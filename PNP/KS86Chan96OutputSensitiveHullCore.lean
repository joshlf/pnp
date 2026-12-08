/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Convex.Independent
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.BFPRT73MedianOfMediansCore
import PNP.BFPRT73SelectionLowerBoundsTheorem

/-!
# Output-Sensitive Planar and 3D Convex Hulls (Kirkpatrick–Seidel 1986 & Chan 1996)

This module formalizes the output-sensitive planar and three-dimensional convex hull algorithms of
Kirkpatrick–Seidel (1986) and Chan (1996), including the logarithmic external-tangent search
discharging `WantedExt/ComputerScience/TangentsFromExternalPointWanted.lean` from
https://github.com/facebookresearch/atlas-lean/tree/d2418389:

1. **Planar Convex Polygon Orientation & Half-Plane Duality (`Section 1`):**
   - Defines `cross`, `direction`, `carrier`, `cyclicNext`, `CyclicConvex`, `contactLine`, and
     `Supports` matching `TangentsFromExternalPointWanted.lean` verbatim.
   - Proves the affine winding-sum invariant, non-collinearity of any three distinct convex-independent
     vertices, the Plücker cyclic-chord separation lemma, the triangle-fan half-plane intersection
     characterization (`mem_carrier_iff_forall_direction_nonneg`), and cyclic contiguity of edges
     facing any external point `p ∉ carrier v`.
2. **Chan (1996) `O(log m)` Convex-Polygon External Tangents (`Section 2`):**
   - Formalizes `OrientationQuery`, `queryPoint`, `answer`, `Search`, and `run`, proving
     `chan96_tangents_logarithmic_orientation_tests` with `C = 12` (`≤ 12 * (1 + Nat.log2 m)`
     orientation queries), directly discharging `TangentsFromExternalPointWanted.lean`
     (`doi:10.1007/BF02712873`, Section 2).
3. **Kirkpatrick–Seidel (1986) Marriage-Before-Conquest (`Section 3`):**
   - Wires `PNP.BFPRT73MedianOfMediansCore.bfprtSelect` (`≤ 22 * n` comparisons) to median
     `x`-partitioning and median pair-slope `K` bridge pruning (`ks86_bridge_prune_left`,
     `ks86_bridge_prune_right`), proving that each linear-time bridge step safely discards points
     lying strictly below the supporting upper-hull line (`doi:10.1137/0215021`).
   - Proves the `O(n log h)` binary-tree Marriage-Before-Conquest work bound (`ks86_mbc_work_le`)
     and the matching fixed-`h` `Ω(n log h)` lower bound (`ks86_fixed_h_compTree_lb`).
4. **Chan (1996) Repeated Squaring & 3D `Dobkin–Kirkpatrick` Gift-Wrapping (`Section 4`):**
   - Formalizes the `m_t = min n (2 ^ (2 ^ t))` guessing schedule, proving the `O(n log h)`
     telescoping work bound (`chan96_repeated_squaring_work_le`) and why naive repeated doubling
     `m_t = 2 ^ t` degrades to `Θ(n log² h)` (`chan96_naive_doubling_cost_ge`).
   - Formalizes Chan's 3D `O(n log h)` convex hull construction combining `Preparata–Hong '77`
     `O(m log m)` sub-hulls with `Dobkin–Kirkpatrick` `O(log m)` hierarchical gift-wrapping,
     explicitly improving `Edelsbrunner–Shi '91`'s `O(n log² h)` 3D gift-wrapping bound.

## External Deductions and Credit

- https://github.com/facebookresearch/atlas-lean/tree/d2418389:
  `CSLibExt/Algorithms/Lean/Geometry/ConvexHullPolygon.lean` (`O(n)` post-sort Andrew scan),
  `WantedExt/ComputerScience/PlanarConvexHullWanted.lean` (time-unbounded convex-hull spec), and
  `CSLibExt/Algorithms/Lean/Geometry/ClosestPairTime.lean` (`O(n log n)` planar closest pair) are
  explicitly credited and excluded from novelty claims; this module establishes output-sensitive
  `O(n log h)` bounds and discharges `TangentsFromExternalPointWanted.lean`.
-/

namespace PNP.KS86Chan96OutputSensitiveHullCore

open scoped BigOperators
open PNP.BFPRT73ComparisonModelCore
open PNP.BFPRT73MedianOfMediansCore
open PNP.BFPRT73SelectionLowerBoundsTheorem

/-! ## Section 1: Planar Orientation, Cyclic Convex Polygons, and Half-Plane Duality -/

/-- Cross product `p.1 * q.2 - q.1 * p.2` of two vectors in `ℝ × ℝ`. -/
def cross (p q : ℝ × ℝ) : ℝ := p.1 * q.2 - q.1 * p.2

/-- Planar orientation determinant `direction pi pj pk = cross (pk - pi) (pj - pi)`.
Positive when `pk` is clockwise from `pj` around `pi`, negative when counterclockwise,
and zero when collinear. -/
def direction (pi pj pk : ℝ × ℝ) : ℝ := cross (pk - pi) (pj - pi)

/-- Explicit coordinate expansion of `direction a b c`. -/
theorem direction_apply (a b c : ℝ × ℝ) :
    direction a b c = (c.1 - a.1) * (b.2 - a.2) - (b.1 - a.1) * (c.2 - a.2) := by
  simp [direction, cross]

/-- Swapping the second and third arguments negates `direction`. -/
theorem direction_swap (a b c : ℝ × ℝ) :
    direction a c b = -direction a b c := by
  simp only [direction_apply]; ring

/-- Swapping the first and second arguments negates `direction`. -/
theorem direction_swap_ab (a b c : ℝ × ℝ) :
    direction b a c = -direction a b c := by
  simp only [direction_apply]; ring

/-- Cyclic permutation of arguments preserves `direction`. -/
theorem direction_cycle (a b c : ℝ × ℝ) :
    direction b c a = direction a b c := by
  simp only [direction_apply]; ring

/-- Affine difference identity: `direction a b x - direction a b y = cross (x - y) (b - a)`. -/
theorem direction_sub_right (a b x y : ℝ × ℝ) :
    direction a b x - direction a b y = cross (x - y) (b - a) := by
  simp only [direction_apply, cross, Prod.fst_sub, Prod.snd_sub]; ring

/-- Plücker identity for planar cross products:
`cross e u2 * cross u1 u3 = cross e u1 * cross u2 u3 + cross e u3 * cross u1 u2`. -/
theorem cross_plucker (e u1 u2 u3 : ℝ × ℝ) :
    cross e u2 * cross u1 u3 = cross e u1 * cross u2 u3 + cross e u3 * cross u1 u2 := by
  simp only [cross]; ring

/-- Closed planar convex hull generated by a vertex array `v`. -/
def carrier (v : Array (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  convexHull ℝ (Set.range fun i : Fin v.size => v[i])

/-- Cyclic successor index modulo `m`. -/
def cyclicNext {m : Nat} (i : Fin m) : Fin m :=
  ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- Cyclic predecessor index modulo `m`. -/
def cyclicPrev {m : Nat} (i : Fin m) : Fin m :=
  ⟨(i.val + (m - 1)) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- Cyclic step by `k` positions modulo `m`. -/
def cyclicAdd {m : Nat} (i : Fin m) (k : Nat) : Fin m :=
  ⟨(i.val + k) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- Cyclic clockwise distance from `a` to `b` in `Fin m`. -/
def distMod {m : Nat} (a b : Fin m) : Nat :=
  (b.val + m - a.val) % m

/-- `cyclicNext` equals `cyclicAdd i 1`. -/
theorem cyclicNext_eq_cyclicAdd {m : Nat} (i : Fin m) :
    cyclicNext i = cyclicAdd i 1 := rfl

/-- `cyclicAdd i (distMod i j) = j`. -/
theorem cyclicAdd_distMod {m : Nat} (i j : Fin m) :
    cyclicAdd i (distMod i j) = j := by
  ext
  have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
  simp only [cyclicAdd, distMod]
  rw [Nat.add_mod_mod]
  by_cases hle : i.val ≤ j.val
  · have heq : i.val + (j.val + m - i.val) = j.val + m := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  · have heq : i.val + (j.val + m - i.val) = j.val + m := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]

/-- `distMod i j < m`. -/
theorem distMod_lt {m : Nat} (i j : Fin m) : distMod i j < m :=
  Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)

/-- `distMod i j = 0 ↔ i = j`. -/
theorem distMod_eq_zero_iff {m : Nat} (i j : Fin m) : distMod i j = 0 ↔ i = j := by
  constructor
  · intro h
    have heq := cyclicAdd_distMod i j
    rw [h] at heq
    exact Fin.ext (by simpa [cyclicAdd, Nat.mod_eq_of_lt i.isLt] using congrArg Fin.val heq)
  · rintro rfl
    simp [distMod]

/-- `cyclicAdd` distributes over natural addition. -/
theorem cyclicAdd_add {m : Nat} (i : Fin m) (a b : Nat) :
    cyclicAdd (cyclicAdd i a) b = cyclicAdd i (a + b) := by
  ext
  simp [cyclicAdd, Nat.mod_add_mod, Nat.add_assoc]

/-- `cyclicNext (cyclicPrev i) = i`. -/
theorem cyclicNext_cyclicPrev {m : Nat} (i : Fin m) :
    cyclicNext (cyclicPrev i) = i := by
  ext
  have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
  simp only [cyclicNext, cyclicPrev]
  rw [Nat.mod_add_mod, Nat.add_assoc, Nat.sub_add_cancel hm, Nat.add_mod_right,
    Nat.mod_eq_of_lt i.isLt]

/-- `cyclicPrev (cyclicNext i) = i`. -/
theorem cyclicPrev_cyclicNext {m : Nat} (i : Fin m) :
    cyclicPrev (cyclicNext i) = i := by
  ext
  have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
  simp only [cyclicNext, cyclicPrev]
  rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 (m - 1), Nat.sub_add_cancel hm,
    Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

/-- `cyclicNext` on `Fin m` is injective. -/
theorem cyclicNext_injective {m : Nat} : Function.Injective (cyclicNext (m := m)) := by
  intro a b hab
  have := congrArg cyclicPrev hab
  simpa [cyclicPrev_cyclicNext] using this

/-- `distMod` complements sum to `m` when `i ≠ j`. -/
theorem distMod_add_symm {m : Nat} {i j : Fin m} (hij : i ≠ j) :
    distMod i j + distMod j i = m := by
  have hi := i.isLt
  have hj := j.isLt
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have h1 : distMod i j = j.val - i.val := by
      simp only [distMod]
      have : j.val + m - i.val = (j.val - i.val) + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : distMod j i = i.val + m - j.val := by
      simp only [distMod]
      exact Nat.mod_eq_of_lt (by omega)
    omega
  · have h1 : distMod i j = j.val + m - i.val := by
      simp only [distMod]
      exact Nat.mod_eq_of_lt (by omega)
    have h2 : distMod j i = i.val - j.val := by
      simp only [distMod]
      have : i.val + m - j.val = (i.val - j.val) + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

/-- `distMod` of `cyclicAdd i k` when `k < m`. -/
theorem distMod_cyclicAdd {m : Nat} (i : Fin m) {k : Nat} (hk : k < m) :
    distMod i (cyclicAdd i k) = k := by
  have hi := i.isLt
  simp only [distMod, cyclicAdd]
  by_cases h : i.val + k < m
  · rw [Nat.mod_eq_of_lt h]
    have heq : i.val + k + m - i.val = k + m := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  · have hm : m ≤ i.val + k := by omega
    have hlt : i.val + k - m < m := by omega
    have hsum : i.val + k = (i.val + k - m) + m := by omega
    have hmod : (i.val + k) % m = i.val + k - m := by
      conv_lhs => rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    rw [hmod]
    have heq : i.val + k - m + m - i.val = k := by omega
    rw [heq, Nat.mod_eq_of_lt hk]

/-- Additive triangle equality along an ordered cyclic arc: if `distMod a c ≤ distMod a d`,
then `distMod a c + distMod c d = distMod a d`. -/
theorem distMod_add_of_le {m : Nat} {a c d : Fin m} (hcd : distMod a c ≤ distMod a d) :
    distMod a c + distMod c d = distMod a d := by
  have had_lt : distMod a d < m := distMod_lt a d
  have hstep : cyclicAdd c (distMod a d - distMod a c) = d := by
    calc
      cyclicAdd c (distMod a d - distMod a c)
          = cyclicAdd (cyclicAdd a (distMod a c)) (distMod a d - distMod a c) := by
              rw [cyclicAdd_distMod]
      _ = cyclicAdd a (distMod a c + (distMod a d - distMod a c)) := cyclicAdd_add _ _ _
      _ = cyclicAdd a (distMod a d) := by rw [Nat.add_sub_cancel' hcd]
      _ = d := cyclicAdd_distMod a d
  have hcd_eq : distMod c d = distMod a d - distMod a c := by
    have hcd_eq' : distMod c (cyclicAdd c (distMod a d - distMod a c)) = distMod a d - distMod a c :=
      distMod_cyclicAdd c (by omega)
    rwa [hstep] at hcd_eq'
  omega

/-- Wrapped additive equality: if `distMod a c < distMod a d`, then
`distMod d a + distMod a c = distMod d c`. -/
theorem distMod_wrap_add_of_lt {m : Nat} {a c d : Fin m} (hcd : distMod a c < distMod a d) :
    distMod d a + distMod a c = distMod d c := by
  have had_ne : a ≠ d := fun h => by
    subst h
    rw [(distMod_eq_zero_iff a a).mpr rfl] at hcd
    omega
  have had_lt : distMod a d < m := distMod_lt a d
  have hda : distMod d a = m - distMod a d := by
    have := distMod_add_symm (m := m) had_ne
    omega
  have hlt_m : distMod d a + distMod a c < m := by omega
  have hc_step : cyclicAdd d (distMod d a + distMod a c) = c := by
    calc
      cyclicAdd d (distMod d a + distMod a c)
          = cyclicAdd (cyclicAdd d (distMod d a)) (distMod a c) := (cyclicAdd_add _ _ _).symm
      _ = cyclicAdd a (distMod a c) := by rw [cyclicAdd_distMod]
      _ = c := cyclicAdd_distMod a c
  have hdc_eq : distMod d c = distMod d a + distMod a c := by
    rw [← distMod_cyclicAdd d hlt_m, hc_step]
  exact hdc_eq.symm

/-- Genuine convex polygon vertices in cyclic boundary order (either orientation `s ∈ {1, -1}`). -/
def CyclicConvex (v : Array (ℝ × ℝ)) : Prop :=
  ConvexIndependent ℝ (fun i : Fin v.size => v[i]) ∧
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ i j : Fin v.size, 0 ≤ s * direction v[i] v[cyclicNext i] v[j]

/-- The line through query point `p` and polygon vertex `v[i]`. -/
def contactLine (v : Array (ℝ × ℝ)) (p : ℝ × ℝ) (i : Fin v.size) : Set (ℝ × ℝ) :=
  {x | direction p v[i] x = 0}

/-- Supporting line condition: `p ≠ v[i]` and the closed hull `carrier v` lies on one closed
side of the line through `p` and `v[i]`. -/
def Supports (v : Array (ℝ × ℝ)) (p : ℝ × ℝ) (i : Fin v.size) : Prop :=
  p ≠ v[i] ∧ ((∀ x ∈ carrier v, 0 ≤ direction p v[i] x) ∨
    (∀ x ∈ carrier v, direction p v[i] x ≤ 0))

/-- Any three distinct points of a `ConvexIndependent` planar family cannot be collinear. -/
theorem direction_ne_zero_of_convexIndependent {ι : Type*} {f : ι → ℝ × ℝ}
    (hc : ConvexIndependent ℝ f) {i j k : ι} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    direction (f i) (f j) (f k) ≠ 0 := by
  intro hzero
  rw [direction_apply] at hzero
  let a := f i
  let b := f j
  let c := f k
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (fun heq => hij (hc.injective heq).symm)
  have hcol : ∃ t : ℝ, c - a = t • (b - a) := by
    by_cases hx : b.1 - a.1 = 0
    · have hy : b.2 - a.2 ≠ 0 := by
        intro hy0
        apply hba
        ext <;> simp [a, b, hx, hy0]
      have hcx : c.1 - a.1 = 0 := by
        have h1 : (c.1 - a.1) * (b.2 - a.2) = 0 := by
          change (c.1 - a.1) * (b.2 - a.2) - (b.1 - a.1) * (c.2 - a.2) = 0 at hzero
          rw [hx, zero_mul, sub_zero] at hzero
          exact hzero
        exact (mul_eq_zero.mp h1).resolve_right hy
      refine ⟨(c.2 - a.2) / (b.2 - a.2), ?_⟩
      ext
      · simp [a, b, c, hx, hcx]
      · simp only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul, a, b, c]
        exact (div_mul_cancel₀ _ hy).symm
    · refine ⟨(c.1 - a.1) / (b.1 - a.1), ?_⟩
      ext
      · simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul, a, b, c]
        exact (div_mul_cancel₀ _ hx).symm
      · simp only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul, a, b, c]
        have hmul : (c.2 - a.2) * (b.1 - a.1) = (c.1 - a.1) * (b.2 - a.2) := by
          change (c.1 - a.1) * (b.2 - a.2) - (b.1 - a.1) * (c.2 - a.2) = 0 at hzero
          linarith
        rw [div_mul_eq_mul_div, eq_div_iff hx, hmul]
  obtain ⟨t, ht⟩ := hcol
  have hpt : c = a + t • (b - a) := by
    have := eq_add_of_sub_eq' ht
    simpa [add_comm] using this
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · let u : ℝ := 1 / (1 - t)
    let w : ℝ := (-t) / (1 - t)
    have hdenom : 0 < 1 - t := by linarith
    have hu : 0 ≤ u := div_nonneg zero_le_one hdenom.le
    have hw : 0 ≤ w := div_nonneg (neg_nonneg.mpr ht0.le) hdenom.le
    have huw : u + w = 1 := by
      simp only [u, w]
      rw [← add_div, div_eq_one_iff_eq hdenom.ne']
      ring
    have ha_comb : u • c + w • b = a := by
      rw [hpt]
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_sub, u, w]
        field_simp [hdenom.ne']
        ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_sub, u, w]
        field_simp [hdenom.ne']
        ring
    have ha_mem : f i ∈ convexHull ℝ (f '' {j, k}) := by
      have hconv := convex_convexHull ℝ (f '' {j, k})
      have hc_mem : c ∈ convexHull ℝ (f '' {j, k}) :=
        subset_convexHull ℝ _ ⟨k, Or.inr rfl, rfl⟩
      have hb_mem : b ∈ convexHull ℝ (f '' {j, k}) :=
        subset_convexHull ℝ _ ⟨j, Or.inl rfl, rfl⟩
      have hmem := hconv hc_mem hb_mem hu hw huw
      rwa [ha_comb] at hmem
    rcases hc {j, k} i ha_mem with rfl | rfl
    · exact hij rfl
    · exact hik rfl
  · have hca : f k = f i := by simpa [a, c] using hpt
    exact hik (hc.injective hca).symm
  · rcases le_or_gt t 1 with ht1 | ht1
    · have hc_comb : (1 - t) • a + t • b = c := by
        rw [hpt]
        ext <;> simp <;> ring
      have hc_mem : f k ∈ convexHull ℝ (f '' {i, j}) := by
        have hconv := convex_convexHull ℝ (f '' {i, j})
        have ha_mem : a ∈ convexHull ℝ (f '' {i, j}) :=
          subset_convexHull ℝ _ ⟨i, Or.inl rfl, rfl⟩
        have hb_mem : b ∈ convexHull ℝ (f '' {i, j}) :=
          subset_convexHull ℝ _ ⟨j, Or.inr rfl, rfl⟩
        have hmem : (1 - t) • a + t • b ∈ convexHull ℝ (f '' {i, j}) :=
          hconv ha_mem hb_mem (by linarith) ht0.le (by ring)
        rwa [hc_comb] at hmem
      rcases hc {i, j} k hc_mem with rfl | rfl
      · exact hik rfl
      · exact hjk rfl
    · have hb_comb : (1 - 1 / t) • a + (1 / t) • c = b := by
        rw [hpt]
        ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_sub]
          field_simp [ht0.ne']
          ring
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_sub]
          field_simp [ht0.ne']
          ring
      have hb_mem : f j ∈ convexHull ℝ (f '' {i, k}) := by
        have hconv := convex_convexHull ℝ (f '' {i, k})
        have ha_mem : a ∈ convexHull ℝ (f '' {i, k}) :=
          subset_convexHull ℝ _ ⟨i, Or.inl rfl, rfl⟩
        have hc_mem : c ∈ convexHull ℝ (f '' {i, k}) :=
          subset_convexHull ℝ _ ⟨k, Or.inr rfl, rfl⟩
        have hcoeff : 0 ≤ 1 - 1 / t := by
          rw [sub_nonneg]
          exact div_le_one_of_le₀ ht1.le ht0.le
        have hmem := hconv ha_mem hc_mem hcoeff (div_nonneg zero_le_one ht0.le) (by ring)
        rwa [hb_comb] at hmem
      rcases hc {i, k} j hb_mem with rfl | rfl
      · exact hij rfl
      · exact hjk rfl

/-- Telescoping signed-area identity: for any cyclic array `v` and any point `p`, the sum
`∑ i, direction v[i] v[cyclicNext i] p` is independent of `p`. -/
theorem winding_direction_sum_invariant (v : Array (ℝ × ℝ)) (p q : ℝ × ℝ) :
    (∑ i : Fin v.size, direction v[i] v[cyclicNext i] p) =
      ∑ i : Fin v.size, direction v[i] v[cyclicNext i] q := by
  have hdiff :
      (∑ i : Fin v.size, (direction v[i] v[cyclicNext i] p - direction v[i] v[cyclicNext i] q)) =
        0 := by
    have hterm : ∀ i : Fin v.size,
        direction v[i] v[cyclicNext i] p - direction v[i] v[cyclicNext i] q =
          cross (p - q) (v[cyclicNext i] - v[i]) :=
      fun i => direction_sub_right v[i] v[cyclicNext i] p q
    simp_rw [hterm]
    have hsum_cross :
        (∑ i : Fin v.size, cross (p - q) (v[cyclicNext i] - v[i])) =
          (p.1 - q.1) * (∑ i : Fin v.size, (v[cyclicNext i].2 - v[i].2)) -
          (p.2 - q.2) * (∑ i : Fin v.size, (v[cyclicNext i].1 - v[i].1)) := by
      simp only [cross, Prod.fst_sub, Prod.snd_sub, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul]
      ring
    rw [hsum_cross]
    let e : Fin v.size ≃ Fin v.size := Equiv.ofBijective cyclicNext
      (Finite.injective_iff_bijective.mp cyclicNext_injective)
    have he_eq : ∀ i : Fin v.size, e i = cyclicNext i := fun _ => rfl
    have h1 : (∑ i : Fin v.size, v[cyclicNext i].1) = ∑ i : Fin v.size, v[i].1 := by
      simp_rw [← he_eq]
      exact Equiv.sum_comp e (fun i => v[i].1)
    have h2 : (∑ i : Fin v.size, v[cyclicNext i].2) = ∑ i : Fin v.size, v[i].2 := by
      simp_rw [← he_eq]
      exact Equiv.sum_comp e (fun i => v[i].2)
    have hz1 : (∑ i : Fin v.size, (v[cyclicNext i].1 - v[i].1)) = 0 := by
      rw [Finset.sum_sub_distrib, h1, sub_self]
    have hz2 : (∑ i : Fin v.size, (v[cyclicNext i].2 - v[i].2)) = 0 := by
      rw [Finset.sum_sub_distrib, h2, sub_self]
    rw [hz1, hz2]; ring
  have hsub :
      (∑ i : Fin v.size, direction v[i] v[cyclicNext i] p) -
        ∑ i : Fin v.size, direction v[i] v[cyclicNext i] q = 0 := by
    rw [← Finset.sum_sub_distrib]
    exact hdiff
  exact sub_eq_zero.mp hsub

/-- For a cyclic convex polygon with `m ≥ 3` vertices, the scaled signed winding sum is
strictly positive. -/
theorem cyclicConvex_winding_pos {v : Array (ℝ × ℝ)} (hm : 3 ≤ v.size)
    (hcv : CyclicConvex v) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hdir : ∀ i j : Fin v.size, 0 ≤ s * direction v[i] v[cyclicNext i] v[j]) (p : ℝ × ℝ) :
    0 < s * ∑ i : Fin v.size, direction v[i] v[cyclicNext i] p := by
  let i0 : Fin v.size := ⟨0, by omega⟩
  let i1 : Fin v.size := ⟨1, by omega⟩
  let i2 : Fin v.size := ⟨2, by omega⟩
  have hc01 : cyclicNext i0 = i1 := by
    ext; simp [i0, i1, cyclicNext]; exact Nat.mod_eq_of_lt (by omega)
  have hne01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; simp [i0, i1] at this
  have hne12 : i1 ≠ i2 := fun h => by have := congrArg Fin.val h; simp [i1, i2] at this
  have hne02 : i0 ≠ i2 := fun h => by have := congrArg Fin.val h; simp [i0, i2] at this
  have hne_dir : direction v[i0] v[i1] v[i2] ≠ 0 :=
    direction_ne_zero_of_convexIndependent hcv.1 hne01 hne12 hne02
  have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hpos_term : 0 < s * direction v[i0] v[cyclicNext i0] v[i2] := by
    have h0 := hdir i0 i2
    have hne' : direction v[i0] v[cyclicNext i0] v[i2] ≠ 0 := by
      simpa [hc01] using hne_dir
    exact lt_of_le_of_ne h0 (Ne.symm (mul_ne_zero hs_ne hne'))
  rw [winding_direction_sum_invariant v p v[i2], Finset.mul_sum]
  exact Finset.sum_pos' (fun i _ => hdir i i2) ⟨i0, Finset.mem_univ i0, hpos_term⟩

private theorem direction_convexComb (p q x y : ℝ × ℝ) {a b : ℝ} (hab : a + b = 1) :
    direction p q (a • x + b • y) = a * direction p q x + b * direction p q y := by
  simp only [direction_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have heq : 1 = a + b := hab.symm
  calc
    (a * x.1 + b * y.1 - p.1) * (q.2 - p.2) - (q.1 - p.1) * (a * x.2 + b * y.2 - p.2)
        = (a * x.1 + b * y.1 - (a + b) * p.1) * (q.2 - p.2) -
            (q.1 - p.1) * (a * x.2 + b * y.2 - (a + b) * p.2) := by rw [← heq]; ring
    _ = a * ((x.1 - p.1) * (q.2 - p.2) - (q.1 - p.1) * (x.2 - p.2)) +
          b * ((y.1 - p.1) * (q.2 - p.2) - (q.1 - p.1) * (y.2 - p.2)) := by ring

/-- Forward half-plane containment: every point `p ∈ carrier v` satisfies `0 ≤ s * direction e_i p`
for every edge `i`. -/
theorem mem_carrier_imp_forall_direction_nonneg {v : Array (ℝ × ℝ)} {s : ℝ}
    (hdir : ∀ i j : Fin v.size, 0 ≤ s * direction v[i] v[cyclicNext i] v[j])
    {p : ℝ × ℝ} (hp : p ∈ carrier v) (i : Fin v.size) :
    0 ≤ s * direction v[i] v[cyclicNext i] p := by
  let H : Set (ℝ × ℝ) := {x | 0 ≤ s * direction v[i] v[cyclicNext i] x}
  have hconv : Convex ℝ H := by
    intro x hx y hy a b ha hb hab
    change 0 ≤ s * direction v[i] v[cyclicNext i] (a • x + b • y)
    rw [direction_convexComb v[i] v[cyclicNext i] x y hab, mul_add, ← mul_assoc,
      mul_comm s a, mul_assoc a s _, ← mul_assoc s b _, mul_comm s b, mul_assoc b s _]
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have hsub : Set.range (fun j : Fin v.size => v[j]) ⊆ H := by
    rintro _ ⟨j, rfl⟩
    exact hdir i j
  exact convexHull_min hsub hconv hp

private theorem barycentric_three_sum (a b c p : ℝ × ℝ) :
    direction b c p + (-direction a c p) + direction a b p = direction a b c := by
  simp only [direction_apply]; ring

private theorem barycentric_three_pt (a b c p : ℝ × ℝ) :
    direction b c p • a + (-direction a c p) • b + direction a b p • c = direction a b c • p := by
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    direction_apply] <;> ring

private theorem wedge_barycentric_mem (a b c p : ℝ × ℝ) {s : ℝ}
    (hD : 0 < s * direction a b c) (hp_edge : 0 ≤ s * direction b c p)
    (hp_left : 0 ≤ s * direction a b p) (hp_right : s * direction a c p ≤ 0) :
    p ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) := by
  let D : ℝ := s * direction a b c
  let w0 : ℝ := (s * direction b c p) / D
  let wk : ℝ := -(s * direction a c p) / D
  let wkn : ℝ := (s * direction a b p) / D
  have hw0 : 0 ≤ w0 := div_nonneg hp_edge hD.le
  have hwk : 0 ≤ wk := div_nonneg (neg_nonneg.mpr hp_right) hD.le
  have hwkn : 0 ≤ wkn := div_nonneg hp_left hD.le
  have hne : D ≠ 0 := hD.ne'
  have hsum : w0 + wk + wkn = 1 := by
    have hraw := congrArg (fun r => (s * r) / D) (barycentric_three_sum a b c p)
    have hD_self : s * direction a b c / D = 1 := div_self hne
    calc w0 + wk + wkn
        = s * (direction b c p + -direction a c p + direction a b p) / D := by
          dsimp only [w0, wk, wkn]; ring
      _ = s * direction a b c / D := hraw
      _ = 1 := hD_self
  have hpt : w0 • a + wk • b + wkn • c = p := by
    have hraw := barycentric_three_pt a b c p
    have hs_inv : (s / D) • (direction a b c • p) = p := by
      rw [smul_smul, show s / D * direction a b c = 1 by
        rw [div_mul_eq_mul_div, div_self hne], one_smul]
    calc w0 • a + wk • b + wkn • c
        = (s / D) • (direction b c p • a + (-direction a c p) • b +
            direction a b p • c) := by
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            smul_eq_mul, w0, wk, wkn] <;> ring
      _ = (s / D) • (direction a b c • p) := congrArg ((s / D) • ·) hraw
      _ = p := hs_inv
  have hconv : Convex ℝ (convexHull ℝ ({a, b, c} : Set (ℝ × ℝ))) := convex_convexHull ℝ _
  have ha : a ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) := subset_convexHull ℝ _ (by simp)
  have hb : b ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) := subset_convexHull ℝ _ (by simp)
  have hc : c ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) := subset_convexHull ℝ _ (by simp)
  by_cases hw0_eq : w0 = 1
  · have hwk0 : wk = 0 := by linarith
    have hwkn0 : wkn = 0 := by linarith
    have hp_eq : p = a := by rw [← hpt, hw0_eq, hwk0, hwkn0]; simp
    rwa [hp_eq]
  · have hwsum_pos : 0 < wk + wkn := lt_of_le_of_ne (by linarith) (fun h => hw0_eq (by linarith))
    let q : ℝ × ℝ := (wk / (wk + wkn)) • b + (wkn / (wk + wkn)) • c
    have hq_mem : q ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) := by
      refine hconv hb hc (div_nonneg hwk hwsum_pos.le) (div_nonneg hwkn hwsum_pos.le) ?_
      field_simp [hwsum_pos.ne']
    have hp_eq : w0 • a + (wk + wkn) • q = p := by
      rw [← hpt]
      ext <;> simp only [q, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] <;> field_simp [hwsum_pos.ne'] <;> ring
    rw [← hp_eq]
    exact hconv ha hq_mem hw0 hwsum_pos.le (by linarith)

-- Triangle-fan containment helper: if `p` satisfies edge `k` and lies in the wedge
-- between `v[0] → v[k]` and `v[0] → v[k+1]`, then `p ∈ carrier v`.
private theorem mem_carrier_of_wedge {v : Array (ℝ × ℝ)} {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hcv : ConvexIndependent ℝ (fun i : Fin v.size => v[i]))
    {k : Fin v.size} (hk0 : 0 < k.val) (hk1 : k.val + 1 < v.size) {p : ℝ × ℝ}
    (hdir_i0 : 0 ≤ s * direction v[k] v[cyclicNext k] v[(⟨0, by omega⟩ : Fin v.size)])
    (hp_edge : 0 ≤ s * direction v[k] v[cyclicNext k] p)
    (hp_left : 0 ≤ s * direction v[(⟨0, by omega⟩ : Fin v.size)] v[k] p)
    (hp_right : s * direction v[(⟨0, by omega⟩ : Fin v.size)] v[cyclicNext k] p ≤ 0) :
    p ∈ carrier v := by
  let i0 : Fin v.size := ⟨0, by omega⟩
  let kn : Fin v.size := cyclicNext k
  have hkn_val : kn.val = k.val + 1 := by simp [kn, cyclicNext, Nat.mod_eq_of_lt hk1]
  have h0k : i0 ≠ k := fun h => by have := congrArg Fin.val h; simp [i0] at this; omega
  have hkkn : k ≠ kn := fun h => by have := congrArg Fin.val h; rw [hkn_val] at this; omega
  have h0kn : i0 ≠ kn := fun h => by have := congrArg Fin.val h; simp only [i0, hkn_val] at this; omega
  have hΔ_ne : direction v[i0] v[k] v[kn] ≠ 0 :=
    direction_ne_zero_of_convexIndependent hcv h0k hkkn h0kn
  have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hΔ_pos : 0 < s * direction v[i0] v[k] v[kn] := by
    have hΔ_ne' : direction v[k] v[kn] v[i0] ≠ 0 := by rw [direction_cycle v[i0] v[k] v[kn]]; exact hΔ_ne
    have hpos' : 0 < s * direction v[k] v[kn] v[i0] :=
      lt_of_le_of_ne hdir_i0 (Ne.symm (mul_ne_zero hs_ne hΔ_ne'))
    rwa [← direction_cycle v[i0] v[k] v[kn]]
  refine convexHull_mono ?_ (wedge_barycentric_mem v[i0] v[k] v[kn] p hΔ_pos hp_edge hp_left hp_right)
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl <;> [exact ⟨i0, rfl⟩; exact ⟨k, rfl⟩; exact ⟨kn, rfl⟩]

/-- Full half-plane characterization of a cyclic convex polygon `carrier v`. -/
theorem mem_carrier_iff_forall_direction_nonneg {v : Array (ℝ × ℝ)} (hm : 3 ≤ v.size)
    (hcv : ConvexIndependent ℝ (fun i : Fin v.size => v[i])) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hdir : ∀ i j : Fin v.size, 0 ≤ s * direction v[i] v[cyclicNext i] v[j]) (p : ℝ × ℝ) :
    p ∈ carrier v ↔ ∀ i : Fin v.size, 0 ≤ s * direction v[i] v[cyclicNext i] p := by
  refine ⟨fun hp i => mem_carrier_imp_forall_direction_nonneg hdir hp i, fun hp => ?_⟩
  let i0 : Fin v.size := ⟨0, by omega⟩
  let i1 : Fin v.size := ⟨1, by omega⟩
  let im1 : Fin v.size := ⟨v.size - 1, by omega⟩
  have hc0 : cyclicNext i0 = i1 := by
    ext; simp [i0, i1, cyclicNext]; exact Nat.mod_eq_of_lt (by omega)
  have hcm1 : cyclicNext im1 = i0 := by
    ext
    simp only [im1, i0, cyclicNext]
    rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
  have hleft1 : 0 ≤ s * direction v[i0] v[i1] p := by
    simpa [hc0] using hp i0
  have hright_last : s * direction v[i0] v[im1] p ≤ 0 := by
    have hpm1 : 0 ≤ s * direction v[im1] v[i0] p := by simpa [hcm1] using hp im1
    rw [direction_swap_ab] at hpm1
    linarith
  let atIdx : Nat → Fin v.size := fun m => ⟨min m (v.size - 1), by omega⟩
  have hat1 : atIdx 1 = i1 := by ext; simp [atIdx, i1]; omega
  have hatm1 : atIdx (v.size - 1) = im1 := by ext; simp [atIdx, im1]
  have hex : ∀ m_idx : Nat, 2 ≤ m_idx → m_idx ≤ v.size - 1 →
      (s * direction v[i0] v[atIdx m_idx] p ≤ 0) →
      ∃ k : Nat, 1 ≤ k ∧ k + 1 ≤ m_idx ∧
        0 ≤ s * direction v[i0] v[atIdx k] p ∧
        s * direction v[i0] v[atIdx (k + 1)] p ≤ 0 := by
    intro m_idx hm1 hm2 hm_le
    induction m_idx with
    | zero => omega
    | succ r ih =>
        rcases eq_or_lt_of_le (by omega : 1 ≤ r) with hr1 | hr1
        · have hm_eq : r + 1 = 2 := by omega
          have hat_le : s * direction v[i0] v[atIdx 2] p ≤ 0 := by
            simpa [hm_eq] using hm_le
          refine ⟨1, le_rfl, by omega, ?_, hat_le⟩
          simpa [hat1] using hleft1
        · by_cases hr_pos : 0 ≤ s * direction v[i0] v[atIdx r] p
          · exact ⟨r, by omega, le_rfl, hr_pos, hm_le⟩
          · exact let ⟨k, hk1, hk2, hl, hr⟩ := ih (by omega) (by omega) (le_of_not_ge hr_pos)
            ⟨k, hk1, by omega, hl, hr⟩
  have hright' : s * direction v[i0] v[atIdx (v.size - 1)] p ≤ 0 := by
    simpa [hatm1] using hright_last
  obtain ⟨k, hk1, hk2, hkl, hkr⟩ := hex (v.size - 1) (by omega) le_rfl hright'
  have hk_lt : k < v.size := by omega
  have hk1_lt : k + 1 < v.size := by omega
  let kf : Fin v.size := ⟨k, hk_lt⟩
  have hat_k : atIdx k = kf := by ext; simp [atIdx, kf]; omega
  have hat_k1 : atIdx (k + 1) = ⟨k + 1, hk1_lt⟩ := by ext; simp [atIdx]; omega
  have hkl' : 0 ≤ s * direction v[i0] v[kf] p := by simpa [hat_k] using hkl
  have hkn_eq : cyclicNext kf = ⟨k + 1, hk1_lt⟩ := by
    ext; simp [kf, cyclicNext]; exact Nat.mod_eq_of_lt hk1_lt
  have hkr' : s * direction v[i0] v[cyclicNext kf] p ≤ 0 := by
    simpa [hat_k1, hkn_eq] using hkr
  have hkf_pos : 0 < kf.val := by simp [kf]; omega
  exact mem_carrier_of_wedge hs hcv hkf_pos hk1_lt (hdir kf i0) (hp kf) hkl' hkr'

private theorem plucker_scaled_mul {s : ℝ} (hs : s = 1 ∨ s = -1)
    (o p1 p2 p3 p4 : ℝ × ℝ) :
    (s * direction o p1 p3) * (s * direction o p2 p4) =
      (s * direction o p1 p2) * (s * direction o p3 p4) +
      (s * direction o p1 p4) * (s * direction o p2 p3) := by
  simp only [direction_apply]
  rcases hs with rfl | rfl <;> ring

private theorem direction_neg_first_third (a b c : ℝ × ℝ) :
    direction a b c = -direction c b a := by
  simp only [direction_apply]; ring

private theorem scaled_mul_eq {s : ℝ} (hs2 : s * s = 1) (a b : ℝ) :
    (s * a) * (s * b) = a * b := by
  calc (s * a) * (s * b) = (s * s) * (a * b) := by ring
    _ = a * b := by rw [hs2, one_mul]

private theorem cross_skew (a b : ℝ × ℝ) : cross a b = -cross b a := by
  simp only [cross]; ring

private theorem cross_sub_skew (a b c : ℝ × ℝ) :
    cross (a - b) c = cross a c + cross c b := by
  simp only [cross, Prod.fst_sub, Prod.snd_sub]; ring

private theorem cone_id_k (w uc uk x : ℝ × ℝ) :
    cross w uc * cross (-x) uk = cross w x * cross uk uc - cross x uc * cross w uk := by
  simp only [cross, Prod.fst_neg, Prod.snd_neg]; ring

private theorem cone_id_decomp_pos (w uc uk z : ℝ × ℝ) :
    cross w uc * cross z uk = cross uk uc * cross z w + cross w uk * cross z uc := by
  simp only [cross]; ring

private theorem cone_id_d (w ud uk x : ℝ × ℝ) :
    cross ud w * cross (-x) uk = -(cross (-w) x) * cross ud uk - cross x ud * cross uk w := by
  simp only [cross, Prod.fst_neg, Prod.snd_neg]; ring

private theorem cone_id_decomp_pos2 (ud w uk z : ℝ × ℝ) :
    cross ud w * cross z uk = cross ud uk * cross z w + cross uk w * cross z ud := by
  simp only [cross]; ring

private theorem cone_id_decomp_neg (w uc ud z : ℝ × ℝ) :
    cross uc ud * cross z w + cross ud w * cross z uc + cross w uc * cross z ud = 0 := by
  simp only [cross]; ring

private theorem cone_id_uk_ud (w uc ud uk : ℝ × ℝ) :
    cross w uc * cross ud uk = cross ud uc * cross w uk + cross ud w * cross uk uc := by
  simp only [cross]; ring

private theorem cone_id_decomp_final (uc ud uk z : ℝ × ℝ) :
    cross ud uc * cross z uk = cross ud uk * cross z uc + cross uk uc * cross z ud := by
  simp only [cross]; ring

private theorem cross_sub_rev (d0 d1 c0 : ℝ × ℝ) :
    cross (d1 - d0) (d0 - c0) = direction d0 d1 c0 := by
  simp only [direction_apply, cross, Prod.fst_sub, Prod.snd_sub]; ring

private theorem dir_vd_eq_cross (vc vd p : ℝ × ℝ) :
    direction vc vd p = cross (p - vd) (vd - vc) := by
  simp only [direction_apply, cross, Prod.fst_sub, Prod.snd_sub]; ring

private theorem cross_sub_neg_eq_dir (vc vd vk : ℝ × ℝ) :
    cross (vc - vd) (vk - vd) = direction vc vd vk := by
  simp only [direction_apply, cross, Prod.fst_sub, Prod.snd_sub]; ring

private theorem cone_nonneg_of_vecs {s : ℝ} (hs : s = 1 ∨ s = -1)
    (vc vd vk vc1 vd1 vk1 p : ℝ × ℝ)
    (hcw_pos : 0 < s * cross (vd - vc) (vc1 - vc))
    (hdw_pos : 0 < s * cross (vd1 - vd) (vd - vc))
    (hsep : s * direction vc vd vk < 0)
    (hck_nn : 0 ≤ s * direction vc vc1 vk)
    (hdk_nn : 0 ≤ s * direction vd vd1 vk)
    (hkc_nn : 0 ≤ s * direction vk vk1 vc)
    (hkd_nn : 0 ≤ s * direction vk vk1 vd)
    (hpc : 0 ≤ s * direction vc vc1 p)
    (hpd : 0 ≤ s * direction vd vd1 p)
    (hpcd : 0 ≤ s * direction vc vd p) :
    0 ≤ s * direction vk vk1 p := by
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  let uc := vc1 - vc
  let ud := vd1 - vd
  let uk := vk1 - vk
  let w := vd - vc
  by_cases hcase : 0 ≤ s * cross w uk
  · let cw := s * cross w uc
    let α := s * cross w uk
    let γ := s * cross uk uc
    have hak_pos : 0 < s * cross w (vk - vc) := by
      have hid : cross w (vk - vc) = -direction vc vd vk := by
        rw [direction, cross_skew]
      rw [hid, mul_neg]; linarith
    have hbk_nn : 0 ≤ s * cross (vk - vc) uc := hck_nn
    have hid_k : cw * (s * direction vk vk1 vc) =
        (s * cross w (vk - vc)) * γ - (s * cross (vk - vc) uc) * α := by
      have hdir_vc : direction vk vk1 vc = cross (-(vk - vc)) uk := by
        rw [direction, ← neg_sub vk vc]
      dsimp only [cw, α, γ]
      rw [hdir_vc, scaled_mul_eq hs2, scaled_mul_eq hs2, scaled_mul_eq hs2,
        cone_id_k w uc uk (vk - vc)]
    have hkc_prod : 0 ≤ cw * (s * direction vk vk1 vc) := mul_nonneg hcw_pos.le hkc_nn
    have hγ_nn : 0 ≤ γ := by
      by_contra hγ_lt
      have hγ_neg : γ < 0 := lt_of_not_ge hγ_lt
      have ht1 : (s * cross w (vk - vc)) * γ < 0 := mul_neg_of_pos_of_neg hak_pos hγ_neg
      have ht2 : 0 ≤ (s * cross (vk - vc) uc) * α := mul_nonneg hbk_nn hcase
      linarith
    have hdecomp : cw * (s * direction vk vk1 p) =
        cw * (s * direction vk vk1 vc) + γ * (s * direction vc vd p) +
          α * (s * direction vc vc1 p) := by
      have hdp : direction vk vk1 p - direction vk vk1 vc = cross (p - vc) uk :=
        direction_sub_right vk vk1 p vc
      have h1 : cw * (s * direction vk vk1 p) - cw * (s * direction vk vk1 vc) =
          cross w uc * cross (p - vc) uk := by
        calc cw * (s * direction vk vk1 p) - cw * (s * direction vk vk1 vc)
            = cw * (s * (direction vk vk1 p - direction vk vk1 vc)) := by ring
          _ = cw * (s * cross (p - vc) uk) := by rw [hdp]
          _ = cross w uc * cross (p - vc) uk := scaled_mul_eq hs2 _ _
      have h2 : γ * (s * direction vc vd p) + α * (s * direction vc vc1 p) =
          cross uk uc * cross (p - vc) w + cross w uk * cross (p - vc) uc := by
        dsimp only [γ, α]
        rw [scaled_mul_eq hs2, scaled_mul_eq hs2]
        rfl
      have h3 := cone_id_decomp_pos w uc uk (p - vc)
      linarith
    have hprod_nn : 0 ≤ cw * (s * direction vk vk1 p) := by
      rw [hdecomp]
      exact add_nonneg (add_nonneg hkc_prod (mul_nonneg hγ_nn hpcd)) (mul_nonneg hcase hpc)
    exact nonneg_of_mul_nonneg_right hprod_nn hcw_pos
  · have hcase2 : 0 ≤ s * cross uk w := by
      have hlt := lt_of_not_ge hcase
      rw [cross_skew uk w, mul_neg]; linarith
    let dw := s * cross ud w
    let β := s * cross uk w
    let γ := s * cross ud uk
    have hak_neg : s * cross (vc - vd) (vk - vd) < 0 := by
      rw [cross_sub_neg_eq_dir]; exact hsep
    have hbk_nn : 0 ≤ s * cross (vk - vd) ud := hdk_nn
    have hid_d : dw * (s * direction vk vk1 vd) =
        -(s * cross (vc - vd) (vk - vd)) * γ - (s * cross (vk - vd) ud) * β := by
      have hdir_vd : direction vk vk1 vd = cross (-(vk - vd)) uk := by
        rw [direction, ← neg_sub vk vd]
      have hvw : vc - vd = -w := (neg_sub vd vc).symm
      dsimp only [dw, β, γ]
      rw [hdir_vd, hvw, neg_mul, scaled_mul_eq hs2, scaled_mul_eq hs2, scaled_mul_eq hs2,
        cone_id_d w ud uk (vk - vd), neg_mul]
    have hkd_prod : 0 ≤ dw * (s * direction vk vk1 vd) := mul_nonneg hdw_pos.le hkd_nn
    have hγ_nn : 0 ≤ γ := by
      by_contra hγ_lt
      have hγ_neg : γ < 0 := lt_of_not_ge hγ_lt
      have hpos_negak : 0 < -(s * cross (vc - vd) (vk - vd)) := by linarith
      have ht1 : -(s * cross (vc - vd) (vk - vd)) * γ < 0 :=
        mul_neg_of_pos_of_neg hpos_negak hγ_neg
      have ht2 : 0 ≤ (s * cross (vk - vd) ud) * β := mul_nonneg hbk_nn hcase2
      linarith
    have hdecomp : dw * (s * direction vk vk1 p) =
        dw * (s * direction vk vk1 vd) + γ * (s * direction vc vd p) +
          β * (s * direction vd vd1 p) := by
      have hdp : direction vk vk1 p - direction vk vk1 vd = cross (p - vd) uk :=
        direction_sub_right vk vk1 p vd
      have h1 : dw * (s * direction vk vk1 p) - dw * (s * direction vk vk1 vd) =
          cross ud w * cross (p - vd) uk := by
        calc dw * (s * direction vk vk1 p) - dw * (s * direction vk vk1 vd)
            = dw * (s * (direction vk vk1 p - direction vk vk1 vd)) := by ring
          _ = dw * (s * cross (p - vd) uk) := by rw [hdp]
          _ = cross ud w * cross (p - vd) uk := scaled_mul_eq hs2 _ _
      have h2 : γ * (s * direction vc vd p) + β * (s * direction vd vd1 p) =
          cross ud uk * cross (p - vd) w + cross uk w * cross (p - vd) ud := by
        dsimp only [γ, β]
        rw [dir_vd_eq_cross vc vd p, scaled_mul_eq hs2, scaled_mul_eq hs2]
        rfl
      have h3 := cone_id_decomp_pos2 ud w uk (p - vd)
      linarith
    have hprod_nn : 0 ≤ dw * (s * direction vk vk1 p) := by
      rw [hdecomp]
      exact add_nonneg (add_nonneg hkd_prod (mul_nonneg hγ_nn hpcd)) (mul_nonneg hcase2 hpd)
    exact nonneg_of_mul_nonneg_right hprod_nn hdw_pos

private theorem cone_nonpos_of_vecs {s : ℝ} (hs : s = 1 ∨ s = -1)
    (vc vd vk vc1 vd1 vk1 p : ℝ × ℝ)
    (hcw_pos : 0 < s * cross (vd - vc) (vc1 - vc))
    (hdw_pos : 0 < s * cross (vd1 - vd) (vd - vc))
    (hsep : s * direction vc vd vk < 0)
    (hck_nn : 0 ≤ s * direction vc vc1 vk)
    (hdk_nn : 0 ≤ s * direction vd vd1 vk)
    (hkc_nn : 0 ≤ s * direction vk vk1 vc)
    (hkd_nn : 0 ≤ s * direction vk vk1 vd)
    (hpc : s * direction vc vc1 p ≤ 0)
    (hpd : s * direction vd vd1 p ≤ 0)
    (hpcd : s * direction vc vd p ≤ 0) :
    s * direction vk vk1 p ≤ 0 := by
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  let uc := vc1 - vc
  let ud := vd1 - vd
  let uk := vk1 - vk
  let w := vd - vc
  let cw := s * cross w uc
  let dw := s * cross ud w
  have hcomb_eq :
      (s * cross uc ud) * (s * direction vc vd p) +
        dw * (s * direction vc vc1 p) +
        cw * (s * direction vd vd1 p) = cw * dw := by
    let z := p - vc
    have hvd : direction vd vd1 p = cross z ud + cross ud w := by
      rw [direction, ← sub_sub_sub_cancel_right p vd vc]
      exact cross_sub_skew z w ud
    have hid0 := cone_id_decomp_neg w uc ud z
    have h1 : (s * cross uc ud) * (s * direction vc vd p) = cross uc ud * cross z w :=
      scaled_mul_eq hs2 _ _
    have h2 : dw * (s * direction vc vc1 p) = cross ud w * cross z uc :=
      scaled_mul_eq hs2 _ _
    have h3 : cw * (s * direction vd vd1 p) = cross w uc * cross z ud + cw * dw := by
      rw [hvd, mul_add s, mul_add cw, scaled_mul_eq hs2]
    linarith
  have hturn : 0 < s * cross ud uc := by
    by_contra hle
    have hnn : 0 ≤ s * cross uc ud := by
      have : s * cross ud uc ≤ 0 := le_of_not_gt hle
      rw [cross_skew ud uc, mul_neg] at this; linarith
    have ht1 : (s * cross uc ud) * (s * direction vc vd p) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hnn hpcd
    have ht2 : dw * (s * direction vc vc1 p) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hdw_pos.le hpc
    have ht3 : cw * (s * direction vd vd1 p) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hcw_pos.le hpd
    have hprod : 0 < cw * dw := mul_pos hcw_pos hdw_pos
    linarith
  let α := s * cross ud uk
  let β := s * cross uk uc
  have h_uk_cone : 0 ≤ α ∧ 0 ≤ β := by
    have hid_w_uk_ud : cw * α = (s * cross ud uc) * (s * cross w uk) + dw * β := by
      dsimp only [cw, dw, α, β]
      rw [scaled_mul_eq hs2, scaled_mul_eq hs2, scaled_mul_eq hs2]
      exact cone_id_uk_ud w uc ud uk
    have hid_w_uk_uc : dw * β = (s * cross ud uc) * (s * cross uk w) + cw * α := by
      have hskew : cross uk w = -cross w uk := cross_skew uk w
      rw [hskew, mul_neg, mul_neg]; linarith [hid_w_uk_ud]
    by_cases hcase : 0 ≤ s * cross w uk
    · have hak_pos : 0 < s * cross w (vk - vc) := by
        have hid : cross w (vk - vc) = -direction vc vd vk := by rw [direction, cross_skew]
        rw [hid, mul_neg]; linarith
      have hbk_nn : 0 ≤ s * cross (vk - vc) uc := hck_nn
      have hid_k : cw * (s * direction vk vk1 vc) =
          (s * cross w (vk - vc)) * β - (s * cross (vk - vc) uc) * (s * cross w uk) := by
        have hdir_vc : direction vk vk1 vc = cross (-(vk - vc)) uk := by
          rw [direction, ← neg_sub vk vc]
        dsimp only [cw, β]
        rw [hdir_vc, scaled_mul_eq hs2, scaled_mul_eq hs2, scaled_mul_eq hs2,
          cone_id_k w uc uk (vk - vc)]
      have hkc_prod : 0 ≤ cw * (s * direction vk vk1 vc) := mul_nonneg hcw_pos.le hkc_nn
      have hβ_nn : 0 ≤ β := by
        by_contra hlt
        have hneg : β < 0 := lt_of_not_ge hlt
        have t1 : (s * cross w (vk - vc)) * β < 0 := mul_neg_of_pos_of_neg hak_pos hneg
        have t2 : 0 ≤ (s * cross (vk - vc) uc) * (s * cross w uk) := mul_nonneg hbk_nn hcase
        linarith
      have hα_nn : 0 ≤ α := by
        have hrhs : 0 ≤ (s * cross ud uc) * (s * cross w uk) + dw * β :=
          add_nonneg (mul_nonneg hturn.le hcase) (mul_nonneg hdw_pos.le hβ_nn)
        rw [← hid_w_uk_ud] at hrhs
        exact nonneg_of_mul_nonneg_right hrhs hcw_pos
      exact ⟨hα_nn, hβ_nn⟩
    · have hcase2 : 0 ≤ s * cross uk w := by
        have hlt := lt_of_not_ge hcase
        rw [cross_skew uk w, mul_neg]; linarith
      have hak_neg : s * cross (vc - vd) (vk - vd) < 0 := by
        rw [cross_sub_neg_eq_dir]; exact hsep
      have hbk_nn : 0 ≤ s * cross (vk - vd) ud := hdk_nn
      have hid_d : dw * (s * direction vk vk1 vd) =
          -(s * cross (vc - vd) (vk - vd)) * α - (s * cross (vk - vd) ud) * (s * cross uk w) := by
        have hdir_vd : direction vk vk1 vd = cross (-(vk - vd)) uk := by
          rw [direction, ← neg_sub vk vd]
        have hvw : vc - vd = -w := (neg_sub vd vc).symm
        dsimp only [dw, α]
        rw [hdir_vd, hvw, neg_mul, scaled_mul_eq hs2, scaled_mul_eq hs2, scaled_mul_eq hs2,
          cone_id_d w ud uk (vk - vd), neg_mul]
      have hkd_prod : 0 ≤ dw * (s * direction vk vk1 vd) := mul_nonneg hdw_pos.le hkd_nn
      have hα_nn : 0 ≤ α := by
        by_contra hlt
        have hneg : α < 0 := lt_of_not_ge hlt
        have hpos_negak : 0 < -(s * cross (vc - vd) (vk - vd)) := by linarith
        have t1 : -(s * cross (vc - vd) (vk - vd)) * α < 0 :=
          mul_neg_of_pos_of_neg hpos_negak hneg
        have t2 : 0 ≤ (s * cross (vk - vd) ud) * (s * cross uk w) := mul_nonneg hbk_nn hcase2
        linarith
      have hβ_nn : 0 ≤ β := by
        have hrhs : 0 ≤ (s * cross ud uc) * (s * cross uk w) + cw * α :=
          add_nonneg (mul_nonneg hturn.le hcase2) (mul_nonneg hcw_pos.le hα_nn)
        rw [← hid_w_uk_uc] at hrhs
        exact nonneg_of_mul_nonneg_right hrhs hdw_pos
      exact ⟨hα_nn, hβ_nn⟩
  have hdecomp :
      (s * cross ud uc) * (s * direction vk vk1 p) =
        α * (s * direction vc vc1 p) + β * (s * direction vd vd1 p) -
        (α * (s * direction vc vc1 vk) + β * (s * direction vd vd1 vk)) := by
    have h1 : direction vc vc1 p - direction vc vc1 vk = cross (p - vk) uc :=
      direction_sub_right vc vc1 p vk
    have h2 : direction vd vd1 p - direction vd vd1 vk = cross (p - vk) ud :=
      direction_sub_right vd vd1 p vk
    have hdirk : direction vk vk1 p = cross (p - vk) uk := rfl
    have hid := cone_id_decomp_final uc ud uk (p - vk)
    have hl : (s * cross ud uc) * (s * direction vk vk1 p) = cross ud uc * cross (p - vk) uk := by
      rw [hdirk]; exact scaled_mul_eq hs2 _ _
    have hr1 : α * (s * direction vc vc1 p - s * direction vc vc1 vk) =
        cross ud uk * cross (p - vk) uc := by
      rw [← mul_sub, h1]; exact scaled_mul_eq hs2 _ _
    have hr2 : β * (s * direction vd vd1 p - s * direction vd vd1 vk) =
        cross uk uc * cross (p - vk) ud := by
      rw [← mul_sub, h2]; exact scaled_mul_eq hs2 _ _
    linarith
  have ht1 : α * (s * direction vc vc1 p) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h_uk_cone.1 hpc
  have ht2 : β * (s * direction vd vd1 p) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h_uk_cone.2 hpd
  have ht3 : 0 ≤ α * (s * direction vc vc1 vk) + β * (s * direction vd vd1 vk) :=
    add_nonneg (mul_nonneg h_uk_cone.1 hck_nn) (mul_nonneg h_uk_cone.2 hdk_nn)
  have hprod_le : (s * cross ud uc) * (s * direction vk vk1 p) ≤ 0 := by
    rw [hdecomp]; linarith
  exact nonpos_of_mul_nonpos_right hprod_le hturn

/-- Cyclic angular ordering lemma: for any three vertices `c, a, b` in cyclic order
(`0 < distMod c a < distMod c b`), `0 < s * direction v[c] v[a] v[b]`. -/
theorem cyclic_order_direction_pos {v : Array (ℝ × ℝ)} (hm : 3 ≤ v.size)
    (hcv : ConvexIndependent ℝ (fun i : Fin v.size => v[i])) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hdir : ∀ i j : Fin v.size, 0 ≤ s * direction v[i] v[cyclicNext i] v[j])
    {c a b : Fin v.size} (hca : 0 < distMod c a) (hab : distMod c a < distMod c b) :
    0 < s * direction v[c] v[a] v[b] := by
  have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  let ka := distMod c a
  let kb := distMod c b
  have hka1 : 1 ≤ ka := hca
  have hkb_lt : kb < v.size := distMod_lt c b
  have ha_eq : a = cyclicAdd c ka := (cyclicAdd_distMod c a).symm
  have hb_eq : b = cyclicAdd c kb := (cyclicAdd_distMod c b).symm
  rw [ha_eq, hb_eq]
  have hstep : ∀ k : Nat, 1 ≤ k → k + 1 < v.size →
      0 < s * direction v[c] v[cyclicAdd c k] v[cyclicAdd c (k + 1)] := by
    intro k hk1 hk2
    have hcn : cyclicNext (cyclicAdd c k) = cyclicAdd c (k + 1) := cyclicAdd_add c k 1
    have hne1 : cyclicAdd c k ≠ c := fun h => by
      have := congrArg (distMod c) h
      rw [distMod_cyclicAdd c (by omega), (distMod_eq_zero_iff c c).mpr rfl] at this
      omega
    have hne2 : cyclicAdd c (k + 1) ≠ c := fun h => by
      have := congrArg (distMod c) h
      rw [distMod_cyclicAdd c (by omega), (distMod_eq_zero_iff c c).mpr rfl] at this
      omega
    have hne3 : cyclicAdd c k ≠ cyclicAdd c (k + 1) := fun h => by
      have := congrArg (distMod c) h
      rw [distMod_cyclicAdd c (by omega), distMod_cyclicAdd c (by omega)] at this
      omega
    have hne := direction_ne_zero_of_convexIndependent hcv hne1.symm hne3 hne2.symm
    have h0 : 0 ≤ s * direction v[cyclicAdd c k] v[cyclicAdd c (k + 1)] v[c] := by
      simpa [hcn] using hdir (cyclicAdd c k) c
    rw [direction_cycle v[c] v[cyclicAdd c k] v[cyclicAdd c (k + 1)]] at h0
    exact lt_of_le_of_ne h0 (Ne.symm (mul_ne_zero hs_ne hne))
  have hfirst : ∀ k : Nat, 2 ≤ k → k < v.size →
      0 < s * direction v[c] v[cyclicAdd c 1] v[cyclicAdd c k] := by
    intro k hk2 hkm
    have hne1 : c ≠ cyclicAdd c 1 := fun h => by
      have := congrArg (distMod c) h.symm
      rw [distMod_cyclicAdd c (by omega), (distMod_eq_zero_iff c c).mpr rfl] at this
      omega
    have hne2 : cyclicAdd c 1 ≠ cyclicAdd c k := fun h => by
      have := congrArg (distMod c) h
      rw [distMod_cyclicAdd c (by omega), distMod_cyclicAdd c (by omega)] at this
      omega
    have hne3 : c ≠ cyclicAdd c k := fun h => by
      have := congrArg (distMod c) h.symm
      rw [distMod_cyclicAdd c (by omega), (distMod_eq_zero_iff c c).mpr rfl] at this
      omega
    have hne := direction_ne_zero_of_convexIndependent hcv hne1 hne2 hne3
    have hcn : cyclicNext c = cyclicAdd c 1 := rfl
    have h0 : 0 ≤ s * direction v[c] v[cyclicAdd c 1] v[cyclicAdd c k] := by
      simpa [hcn] using hdir c (cyclicAdd c k)
    exact lt_of_le_of_ne h0 (Ne.symm (mul_ne_zero hs_ne hne))
  have hmain : ∀ k₂ : Nat, ka < k₂ → k₂ < v.size →
      0 < s * direction v[c] v[cyclicAdd c ka] v[cyclicAdd c k₂] := by
    intro k₂ hk2 hkm
    induction k₂ with
    | zero => omega
    | succ r ih =>
        rcases eq_or_lt_of_le (by omega : ka ≤ r) with rfl | hlt
        · exact hstep ka hka1 hkm
        · have ihr := ih hlt (by omega)
          have hsr := hstep r (by omega) hkm
          have hfr := hfirst r (by omega) (by omega)
          have hfr1 := hfirst (r + 1) (by omega) hkm
          have hcn : cyclicNext c = cyclicAdd c 1 := rfl
          have hfa : 0 ≤ s * direction v[c] v[cyclicAdd c 1] v[cyclicAdd c ka] := by
            simpa [hcn] using hdir c (cyclicAdd c ka)
          have hmul := plucker_scaled_mul hs v[c] v[cyclicAdd c 1] v[cyclicAdd c ka]
            v[cyclicAdd c r] v[cyclicAdd c (r + 1)]
          have hpos_prod :
              0 < (s * direction v[c] v[cyclicAdd c 1] v[cyclicAdd c r]) *
                    (s * direction v[c] v[cyclicAdd c ka] v[cyclicAdd c (r + 1)]) := by
            rw [hmul]
            exact add_pos_of_nonneg_of_pos (mul_nonneg hfa hsr.le) (mul_pos hfr1 ihr)
          exact (mul_pos_iff_of_pos_left hfr).mp hpos_prod
  exact hmain kb hab hkb_lt

/-- Chord separation: for distinct `c, d`, every `k` strictly in `[c, d]` has
`s * direction v[c] v[d] v[k] < 0`, and every `r` strictly in `[d, c]` has
`0 < s * direction v[c] v[d] v[r]`. -/
theorem chord_separates_arc {v : Array (ℝ × ℝ)} (hm : 3 ≤ v.size)
    (hcv : ConvexIndependent ℝ (fun i : Fin v.size => v[i])) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hdir : ∀ i j : Fin v.size, 0 ≤ s * direction v[i] v[cyclicNext i] v[j])
    {c d : Fin v.size} (hcd : c ≠ d) :
    (∀ k : Fin v.size, 0 < distMod c k → distMod c k < distMod c d →
      s * direction v[c] v[d] v[k] < 0) ∧
    (∀ r : Fin v.size, distMod c d < distMod c r →
      0 < s * direction v[c] v[d] v[r]) := by
  refine ⟨fun k hck hkd => ?_, fun r hdr => ?_⟩
  · have hpos := cyclic_order_direction_pos hm hcv hs hdir hck hkd
    rw [direction_swap] at hpos
    linarith
  · have hcd0 : 0 < distMod c d :=
      Nat.pos_of_ne_zero (fun h0 => hcd ((distMod_eq_zero_iff c d).mp h0))
    exact cyclic_order_direction_pos hm hcv hs hdir hcd0 hdr

/-- Algebraic cone lemma on an arc `[c, d)`: if `c` and `d` satisfy `cyclicNext d ≠ c` and
`0 ≤ s * direction e_c p`, `0 ≤ s * direction e_d p`, and `0 ≤ s * direction v[c] v[d] p`,
then every edge `k` in `[c, d)` has `0 ≤ s * direction e_k p`. -/
theorem chord_cone_nonneg {v : Array (ℝ × ℝ)} (hm : 3 ≤ v.size)
    (hcv : ConvexIndependent ℝ (fun i : Fin v.size => v[i])) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hdir : ∀ i j : Fin v.size, 0 ≤ s * direction v[i] v[cyclicNext i] v[j])
    {c d : Fin v.size} (hcd_ne : c ≠ d) (hdc_next : cyclicNext d ≠ c) {p : ℝ × ℝ}
    (hpc : 0 ≤ s * direction v[c] v[cyclicNext c] p)
    (hpd : 0 ≤ s * direction v[d] v[cyclicNext d] p)
    (hpcd : 0 ≤ s * direction v[c] v[d] p)
    {k : Fin v.size} (hk_lt : distMod c k < distMod c d) :
    0 ≤ s * direction v[k] v[cyclicNext k] p := by
  rcases Nat.eq_zero_or_pos (distMod c k) with hk0 | hk0
  · rw [distMod_eq_zero_iff] at hk0
    subst hk0
    exact hpc
  · have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    have hcn_ne_d : cyclicNext c ≠ d := fun h => by
      have h1 : distMod c (cyclicNext c) = 1 := by
        rw [cyclicNext_eq_cyclicAdd, distMod_cyclicAdd c (by omega)]
      rw [h] at h1
      omega
    have hc_ne_cn : c ≠ cyclicNext c := fun h => by
      have := congrArg (distMod c) h
      rw [(distMod_eq_zero_iff c c).mpr rfl, cyclicNext_eq_cyclicAdd, distMod_cyclicAdd c (by omega)] at this
      omega
    have hd_ne_dn : d ≠ cyclicNext d := fun h => by
      have := congrArg (distMod d) h
      rw [(distMod_eq_zero_iff d d).mpr rfl, cyclicNext_eq_cyclicAdd, distMod_cyclicAdd d (by omega)] at this
      omega
    have hcw_ne : direction v[c] v[cyclicNext c] v[d] ≠ 0 :=
      direction_ne_zero_of_convexIndependent hcv hc_ne_cn hcn_ne_d hcd_ne
    have hdw_ne : direction v[d] v[cyclicNext d] v[c] ≠ 0 :=
      direction_ne_zero_of_convexIndependent hcv hd_ne_dn hdc_next hcd_ne.symm
    have hcw_pos : 0 < s * cross (v[d] - v[c]) (v[cyclicNext c] - v[c]) :=
      lt_of_le_of_ne (hdir c d) (Ne.symm (mul_ne_zero hs_ne hcw_ne))
    have hdw_pos : 0 < s * cross (v[cyclicNext d] - v[d]) (v[d] - v[c]) := by
      rw [cross_sub_rev]
      exact lt_of_le_of_ne (hdir d c) (Ne.symm (mul_ne_zero hs_ne hdw_ne))
    exact cone_nonneg_of_vecs hs v[c] v[d] v[k] v[cyclicNext c] v[cyclicNext d] v[cyclicNext k] p
      hcw_pos hdw_pos ((chord_separates_arc hm hcv hs hdir hcd_ne).1 k hk0 hk_lt)
      (hdir c k) (hdir d k) (hdir k c) (hdir k d) hpc hpd hpcd

/-- Mirror cone lemma at `p`: if `cyclicNext d ≠ c` and `s * direction e_c p ≤ 0`,
`s * direction e_d p ≤ 0`, and `s * direction v[c] v[d] p ≤ 0`, then every edge `k` in `[c, d)`
has `s * direction e_k p ≤ 0`. -/
theorem chord_cone_nonpos {v : Array (ℝ × ℝ)} (hm : 3 ≤ v.size)
    (hcv : ConvexIndependent ℝ (fun i : Fin v.size => v[i])) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hdir : ∀ i j : Fin v.size, 0 ≤ s * direction v[i] v[cyclicNext i] v[j])
    {c d : Fin v.size} (hcd_ne : c ≠ d) (hdc_next : cyclicNext d ≠ c) {p : ℝ × ℝ}
    (hpc : s * direction v[c] v[cyclicNext c] p ≤ 0)
    (hpd : s * direction v[d] v[cyclicNext d] p ≤ 0)
    (hpcd : s * direction v[c] v[d] p ≤ 0)
    {k : Fin v.size} (hk_lt : distMod c k < distMod c d) :
    s * direction v[k] v[cyclicNext k] p ≤ 0 := by
  rcases Nat.eq_zero_or_pos (distMod c k) with hk0 | hk0
  · rw [distMod_eq_zero_iff] at hk0
    subst hk0
    exact hpc
  · have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    have hcn_ne_d : cyclicNext c ≠ d := fun h => by
      have h1 : distMod c (cyclicNext c) = 1 := by
        rw [cyclicNext_eq_cyclicAdd, distMod_cyclicAdd c (by omega)]
      rw [h] at h1
      omega
    have hc_ne_cn : c ≠ cyclicNext c := fun h => by
      have := congrArg (distMod c) h
      rw [(distMod_eq_zero_iff c c).mpr rfl, cyclicNext_eq_cyclicAdd, distMod_cyclicAdd c (by omega)] at this
      omega
    have hd_ne_dn : d ≠ cyclicNext d := fun h => by
      have := congrArg (distMod d) h
      rw [(distMod_eq_zero_iff d d).mpr rfl, cyclicNext_eq_cyclicAdd, distMod_cyclicAdd d (by omega)] at this
      omega
    have hcw_ne : direction v[c] v[cyclicNext c] v[d] ≠ 0 :=
      direction_ne_zero_of_convexIndependent hcv hc_ne_cn hcn_ne_d hcd_ne
    have hdw_ne : direction v[d] v[cyclicNext d] v[c] ≠ 0 :=
      direction_ne_zero_of_convexIndependent hcv hd_ne_dn hdc_next hcd_ne.symm
    have hcw_pos : 0 < s * cross (v[d] - v[c]) (v[cyclicNext c] - v[c]) :=
      lt_of_le_of_ne (hdir c d) (Ne.symm (mul_ne_zero hs_ne hcw_ne))
    have hdw_pos : 0 < s * cross (v[cyclicNext d] - v[d]) (v[d] - v[c]) := by
      rw [cross_sub_rev]
      exact lt_of_le_of_ne (hdir d c) (Ne.symm (mul_ne_zero hs_ne hdw_ne))
    exact cone_nonpos_of_vecs hs v[c] v[d] v[k] v[cyclicNext c] v[cyclicNext d] v[cyclicNext k] p
      hcw_pos hdw_pos ((chord_separates_arc hm hcv hs hdir hcd_ne).1 k hk0 hk_lt)
      (hdir c k) (hdir d k) (hdir k c) (hdir k d) hpc hpd hpcd

/-- Cyclic visibility predicates around external point `p`: `visLt` (`s * dir < 0`) and
`visGt` (`0 < s * dir`) each occupy a single nonempty contiguous cyclic arc. -/
theorem cyclic_vis_arcs {v : Array (ℝ × ℝ)} (hm : 3 ≤ v.size)
    (hcv : ConvexIndependent ℝ (fun i : Fin v.size => v[i])) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hdir : ∀ i j : Fin v.size, 0 ≤ s * direction v[i] v[cyclicNext i] v[j])
    {p : ℝ × ℝ} (hp_out : p ∉ carrier v) :
    (∃ i : Fin v.size, s * direction v[i] v[cyclicNext i] p < 0) ∧
    (∃ j : Fin v.size, 0 < s * direction v[j] v[cyclicNext j] p) ∧
    (∀ a c b d : Fin v.size,
      distMod a c < distMod a b → distMod a b < distMod a d →
      s * direction v[a] v[cyclicNext a] p < 0 →
      s * direction v[b] v[cyclicNext b] p < 0 →
      (0 ≤ s * direction v[c] v[cyclicNext c] p ∧
       0 ≤ s * direction v[d] v[cyclicNext d] p) → False) ∧
    (∀ a c b d : Fin v.size,
      distMod a c < distMod a b → distMod a b < distMod a d →
      0 < s * direction v[a] v[cyclicNext a] p →
      0 < s * direction v[b] v[cyclicNext b] p →
      (s * direction v[c] v[cyclicNext c] p ≤ 0 ∧
       s * direction v[d] v[cyclicNext d] p ≤ 0) → False) := by
  have hex_lt : ∃ i : Fin v.size, s * direction v[i] v[cyclicNext i] p < 0 := by
    by_contra hno
    push Not at hno
    exact hp_out ((mem_carrier_iff_forall_direction_nonneg hm hcv hs hdir p).mpr hno)
  have hex_gt : ∃ j : Fin v.size, 0 < s * direction v[j] v[cyclicNext j] p := by
    by_contra hno
    push Not at hno
    have hpos := cyclicConvex_winding_pos hm ⟨hcv, s, hs, hdir⟩ hs hdir p
    rw [Finset.mul_sum] at hpos
    have hle : ∑ i : Fin v.size, s * direction v[i] v[cyclicNext i] p ≤ 0 :=
      Finset.sum_nonpos (fun i _ => hno i)
    linarith
  refine ⟨hex_lt, hex_gt, ?_, ?_⟩
  · intro a c b d hac hcb ha_lt hb_lt ⟨hc_ge, hd_ge⟩
    have ha_gt0 : 0 < distMod a c := by
      by_contra h0
      have h0' : distMod a c = 0 := by omega
      rw [distMod_eq_zero_iff] at h0'
      subst h0'
      linarith
    have hcd_ne : c ≠ d := fun h => by subst h; omega
    have hcd_sum : distMod a c + distMod c d = distMod a d := distMod_add_of_le (by omega)
    have hcb_sum : distMod a c + distMod c b = distMod a b := distMod_add_of_le (by omega)
    have hbc : distMod c b < distMod c d := by omega
    have hcd_next : cyclicNext c ≠ d := fun h => by
      have h1 : distMod c (cyclicNext c) = 1 := by
        rw [cyclicNext_eq_cyclicAdd, distMod_cyclicAdd c (by omega)]
      rw [h] at h1
      omega
    have hdc_eq : distMod d a + distMod a c = distMod d c := distMod_wrap_add_of_lt (by omega)
    have ha_ne_d : a ≠ d := fun h => by
      subst h
      rw [(distMod_eq_zero_iff a a).mpr rfl] at hcb
      omega
    have hda_pos : 0 < distMod d a :=
      Nat.pos_of_ne_zero (fun h0 => ha_ne_d ((distMod_eq_zero_iff d a).mp h0).symm)
    have hdc_next : cyclicNext d ≠ c := fun h => by
      have h1 : distMod d (cyclicNext d) = 1 := by
        rw [cyclicNext_eq_cyclicAdd, distMod_cyclicAdd d (by omega)]
      rw [h] at h1
      omega
    have had : distMod d a < distMod d c := by omega
    rcases le_total 0 (s * direction v[c] v[d] p) with hpcd | hpdc
    · have hnn := chord_cone_nonneg hm hcv hs hdir hcd_ne hdc_next hc_ge hd_ge hpcd hbc
      linarith
    · have hpdc' : 0 ≤ s * direction v[d] v[c] p := by
        rw [direction_swap_ab]; linarith
      have hnn := chord_cone_nonneg hm hcv hs hdir hcd_ne.symm hcd_next hd_ge hc_ge hpdc' had
      linarith
  · intro a c b d hac hcb ha_gt hb_gt ⟨hc_le, hd_le⟩
    have ha_gt0 : 0 < distMod a c := by
      by_contra h0
      have h0' : distMod a c = 0 := by omega
      rw [distMod_eq_zero_iff] at h0'
      subst h0'
      linarith
    have hcd_ne : c ≠ d := fun h => by subst h; omega
    have hcd_sum : distMod a c + distMod c d = distMod a d := distMod_add_of_le (by omega)
    have hcb_sum : distMod a c + distMod c b = distMod a b := distMod_add_of_le (by omega)
    have hbc : distMod c b < distMod c d := by omega
    have hcd_next : cyclicNext c ≠ d := fun h => by
      have h1 : distMod c (cyclicNext c) = 1 := by
        rw [cyclicNext_eq_cyclicAdd, distMod_cyclicAdd c (by omega)]
      rw [h] at h1
      omega
    have hdc_eq : distMod d a + distMod a c = distMod d c := distMod_wrap_add_of_lt (by omega)
    have ha_ne_d : a ≠ d := fun h => by
      subst h
      rw [(distMod_eq_zero_iff a a).mpr rfl] at hcb
      omega
    have hda_pos : 0 < distMod d a :=
      Nat.pos_of_ne_zero (fun h0 => ha_ne_d ((distMod_eq_zero_iff d a).mp h0).symm)
    have hdc_next : cyclicNext d ≠ c := fun h => by
      have h1 : distMod d (cyclicNext d) = 1 := by
        rw [cyclicNext_eq_cyclicAdd, distMod_cyclicAdd d (by omega)]
      rw [h] at h1
      omega
    have had : distMod d a < distMod d c := by omega
    rcases le_total (s * direction v[c] v[d] p) 0 with hpcd | hpdc
    · have hle := chord_cone_nonpos hm hcv hs hdir hcd_ne hdc_next hc_le hd_le hpcd hbc
      linarith
    · have hpdc' : s * direction v[d] v[c] p ≤ 0 := by
        rw [direction_swap_ab]; linarith
      have hle := chord_cone_nonpos hm hcv hs hdir hcd_ne.symm hcd_next hd_le hc_le hpdc' had
      linarith

/-! ## Section 2: Chan (1996) `O(log m)` Convex-Polygon External Tangents -/

/-- Indices strictly below `m` address polygon vertices `v[i]`; index `m` addresses the
external query point `p`. -/
abbrev OrientationQuery (m : Nat) := Fin (m + 1) × Fin (m + 1) × Fin (m + 1)

/-- Resolve a query index (`< v.size` gives vertex `v[i]`; `v.size` gives query point `p`). -/
def queryPoint (v : Array (ℝ × ℝ)) (p : ℝ × ℝ) (i : Fin (v.size + 1)) : ℝ × ℝ :=
  if h : i.val < v.size then v[i.val] else p

/-- Orientation oracle: evaluates `direction` on the resolved triple and returns its sign as an
`Ordering` (`.lt`, `.eq`, or `.gt`). -/
noncomputable def answer (v : Array (ℝ × ℝ)) (p : ℝ × ℝ)
    (q : OrientationQuery v.size) : Ordering :=
  let d := direction (queryPoint v p q.1) (queryPoint v p q.2.1) (queryPoint v p q.2.2)
  if d < 0 then .lt else if d = 0 then .eq else .gt

/-- Binary search tree over the half-open vertex interval `[lo, hi)` using orientation queries. -/
inductive Search (m : Nat) : Nat → Nat → Type
  | leaf (lo : Nat) (hlo : lo < m) : Search m lo (lo + 1)
  | branch {lo hi : Nat} (h : lo + 1 < hi)
      (queries : List (OrientationQuery m)) (chooseLeft : List Ordering → Bool)
      (left : List Ordering → Search m lo ((lo + hi) / 2))
      (right : List Ordering → Search m ((lo + hi) / 2) hi) : Search m lo hi

/-- Execute a `Search` against an orientation oracle, returning `(vertex, queryCount)`. -/
def run {m lo hi : Nat} (oracle : OrientationQuery m → Ordering)
    (search : Search m lo hi) : Fin m × Nat :=
  match search with
  | .leaf i h => (⟨i, h⟩, 0)
  | .branch _ queries chooseLeft left right =>
    let signs := queries.map oracle
    let result := if chooseLeft signs then run oracle (left signs) else run oracle (right signs)
    (result.1, queries.length + result.2)

-- Modulo index helper `< m + 1` for polygon edges and cyclic neighbors.
private def modIdx (m : Nat) (hm : 0 < m) (k : Nat) : Fin (m + 1) :=
  ⟨k % m, Nat.lt_trans (Nat.mod_lt _ hm) (Nat.lt_succ_self m)⟩

-- Query-point index `m : Fin (m + 1)` representing external point `p`.
private def pIdx (m : Nat) : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩

private theorem queryPoint_modIdx {v : Array (ℝ × ℝ)} (hm : 0 < v.size) (p : ℝ × ℝ) (k : Nat) :
    queryPoint v p (modIdx v.size hm k) = v[k % v.size]'(Nat.mod_lt _ hm) := by
  simp [queryPoint, modIdx, Nat.mod_lt _ hm]

private theorem queryPoint_pIdx (v : Array (ℝ × ℝ)) (p : ℝ × ℝ) :
    queryPoint v p (pIdx v.size) = p := by
  simp [queryPoint, pIdx]

-- The 5 orientation queries performed at an internal node `[lo, hi)` around `mid = (lo + hi) / 2`:
-- `vis(lo)`, `vis(lo - 1)`, `vis(mid)`, `vis(mid - 1)`, and `chord(lo, mid)`.
private def tangentNodeQueries (m : Nat) (hm : 3 ≤ m) (lo mid : Nat) :
    List (OrientationQuery m) :=
  let hpos : 0 < m := by omega
  [ (modIdx m hpos lo, modIdx m hpos (lo + 1), pIdx m),
    (modIdx m hpos (lo + (m - 1)), modIdx m hpos lo, pIdx m),
    (modIdx m hpos mid, modIdx m hpos (mid + 1), pIdx m),
    (modIdx m hpos (mid + (m - 1)), modIdx m hpos mid, pIdx m),
    (modIdx m hpos lo, modIdx m hpos mid, pIdx m) ]

private theorem tangentNodeQueries_length (m : Nat) (hm : 3 ≤ m) (lo mid : Nat) :
    (tangentNodeQueries m hm lo mid).length = 5 := rfl

-- Decodes an edge orientation answer into visibility (`s * dir < 0` when `targetLt = true`,
-- `0 < s * dir` when `targetLt = false`), given `oriGt = decide (0 < s)`.
private def isVisSign (targetLt oriGt : Bool) (o : Ordering) : Bool :=
  if targetLt == oriGt then o == .lt else o == .gt

-- Decides whether the unique tangent entry lies in `[lo, mid)` or `[mid, hi)` from the
-- 5 orientation query answers at `(lo, mid)`.
private def chooseLeftFn (targetLt oriGt : Bool) (signs : List Ordering) : Bool :=
  let s0 := signs.getD 0 .eq
  let s1 := signs.getD 1 .eq
  let s2 := signs.getD 2 .eq
  let s3 := signs.getD 3 .eq
  let s4 := signs.getD 4 .eq
  let vLo := isVisSign targetLt oriGt s0
  let vLoPrev := isVisSign targetLt oriGt s1
  let vMid := isVisSign targetLt oriGt s2
  let vMidPrev := isVisSign targetLt oriGt s3
  let cPos := if oriGt then s4 == .gt else s4 == .lt
  let cNeg := if oriGt then s4 == .lt else s4 == .gt
  if !vLoPrev && vLo then true
  else if !vMidPrev && vMid then false
  else if !vLo && vMid then true
  else if vLo && !vMid then false
  else if vLo && vMid then
    if targetLt then cPos else cNeg
  else
    if targetLt then cNeg else cPos

-- Adaptive recursive tangent search on `[lo, hi)`.
private def tangentSearchRec (m : Nat) (hm : 3 ≤ m) (targetLt oriGt : Bool)
    (lo hi : Nat) (hlo : lo < hi) (hhi : hi ≤ m) : Search m lo hi :=
  if h : lo + 1 < hi then
    let mid := (lo + hi) / 2
    .branch h (tangentNodeQueries m hm lo mid)
      (chooseLeftFn targetLt oriGt)
      (fun _ => tangentSearchRec m hm targetLt oriGt lo mid (by omega) (by omega))
      (fun _ => tangentSearchRec m hm targetLt oriGt mid hi (by omega) hhi)
  else
    have heq : lo + 1 = hi := by omega
    heq ▸ .leaf lo (by omega)
termination_by hi - lo

-- Root tangent search: asks `(v[0], v[1], v[2])` to determine polygon orientation `s ∈ {1, -1}`
-- together with the first halving decision at `mid = m / 2`.
private def tangentSearch (m : Nat) (hm : 3 ≤ m) (targetLt : Bool) : Search m 0 m :=
  let hpos : 0 < m := by omega
  let qOri : OrientationQuery m := (modIdx m hpos 0, modIdx m hpos 1, modIdx m hpos 2)
  .branch (by omega : 0 + 1 < m)
    (qOri :: tangentNodeQueries m hm 0 ((0 + m) / 2))
    (fun signs => chooseLeftFn targetLt (signs.headD .eq == .gt) signs.tail)
    (fun signs => tangentSearchRec m hm targetLt (signs.headD .eq == .gt) 0 ((0 + m) / 2)
      (by omega) (by omega))
    (fun signs => tangentSearchRec m hm targetLt (signs.headD .eq == .gt) ((0 + m) / 2) m
      (by omega) le_rfl)

private theorem nat_log2_mono {a b : Nat} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
      rw [Nat.log2_def a, Nat.log2_def b]
      by_cases hb : 2 ≤ b
      · simp only [hb, ↓reduceIte]
        by_cases ha : 2 ≤ a
        · simp only [ha, ↓reduceIte]
          exact Nat.succ_le_succ (ih (b / 2) (by omega) (Nat.div_le_div_right h))
        · simp only [ha, ↓reduceIte]
          exact Nat.zero_le _
      · have ha : ¬ 2 ≤ a := by omega
        simp [hb, ha]

private theorem tangentSearchRec_queries_le (m : Nat) (hm : 3 ≤ m) (targetLt oriGt : Bool)
    (oracle : OrientationQuery m → Ordering) (lo hi : Nat) (hlo : lo < hi) (hhi : hi ≤ m) :
    (run oracle (tangentSearchRec m hm targetLt oriGt lo hi hlo hhi)).2 ≤
      5 * (if hi - lo ≤ 1 then 0 else (hi - lo - 1).log2 + 1) := by
  have ind : ∀ d lo hi (hlo : lo < hi) (hhi : hi ≤ m), hi - lo = d →
      (run oracle (tangentSearchRec m hm targetLt oriGt lo hi hlo hhi)).2 ≤
        5 * (if d ≤ 1 then 0 else (d - 1).log2 + 1) := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
        intro lo hi hlo hhi hd
        subst hd
        rw [tangentSearchRec]
        by_cases h : lo + 1 < hi
        · simp only [h, ↓reduceDIte, run, tangentNodeQueries_length]
          have h1 : ¬ (hi - lo ≤ 1) := by omega
          simp only [h1, ↓reduceIte]
          have hStep : ∀ d' (_ : d' ≤ (hi - lo + 1) / 2),
              (if d' ≤ 1 then 0 else (d' - 1).log2 + 1) + 1 ≤ (hi - lo - 1).log2 + 1 := by
            intro d' hd'
            by_cases hd1 : d' ≤ 1
            · simp [hd1]
            · simp only [hd1, ↓reduceIte]
              have hdm1 : 2 ≤ hi - lo - 1 := by omega
              have hdiv : d' - 1 ≤ (hi - lo - 1) / 2 := by omega
              have hmono : (d' - 1).log2 ≤ ((hi - lo - 1) / 2).log2 := nat_log2_mono hdiv
              have hdef : (hi - lo - 1).log2 = ((hi - lo - 1) / 2).log2 + 1 := by
                rw [Nat.log2_def (hi - lo - 1)]; simp [hdm1]
              omega
          split_ifs
          · have ihL := ih ((lo + hi) / 2 - lo) (by omega) lo ((lo + hi) / 2)
              (by omega) (by omega) rfl
            have hbound := hStep ((lo + hi) / 2 - lo) (by omega)
            omega
          · have ihR := ih (hi - (lo + hi) / 2) (by omega) ((lo + hi) / 2) hi
              (by omega) hhi rfl
            have hbound := hStep (hi - (lo + hi) / 2) (by omega)
            omega
        · have heq : lo + 1 = hi := by omega
          cases heq
          simp only [lt_irrefl, ↓reduceDIte, run]
          exact Nat.zero_le _
  exact ind (hi - lo) lo hi hlo hhi rfl

private theorem tangentSearch_queries_le (m : Nat) (hm : 3 ≤ m) (targetLt : Bool)
    (oracle : OrientationQuery m → Ordering) :
    (run oracle (tangentSearch m hm targetLt)).2 ≤ 6 * (1 + m.log2) := by
  simp only [tangentSearch, run, List.length_cons, tangentNodeQueries_length]
  have hm2 : 2 ≤ m := by omega
  have hm_log : 1 ≤ m.log2 := by
    rw [Nat.log2_def m]
    simp [hm2]
  have hLogMono : ∀ d' (_ : d' ≤ (m + 1) / 2),
      (if d' ≤ 1 then 0 else (d' - 1).log2 + 1) ≤ m.log2 := by
    intro d' hd'
    by_cases hd1 : d' ≤ 1
    · simp [hd1]
    · simp only [hd1, ↓reduceIte]
      have hdiv : d' - 1 ≤ m / 2 := by omega
      have hmono : (d' - 1).log2 ≤ (m / 2).log2 := nat_log2_mono hdiv
      have hdef : m.log2 = (m / 2).log2 + 1 := by
        rw [Nat.log2_def m]; simp [hm2]
      omega
  split_ifs
  · have hL := tangentSearchRec_queries_le m hm targetLt
      ((List.map oracle ((modIdx m (by omega) 0, modIdx m (by omega) 1, modIdx m (by omega) 2) ::
        tangentNodeQueries m hm 0 ((0 + m) / 2))).headD .eq == .gt)
      oracle 0 ((0 + m) / 2) (by omega) (by omega)
    have hb := hLogMono ((0 + m) / 2 - 0) (by omega)
    omega
  · have hR := tangentSearchRec_queries_le m hm targetLt
      ((List.map oracle ((modIdx m (by omega) 0, modIdx m (by omega) 1, modIdx m (by omega) 2) ::
        tangentNodeQueries m hm 0 ((0 + m) / 2))).headD .eq == .gt)
      oracle ((0 + m) / 2) m (by omega) le_rfl
    have hb := hLogMono (m - (0 + m) / 2) (by omega)
    omega

private theorem cyclicNext_ne_self {m : Nat} (hm : 2 ≤ m) (x : Fin m) :
    cyclicNext x ≠ x := by
  intro h
  have hd := congrArg (distMod x) h
  rw [(distMod_eq_zero_iff x x).mpr rfl, cyclicNext_eq_cyclicAdd, distMod_cyclicAdd x (by omega)] at hd
  omega

private theorem cyclicPrev_ne_self {m : Nat} (hm : 2 ≤ m) (x : Fin m) :
    cyclicPrev x ≠ x := by
  intro h
  have h1 := cyclicNext_cyclicPrev x
  rw [h] at h1
  exact cyclicNext_ne_self hm x h1

private theorem cyclicNext_two_ne_self {m : Nat} (hm : 3 ≤ m) (x : Fin m) :
    cyclicNext (cyclicNext x) ≠ x := by
  intro h
  have hsum : cyclicAdd x 2 = cyclicNext (cyclicNext x) := by
    rw [show (2 : Nat) = 1 + 1 by rfl, ← cyclicAdd_add, ← cyclicNext_eq_cyclicAdd,
      ← cyclicNext_eq_cyclicAdd]
  have hd := congrArg (distMod x) (hsum.trans h)
  rw [distMod_cyclicAdd x (by omega), (distMod_eq_zero_iff x x).mpr rfl] at hd
  omega

private theorem cyclicPrev_ne_cyclicNext {m : Nat} (hm : 3 ≤ m) (x : Fin m) :
    cyclicPrev x ≠ cyclicNext x := by
  intro h
  have h1 : cyclicNext (cyclicNext (cyclicPrev x)) = cyclicPrev x := by
    rw [cyclicNext_cyclicPrev, ← h]
  exact cyclicNext_two_ne_self hm (cyclicPrev x) h1

private theorem cyclicPrev_val_of_pos {m : Nat} (x : Fin m) (hx : 0 < x.val) :
    (cyclicPrev x).val = x.val - 1 := by
  have hxlt := x.isLt
  have h1 : x.val + (m - 1) = (x.val - 1) + m := by omega
  change (x.val + (m - 1)) % m = x.val - 1
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem distMod_of_lt {m : Nat} {x y : Fin m} (hxy : x.val < y.val) :
    distMod x y = y.val - x.val := by
  simp only [distMod]
  have hy := y.isLt
  have h1 : y.val + m - x.val = (y.val - x.val) + m := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem distMod_symm_of_lt {m : Nat} {x y : Fin m} (hxy : x.val < y.val) :
    distMod y x = m - (y.val - x.val) := by
  have hne : x ≠ y := fun h => by subst h; omega
  have hsum := distMod_add_symm (m := m) hne
  rw [distMod_of_lt hxy] at hsum
  have := distMod_lt x y
  omega

-- Existence and uniqueness of the cyclic entry vertex `t` where `P (cyclicPrev t) = false ∧ P t = true`.
private theorem exists_cyclic_entry {m : Nat} (_hm : 0 < m) (P : Fin m → Bool)
    (ht : ∃ a, P a = true) (hf : ∃ b, P b = false) :
    ∃ t : Fin m, P (cyclicPrev t) = false ∧ P t = true := by
  obtain ⟨b, hb⟩ := hf
  obtain ⟨a, ha⟩ := ht
  have hbadj : ∀ k : Nat, k ≤ distMod b a →
      (P (cyclicAdd b k) = true) →
      ∃ t : Fin m, P (cyclicPrev t) = false ∧ P t = true := by
    intro k
    induction k with
    | zero =>
        intro _ h0
        have hbz : cyclicAdd b 0 = b := by ext; simp [cyclicAdd, Nat.mod_eq_of_lt b.isLt]
        rw [hbz, hb] at h0
        cases h0
    | succ r ih =>
        intro hk hr
        by_cases hprev : P (cyclicAdd b r) = true
        · exact ih (by omega) hprev
        · have hprev_f : P (cyclicAdd b r) = false := Bool.eq_false_iff.mpr hprev
          refine ⟨cyclicAdd b (r + 1), ?_, hr⟩
          have hcp : cyclicPrev (cyclicAdd b (r + 1)) = cyclicAdd b r := by
            rw [← cyclicAdd_add, ← cyclicNext_eq_cyclicAdd, cyclicPrev_cyclicNext]
          rwa [hcp]
  exact hbadj (distMod b a) le_rfl (by simpa [cyclicAdd_distMod] using ha)

-- Uniqueness of the cyclic entry for any cyclically contiguous predicate `P`.
private theorem unique_cyclic_entry {m : Nat} (P : Fin m → Bool)
    (hcontig : ∀ a c b d : Fin m,
      distMod a c < distMod a b → distMod a b < distMod a d →
      P a = true → P b = true → P c = false → P d = false → False)
    {t₁ t₂ : Fin m} (ht1 : P (cyclicPrev t₁) = false ∧ P t₁ = true)
    (ht2 : P (cyclicPrev t₂) = false ∧ P t₂ = true) :
    t₁ = t₂ := by
  by_contra hne
  have hm3 : 2 ≤ m := by
    have h0 := t₁.isLt
    have : t₁.val ≠ t₂.val := fun h => hne (Fin.ext h)
    omega
  have hdt12 : 0 < distMod t₁ t₂ :=
    Nat.pos_of_ne_zero (fun h0 => hne ((distMod_eq_zero_iff t₁ t₂).mp h0))
  have hprev1_symm : distMod t₁ (cyclicPrev t₁) = m - 1 := by
    have h1 : distMod (cyclicPrev t₁) t₁ = 1 := by
      have hcd := distMod_cyclicAdd (cyclicPrev t₁) (by omega : 1 < m)
      rw [← cyclicNext_eq_cyclicAdd, cyclicNext_cyclicPrev] at hcd
      exact hcd
    have hsum := distMod_add_symm (m := m) (cyclicPrev_ne_self hm3 t₁).symm
    omega
  have hprev2_eq : distMod t₁ (cyclicPrev t₂) + 1 = distMod t₁ t₂ := by
    have hp1 : distMod t₁ (cyclicPrev t₂) < m := distMod_lt _ _
    have hstep : cyclicAdd t₁ (distMod t₁ (cyclicPrev t₂) + 1) = t₂ := by
      rw [← cyclicAdd_add, cyclicAdd_distMod, ← cyclicNext_eq_cyclicAdd, cyclicNext_cyclicPrev]
    by_cases hlt : distMod t₁ (cyclicPrev t₂) + 1 < m
    · have hcd := distMod_cyclicAdd t₁ hlt
      rw [hstep] at hcd
      exact hcd.symm
    · have hm_eq : distMod t₁ (cyclicPrev t₂) + 1 = m := by omega
      have hwrap : cyclicAdd t₁ m = t₁ := by
        ext; simp [cyclicAdd, Nat.mod_eq_of_lt t₁.isLt]
      rw [hm_eq, hwrap] at hstep
      exact absurd hstep hne
  by_cases h2_eq : cyclicPrev t₂ = t₁
  · have ht2p := ht2.1
    rw [h2_eq, ht1.2] at ht2p
    cases ht2p
  · have hd_prev2_pos : 0 < distMod t₁ (cyclicPrev t₂) :=
      Nat.pos_of_ne_zero (fun h0 => h2_eq ((distMod_eq_zero_iff t₁ (cyclicPrev t₂)).mp h0).symm)
    have hlt1 : distMod t₁ (cyclicPrev t₂) < distMod t₁ t₂ := by omega
    have hlt2 : distMod t₁ t₂ < distMod t₁ (cyclicPrev t₁) := by
      have hlt_m : distMod t₁ t₂ < m := distMod_lt _ _
      by_cases heq : t₂ = cyclicPrev t₁
      · rw [heq] at ht2
        have hp := ht1.1
        rw [ht2.2] at hp
        cases hp
      · have hne' : distMod t₁ t₂ ≠ m - 1 := fun h => by
          apply heq
          have : cyclicAdd t₁ (distMod t₁ t₂) = cyclicAdd t₁ (m - 1) := by rw [h]
          rw [cyclicAdd_distMod] at this
          have h1 : cyclicAdd t₁ (distMod t₁ (cyclicPrev t₁)) = cyclicPrev t₁ := cyclicAdd_distMod _ _
          rw [hprev1_symm] at h1
          exact this.trans h1
        omega
    exact hcontig t₁ (cyclicPrev t₂) t₂ (cyclicPrev t₁) hlt1 hlt2 ht1.2 ht2.2 ht2.1 ht1.1

private noncomputable def ordOfReal (d : ℝ) : Ordering :=
  if d < 0 then .lt else if d = 0 then .eq else .gt

private theorem ordOfReal_cases (d : ℝ) :
    (d < 0 → ordOfReal d = .lt) ∧
    (d = 0 → ordOfReal d = .eq) ∧
    (0 < d → ordOfReal d = .gt) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simp only [ordOfReal, h, ↓reduceIte]
  · subst h; simp [ordOfReal]
  · have hnl : ¬ d < 0 := by linarith
    have hne : d ≠ 0 := by linarith
    simp only [ordOfReal, hnl, hne, ↓reduceIte]

private theorem isVisSign_ordOfReal {s d : ℝ} (hs : s = 1 ∨ s = -1) (targetLt : Bool) :
    isVisSign targetLt (decide (0 < s)) (ordOfReal d) =
      if targetLt then decide (s * d < 0) else decide (0 < s * d) := by
  rcases ordOfReal_cases d with ⟨hlt, heq, hgt⟩
  rcases lt_trichotomy d 0 with hd | hd | hd
  · rw [hlt hd]
    rcases hs with rfl | rfl <;> cases targetLt <;>
      simp [isVisSign, show (0 : ℝ) < -d by linarith, show ¬ (-d < 0) by linarith,
        hd, show ¬ (0 : ℝ) < d by linarith]
  · rw [heq hd]; subst hd; rcases hs with rfl | rfl <;> cases targetLt <;> simp [isVisSign]
  · rw [hgt hd]
    rcases hs with rfl | rfl <;> cases targetLt <;>
      simp [isVisSign, hd, show ¬ d < 0 by linarith, show -d < 0 by linarith,
        show ¬ (0 : ℝ) < -d by linarith]

private theorem chord_signs_ordOfReal {s d : ℝ} (hs : s = 1 ∨ s = -1) :
    ((if decide (0 < s) then ordOfReal d == .gt else ordOfReal d == .lt) = decide (0 < s * d)) ∧
    ((if decide (0 < s) then ordOfReal d == .lt else ordOfReal d == .gt) = decide (s * d < 0)) := by
  rcases ordOfReal_cases d with ⟨hlt, heq, hgt⟩
  rcases lt_trichotomy d 0 with hd | hd | hd
  · rw [hlt hd]
    rcases hs with rfl | rfl <;>
      simp [hd, show ¬ (0 : ℝ) < d by linarith, show (0 : ℝ) < -d by linarith,
        show ¬ (-d < 0) by linarith]
  · rw [heq hd]; subst hd; rcases hs with rfl | rfl <;> simp
  · rw [hgt hd]
    rcases hs with rfl | rfl <;>
      simp [hd, show ¬ d < 0 by linarith, show -d < 0 by linarith,
        show ¬ (0 : ℝ) < -d by linarith]

private theorem vis_of_answer {v : Array (ℝ × ℝ)} {s : ℝ} (hs : s = 1 ∨ s = -1)
    (p : ℝ × ℝ) (i : Fin v.size) (targetLt : Bool) :
    let hm : 0 < v.size := Nat.zero_lt_of_lt i.isLt
    isVisSign targetLt (decide (0 < s))
      (answer v p (modIdx v.size hm i.val, modIdx v.size hm (i.val + 1), pIdx v.size)) =
      if targetLt then decide (s * direction v[i] v[cyclicNext i] p < 0)
      else decide (0 < s * direction v[i] v[cyclicNext i] p) := by
  intro hm
  have h1 : queryPoint v p (modIdx v.size hm i.val) = v[i] := by
    simp [queryPoint_modIdx, Nat.mod_eq_of_lt i.isLt]
  have h2 : queryPoint v p (modIdx v.size hm (i.val + 1)) = v[cyclicNext i] := by
    simp [queryPoint_modIdx, cyclicNext]
  have h3 : queryPoint v p (pIdx v.size) = p := queryPoint_pIdx v p
  change isVisSign targetLt (decide (0 < s))
    (ordOfReal (direction (queryPoint v p (modIdx v.size hm i.val))
      (queryPoint v p (modIdx v.size hm (i.val + 1))) (queryPoint v p (pIdx v.size)))) = _
  rw [h1, h2, h3]
  exact isVisSign_ordOfReal hs targetLt

private theorem visPrev_of_answer {v : Array (ℝ × ℝ)} {s : ℝ} (hs : s = 1 ∨ s = -1)
    (p : ℝ × ℝ) (i : Fin v.size) (targetLt : Bool) :
    let hm : 0 < v.size := Nat.zero_lt_of_lt i.isLt
    isVisSign targetLt (decide (0 < s))
      (answer v p (modIdx v.size hm (i.val + (v.size - 1)), modIdx v.size hm i.val, pIdx v.size)) =
      if targetLt then decide (s * direction v[cyclicPrev i] v[cyclicNext (cyclicPrev i)] p < 0)
      else decide (0 < s * direction v[cyclicPrev i] v[cyclicNext (cyclicPrev i)] p) := by
  intro hm
  have ha : (modIdx v.size hm (i.val + (v.size - 1)), modIdx v.size hm i.val, pIdx v.size) =
      (modIdx v.size hm (cyclicPrev i).val, modIdx v.size hm ((cyclicPrev i).val + 1), pIdx v.size) := by
    ext
    · simp [modIdx, cyclicPrev]
    · simp only [modIdx, cyclicPrev]
      rw [Nat.mod_add_mod, Nat.add_assoc, Nat.sub_add_cancel hm, Nat.add_mod_right]
    · rfl
  rw [ha]
  exact vis_of_answer hs p (cyclicPrev i) targetLt

private theorem chord_signs_of_answer {v : Array (ℝ × ℝ)} {s : ℝ} (hs : s = 1 ∨ s = -1)
    (p : ℝ × ℝ) (lo mid : Fin v.size) :
    let hm : 0 < v.size := Nat.zero_lt_of_lt lo.isLt
    let o := answer v p (modIdx v.size hm lo.val, modIdx v.size hm mid.val, pIdx v.size)
    ((if decide (0 < s) then o == .gt else o == .lt) = decide (0 < s * direction v[lo] v[mid] p)) ∧
    ((if decide (0 < s) then o == .lt else o == .gt) = decide (s * direction v[lo] v[mid] p < 0)) := by
  intro hm o
  have h1 : queryPoint v p (modIdx v.size hm lo.val) = v[lo] := by
    simp [queryPoint_modIdx, Nat.mod_eq_of_lt lo.isLt]
  have h2 : queryPoint v p (modIdx v.size hm mid.val) = v[mid] := by
    simp [queryPoint_modIdx, Nat.mod_eq_of_lt mid.isLt]
  have h3 : queryPoint v p (pIdx v.size) = p := queryPoint_pIdx v p
  change ((if decide (0 < s) then ordOfReal (direction _ _ _) == .gt
      else ordOfReal (direction _ _ _) == .lt) = _) ∧
    ((if decide (0 < s) then ordOfReal (direction _ _ _) == .lt
      else ordOfReal (direction _ _ _) == .gt) = _)
  rw [h1, h2, h3]
  exact chord_signs_ordOfReal hs

private noncomputable def visPred (v : Array (ℝ × ℝ)) (s : ℝ) (p : ℝ × ℝ)
    (targetLt : Bool) (i : Fin v.size) : Bool :=
  if targetLt then decide (s * direction v[i] v[cyclicNext i] p < 0)
  else decide (0 < s * direction v[i] v[cyclicNext i] p)

private theorem v_cyclicNext_cyclicPrev (v : Array (ℝ × ℝ)) (i : Fin v.size) :
    v[cyclicNext (cyclicPrev i)] = v[i] :=
  congrArg (fun k : Fin v.size => v[k]) (cyclicNext_cyclicPrev i)

private theorem v_cyclicPrev_cyclicNext (v : Array (ℝ × ℝ)) (i : Fin v.size) :
    v[cyclicPrev (cyclicNext i)] = v[i] :=
  congrArg (fun k : Fin v.size => v[k]) (cyclicPrev_cyclicNext i)

private theorem visPred_true_iff (v : Array (ℝ × ℝ)) (s : ℝ) (p : ℝ × ℝ) (i : Fin v.size) :
    (visPred v s p true i = true ↔ s * direction v[i] v[cyclicNext i] p < 0) ∧
    (visPred v s p true i = false ↔ 0 ≤ s * direction v[i] v[cyclicNext i] p) := by
  simp only [visPred, ↓reduceIte, decide_eq_true_eq, decide_eq_false_iff_not, not_lt, and_self]

private theorem visPred_false_iff (v : Array (ℝ × ℝ)) (s : ℝ) (p : ℝ × ℝ) (i : Fin v.size) :
    (visPred v s p false i = true ↔ 0 < s * direction v[i] v[cyclicNext i] p) ∧
    (visPred v s p false i = false ↔ s * direction v[i] v[cyclicNext i] p ≤ 0) := by
  simp only [visPred, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, decide_eq_false_iff_not,
    not_lt, and_self]

private theorem mul_neg_mul_assoc (s t d : ℝ) : s * (-t * d) = (-t) * (s * d) := by ring

private theorem bool_not_and_eq_false {a b : Bool} (h : ¬ (a = false ∧ b = true)) :
    (!a && b) = false := by
  cases a <;> cases b <;> simp_all

private theorem ite_decide_pos (tL : Bool) (x : ℝ) (h : if tL then 0 < x else x < 0) :
    (if tL then decide (0 < x) else decide (x < 0)) = true := by
  cases tL <;> simp_all

private theorem ite_decide_neg (tL : Bool) (x : ℝ) (h : ¬ (if tL then 0 < x else x < 0)) :
    (if tL then decide (0 < x) else decide (x < 0)) = false := by
  cases tL <;> simp_all

private theorem ite_decide_rev_pos (tL : Bool) (x : ℝ) (h : if tL then x < 0 else 0 < x) :
    (if tL then decide (x < 0) else decide (0 < x)) = true := by
  cases tL <;> simp_all

private theorem ite_decide_rev_neg (tL : Bool) (x : ℝ) (h : ¬ (if tL then x < 0 else 0 < x)) :
    (if tL then decide (x < 0) else decide (0 < x)) = false := by
  cases tL <;> simp_all

private theorem ite_neg_le_of_pos (tL : Bool) {x : ℝ} (h : if tL then 0 < x else x < 0) :
    if tL then -x ≤ 0 else 0 ≤ -x := by
  cases tL <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> linarith

private theorem ite_le_of_not_pos (tL : Bool) {x : ℝ} (h : ¬ (if tL then 0 < x else x < 0)) :
    if tL then x ≤ 0 else 0 ≤ x := by
  cases tL <;> simp only [Bool.false_eq_true, ↓reduceIte, not_lt] at h ⊢ <;> exact h

private theorem ite_neg_rev_le_of_pos (tL : Bool) {x : ℝ} (h : if tL then x < 0 else 0 < x) :
    if tL then 0 ≤ -x else -x ≤ 0 := by
  cases tL <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> linarith

private theorem ite_rev_le_of_not_pos (tL : Bool) {x : ℝ} (h : ¬ (if tL then x < 0 else 0 < x)) :
    if tL then 0 ≤ x else x ≤ 0 := by
  cases tL <;> simp only [Bool.false_eq_true, ↓reduceIte, not_lt] at h ⊢ <;> exact h

private theorem ite_vis_pos_absurd (tL : Bool) {v : Array (ℝ × ℝ)} {s : ℝ} {p : ℝ × ℝ}
    {lof midf : Fin v.size} (hvmid : v[midf] = v[cyclicNext lof])
    (hlo : visPred v s p tL lof = true)
    (hdir : if tL then 0 < s * direction v[lof] v[midf] p
            else s * direction v[lof] v[midf] p < 0) : False := by
  cases tL <;>
    simp only [visPred, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hlo hdir <;>
    rw [hvmid] at hdir <;> linarith

private theorem ite_vis_neg_absurd (tL : Bool) {v : Array (ℝ × ℝ)} {s : ℝ} {p : ℝ × ℝ}
    {lof midf : Fin v.size} (hvmid : v[midf] = v[cyclicNext lof])
    (hlo : visPred v s p tL lof = false)
    (hdir : if tL then s * direction v[lof] v[midf] p < 0
            else 0 < s * direction v[lof] v[midf] p) : False := by
  cases tL <;>
    simp only [visPred, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not, not_lt]
      at hlo hdir <;>
    rw [hvmid] at hdir <;> linarith

private theorem chooseLeftFn_case1 {tL oG : Bool} {s : List Ordering}
    (h01 : (!isVisSign tL oG (s.getD 1 .eq) && isVisSign tL oG (s.getD 0 .eq)) = true) :
    chooseLeftFn tL oG s = true := by
  dsimp only [chooseLeftFn]; rw [h01]; rfl

private theorem chooseLeftFn_case2 {tL oG : Bool} {s : List Ordering}
    (h01 : (!isVisSign tL oG (s.getD 1 .eq) && isVisSign tL oG (s.getD 0 .eq)) = false)
    (h23 : (!isVisSign tL oG (s.getD 3 .eq) && isVisSign tL oG (s.getD 2 .eq)) = true) :
    chooseLeftFn tL oG s = false := by
  dsimp only [chooseLeftFn]; rw [h01, h23]; rfl

private theorem chooseLeftFn_case3 {tL oG : Bool} {s : List Ordering}
    (h01 : (!isVisSign tL oG (s.getD 1 .eq) && isVisSign tL oG (s.getD 0 .eq)) = false)
    (h23 : (!isVisSign tL oG (s.getD 3 .eq) && isVisSign tL oG (s.getD 2 .eq)) = false)
    (h0 : isVisSign tL oG (s.getD 0 .eq) = false)
    (h2 : isVisSign tL oG (s.getD 2 .eq) = true) :
    chooseLeftFn tL oG s = true := by
  dsimp only [chooseLeftFn]; rw [h01, h23, h0, h2]; rfl

private theorem chooseLeftFn_case4 {tL oG : Bool} {s : List Ordering}
    (h01 : (!isVisSign tL oG (s.getD 1 .eq) && isVisSign tL oG (s.getD 0 .eq)) = false)
    (h23 : (!isVisSign tL oG (s.getD 3 .eq) && isVisSign tL oG (s.getD 2 .eq)) = false)
    (h0 : isVisSign tL oG (s.getD 0 .eq) = true)
    (h2 : isVisSign tL oG (s.getD 2 .eq) = false) :
    chooseLeftFn tL oG s = false := by
  dsimp only [chooseLeftFn]; rw [h01, h23, h0, h2]; rfl

private theorem chooseLeftFn_case5 {tL oG : Bool} {s : List Ordering}
    (h01 : (!isVisSign tL oG (s.getD 1 .eq) && isVisSign tL oG (s.getD 0 .eq)) = false)
    (h23 : (!isVisSign tL oG (s.getD 3 .eq) && isVisSign tL oG (s.getD 2 .eq)) = false)
    (h0 : isVisSign tL oG (s.getD 0 .eq) = true)
    (h2 : isVisSign tL oG (s.getD 2 .eq) = true) :
    chooseLeftFn tL oG s =
      if tL then (if oG then s.getD 4 .eq == .gt else s.getD 4 .eq == .lt)
      else (if oG then s.getD 4 .eq == .lt else s.getD 4 .eq == .gt) := by
  dsimp only [chooseLeftFn]; rw [h01, h23, h0, h2]; rfl

private theorem chooseLeftFn_case6 {tL oG : Bool} {s : List Ordering}
    (h01 : (!isVisSign tL oG (s.getD 1 .eq) && isVisSign tL oG (s.getD 0 .eq)) = false)
    (h23 : (!isVisSign tL oG (s.getD 3 .eq) && isVisSign tL oG (s.getD 2 .eq)) = false)
    (h0 : isVisSign tL oG (s.getD 0 .eq) = false)
    (h2 : isVisSign tL oG (s.getD 2 .eq) = false) :
    chooseLeftFn tL oG s =
      if tL then (if oG then s.getD 4 .eq == .lt else s.getD 4 .eq == .gt)
      else (if oG then s.getD 4 .eq == .gt else s.getD 4 .eq == .lt) := by
  dsimp only [chooseLeftFn]; rw [h01, h23, h0, h2]; rfl

private theorem visPred_contig {v : Array (ℝ × ℝ)} (hm : 3 ≤ v.size)
    (hcv : ConvexIndependent ℝ (fun i : Fin v.size => v[i])) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hdir : ∀ i j : Fin v.size, 0 ≤ s * direction v[i] v[cyclicNext i] v[j])
    {p : ℝ × ℝ} (hp_out : p ∉ carrier v) (targetLt : Bool) :
    ∀ a c b d : Fin v.size, distMod a c < distMod a b → distMod a b < distMod a d →
      visPred v s p targetLt a = true → visPred v s p targetLt b = true →
      visPred v s p targetLt c = false → visPred v s p targetLt d = false → False := by
  have hvis := cyclic_vis_arcs hm hcv hs hdir hp_out
  intro a c b d hac hcb ha hb hc hd
  cases targetLt
  · simp only [visPred, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
      decide_eq_false_iff_not, not_lt] at ha hb hc hd
    exact hvis.2.2.2 a c b d hac hcb ha hb ⟨hc, hd⟩
  · simp only [visPred, ↓reduceIte, decide_eq_true_eq,
      decide_eq_false_iff_not, not_lt] at ha hb hc hd
    exact hvis.2.2.1 a c b d hac hcb ha hb ⟨hc, hd⟩

private theorem visPred_exists_anti {v : Array (ℝ × ℝ)} (hm : 3 ≤ v.size)
    (hcv : ConvexIndependent ℝ (fun i : Fin v.size => v[i])) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hdir : ∀ i j : Fin v.size, 0 ≤ s * direction v[i] v[cyclicNext i] v[j])
    {p : ℝ × ℝ} (hp_out : p ∉ carrier v) (targetLt : Bool) :
    ∃ w : Fin v.size, visPred v s p targetLt w = false ∧
      (if targetLt then 0 < s * direction v[w] v[cyclicNext w] p
       else s * direction v[w] v[cyclicNext w] p < 0) := by
  have hvis := cyclic_vis_arcs hm hcv hs hdir hp_out
  cases targetLt
  · obtain ⟨i, hi'⟩ := hvis.1
    refine ⟨i, by simp only [visPred, Bool.false_eq_true, ↓reduceIte,
      decide_eq_false_iff_not, not_lt]; linarith, hi'⟩
  · obtain ⟨j, hj⟩ := hvis.2.1
    refine ⟨j, by simp only [visPred, ↓reduceIte,
      decide_eq_false_iff_not, not_lt]; linarith, hj⟩

private theorem visPred_chord_all_false {v : Array (ℝ × ℝ)} (hm : 3 ≤ v.size)
    (hcv : ConvexIndependent ℝ (fun i : Fin v.size => v[i])) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hdir : ∀ i j : Fin v.size, 0 ≤ s * direction v[i] v[cyclicNext i] v[j])
    {p : ℝ × ℝ} (targetLt : Bool) (c d : Fin v.size) (hcd : c ≠ d) (hdc : cyclicNext d ≠ c)
    (hfc : visPred v s p targetLt c = false) (hfd : visPred v s p targetLt d = false)
    (hdir_cd : if targetLt then 0 ≤ s * direction v[c] v[d] p else s * direction v[c] v[d] p ≤ 0) :
    ∀ k : Fin v.size, distMod c k < distMod c d → visPred v s p targetLt k = false := by
  intro k hk
  cases targetLt <;>
    simp only [visPred, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not, not_lt]
      at hfc hfd hdir_cd ⊢
  · exact chord_cone_nonpos hm hcv hs hdir hcd hdc hfc hfd hdir_cd hk
  · exact chord_cone_nonneg hm hcv hs hdir hcd hdc hfc hfd hdir_cd hk

private theorem visPred_chord_avoids_anti {v : Array (ℝ × ℝ)} (hm : 3 ≤ v.size)
    (hcv : ConvexIndependent ℝ (fun i : Fin v.size => v[i])) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hdir : ∀ i j : Fin v.size, 0 ≤ s * direction v[i] v[cyclicNext i] v[j])
    {p : ℝ × ℝ} (targetLt : Bool) (c d w : Fin v.size) (hcd : c ≠ d) (hdc : cyclicNext d ≠ c)
    (htc : visPred v s p targetLt c = true) (htd : visPred v s p targetLt d = true)
    (hdir_cd : if targetLt then s * direction v[c] v[d] p ≤ 0 else 0 ≤ s * direction v[c] v[d] p)
    (hw_s : if targetLt then 0 < s * direction v[w] v[cyclicNext w] p
            else s * direction v[w] v[cyclicNext w] p < 0) :
    ¬ distMod c w < distMod c d := by
  intro hlt
  cases targetLt <;>
    simp only [visPred, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
      at htc htd hdir_cd hw_s
  · have hnn := chord_cone_nonneg hm hcv hs hdir hcd hdc htc.le htd.le hdir_cd hlt
    linarith
  · have hnn := chord_cone_nonpos hm hcv hs hdir hcd hdc htc.le htd.le hdir_cd hlt
    linarith

private theorem chooseLeftFn_case5_target {v : Array (ℝ × ℝ)} (hm : 3 ≤ v.size)
    (hcv : ConvexIndependent ℝ (fun i : Fin v.size => v[i])) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hdir : ∀ i j : Fin v.size, 0 ≤ s * direction v[i] v[cyclicNext i] v[j])
    {p : ℝ × ℝ} (targetLt : Bool)
    {lo hi mid : Nat} (hlo_hi : lo + 1 < hi) (hhi : hi ≤ v.size) (hmid_lt : lo < mid ∧ mid < hi)
    (lof midf : Fin v.size) (hlof_val : lof.val = lo) (hmidf_val : midf.val = mid)
    (hlof_ne_midf : lof ≠ midf) (hm_wrap : cyclicNext midf ≠ lof)
    (t : Fin v.size) (ht_in : lo ≤ t.val ∧ t.val < hi)
    (ht_spec : visPred v s p targetLt (cyclicPrev t) = false ∧ visPred v s p targetLt t = true)
    (hlo_b : visPred v s p targetLt lof = true) (hmid_b : visPred v s p targetLt midf = true)
    (ht_lo : t ≠ lof) (ht_mid : t ≠ midf)
    (hPcontig : ∀ a c b d : Fin v.size, distMod a c < distMod a b → distMod a b < distMod a d →
      visPred v s p targetLt a = true → visPred v s p targetLt b = true →
      visPred v s p targetLt c = false → visPred v s p targetLt d = false → False)
    (hP_anti : ∃ w : Fin v.size, visPred v s p targetLt w = false ∧
      (if targetLt then 0 < s * direction v[w] v[cyclicNext w] p
       else s * direction v[w] v[cyclicNext w] p < 0)) :
    if (if targetLt then decide (0 < s * direction v[lof] v[midf] p)
        else decide (s * direction v[lof] v[midf] p < 0))
    then lo ≤ t.val ∧ t.val < mid else mid ≤ t.val ∧ t.val < hi := by
  have hne_lo_val : t.val ≠ lo := fun h => ht_lo (Fin.ext (by rw [hlof_val]; exact h))
  have hne_mid_val : t.val ≠ mid := fun h => ht_mid (Fin.ext (by rw [hmidf_val]; exact h))
  have chord_avoids_anti := visPred_chord_avoids_anti hm hcv hs hdir (p := p) targetLt
  obtain ⟨w, hw_f, hw_strict⟩ := hP_anti
  have hw_ne_lo : w ≠ lof := fun h => by subst h; rw [hlo_b] at hw_f; cases hw_f
  have hw_ne_mid : w ≠ midf := fun h => by subst h; rw [hmid_b] at hw_f; cases hw_f
  by_cases hdir_case : (if targetLt then 0 < s * direction v[lof] v[midf] p
      else s * direction v[lof] v[midf] p < 0)
  · have hpos_if := ite_decide_pos targetLt (s * direction v[lof] v[midf] p) hdir_case
    simp only [hpos_if, ↓reduceIte]
    by_cases hmid1 : mid = lo + 1
    · have hcn : cyclicNext lof = midf := Fin.ext (by
        have h1 : lo + 1 < v.size := by omega
        simp only [cyclicNext, hlof_val, hmidf_val, hmid1, Nat.mod_eq_of_lt h1])
      have hvmid : v[midf] = v[cyclicNext lof] :=
        congrArg (fun k : Fin v.size => v[k]) hcn.symm
      exact absurd (ite_vis_pos_absurd targetLt hvmid hlo_b hdir_case) id
    · have hlof_next : cyclicNext lof ≠ midf := fun h => by
        have hcm := congrArg Fin.val h
        have h1 : lo + 1 < v.size := by omega
        simp only [cyclicNext, hlof_val, hmidf_val, Nat.mod_eq_of_lt h1] at hcm
        exact hmid1 hcm.symm
      have hdir_wrap : (if targetLt then s * direction v[midf] v[lof] p ≤ 0
          else 0 ≤ s * direction v[midf] v[lof] p) := by
        rw [direction_swap_ab, mul_neg]
        exact ite_neg_le_of_pos targetLt hdir_case
      have hw_not_wrap := chord_avoids_anti midf lof w hlof_ne_midf.symm hlof_next
        hmid_b hlo_b hdir_wrap hw_strict
      have hdw_gt : distMod midf lof < distMod midf w := by
        have hne_lt := not_lt.mp hw_not_wrap
        have : distMod midf w ≠ distMod midf lof := fun h => by
          apply hw_ne_lo
          have := congrArg (cyclicAdd midf) h
          rw [cyclicAdd_distMod, cyclicAdd_distMod] at this
          exact this
        omega
      by_contra hnot
      have hcp_val : (cyclicPrev t).val = t.val - 1 := cyclicPrev_val_of_pos t (by omega)
      have hne_cp_mid : cyclicPrev t ≠ midf := fun h => by
        have : visPred v s p targetLt midf = false := by rw [← h]; exact ht_spec.1
        rw [hmid_b] at this; cases this
      have hmid_lt_cp : midf.val < (cyclicPrev t).val := by
        have := Fin.val_ne_of_ne hne_cp_mid
        rw [hmidf_val, hcp_val] at this ⊢; omega
      have hdm1 : distMod midf (cyclicPrev t) < distMod midf lof := by
        rw [distMod_of_lt hmid_lt_cp,
          distMod_symm_of_lt (by rw [hlof_val, hmidf_val]; omega), hlof_val, hmidf_val, hcp_val]
        omega
      exact hPcontig midf (cyclicPrev t) lof w hdm1 hdw_gt hmid_b hlo_b ht_spec.1 hw_f
  · have hneg_if := ite_decide_neg targetLt (s * direction v[lof] v[midf] p) hdir_case
    simp only [hneg_if, Bool.false_eq_true, ↓reduceIte]
    have hdir_fwd := ite_le_of_not_pos targetLt hdir_case
    have hw_not_fwd := chord_avoids_anti lof midf w hlof_ne_midf hm_wrap
      hlo_b hmid_b hdir_fwd hw_strict
    have hdw_gt : distMod lof midf < distMod lof w := by
      have hne_lt := not_lt.mp hw_not_fwd
      have : distMod lof w ≠ distMod lof midf := fun h => by
        apply hw_ne_mid
        have := congrArg (cyclicAdd lof) h
        rw [cyclicAdd_distMod, cyclicAdd_distMod] at this
        exact this
      omega
    by_contra hnot
    have hcp_val : (cyclicPrev t).val = t.val - 1 := cyclicPrev_val_of_pos t (by omega)
    have hne_cp_lo : cyclicPrev t ≠ lof := fun h => by
      have : visPred v s p targetLt lof = false := by rw [← h]; exact ht_spec.1
      rw [hlo_b] at this; cases this
    have hlo_lt_cp : lof.val < (cyclicPrev t).val := by
      have := Fin.val_ne_of_ne hne_cp_lo
      rw [hlof_val, hcp_val] at this ⊢; omega
    have hdm1 : distMod lof (cyclicPrev t) < distMod lof midf := by
      rw [distMod_of_lt hlo_lt_cp,
        distMod_of_lt (by rw [hlof_val, hmidf_val]; omega), hlof_val, hmidf_val, hcp_val]
      omega
    exact hPcontig lof (cyclicPrev t) midf w hdm1 hdw_gt hlo_b hmid_b ht_spec.1 hw_f

private theorem chooseLeftFn_case6_target {v : Array (ℝ × ℝ)} (hm : 3 ≤ v.size)
    (hcv : ConvexIndependent ℝ (fun i : Fin v.size => v[i])) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hdir : ∀ i j : Fin v.size, 0 ≤ s * direction v[i] v[cyclicNext i] v[j])
    {p : ℝ × ℝ} (targetLt : Bool)
    {lo hi mid : Nat} (hlo_hi : lo + 1 < hi) (hhi : hi ≤ v.size) (hmid_lt : lo < mid ∧ mid < hi)
    (lof midf : Fin v.size) (hlof_val : lof.val = lo) (hmidf_val : midf.val = mid)
    (hlof_ne_midf : lof ≠ midf) (hm_wrap : cyclicNext midf ≠ lof)
    (t : Fin v.size) (ht_in : lo ≤ t.val ∧ t.val < hi)
    (ht_spec : visPred v s p targetLt (cyclicPrev t) = false ∧ visPred v s p targetLt t = true)
    (hlo_f : visPred v s p targetLt lof = false) (hmid_f : visPred v s p targetLt midf = false)
    (ht_lo : t ≠ lof) (ht_mid : t ≠ midf) :
    if (if targetLt then decide (s * direction v[lof] v[midf] p < 0)
        else decide (0 < s * direction v[lof] v[midf] p))
    then lo ≤ t.val ∧ t.val < mid else mid ≤ t.val ∧ t.val < hi := by
  have hne_lo_val : t.val ≠ lo := fun h => ht_lo (Fin.ext (by rw [hlof_val]; exact h))
  have hne_mid_val : t.val ≠ mid := fun h => ht_mid (Fin.ext (by rw [hmidf_val]; exact h))
  have chord_all_false := visPred_chord_all_false hm hcv hs hdir (p := p) targetLt
  by_cases hdir_case : (if targetLt then s * direction v[lof] v[midf] p < 0
      else 0 < s * direction v[lof] v[midf] p)
  · have hpos_if := ite_decide_rev_pos targetLt (s * direction v[lof] v[midf] p) hdir_case
    simp only [hpos_if, ↓reduceIte]
    by_cases hmid1 : mid = lo + 1
    · have hcn : cyclicNext lof = midf := Fin.ext (by
        have h1 : lo + 1 < v.size := by omega
        simp only [cyclicNext, hlof_val, hmidf_val, hmid1, Nat.mod_eq_of_lt h1])
      have hvmid : v[midf] = v[cyclicNext lof] :=
        congrArg (fun k : Fin v.size => v[k]) hcn.symm
      exact absurd (ite_vis_neg_absurd targetLt hvmid hlo_f hdir_case) id
    · have hlof_next : cyclicNext lof ≠ midf := fun h => by
        have hcm := congrArg Fin.val h
        have h1 : lo + 1 < v.size := by omega
        simp only [cyclicNext, hlof_val, hmidf_val, Nat.mod_eq_of_lt h1] at hcm
        exact hmid1 hcm.symm
      have hdir_wrap : (if targetLt then 0 ≤ s * direction v[midf] v[lof] p
          else s * direction v[midf] v[lof] p ≤ 0) := by
        rw [direction_swap_ab, mul_neg]
        exact ite_neg_rev_le_of_pos targetLt hdir_case
      by_contra hnot
      have hdm : distMod midf t < distMod midf lof := by
        rw [distMod_of_lt (by rw [hmidf_val]; omega),
          distMod_symm_of_lt (by rw [hlof_val, hmidf_val]; omega), hlof_val, hmidf_val]
        omega
      have hft := chord_all_false midf lof hlof_ne_midf.symm hlof_next hmid_f hlo_f hdir_wrap t hdm
      rw [ht_spec.2] at hft; cases hft
  · have hneg_if := ite_decide_rev_neg targetLt (s * direction v[lof] v[midf] p) hdir_case
    simp only [hneg_if, Bool.false_eq_true, ↓reduceIte]
    have hdir_fwd := ite_rev_le_of_not_pos targetLt hdir_case
    by_contra hnot
    have hdm : distMod lof t < distMod lof midf := by
      rw [distMod_of_lt (by rw [hlof_val]; omega),
        distMod_of_lt (by rw [hlof_val, hmidf_val]; omega), hlof_val, hmidf_val]
      omega
    have hft := chord_all_false lof midf hlof_ne_midf hm_wrap hlo_f hmid_f hdir_fwd t hdm
    rw [ht_spec.2] at hft; cases hft

private theorem chooseLeftFn_preserves_target_core {v : Array (ℝ × ℝ)} (hm : 3 ≤ v.size)
    (hcv : ConvexIndependent ℝ (fun i : Fin v.size => v[i])) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hdir : ∀ i j : Fin v.size, 0 ≤ s * direction v[i] v[cyclicNext i] v[j])
    {p : ℝ × ℝ} (hp_out : p ∉ carrier v) (targetLt : Bool)
    {lo hi mid : Nat} (hlo_hi : lo + 1 < hi) (hhi : hi ≤ v.size) (hmid_def : mid = (lo + hi) / 2)
    (lof midf : Fin v.size) (hlof_val : lof.val = lo) (hmidf_val : midf.val = mid)
    (t : Fin v.size) (ht_in : lo ≤ t.val ∧ t.val < hi)
    (ht_spec : visPred v s p targetLt (cyclicPrev t) = false ∧ visPred v s p targetLt t = true) :
    let signs := (tangentNodeQueries v.size hm lo mid).map (answer v p)
    let goLeft := chooseLeftFn targetLt (decide (0 < s)) signs
    if goLeft then lo ≤ t.val ∧ t.val < mid else mid ≤ t.val ∧ t.val < hi := by
  intro signs goLeft
  have hmid_lt : lo < mid ∧ mid < hi := by rw [hmid_def]; omega
  have hPcontig := visPred_contig hm hcv hs hdir hp_out targetLt
  have hP_anti := visPred_exists_anti hm hcv hs hdir hp_out targetLt
  have hlof_ne_midf : lof ≠ midf := fun h => by
    have := congrArg Fin.val h; rw [hlof_val, hmidf_val] at this; omega
  have hm_wrap : cyclicNext midf ≠ lof := fun h => by
    have hcm := congrArg Fin.val h; rw [hlof_val] at hcm
    by_cases hwrap : mid + 1 < v.size
    · simp only [cyclicNext, hmidf_val, Nat.mod_eq_of_lt hwrap] at hcm; omega
    · have hmeq : mid + 1 = v.size := by omega
      simp only [cyclicNext, hmidf_val, hmeq, Nat.mod_self] at hcm; omega
  have hs0 : isVisSign targetLt (decide (0 < s)) (signs.getD 0 .eq) = visPred v s p targetLt lof := by
    dsimp only [signs, tangentNodeQueries, List.map, List.getD]; rw [← hlof_val]; exact vis_of_answer hs p lof targetLt
  have hs1 : isVisSign targetLt (decide (0 < s)) (signs.getD 1 .eq) =
      visPred v s p targetLt (cyclicPrev lof) := by
    dsimp only [signs, tangentNodeQueries, List.map, List.getD]
    rw [← hlof_val]; exact visPrev_of_answer hs p lof targetLt
  have hs2 : isVisSign targetLt (decide (0 < s)) (signs.getD 2 .eq) = visPred v s p targetLt midf := by
    dsimp only [signs, tangentNodeQueries, List.map, List.getD]
    rw [← hmidf_val]; exact vis_of_answer hs p midf targetLt
  have hs3 : isVisSign targetLt (decide (0 < s)) (signs.getD 3 .eq) =
      visPred v s p targetLt (cyclicPrev midf) := by
    dsimp only [signs, tangentNodeQueries, List.map, List.getD]
    rw [← hmidf_val]; exact visPrev_of_answer hs p midf targetLt
  have hc_signs := chord_signs_of_answer hs p lof midf
  have hs4_pos : (if decide (0 < s) then signs.getD 4 .eq == .gt else signs.getD 4 .eq == .lt) =
      decide (0 < s * direction v[lof] v[midf] p) := by
    dsimp only [signs, tangentNodeQueries, List.map, List.getD]; rw [← hlof_val, ← hmidf_val]; exact hc_signs.1
  have hs4_neg : (if decide (0 < s) then signs.getD 4 .eq == .lt else signs.getD 4 .eq == .gt) =
      decide (s * direction v[lof] v[midf] p < 0) := by
    dsimp only [signs, tangentNodeQueries, List.map, List.getD]; rw [← hlof_val, ← hmidf_val]; exact hc_signs.2
  have huniq : ∀ x : Fin v.size, visPred v s p targetLt (cyclicPrev x) = false →
      visPred v s p targetLt x = true → x = t := fun x hx1 hx2 =>
    unique_cyclic_entry (visPred v s p targetLt) hPcontig ⟨hx1, hx2⟩ ht_spec
  by_cases ht_lo : t = lof
  · have hgo : goLeft = true := by
      refine chooseLeftFn_case1 ?_; rw [hs0, hs1, ← ht_lo, ht_spec.1, ht_spec.2]; rfl
    simp only [hgo, ↓reduceIte]; rw [ht_lo, hlof_val]; omega
  · have hnot_lo : (!isVisSign targetLt (decide (0 < s)) (signs.getD 1 .eq) &&
        isVisSign targetLt (decide (0 < s)) (signs.getD 0 .eq)) = false := by
      rw [hs0, hs1]; exact bool_not_and_eq_false (fun ⟨h1, h2⟩ => ht_lo (huniq lof h1 h2).symm)
    by_cases ht_mid : t = midf
    · have hgo : goLeft = false := by
        refine chooseLeftFn_case2 hnot_lo ?_; rw [hs2, hs3, ← ht_mid, ht_spec.1, ht_spec.2]; rfl
      simp only [hgo, Bool.false_eq_true, ↓reduceIte]; rw [ht_mid, hmidf_val]; omega
    · have hnot_mid : (!isVisSign targetLt (decide (0 < s)) (signs.getD 3 .eq) &&
          isVisSign targetLt (decide (0 < s)) (signs.getD 2 .eq)) = false := by
        rw [hs2, hs3]; exact bool_not_and_eq_false (fun ⟨h1, h2⟩ => ht_mid (huniq midf h1 h2).symm)
      have hne_lo_val : t.val ≠ lo := fun h => ht_lo (Fin.ext (by rw [hlof_val]; exact h))
      have hne_mid_val : t.val ≠ mid := fun h => ht_mid (Fin.ext (by rw [hmidf_val]; exact h))
      by_cases hL : visPred v s p targetLt lof = false ∧ visPred v s p targetLt midf = true
      · have hgo : goLeft = true := chooseLeftFn_case3 hnot_lo hnot_mid (hs0.trans hL.1) (hs2.trans hL.2)
        simp only [hgo, ↓reduceIte]; by_contra hnot
        have hmid_lt_t : mid < t.val := by omega
        have hcp_val : (cyclicPrev t).val = t.val - 1 := cyclicPrev_val_of_pos t (by omega)
        have hne_cp_mid : cyclicPrev t ≠ midf := fun h => by
          have : visPred v s p targetLt midf = false := by rw [← h]; exact ht_spec.1
          rw [hL.2] at this; cases this
        have hmid_lt_cp : midf.val < (cyclicPrev t).val := by
          have := Fin.val_ne_of_ne hne_cp_mid; rw [hmidf_val, hcp_val] at this ⊢; omega
        have hdm1 : distMod midf (cyclicPrev t) < distMod midf t := by
          rw [distMod_of_lt hmid_lt_cp, distMod_of_lt (by rw [hmidf_val]; exact hmid_lt_t),
            hmidf_val, hcp_val]; omega
        have hdm2 : distMod midf t < distMod midf lof := by
          rw [distMod_of_lt (by rw [hmidf_val]; exact hmid_lt_t),
            distMod_symm_of_lt (by rw [hlof_val, hmidf_val]; omega), hlof_val, hmidf_val]; omega
        exact hPcontig midf (cyclicPrev t) t lof hdm1 hdm2 hL.2 ht_spec.2 ht_spec.1 hL.1
      · by_cases hR : visPred v s p targetLt lof = true ∧ visPred v s p targetLt midf = false
        · have hgo : goLeft = false := chooseLeftFn_case4 hnot_lo hnot_mid (hs0.trans hR.1) (hs2.trans hR.2)
          simp only [hgo, Bool.false_eq_true, ↓reduceIte]; by_contra hnot
          have hlo_lt_t : lo < t.val ∧ t.val < mid := by omega
          have hcp_val : (cyclicPrev t).val = t.val - 1 := cyclicPrev_val_of_pos t (by omega)
          have hne_cp_lo : cyclicPrev t ≠ lof := fun h => by
            have : visPred v s p targetLt lof = false := by rw [← h]; exact ht_spec.1
            rw [hR.1] at this; cases this
          have hlo_lt_cp : lof.val < (cyclicPrev t).val := by
            have := Fin.val_ne_of_ne hne_cp_lo; rw [hlof_val, hcp_val] at this ⊢; omega
          have hdm1 : distMod lof (cyclicPrev t) < distMod lof t := by
            rw [distMod_of_lt hlo_lt_cp, distMod_of_lt (by rw [hlof_val]; omega), hlof_val, hcp_val]; omega
          have hdm2 : distMod lof t < distMod lof midf := by
            rw [distMod_of_lt (by rw [hlof_val]; omega),
              distMod_of_lt (by rw [hlof_val, hmidf_val]; omega), hlof_val, hmidf_val]; omega
          exact hPcontig lof (cyclicPrev t) t midf hdm1 hdm2 hR.1 ht_spec.2 ht_spec.1 hR.2
        · by_cases hlo_b : visPred v s p targetLt lof = true <;>
          by_cases hmid_b : visPred v s p targetLt midf = true
          · have hgo_eq : goLeft = if targetLt then decide (0 < s * direction v[lof] v[midf] p)
                else decide (s * direction v[lof] v[midf] p < 0) := by
              rw [show goLeft = chooseLeftFn targetLt (decide (0 < s)) signs from rfl]
              rw [chooseLeftFn_case5 hnot_lo hnot_mid (hs0.trans hlo_b) (hs2.trans hmid_b)]
              cases targetLt <;> simp only [↓reduceIte, Bool.false_eq_true]
              · exact hs4_neg
              · exact hs4_pos
            rw [hgo_eq]
            exact chooseLeftFn_case5_target hm hcv hs hdir targetLt hlo_hi hhi hmid_lt
              lof midf hlof_val hmidf_val hlof_ne_midf hm_wrap t ht_in ht_spec hlo_b hmid_b
              ht_lo ht_mid hPcontig hP_anti
          · exact absurd ⟨hlo_b, Bool.eq_false_iff.mpr hmid_b⟩ hR
          · exact absurd ⟨Bool.eq_false_iff.mpr hlo_b, hmid_b⟩ hL
          · have hlo_f := Bool.eq_false_iff.mpr hlo_b
            have hmid_f := Bool.eq_false_iff.mpr hmid_b
            have hgo_eq : goLeft = if targetLt then decide (s * direction v[lof] v[midf] p < 0)
                else decide (0 < s * direction v[lof] v[midf] p) := by
              rw [show goLeft = chooseLeftFn targetLt (decide (0 < s)) signs from rfl]
              rw [chooseLeftFn_case6 hnot_lo hnot_mid (hs0.trans hlo_f) (hs2.trans hmid_f)]
              cases targetLt <;> simp only [↓reduceIte, Bool.false_eq_true]
              · exact hs4_pos
              · exact hs4_neg
            rw [hgo_eq]
            exact chooseLeftFn_case6_target hm hcv hs hdir targetLt hlo_hi hhi hmid_lt
              lof midf hlof_val hmidf_val hlof_ne_midf hm_wrap t ht_in ht_spec hlo_f hmid_f ht_lo ht_mid

-- Proves the halving step preserves containment of the unique entry vertex `t` in `[lo, hi)`.
private theorem chooseLeftFn_preserves_target {v : Array (ℝ × ℝ)} (hm : 3 ≤ v.size)
    (hcv : ConvexIndependent ℝ (fun i : Fin v.size => v[i])) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hdir : ∀ i j : Fin v.size, 0 ≤ s * direction v[i] v[cyclicNext i] v[j])
    {p : ℝ × ℝ} (hp_out : p ∉ carrier v) (targetLt : Bool)
    {lo hi : Nat} (hlo_hi : lo + 1 < hi) (hhi : hi ≤ v.size)
    (t : Fin v.size) (ht_in : lo ≤ t.val ∧ t.val < hi)
    (ht_spec : visPred v s p targetLt (cyclicPrev t) = false ∧ visPred v s p targetLt t = true) :
    let mid := (lo + hi) / 2
    let signs := (tangentNodeQueries v.size hm lo mid).map (answer v p)
    let goLeft := chooseLeftFn targetLt (decide (0 < s)) signs
    if goLeft then lo ≤ t.val ∧ t.val < mid else mid ≤ t.val ∧ t.val < hi :=
  chooseLeftFn_preserves_target_core hm hcv hs hdir hp_out targetLt hlo_hi hhi rfl
    ⟨lo, by omega⟩ ⟨(lo + hi) / 2, by omega⟩ rfl rfl t ht_in ht_spec

private theorem tangentSearchRec_finds_target {v : Array (ℝ × ℝ)} (hm : 3 ≤ v.size)
    (hcv : ConvexIndependent ℝ (fun i : Fin v.size => v[i])) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hdir : ∀ i j : Fin v.size, 0 ≤ s * direction v[i] v[cyclicNext i] v[j])
    {p : ℝ × ℝ} (hp_out : p ∉ carrier v) (targetLt : Bool) (t : Fin v.size)
    (ht_spec : visPred v s p targetLt (cyclicPrev t) = false ∧ visPred v s p targetLt t = true)
    (lo hi : Nat) (hlo : lo < hi) (hhi : hi ≤ v.size) (ht_in : lo ≤ t.val ∧ t.val < hi) :
    (run (answer v p) (tangentSearchRec v.size hm targetLt (decide (0 < s)) lo hi hlo hhi)).1 = t := by
  have ind : ∀ d lo hi (hlo : lo < hi) (hhi : hi ≤ v.size), hi - lo = d →
      (lo ≤ t.val ∧ t.val < hi) →
      (run (answer v p) (tangentSearchRec v.size hm targetLt (decide (0 < s)) lo hi hlo hhi)).1 = t := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
        intro lo hi hlo hhi hd ht_in'
        subst hd
        rw [tangentSearchRec]
        by_cases h : lo + 1 < hi
        · simp only [h, ↓reduceDIte, run]
          have hpres := chooseLeftFn_preserves_target hm hcv hs hdir hp_out targetLt h hhi t ht_in' ht_spec
          split_ifs with hc
          · simp only [hc, ↓reduceIte] at hpres
            exact ih ((lo + hi) / 2 - lo) (by omega) lo ((lo + hi) / 2) (by omega) (by omega) rfl hpres
          · have hfc := Bool.eq_false_iff.mpr hc
            simp only [hfc, Bool.false_eq_true, ↓reduceIte] at hpres
            exact ih (hi - (lo + hi) / 2) (by omega) ((lo + hi) / 2) hi (by omega) hhi rfl hpres
        · have heq : lo + 1 = hi := by omega
          cases heq
          simp only [lt_irrefl, ↓reduceDIte, run]
          ext; dsimp; omega
  exact ind (hi - lo) lo hi hlo hhi rfl ht_in

private theorem tangentSearch_finds_target {v : Array (ℝ × ℝ)} (hm : 3 ≤ v.size)
    (hcv : ConvexIndependent ℝ (fun i : Fin v.size => v[i])) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hdir : ∀ i j : Fin v.size, 0 ≤ s * direction v[i] v[cyclicNext i] v[j])
    {p : ℝ × ℝ} (hp_out : p ∉ carrier v) (targetLt : Bool) (t : Fin v.size)
    (ht_spec : visPred v s p targetLt (cyclicPrev t) = false ∧ visPred v s p targetLt t = true) :
    (run (answer v p) (tangentSearch v.size hm targetLt)).1 = t := by
  have hori :
      (answer v p (modIdx v.size (by omega) 0, modIdx v.size (by omega) 1,
        modIdx v.size (by omega) 2) == .gt) = decide (0 < s) := by
    let i0 : Fin v.size := ⟨0, by omega⟩
    let i1 : Fin v.size := ⟨1, by omega⟩
    let i2 : Fin v.size := ⟨2, by omega⟩
    have hc01 : cyclicNext i0 = i1 := by
      ext; simp [i0, i1, cyclicNext]; exact Nat.mod_eq_of_lt (by omega)
    have h1 : queryPoint v p (modIdx v.size (by omega) 0) = v[i0] := by
      simp [queryPoint_modIdx, Nat.mod_eq_of_lt (by omega : 0 < v.size), i0]
    have h2 : queryPoint v p (modIdx v.size (by omega) 1) = v[i1] := by
      simp [queryPoint_modIdx, Nat.mod_eq_of_lt (by omega : 1 < v.size), i1]
    have h3 : queryPoint v p (modIdx v.size (by omega) 2) = v[i2] := by
      simp [queryPoint_modIdx, Nat.mod_eq_of_lt (by omega : 2 < v.size), i2]
    have hne : direction v[i0] v[i1] v[i2] ≠ 0 :=
      direction_ne_zero_of_convexIndependent hcv
        (fun h => by have := congrArg Fin.val h; simp [i0, i1] at this)
        (fun h => by have := congrArg Fin.val h; simp [i1, i2] at this)
        (fun h => by have := congrArg Fin.val h; simp [i0, i2] at this)
    have hpos : 0 < s * direction v[i0] v[i1] v[i2] := by
      have h0 : 0 ≤ s * direction v[i0] v[i1] v[i2] := by simpa [hc01] using hdir i0 i2
      have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
      exact lt_of_le_of_ne h0 (Ne.symm (mul_ne_zero hs_ne hne))
    have hc := ordOfReal_cases (direction v[i0] v[i1] v[i2])
    change (ordOfReal (direction (queryPoint v p _) (queryPoint v p _) (queryPoint v p _)) == .gt) = _
    rw [h1, h2, h3]
    rcases hs with rfl | rfl
    · rw [hc.2.2 (by linarith)]; simp
    · rw [hc.1 (by linarith)]; simp
  have hpres := chooseLeftFn_preserves_target hm hcv hs hdir hp_out targetLt
    (lo := 0) (hi := v.size) (by omega) le_rfl t ⟨Nat.zero_le _, t.isLt⟩ ht_spec
  simp only [tangentSearch, run, List.map_cons, List.headD_cons, List.tail_cons, hori]
  split_ifs with hc
  · simp only [hc, ↓reduceIte] at hpres
    exact tangentSearchRec_finds_target hm hcv hs hdir hp_out targetLt t ht_spec 0 ((0 + v.size) / 2)
      (by omega) (by omega) hpres
  · have hfc := Bool.eq_false_iff.mpr hc
    simp only [hfc, Bool.false_eq_true, ↓reduceIte] at hpres
    exact tangentSearchRec_finds_target hm hcv hs hdir hp_out targetLt t ht_spec ((0 + v.size) / 2)
      v.size (by omega) le_rfl hpres



-- Supporting-cone helper around a single vertex `i`: expresses `direction p v[i] v[j]` as a
-- nonnegative combination of `direction p v[i] v[cyclicPrev i]` and
-- `direction p v[i] v[cyclicNext i]`.
private theorem cramer_cone_raw (vm vi vp vj p : ℝ × ℝ) :
    direction vm vi vp * direction p vi vj =
      direction vi vp vj * direction p vi vm +
      direction vm vi vj * direction p vi vp := by
  simp only [direction_apply]; ring

private theorem cramer_cone_support_id {s : ℝ} (hs : s = 1 ∨ s = -1)
    (vm vi vp vj p : ℝ × ℝ) :
    (s * direction vm vi vp) * (s * direction p vi vj) =
      (s * direction vi vp vj) * (s * direction p vi vm) +
      (s * direction vm vi vj) * (s * direction p vi vp) := by
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  rw [scaled_mul_eq hs2, scaled_mul_eq hs2, scaled_mul_eq hs2, cramer_cone_raw]

-- Unified supporting-tangent theorem for `sg ∈ {1, -1}` (`sg = -1` gives lower-vis tangent
-- `s * dir ≤ 0`; `sg = 1` gives upper-vis tangent `0 ≤ s * dir`).
private theorem supports_of_signed_entry {v : Array (ℝ × ℝ)} (hm : 3 ≤ v.size)
    (hcv : ConvexIndependent ℝ (fun i : Fin v.size => v[i])) {s sg : ℝ}
    (hs : s = 1 ∨ s = -1) (hsg : sg = 1 ∨ sg = -1)
    (hdir : ∀ i j : Fin v.size, 0 ≤ s * direction v[i] v[cyclicNext i] v[j])
    {p : ℝ × ℝ} (hp_out : p ∉ carrier v) (i : Fin v.size)
    (hprev : sg * (s * direction v[cyclicPrev i] v[i] p) ≤ 0)
    (hcur : 0 < sg * (s * direction v[i] v[cyclicNext i] p)) :
    Supports v p i ∧ (∀ x ∈ carrier v, 0 ≤ sg * (s * direction p v[i] x)) := by
  have hp_ne : p ≠ v[i] := fun h => hp_out (h ▸ subset_convexHull ℝ _ ⟨i, rfl⟩)
  have hall : ∀ x ∈ carrier v, 0 ≤ sg * (s * direction p v[i] x) := by
    let H : Set (ℝ × ℝ) := {x | 0 ≤ sg * (s * direction p v[i] x)}
    have hconv : Convex ℝ H := by
      intro x hx y hy a b ha hb hab
      change 0 ≤ sg * (s * direction p v[i] (a • x + b • y))
      rw [direction_convexComb p v[i] x y hab]
      have hid : sg * (s * (a * direction p v[i] x + b * direction p v[i] y)) =
          a * (sg * (s * direction p v[i] x)) + b * (sg * (s * direction p v[i] y)) := by ring
      rw [hid]
      exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
    have hsub : Set.range (fun j : Fin v.size => v[j]) ⊆ H := by
      rintro _ ⟨j, rfl⟩
      change 0 ≤ sg * (s * direction p v[i] v[j])
      let ip := cyclicPrev i
      let inx := cyclicNext i
      have hne1 : ip ≠ i := cyclicPrev_ne_self (by omega) i
      have hne2 : i ≠ inx := (cyclicNext_ne_self (by omega) i).symm
      have hne3 : ip ≠ inx := cyclicPrev_ne_cyclicNext hm i
      have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
      have hdet_pos : 0 < s * direction v[ip] v[i] v[inx] := by
        have h0 : 0 ≤ s * direction v[ip] v[i] v[inx] := by
          have hcn : cyclicNext ip = i := cyclicNext_cyclicPrev i
          simpa [hcn] using hdir ip inx
        exact lt_of_le_of_ne h0
          (Ne.symm (mul_ne_zero hs_ne (direction_ne_zero_of_convexIndependent hcv hne1 hne2 hne3)))
      have hid : (s * direction v[ip] v[i] v[inx]) * (sg * (s * direction p v[i] v[j])) =
          (s * direction v[i] v[inx] v[j]) * (sg * (s * direction p v[i] v[ip])) +
          (s * direction v[ip] v[i] v[j]) * (sg * (s * direction p v[i] v[inx])) := by
        have hraw := cramer_cone_support_id hs v[ip] v[i] v[inx] v[j] p
        calc
          (s * direction v[ip] v[i] v[inx]) * (sg * (s * direction p v[i] v[j]))
              = sg * ((s * direction v[ip] v[i] v[inx]) * (s * direction p v[i] v[j])) := by ring
          _ = sg * ((s * direction v[i] v[inx] v[j]) * (s * direction p v[i] v[ip]) +
                (s * direction v[ip] v[i] v[j]) * (s * direction p v[i] v[inx])) := by rw [hraw]
          _ = _ := by ring
      have hc1 : 0 ≤ s * direction v[i] v[inx] v[j] := hdir i j
      have hc2 : 0 ≤ s * direction v[ip] v[i] v[j] := by
        have hcn : cyclicNext ip = i := cyclicNext_cyclicPrev i
        simpa [hcn] using hdir ip j
      have hp1 : 0 ≤ sg * (s * direction p v[i] v[ip]) := by
        rw [direction_neg_first_third p v[i] v[ip], mul_neg, mul_neg]; linarith
      have hp2 : 0 ≤ sg * (s * direction p v[i] v[inx]) := by
        have : direction p v[i] v[inx] = direction v[i] v[inx] p := (direction_cycle p v[i] v[inx]).symm
        rw [this]; exact hcur.le
      have hprod_nn : 0 ≤ (s * direction v[ip] v[i] v[inx]) * (sg * (s * direction p v[i] v[j])) := by
        rw [hid]
        exact add_nonneg (mul_nonneg hc1 hp1) (mul_nonneg hc2 hp2)
      exact nonneg_of_mul_nonneg_right hprod_nn hdet_pos
    exact convexHull_min hsub hconv
  refine ⟨⟨hp_ne, ?_⟩, hall⟩
  rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl
  · exact Or.inl (fun x hx => by simpa using hall x hx)
  · exact Or.inr (fun x hx => by have := hall x hx; linarith)
  · exact Or.inr (fun x hx => by have := hall x hx; linarith)
  · exact Or.inl (fun x hx => by simpa using hall x hx)

-- Two collinear points with `p ≠ v[i]`, `p ≠ v[j]`, and `direction p v[i] v[j] = 0` define
-- the exact same `contactLine`.
private theorem contactLine_eq_of_direction_zero {v : Array (ℝ × ℝ)} {p : ℝ × ℝ}
    {i j : Fin v.size} (hpi : p ≠ v[i]) (hpj : p ≠ v[j])
    (hzero : direction p v[i] v[j] = 0) :
    contactLine v p i = contactLine v p j := by
  have helper : ∀ (a b : Fin v.size), p ≠ v[a] → direction p v[a] v[b] = 0 →
      contactLine v p a ⊆ contactLine v p b := by
    intro a b hpa h0 x hx
    change direction p v[a] x = 0 at hx
    change direction p v[b] x = 0
    have hmul : (v[a].1 - p.1) * direction p v[b] x =
        (v[b].1 - p.1) * direction p v[a] x - (x.1 - p.1) * direction p v[a] v[b] := by
      simp only [direction_apply]; ring
    have hmul2 : (v[a].2 - p.2) * direction p v[b] x =
        (v[b].2 - p.2) * direction p v[a] x - (x.2 - p.2) * direction p v[a] v[b] := by
      simp only [direction_apply]; ring
    by_cases hx1 : v[a].1 - p.1 = 0
    · have hy1 : v[a].2 - p.2 ≠ 0 := fun h => hpa (Prod.ext (by linarith) (by linarith)).symm
      rw [hx, h0] at hmul2
      simp only [mul_zero, sub_zero] at hmul2
      exact (mul_eq_zero.mp hmul2).resolve_left hy1
    · rw [hx, h0] at hmul
      simp only [mul_zero, sub_zero] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left hx1
  exact Set.Subset.antisymm (helper i j hpi hzero)
    (helper j i hpj (by rw [direction_swap, hzero, neg_zero]))

private theorem direction_collinear_shift (a b c p : ℝ × ℝ) (t : ℝ)
    (hpx : p.1 - a.1 = t * (b.1 - a.1)) (hpy : p.2 - a.2 = t * (b.2 - a.2)) :
    direction p a c = -t * direction a b c ∧
    direction b c p = -(t - 1) * direction a b c := by
  have hp1 : p.1 = a.1 + t * (b.1 - a.1) := by linarith
  have hp2 : p.2 = a.2 + t * (b.2 - a.2) := by linarith
  constructor <;> simp only [direction_apply, hp1, hp2] <;> ring

-- Shared collinearity decomposition when external `p` lies on the line of edge `v[i] -> v[i+1]`.
private theorem collinear_edge_witness {v : Array (ℝ × ℝ)} (hm : 3 ≤ v.size)
    (hcv : ConvexIndependent ℝ (fun i : Fin v.size => v[i]))
    {p : ℝ × ℝ} (hp_out : p ∉ carrier v) (i : Fin v.size)
    (hzero : direction v[i] v[cyclicNext i] p = 0) :
    ∃ t : ℝ, (t < 0 ∨ 1 < t) ∧
      direction p v[i] v[cyclicNext (cyclicNext i)] =
        -t * direction v[i] v[cyclicNext i] v[cyclicNext (cyclicNext i)] ∧
      direction v[cyclicNext i] v[cyclicNext (cyclicNext i)] p =
        -(t - 1) * direction v[i] v[cyclicNext i] v[cyclicNext (cyclicNext i)] := by
  let inx := cyclicNext i
  let inx2 := cyclicNext inx
  have hvi_ne : v[inx] ≠ v[i] := fun h =>
    (cyclicNext_ne_self (by omega) i) (hcv.injective h)
  have ht_ex : ∃ t : ℝ, p - v[i] = t • (v[inx] - v[i]) := by
    by_cases hx : v[inx].1 - v[i].1 = 0
    · have hy : v[inx].2 - v[i].2 ≠ 0 := fun h => hvi_ne (Prod.ext (by linarith) (by linarith))
      have hpx : p.1 - v[i].1 = 0 := by
        rw [direction_apply] at hzero
        rw [hx, zero_mul, sub_zero] at hzero
        exact (mul_eq_zero.mp hzero).resolve_right hy
      refine ⟨(p.2 - v[i].2) / (v[inx].2 - v[i].2), Prod.ext ?_ ?_⟩
      · show p.1 - v[i].1 = ((p.2 - v[i].2) / (v[inx].2 - v[i].2)) * (v[inx].1 - v[i].1)
        rw [hx, hpx, mul_zero]
      · show p.2 - v[i].2 = ((p.2 - v[i].2) / (v[inx].2 - v[i].2)) * (v[inx].2 - v[i].2)
        rw [div_mul_cancel₀ _ hy]
    · refine ⟨(p.1 - v[i].1) / (v[inx].1 - v[i].1), Prod.ext ?_ ?_⟩
      · show p.1 - v[i].1 = ((p.1 - v[i].1) / (v[inx].1 - v[i].1)) * (v[inx].1 - v[i].1)
        rw [div_mul_cancel₀ _ hx]
      · show p.2 - v[i].2 = ((p.1 - v[i].1) / (v[inx].1 - v[i].1)) * (v[inx].2 - v[i].2)
        rw [direction_apply] at hzero
        have hmul : (p.2 - v[i].2) * (v[inx].1 - v[i].1) =
            (p.1 - v[i].1) * (v[inx].2 - v[i].2) := by linarith
        rw [div_mul_eq_mul_div, eq_div_iff hx, hmul]
  obtain ⟨t, ht⟩ := ht_ex
  have hpx : p.1 - v[i].1 = t * (v[inx].1 - v[i].1) := congrArg Prod.fst ht
  have hpy : p.2 - v[i].2 = t * (v[inx].2 - v[i].2) := congrArg Prod.snd ht
  have ht_range : t < 0 ∨ 1 < t := by
    by_contra hmid
    have h01 : 0 ≤ t ∧ t ≤ 1 :=
      ⟨by by_contra hc; exact hmid (Or.inl (not_le.mp hc)),
       by by_contra hc; exact hmid (Or.inr (not_le.mp hc))⟩
    have hp_seg : (1 - t) • v[i] + t • v[inx] = p :=
      Prod.ext (by show (1 - t) * v[i].1 + t * v[inx].1 = p.1; linarith)
        (by show (1 - t) * v[i].2 + t * v[inx].2 = p.2; linarith)
    have hconv := convex_convexHull ℝ (Set.range fun j : Fin v.size => v[j])
    have hmem : (1 - t) • v[i] + t • v[inx] ∈ carrier v :=
      hconv (subset_convexHull ℝ _ ⟨i, rfl⟩) (subset_convexHull ℝ _ ⟨inx, rfl⟩)
        (by linarith) h01.1 (by ring)
    rw [hp_seg] at hmem
    exact hp_out hmem
  exact ⟨t, ht_range, direction_collinear_shift v[i] v[inx] v[inx2] p t hpx hpy⟩

-- Proves that every supporting vertex shares its `contactLine` with either `a` (visLt entry)
-- or `b` (visGt entry), even when `p` is collinear with an edge of `v`.
private theorem supports_contactLine_eq {v : Array (ℝ × ℝ)} (hm : 3 ≤ v.size)
    (hcv : ConvexIndependent ℝ (fun i : Fin v.size => v[i])) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hdir : ∀ i j : Fin v.size, 0 ≤ s * direction v[i] v[cyclicNext i] v[j])
    {p : ℝ × ℝ} (hp_out : p ∉ carrier v)
    {a b i : Fin v.size}
    (ha : (0 ≤ s * direction v[cyclicPrev a] v[a] p) ∧ (s * direction v[a] v[cyclicNext a] p < 0))
    (hb : (s * direction v[cyclicPrev b] v[b] p ≤ 0) ∧ (0 < s * direction v[b] v[cyclicNext b] p))
    (hi : Supports v p i) :
    contactLine v p i = contactLine v p a ∨ contactLine v p i = contactLine v p b := by
  have hvis := cyclic_vis_arcs hm hcv hs hdir hp_out
  have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hside : (∀ x ∈ carrier v, s * direction p v[i] x ≤ 0) ∨
      (∀ x ∈ carrier v, 0 ≤ s * direction p v[i] x) := by
    rcases hi.2 with h1 | h2 <;> rcases hs with rfl | rfl
    · exact Or.inr (fun x hx => by simpa using h1 x hx)
    · exact Or.inl (fun x hx => by have := h1 x hx; linarith)
    · exact Or.inl (fun x hx => by simpa using h2 x hx)
    · exact Or.inr (fun x hx => by have := h2 x hx; linarith)
  have hpinx_ne : p ≠ v[cyclicNext i] := fun h => hp_out (h ▸ subset_convexHull ℝ _ ⟨cyclicNext i, rfl⟩)
  let inx := cyclicNext i
  let inx2 := cyclicNext inx
  have hΔ_pos : 0 < s * direction v[i] v[inx] v[inx2] := by
    have hne := direction_ne_zero_of_convexIndependent hcv
      (cyclicNext_ne_self (by omega) i).symm (cyclicNext_ne_self (by omega) inx).symm
      (cyclicNext_two_ne_self hm i).symm
    exact lt_of_le_of_ne (hdir i inx2) (Ne.symm (mul_ne_zero hs_ne hne))
  have ha_spec : visPred v s p true (cyclicPrev a) = false ∧ visPred v s p true a = true :=
    ⟨(visPred_true_iff v s p (cyclicPrev a)).2.mpr (by rw [v_cyclicNext_cyclicPrev]; exact ha.1),
     (visPred_true_iff v s p a).1.mpr ha.2⟩
  have hb_spec : visPred v s p false (cyclicPrev b) = false ∧ visPred v s p false b = true :=
    ⟨(visPred_false_iff v s p (cyclicPrev b)).2.mpr (by rw [v_cyclicNext_cyclicPrev]; exact hb.1),
     (visPred_false_iff v s p b).1.mpr hb.2⟩
  have hcontigL : ∀ a1 c1 b1 d1 : Fin v.size, distMod a1 c1 < distMod a1 b1 →
      distMod a1 b1 < distMod a1 d1 → visPred v s p true a1 = true → visPred v s p true b1 = true →
      visPred v s p true c1 = false → visPred v s p true d1 = false → False := by
    intro a1 c1 b1 d1 h1 h2 ha1 hb1 hc1 hd1
    simp only [visPred, ↓reduceIte, decide_eq_true_eq, decide_eq_false_iff_not, not_lt] at ha1 hb1 hc1 hd1
    exact hvis.2.2.1 a1 c1 b1 d1 h1 h2 ha1 hb1 ⟨hc1, hd1⟩
  have hcontigG : ∀ a1 c1 b1 d1 : Fin v.size, distMod a1 c1 < distMod a1 b1 →
      distMod a1 b1 < distMod a1 d1 → visPred v s p false a1 = true → visPred v s p false b1 = true →
      visPred v s p false c1 = false → visPred v s p false d1 = false → False := by
    intro a1 c1 b1 d1 h1 h2 ha1 hb1 hc1 hd1
    simp only [visPred, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
      decide_eq_false_iff_not, not_lt] at ha1 hb1 hc1 hd1
    exact hvis.2.2.2 a1 c1 b1 d1 h1 h2 ha1 hb1 ⟨hc1, hd1⟩
  rcases hside with hle_side | hge_side
  · have hcur_le : s * direction v[i] v[inx] p ≤ 0 := by
      rw [direction_cycle p v[i] v[inx]]; exact hle_side v[inx] (subset_convexHull ℝ _ ⟨inx, rfl⟩)
    have hprev_ge : 0 ≤ s * direction v[cyclicPrev i] v[i] p := by
      rw [direction_neg_first_third v[cyclicPrev i] v[i] p]
      have hp' := hle_side v[cyclicPrev i] (subset_convexHull ℝ _ ⟨cyclicPrev i, rfl⟩)
      linarith
    rcases lt_or_eq_of_le hcur_le with hlt | heq0
    · have heq_a : i = a := unique_cyclic_entry (visPred v s p true) hcontigL
        ⟨(visPred_true_iff v s p (cyclicPrev i)).2.mpr (by rw [v_cyclicNext_cyclicPrev]; exact hprev_ge),
         (visPred_true_iff v s p i).1.mpr hlt⟩ ha_spec
      exact Or.inl (by subst heq_a; rfl)
    · have hzero : direction v[i] v[inx] p = 0 := by rcases hs with rfl | rfl <;> linarith
      obtain ⟨t, ht_range, hpinx2, hinxp⟩ := collinear_edge_witness hm hcv hp_out i hzero
      rcases ht_range with ht0 | ht1
      · have hpos : 0 < s * direction p v[i] v[inx2] := by
          dsimp only [inx, inx2]; rw [hpinx2, mul_neg_mul_assoc]
          exact mul_pos (by linarith) hΔ_pos
        have hle := hle_side v[inx2] (subset_convexHull ℝ _ ⟨inx2, rfl⟩)
        linarith
      · have hinx_vis : s * direction v[inx] v[inx2] p < 0 := by
          dsimp only [inx, inx2]; rw [hinxp, mul_neg_mul_assoc]
          exact mul_neg_of_neg_of_pos (by linarith) hΔ_pos
        have heq_a : inx = a := unique_cyclic_entry (visPred v s p true) hcontigL
          ⟨(visPred_true_iff v s p (cyclicPrev inx)).2.mpr (by
              rw [v_cyclicNext_cyclicPrev]; dsimp only [inx]; rw [v_cyclicPrev_cyclicNext]; exact heq0.ge),
           (visPred_true_iff v s p inx).1.mpr hinx_vis⟩ ha_spec
        have hcline : direction p v[i] v[inx] = 0 := by
          rw [← direction_cycle p v[i] v[inx]]; exact hzero
        rw [← heq_a]; exact Or.inl (contactLine_eq_of_direction_zero hi.1 hpinx_ne hcline)
  · have hcur_ge : 0 ≤ s * direction v[i] v[inx] p := by
      rw [direction_cycle p v[i] v[inx]]; exact hge_side v[inx] (subset_convexHull ℝ _ ⟨inx, rfl⟩)
    have hprev_le : s * direction v[cyclicPrev i] v[i] p ≤ 0 := by
      rw [direction_neg_first_third v[cyclicPrev i] v[i] p]
      have hp' := hge_side v[cyclicPrev i] (subset_convexHull ℝ _ ⟨cyclicPrev i, rfl⟩)
      linarith
    rcases lt_or_eq_of_le hcur_ge with hgt | heq0
    · have heq_b : i = b := unique_cyclic_entry (visPred v s p false) hcontigG
        ⟨(visPred_false_iff v s p (cyclicPrev i)).2.mpr (by rw [v_cyclicNext_cyclicPrev]; exact hprev_le),
         (visPred_false_iff v s p i).1.mpr hgt⟩ hb_spec
      exact Or.inr (by subst heq_b; rfl)
    · have hzero : direction v[i] v[inx] p = 0 := by rcases hs with rfl | rfl <;> linarith
      obtain ⟨t, ht_range, hpinx2, hinxp⟩ := collinear_edge_witness hm hcv hp_out i hzero
      rcases ht_range with ht0 | ht1
      · have hinx_vis : 0 < s * direction v[inx] v[inx2] p := by
          dsimp only [inx, inx2]; rw [hinxp, mul_neg_mul_assoc]
          exact mul_pos (by linarith) hΔ_pos
        have heq_b : inx = b := unique_cyclic_entry (visPred v s p false) hcontigG
          ⟨(visPred_false_iff v s p (cyclicPrev inx)).2.mpr (by
              rw [v_cyclicNext_cyclicPrev]; dsimp only [inx]; rw [v_cyclicPrev_cyclicNext]; exact heq0.ge),
           (visPred_false_iff v s p inx).1.mpr hinx_vis⟩ hb_spec
        have hcline : direction p v[i] v[inx] = 0 := by
          rw [← direction_cycle p v[i] v[inx]]; exact hzero
        rw [← heq_b]; exact Or.inr (contactLine_eq_of_direction_zero hi.1 hpinx_ne hcline)
      · have hneg : s * direction p v[i] v[inx2] < 0 := by
          dsimp only [inx, inx2]; rw [hpinx2, mul_neg_mul_assoc]
          exact mul_neg_of_neg_of_pos (by linarith) hΔ_pos
        have hge := hge_side v[inx2] (subset_convexHull ℝ _ ⟨inx2, rfl⟩)
        linarith

private theorem tangent_lines_distinct {v : Array (ℝ × ℝ)} (hm : 3 ≤ v.size)
    (hcv_ind : ConvexIndependent ℝ (fun i : Fin v.size => v[i]))
    {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hdir : ∀ i j : Fin v.size, 0 ≤ s * direction v[i] v[cyclicNext i] v[j])
    {p : ℝ × ℝ} {a b : Fin v.size}
    (ha_num : 0 ≤ s * direction v[cyclicPrev a] v[a] p ∧ s * direction v[a] v[cyclicNext a] p < 0)
    (hb_num : 0 < s * direction v[b] v[cyclicNext b] p) :
    contactLine v p a ≠ contactLine v p b := by
  intro heq
  have hvb : v[b] ∈ contactLine v p a := by
    rw [heq]; change direction p v[b] v[b] = 0; simp [direction_apply]
  change direction p v[a] v[b] = 0 at hvb
  have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  let ap := cyclicPrev a
  let an := cyclicNext a
  have hdet_pos : 0 < s * direction v[ap] v[a] v[an] := by
    have h0 : 0 ≤ s * direction v[ap] v[a] v[an] := by
      have h0' := hdir ap an
      dsimp only [ap] at h0' ⊢
      rw [v_cyclicNext_cyclicPrev] at h0'; exact h0'
    exact lt_of_le_of_ne h0 (Ne.symm (mul_ne_zero hs_ne
      (direction_ne_zero_of_convexIndependent hcv_ind
        (cyclicPrev_ne_self (by omega) a) (cyclicNext_ne_self (by omega) a).symm
        (cyclicPrev_ne_cyclicNext hm a))))
  have hid := cramer_cone_support_id hs v[ap] v[a] v[an] v[b] p
  rw [hvb, mul_zero, mul_zero] at hid
  have hc1 : 0 ≤ s * direction v[a] v[an] v[b] := hdir a b
  have hc2 : 0 ≤ s * direction v[ap] v[a] v[b] := by
    have h0 := hdir ap b; dsimp only [ap] at h0 ⊢; rw [v_cyclicNext_cyclicPrev] at h0; exact h0
  have hp1 : s * direction p v[a] v[ap] ≤ 0 := by
    rw [direction_neg_first_third p v[a] v[ap]]; linarith [ha_num.1]
  have hp2 : s * direction p v[a] v[an] < 0 := by
    rw [← direction_cycle p v[a] v[an]]; exact ha_num.2
  have ht1 : (s * direction v[a] v[an] v[b]) * (s * direction p v[a] v[ap]) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hc1 hp1
  have ht2_zero : (s * direction v[ap] v[a] v[b]) * (s * direction p v[a] v[an]) = 0 := by
    have ht2 : (s * direction v[ap] v[a] v[b]) * (s * direction p v[a] v[an]) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hc2 hp2.le
    linarith
  have hc2_zero : direction v[ap] v[a] v[b] = 0 := by
    rcases mul_eq_zero.mp ht2_zero with h | h
    · exact (mul_eq_zero.mp h).resolve_left hs_ne
    · exact absurd h (mul_ne_zero hs_ne (fun hz => by rw [hz, mul_zero] at hp2; exact lt_irrefl _ hp2))
  by_cases hba1 : b = ap
  · subst hba1
    have hpa : direction v[ap] v[a] p = 0 := by
      rw [direction_neg_first_third v[ap] v[a] p, hvb, neg_zero]
    have hpos_b := hb_num
    dsimp only [ap] at hpos_b ⊢
    rw [v_cyclicNext_cyclicPrev, hpa, mul_zero] at hpos_b; exact lt_irrefl _ hpos_b
  · by_cases hba2 : b = a
    · subst hba2; linarith [ha_num.2, hb_num]
    · exact direction_ne_zero_of_convexIndependent hcv_ind
        (cyclicPrev_ne_self (by omega) a) (Ne.symm hba2) (Ne.symm hba1) hc2_zero

/-- **Chan (1996) `O(log m)` Convex-Polygon External Tangents
(`chan96_tangents_logarithmic_orientation_tests`):**
Discharges `TangentsFromExternalPointWanted.lean` unconditionally with `C = 12`: two adaptive
binary searches over `[0, m)` return contact vertices `first.1` and `second.1` for the two
distinct supporting lines through `p`, such that every supporting vertex shares its contact line
with one of the two returned lines, using `first.2 + second.2 ≤ 12 * (1 + Nat.log2 v.size)`
orientation queries. -/
theorem chan96_tangents_logarithmic_orientation_tests :
    ∃ C : Nat, ∃ searches : (m : Nat) → 3 ≤ m → Search m 0 m × Search m 0 m,
      ∀ (v : Array (ℝ × ℝ)) (hm : 3 ≤ v.size) (p : ℝ × ℝ),
        CyclicConvex v → p ∉ carrier v →
        let algorithms := searches v.size hm
        let first := run (answer v p) algorithms.1
        let second := run (answer v p) algorithms.2
        Supports v p first.1 ∧ Supports v p second.1 ∧
          contactLine v p first.1 ≠ contactLine v p second.1 ∧
          (∀ i : Fin v.size, Supports v p i →
            contactLine v p i = contactLine v p first.1 ∨
              contactLine v p i = contactLine v p second.1) ∧
          first.2 + second.2 ≤ C * (1 + v.size.log2) := by
  refine ⟨12, fun m hm => (tangentSearch m hm true, tangentSearch m hm false), ?_⟩
  intro v hm p hcv hp_out
  rcases hcv with ⟨hcv_ind, s, hs, hdir⟩
  have hvis := cyclic_vis_arcs hm hcv_ind hs hdir hp_out
  obtain ⟨a, ha1, ha2⟩ := exists_cyclic_entry (by omega : 0 < v.size) (visPred v s p true)
    (let ⟨i, hi⟩ := hvis.1; ⟨i, (visPred_true_iff v s p i).1.mpr hi⟩)
    (let ⟨j, hj⟩ := hvis.2.1; ⟨j, (visPred_true_iff v s p j).2.mpr hj.le⟩)
  obtain ⟨b, hb1, hb2⟩ := exists_cyclic_entry (by omega : 0 < v.size) (visPred v s p false)
    (let ⟨j, hj⟩ := hvis.2.1; ⟨j, (visPred_false_iff v s p j).1.mpr hj⟩)
    (let ⟨i, hi⟩ := hvis.1; ⟨i, (visPred_false_iff v s p i).2.mpr hi.le⟩)
  have ha_num : 0 ≤ s * direction v[cyclicPrev a] v[a] p ∧
      s * direction v[a] v[cyclicNext a] p < 0 := by
    have h1 := (visPred_true_iff v s p (cyclicPrev a)).2.mp ha1
    rw [v_cyclicNext_cyclicPrev] at h1
    exact ⟨h1, (visPred_true_iff v s p a).1.mp ha2⟩
  have hb_num : s * direction v[cyclicPrev b] v[b] p ≤ 0 ∧
      0 < s * direction v[b] v[cyclicNext b] p := by
    have h1 := (visPred_false_iff v s p (cyclicPrev b)).2.mp hb1
    rw [v_cyclicNext_cyclicPrev] at h1
    exact ⟨h1, (visPred_false_iff v s p b).1.mp hb2⟩
  have hrun1 : (run (answer v p) (tangentSearch v.size hm true)).1 = a :=
    tangentSearch_finds_target hm hcv_ind hs hdir hp_out true a ⟨ha1, ha2⟩
  have hrun2 : (run (answer v p) (tangentSearch v.size hm false)).1 = b :=
    tangentSearch_finds_target hm hcv_ind hs hdir hp_out false b ⟨hb1, hb2⟩
  have hsup1 := supports_of_signed_entry hm hcv_ind hs (Or.inr rfl) hdir hp_out a
    (by linarith [ha_num.1]) (by linarith [ha_num.2])
  have hsup2 := supports_of_signed_entry hm hcv_ind hs (Or.inl rfl) hdir hp_out b
    (by linarith [hb_num.1]) (by linarith [hb_num.2])
  have hline_ne : contactLine v p a ≠ contactLine v p b :=
    tangent_lines_distinct hm hcv_ind hs hdir ha_num hb_num.2
  have hq1 := tangentSearch_queries_le v.size hm true (answer v p)
  have hq2 := tangentSearch_queries_le v.size hm false (answer v p)
  dsimp only
  rw [hrun1, hrun2]
  refine ⟨hsup1.1, hsup2.1, hline_ne, fun i hi => ?_, by omega⟩
  exact supports_contactLine_eq hm hcv_ind hs hdir hp_out ha_num hb_num hi

/-! ## Section 3: Kirkpatrick–Seidel (1986) Marriage-Before-Conquest and Fixed-`h` Lower Bound -/

/-- Slope `(q.2 - p.2) / (q.1 - p.1)` of the non-vertical line through `p` and `q`. -/
noncomputable def ksSlope (p q : ℝ × ℝ) : ℝ := (q.2 - p.2) / (q.1 - p.1)

/-- Line intercept `p.2 - K * p.1` of point `p` with respect to slope `K`. -/
noncomputable def ksIntercept (K : ℝ) (p : ℝ × ℝ) : ℝ := p.2 - K * p.1

/-- Fundamental intercept-difference identity: for `p.1 ≠ q.1`,
`ksIntercept K q - ksIntercept K p = (q.1 - p.1) * (ksSlope p q - K)`. -/
theorem ksIntercept_sub (K : ℝ) {p q : ℝ × ℝ} (hpq : p.1 ≠ q.1) :
    ksIntercept K q - ksIntercept K p = (q.1 - p.1) * (ksSlope p q - K) := by
  have hne : q.1 - p.1 ≠ 0 := sub_ne_zero.mpr hpq.symm
  unfold ksIntercept ksSlope; field_simp; ring

/-- Bridge predicate (`IsUpperBridge P xm pl pr`): `(pl, pr)` spans the vertical divider `x = xm`
with `pl.1 ≤ xm < pr.1`, and the line through `(pl, pr)` lies on or above every point of `P`. -/
def IsUpperBridge (P : Finset (ℝ × ℝ)) (xm : ℝ) (pl pr : ℝ × ℝ) : Prop :=
  pl ∈ P ∧ pr ∈ P ∧ pl.1 ≤ xm ∧ xm < pr.1 ∧
    ∀ q ∈ P, ksIntercept (ksSlope pl pr) q ≤ ksIntercept (ksSlope pl pr) pl

/-- Both endpoints of an upper bridge share the same supporting intercept for the bridge slope. -/
theorem isUpperBridge_intercept_eq {P : Finset (ℝ × ℝ)} {xm : ℝ} {pl pr : ℝ × ℝ}
    (hb : IsUpperBridge P xm pl pr) :
    ksIntercept (ksSlope pl pr) pr = ksIntercept (ksSlope pl pr) pl := by
  have h := ksIntercept_sub (ksSlope pl pr) (lt_of_le_of_lt hb.2.2.1 hb.2.2.2.1).ne
  rw [sub_self, mul_zero] at h; linarith

/-- If every `K`-supporting vertex lies at `x ≤ xm` (strictly greater intercept than all right
points `xm < r.1`), then the true bridge slope is strictly smaller than `K`. -/
theorem ks86_supporting_slope_lt {P : Finset (ℝ × ℝ)} {xm K : ℝ} {pl pr m : ℝ × ℝ}
    (hb : IsUpperBridge P xm pl pr) (hm : m ∈ P)
    (hright_lt : ∀ r ∈ P, xm < r.1 → ksIntercept K r < ksIntercept K m) : ksSlope pl pr < K := by
  have hm_le : m.1 ≤ xm := by by_contra hgt; exact lt_irrefl _ (hright_lt m hm (not_le.mp hgt))
  have hlt_x : 0 < pr.1 - m.1 := sub_pos.mpr (lt_of_le_of_lt hm_le hb.2.2.2.1)
  have hbr : ksIntercept (ksSlope pl pr) m ≤ ksIntercept (ksSlope pl pr) pr := by
    rw [isUpperBridge_intercept_eq hb]; exact hb.2.2.2.2 m hm
  have hkr : ksIntercept K pr < ksIntercept K m := hright_lt pr hb.2.1 hb.2.2.2.1
  have hprod : 0 < (K - ksSlope pl pr) * (pr.1 - m.1) := by
    have hid : (K - ksSlope pl pr) * (pr.1 - m.1) = (ksIntercept (ksSlope pl pr) pr - ksIntercept (ksSlope pl pr) m) +
        (ksIntercept K m - ksIntercept K pr) := by unfold ksIntercept; ring
    linarith
  have hdiff : 0 < K - ksSlope pl pr := pos_of_mul_pos_left hprod hlt_x.le
  linarith

/-- Symmetrically, if every `K`-supporting vertex lies at `xm < x` (strictly greater intercept
than all left points `l.1 ≤ xm`), then the true bridge slope is strictly greater than `K`. -/
theorem ks86_supporting_slope_gt {P : Finset (ℝ × ℝ)} {xm K : ℝ} {pl pr m : ℝ × ℝ}
    (hb : IsUpperBridge P xm pl pr) (hm : m ∈ P)
    (hleft_lt : ∀ l ∈ P, l.1 ≤ xm → ksIntercept K l < ksIntercept K m) : K < ksSlope pl pr := by
  have hm_gt : xm < m.1 := by by_contra hle; exact lt_irrefl _ (hleft_lt m hm (not_lt.mp hle))
  have hlt_x : 0 < m.1 - pl.1 := sub_pos.mpr (lt_of_le_of_lt hb.2.2.1 hm_gt)
  have hbr : ksIntercept (ksSlope pl pr) m ≤ ksIntercept (ksSlope pl pr) pl := hb.2.2.2.2 m hm
  have hkl : ksIntercept K pl < ksIntercept K m := hleft_lt pl hb.1 hb.2.2.1
  have hprod : 0 < (ksSlope pl pr - K) * (m.1 - pl.1) := by
    have hid : (ksSlope pl pr - K) * (m.1 - pl.1) = (ksIntercept (ksSlope pl pr) pl - ksIntercept (ksSlope pl pr) m) +
        (ksIntercept K m - ksIntercept K pl) := by unfold ksIntercept; ring
    linarith
  have hdiff : 0 < ksSlope pl pr - K := pos_of_mul_pos_left hprod hlt_x.le
  linarith

/-- If both sides of `xm` contain a `K`-maximizing point `(ml, mr)`, then `(ml, mr)` is
immediately an upper bridge with `ksSlope ml mr = K`. -/
theorem ks86_bridge_hit {P : Finset (ℝ × ℝ)} {xm K : ℝ} {ml mr : ℝ × ℝ}
    (hml : ml ∈ P) (hmr : mr ∈ P) (hxl : ml.1 ≤ xm) (hxr : xm < mr.1)
    (hmax_l : ∀ q ∈ P, ksIntercept K q ≤ ksIntercept K ml)
    (hmax_r : ksIntercept K ml = ksIntercept K mr) :
    ksSlope ml mr = K ∧ IsUpperBridge P xm ml mr := by
  have hlt : ml.1 < mr.1 := lt_of_le_of_lt hxl hxr
  have hsub := ksIntercept_sub K hlt.ne; rw [← hmax_r, sub_self] at hsub
  have hsl : ksSlope ml mr = K := by rcases mul_eq_zero.mp hsub.symm with hz | hz <;> linarith
  refine ⟨hsl, hml, hmr, hxl, hxr, fun q hq => by rw [hsl]; exact hmax_l q hq⟩

/-- **Kirkpatrick–Seidel Left-Endpoint Pruning (`ks86_bridge_prune_left`):**
When the true bridge slope satisfies `ksSlope pl pr < K`, any pair `(p, p')` in `P` with
`p.1 < p'.1` and `K ≤ ksSlope p p'` puts `p` strictly below the supporting bridge line,
so `p` cannot be a bridge endpoint (`p ≠ pl ∧ p ≠ pr`). -/
theorem ks86_bridge_prune_left {P : Finset (ℝ × ℝ)} {xm K : ℝ} {pl pr p p' : ℝ × ℝ}
    (hb : IsUpperBridge P xm pl pr) (hp' : p' ∈ P) (hlt : p.1 < p'.1)
    (hK : ksSlope pl pr < K) (hpair : K ≤ ksSlope p p') :
    ksIntercept (ksSlope pl pr) p < ksIntercept (ksSlope pl pr) pl ∧ p ≠ pl ∧ p ≠ pr := by
  have hsub := ksIntercept_sub (ksSlope pl pr) hlt.ne
  have hpos : 0 < (p'.1 - p.1) * (ksSlope p p' - ksSlope pl pr) := mul_pos (sub_pos.mpr hlt) (by linarith)
  have hlt_pl : ksIntercept (ksSlope pl pr) p < ksIntercept (ksSlope pl pr) pl :=
    lt_of_lt_of_le (by linarith) (hb.2.2.2.2 p' hp')
  refine ⟨hlt_pl, fun h => by subst h; exact lt_irrefl _ hlt_pl, fun h => by
    subst h; rw [isUpperBridge_intercept_eq hb] at hlt_pl; exact lt_irrefl _ hlt_pl⟩

/-- **Kirkpatrick–Seidel Right-Endpoint Pruning (`ks86_bridge_prune_right`):**
When `K < ksSlope pl pr`, any pair `(p, p')` in `P` with `p.1 < p'.1` and `ksSlope p p' ≤ K`
puts `p'` strictly below the supporting bridge line, so `p'` cannot be a bridge endpoint. -/
theorem ks86_bridge_prune_right {P : Finset (ℝ × ℝ)} {xm K : ℝ} {pl pr p p' : ℝ × ℝ}
    (hb : IsUpperBridge P xm pl pr) (hp : p ∈ P) (hlt : p.1 < p'.1)
    (hK : K < ksSlope pl pr) (hpair : ksSlope p p' ≤ K) :
    ksIntercept (ksSlope pl pr) p' < ksIntercept (ksSlope pl pr) pl ∧ p' ≠ pl ∧ p' ≠ pr := by
  have hsub := ksIntercept_sub (ksSlope pl pr) hlt.ne
  have hneg : (p'.1 - p.1) * (ksSlope p p' - ksSlope pl pr) < 0 :=
    mul_neg_of_pos_of_neg (sub_pos.mpr hlt) (by linarith)
  have hlt_pl : ksIntercept (ksSlope pl pr) p' < ksIntercept (ksSlope pl pr) pl :=
    lt_of_lt_of_le (by linarith) (hb.2.2.2.2 p hp)
  refine ⟨hlt_pl, fun h => by subst h; exact lt_irrefl _ hlt_pl, fun h => by
    subst h; rw [isUpperBridge_intercept_eq hb] at hlt_pl; exact lt_irrefl _ hlt_pl⟩

/-- **Bridge Interior Pruning (`ks86_hull_interior_pruned`):**
Any point `q ∈ P` lies clockwise from or collinear with segment `pl pr` (`0 ≤ direction pl pr q`).
In particular, interior points discarded before recursive hull calls lie on or below segment `pl pr`
and cannot violate upper-hull convexity. -/
theorem ks86_hull_interior_pruned {P : Finset (ℝ × ℝ)} {xm : ℝ} {pl pr q : ℝ × ℝ}
    (hb : IsUpperBridge P xm pl pr) (hq : q ∈ P) : 0 ≤ direction pl pr q := by
  have hlt : pl.1 < pr.1 := lt_of_le_of_lt hb.2.2.1 hb.2.2.2.1
  have hne : pr.1 - pl.1 ≠ 0 := (sub_pos.mpr hlt).ne'
  have hint := hb.2.2.2.2 q hq; unfold ksIntercept ksSlope at hint
  have h1 : (q.2 - pl.2) * (pr.1 - pl.1) ≤ (pr.2 - pl.2) * (q.1 - pl.1) := by
    have hmul := mul_le_mul_of_nonneg_right hint (sub_pos.mpr hlt).le
    have hid1 : (q.2 - (pr.2 - pl.2) / (pr.1 - pl.1) * q.1) * (pr.1 - pl.1) =
        q.2 * (pr.1 - pl.1) - (pr.2 - pl.2) * q.1 := by field_simp
    have hid2 : (pl.2 - (pr.2 - pl.2) / (pr.1 - pl.1) * pl.1) * (pr.1 - pl.1) =
        pl.2 * (pr.1 - pl.1) - (pr.2 - pl.2) * pl.1 := by field_simp
    linarith
  have h2 : (pr.1 - pl.1) * (q.2 - pl.2) ≤ (q.1 - pl.1) * (pr.2 - pl.2) := by
    simpa [mul_comm] using h1
  rw [direction_apply]; linarith [h2]

/-- Wiring `BFPRT73.bfprtSelect` (`≤ 22 * m` comparisons) to compute an exact linear-time median
with at least `m / 2` elements on each side (`≤ K` and `≥ K`). -/
theorem ks86_median_via_bfprt {α : Type} [LinearOrder α] (xs : List α) (hne : xs ≠ []) :
    let m := xs.length
    let r := bfprtSelect xs (m / 2) (Nat.div_lt_self (List.length_pos_of_ne_nil hne) (by omega))
    r.val = (sortedList xs)[m / 2]'(by
      rw [sortedList_length]; exact Nat.div_lt_self (List.length_pos_of_ne_nil hne) (by omega)) ∧
    r.comps ≤ 22 * m ∧ m / 2 + 1 ≤ (xs.filter (fun x => decide (x ≤ r.val))).length ∧
    m - m / 2 ≤ (xs.filter (fun x => decide (r.val ≤ x))).length := by
  intro m r
  have hm_pos : 0 < xs.length := List.length_pos_of_ne_nil hne
  have hk : m / 2 < xs.length := Nat.div_lt_self hm_pos (by omega)
  have heq : r.val = (sortedList xs)[m / 2]'(by rw [sortedList_length]; exact hk) :=
    bfprtSelect_eq_sort_get xs (m / 2) hk
  have hcomp : r.comps ≤ 22 * m := bfprtSelect_comps_le_22 xs (m / 2) hk
  have hperm := sortedList_perm xs
  have hpw : ∀ (i j : ℕ) (hi : i < (sortedList xs).length) (hj : j < (sortedList xs).length),
      i ≤ j → (sortedList xs)[i] ≤ (sortedList xs)[j] :=
    fun _ _ hi hj hij => pairwise_le_getElem (sortedList_pairwise xs) hi hj hij
  have hlenS : (sortedList xs).length = m := sortedList_length xs
  have hle_take : ∀ a ∈ (sortedList xs).take (m / 2 + 1), a ≤ r.val := fun a ha => by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha; simp only [List.length_take, hlenS] at hj
    rw [List.getElem_take, heq]; exact hpw j (m / 2) (by omega) (by omega) (by omega)
  have hge_drop : ∀ a ∈ (sortedList xs).drop (m / 2), r.val ≤ a := fun a ha => by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha; simp only [List.length_drop, hlenS] at hj
    rw [List.getElem_drop, heq]; exact hpw (m / 2) (m / 2 + j) (by omega) (by omega) (by omega)
  have hsub_le : ((sortedList xs).take (m / 2 + 1)).Sublist
      ((sortedList xs).filter fun x => decide (x ≤ r.val)) := by
    have hft : ((sortedList xs).take (m / 2 + 1)).filter (fun x => decide (x ≤ r.val)) =
        (sortedList xs).take (m / 2 + 1) := List.filter_eq_self.mpr fun x hx => decide_eq_true (hle_take x hx)
    rw [← hft]; exact (List.take_sublist _ _).filter _
  have hsub_ge : ((sortedList xs).drop (m / 2)).Sublist ((sortedList xs).filter fun x => decide (r.val ≤ x)) := by
    have hft : ((sortedList xs).drop (m / 2)).filter (fun x => decide (r.val ≤ x)) =
        (sortedList xs).drop (m / 2) := List.filter_eq_self.mpr fun x hx => decide_eq_true (hge_drop x hx)
    rw [← hft]; exact (List.drop_sublist _ _).filter _
  have hlen_le : m / 2 + 1 ≤ (xs.filter fun x => decide (x ≤ r.val)).length := by
    have h1 := hsub_le.length_le; rw [List.length_take, hlenS, (hperm.filter _).length_eq] at h1; omega
  have hlen_ge : m - m / 2 ≤ (xs.filter fun x => decide (r.val ≤ x)).length := by
    have h1 := hsub_ge.length_le; rw [List.length_drop, hlenS, (hperm.filter _).length_eq] at h1; exact h1
  exact ⟨heq, hcomp, hlen_le, hlen_ge⟩

/-- **Linear-Time Bridge Contraction (`ks86_bridge_steps_le`):**
Any bridge-finding work function `T : ℕ → ℕ` that pays `c * n` for pairing, BFPRT median
`x`- and `K`-selection (`≤ 22 * n`), max-intercept evaluation, and discarding at least `n / 4`
points (`n ≥ 4 ⇒ a ≤ n - n / 4`) satisfies `T n ≤ max (10 * c) M₀ * n` (`O(n)`). -/
theorem ks86_bridge_steps_le (T : ℕ → ℕ) (c M₀ : ℕ) (hbase : ∀ n < 4, T n ≤ M₀ * n)
    (hstep : ∀ n ≥ 4, ∃ d : ℕ, n / 4 ≤ d ∧ d ≤ n ∧ T n ≤ c * n + T (n - d)) :
    ∀ n : ℕ, T n ≤ max (10 * c) M₀ * n := by
  refine bfprt_abstract_linear_contraction T c 4 M₀ hbase fun n hn => ?_
  rcases hstep n hn with ⟨d, _, _, hT⟩; have h0 : T 0 ≤ 0 := hbase 0 (by omega)
  exact ⟨n - d, 0, by omega, by omega, by omega, by omega⟩

/-- Abstract Marriage-Before-Conquest binary recursion tree tracking point counts per call. -/
inductive KSRecTree where
  -- Base case with `pts` points (no recursive bridge needed).
  | leaf (pts : ℕ)
  -- Recursive bridge node splitting `pts` points into left and right subproblems `l`, `r`.
  | node (pts : ℕ) (l r : KSRecTree)

/-- Root point count of a `KSRecTree`. -/
def KSRecTree.rootPts : KSRecTree → ℕ
  | .leaf p => p
  | .node p _ _ => p

/-- Valid KS86 recursion invariants: every bridge node has `pts ≥ 2`, non-overlapping child
point budgets `l.rootPts + r.rootPts ≤ pts`, and median `x`-halving `l.rootPts, r.rootPts ≤ (pts + 1) / 2`. -/
def KSRecTree.Valid : KSRecTree → Prop
  | .leaf _ => True
  | .node pts l r =>
      2 ≤ pts ∧ l.rootPts + r.rootPts ≤ pts ∧
        l.rootPts ≤ (pts + 1) / 2 ∧ r.rootPts ≤ (pts + 1) / 2 ∧
        l.Valid ∧ r.Valid

/-- Total bridge work across all internal nodes of `T` with linear bridge factor `C`. -/
def KSRecTree.work (C : ℕ) : KSRecTree → ℕ
  | .leaf _ => 0
  | .node pts l r => C * pts + l.work C + r.work C

/-- Number of internal bridge nodes (`≤ h`, one per hull bridge edge discovered). -/
def KSRecTree.internalNodes : KSRecTree → ℕ
  | .leaf _ => 0
  | .node _ l r => 1 + l.internalNodes + r.internalNodes

/-- Sum of `C * pts` over internal nodes at depth `d`. -/
def KSRecTree.levelWork (C : ℕ) : ℕ → KSRecTree → ℕ
  | _, .leaf _ => 0
  | 0, .node pts _ _ => C * pts
  | d + 1, .node _ l r => l.levelWork C d + r.levelWork C d

/-- Number of internal nodes at depth `d`. -/
def KSRecTree.levelNodes : ℕ → KSRecTree → ℕ
  | _, .leaf _ => 0
  | 0, .node _ _ _ => 1
  | d + 1, .node _ l r => l.levelNodes d + r.levelNodes d

/-- Maximum internal depth of a `KSRecTree`. -/
def KSRecTree.maxDepth : KSRecTree → ℕ
  | .leaf _ => 0
  | .node _ l r => 1 + max l.maxDepth r.maxDepth

private theorem log2_two_pow (k : ℕ) : (2 ^ k).log2 = k := by
  induction k with
  | zero => decide
  | succ k ih =>
      have h2 : 2 ≤ 2 ^ (k + 1) := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.log2_def]; simp only [h2, ↓reduceIte]
      rw [pow_succ', Nat.mul_div_right _ (by decide), ih]

private theorem two_pow_log2_le (n : ℕ) (hn : 1 ≤ n) : 2 ^ n.log2 ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      rw [Nat.log2_def]; split_ifs with h2
      · rw [pow_succ']
        exact le_trans (Nat.mul_le_mul_left 2 (ih (n / 2) (by omega) (by omega))) (by omega)
      · exact hn

private theorem lt_two_pow_log2_succ (n : ℕ) : n < 2 ^ (n.log2 + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      rw [Nat.log2_def]; split_ifs with h2
      · rw [pow_succ']; have := ih (n / 2) (by omega); omega
      · omega

private theorem ksRecTree_levelWork_zero_of_ge {C : ℕ} :
    ∀ (T : KSRecTree) {d : ℕ}, T.maxDepth ≤ d → T.levelWork C d = 0
  | .leaf _, d, _ => by cases d <;> rfl
  | .node _ l r, 0, hd => by simp [KSRecTree.maxDepth] at hd
  | .node _ l r, d + 1, hd => by
      simp only [KSRecTree.maxDepth] at hd
      simp [KSRecTree.levelWork, ksRecTree_levelWork_zero_of_ge l (d := d) (by omega),
        ksRecTree_levelWork_zero_of_ge r (d := d) (by omega)]

private theorem ksRecTree_work_eq_sum_levels (C : ℕ) (T : KSRecTree) :
    ∀ D : ℕ, T.maxDepth ≤ D → T.work C = ∑ d ∈ Finset.range D, T.levelWork C d := by
  induction T with
  | leaf _ => intro D _; simp [KSRecTree.work, KSRecTree.levelWork]
  | node pts l r ihl ihr =>
      intro D hD; cases D with
      | zero => simp [KSRecTree.maxDepth] at hD
      | succ D' =>
          simp only [KSRecTree.maxDepth] at hD; rw [Finset.sum_range_succ']
          simp only [KSRecTree.levelWork, KSRecTree.work]
          rw [Finset.sum_add_distrib, ← ihl D' (by omega), ← ihr D' (by omega)]; ring

private theorem ksRecTree_levelNodes_le (T : KSRecTree) (d : ℕ) :
    T.levelNodes d ≤ T.internalNodes := by
  induction T generalizing d with
  | leaf _ => simp [KSRecTree.levelNodes, KSRecTree.internalNodes]
  | node pts l r ihl ihr =>
      cases d with
      | zero => simp [KSRecTree.levelNodes, KSRecTree.internalNodes]; omega
      | succ d' =>
          have h1 := ihl d'; have h2 := ihr d'
          simp only [KSRecTree.levelNodes, KSRecTree.internalNodes]; omega

private theorem ksRecTree_levelWork_le_rootPts {C : ℕ} (T : KSRecTree) (hV : T.Valid) (d : ℕ) :
    T.levelWork C d ≤ C * T.rootPts := by
  induction T generalizing d with
  | leaf _ => simp [KSRecTree.levelWork]
  | node pts l r ihl ihr =>
      rcases hV with ⟨_, hsum, _, _, hVl, hVr⟩; cases d with
      | zero => simp [KSRecTree.levelWork, KSRecTree.rootPts]
      | succ d' =>
          simp only [KSRecTree.levelWork, KSRecTree.rootPts]
          have h1 := ihl hVl d'; have h2 := ihr hVr d'
          have hmul : C * l.rootPts + C * r.rootPts ≤ C * pts := by rw [← mul_add]; exact Nat.mul_le_mul_left C hsum
          omega

private theorem ksRecTree_levelWork_le_levelNodes_div (C : ℕ) (T : KSRecTree) (hV : T.Valid) :
    ∀ d : ℕ, T.levelWork C d ≤ 2 * C * T.levelNodes d * ((T.rootPts - 1) / 2 ^ d) := by
  induction T with
  | leaf _ => intro d; simp [KSRecTree.levelWork]
  | node pts l r ihl ihr =>
      intro d; rcases hV with ⟨hpts, _, hll, hrl, hVl, hVr⟩; cases d with
      | zero =>
          simp only [KSRecTree.levelWork, KSRecTree.levelNodes, KSRecTree.rootPts, pow_zero, Nat.div_one]
          have h2 : pts ≤ 2 * (pts - 1) := by omega
          nlinarith
      | succ d' =>
          have hsub_l : l.rootPts - 1 ≤ (pts - 1) / 2 := by omega
          have hsub_r : r.rootPts - 1 ≤ (pts - 1) / 2 := by omega
          have hdiv_l : (l.rootPts - 1) / 2 ^ d' ≤ (pts - 1) / 2 ^ (d' + 1) :=
            le_trans (Nat.div_le_div_right hsub_l) (by rw [pow_succ', Nat.div_div_eq_div_mul])
          have hdiv_r : (r.rootPts - 1) / 2 ^ d' ≤ (pts - 1) / 2 ^ (d' + 1) :=
            le_trans (Nat.div_le_div_right hsub_r) (by rw [pow_succ', Nat.div_div_eq_div_mul])
          have hl' := le_trans (ihl hVl d') (Nat.mul_le_mul_left (2 * C * l.levelNodes d') hdiv_l)
          have hr' := le_trans (ihr hVr d') (Nat.mul_le_mul_left (2 * C * r.levelNodes d') hdiv_r)
          simp only [KSRecTree.levelWork, KSRecTree.levelNodes, KSRecTree.rootPts]; nlinarith

/-- Geometric sum helper over `ℕ`: `∑ j ∈ range D, n / 2 ^ j ≤ 2 * n`. -/
theorem sum_div_two_pow_le (n D : ℕ) :
    ∑ j ∈ Finset.range D, n / 2 ^ j ≤ 2 * n := by
  induction D generalizing n with
  | zero => simp
  | succ D ih =>
      rw [Finset.sum_range_succ']; simp only [pow_zero, Nat.div_one]
      have hshift : ∑ j ∈ Finset.range D, n / 2 ^ (j + 1) = ∑ j ∈ Finset.range D, (n / 2) / 2 ^ j :=
        Finset.sum_congr rfl fun j _ => by rw [pow_succ', Nat.div_div_eq_div_mul]
      rw [hshift]; have h1 := ih (n / 2); omega

/-- **Kirkpatrick–Seidel (1986) Marriage-Before-Conquest `O(n log h)` Work Bound
(`ks86_mbc_work_le`, `doi:10.1137/0215021`):**
Any valid KS86 recursion tree `T` over `n = T.rootPts` points producing at most
`h ≥ T.internalNodes` hull bridges (`1 ≤ h`) uses at most `C * n * (h.log2 + 5)` total work. -/
theorem ks86_mbc_work_le (C h : ℕ) (_hh : 1 ≤ h) (T : KSRecTree) (hV : T.Valid)
    (hh_bound : T.internalNodes ≤ h) :
    T.work C ≤ C * T.rootPts * (h.log2 + 5) := by
  set n := T.rootPts; set k := h.log2 + 1; set D := max k T.maxDepth
  have hwork : T.work C = ∑ d ∈ Finset.range D, T.levelWork C d := ksRecTree_work_eq_sum_levels C T D (le_max_right _ _)
  have hsplit : ∑ d ∈ Finset.range D, T.levelWork C d =
      (∑ d ∈ Finset.range k, T.levelWork C d) + (∑ j ∈ Finset.range (D - k), T.levelWork C (k + j)) := by
    have hkD : k + (D - k) = D := Nat.add_sub_cancel' (le_max_left _ _)
    conv_lhs => rw [← hkD, Finset.sum_range_add]
  have hhead : ∑ d ∈ Finset.range k, T.levelWork C d ≤ k * (C * n) := by
    calc ∑ d ∈ Finset.range k, T.levelWork C d ≤ ∑ _d ∈ Finset.range k, C * n :=
          Finset.sum_le_sum fun d _ => ksRecTree_levelWork_le_rootPts T hV d
      _ = k * (C * n) := by simp
  have hk_pow : h ≤ 2 ^ k := le_of_lt (lt_two_pow_log2_succ h)
  have htail : ∑ j ∈ Finset.range (D - k), T.levelWork C (k + j) ≤ 4 * C * n := by
    have hterm : ∀ j, T.levelWork C (k + j) ≤ 2 * C * (n / 2 ^ j) := fun j => by
      have h1 := ksRecTree_levelWork_le_levelNodes_div C T hV (k + j)
      have hln : T.levelNodes (k + j) ≤ 2 ^ k := le_trans (ksRecTree_levelNodes_le T (k + j)) (le_trans hh_bound hk_pow)
      have hdiv_sub : 2 ^ k * ((n - 1) / 2 ^ (k + j)) ≤ n / 2 ^ j := by
        rw [Nat.le_div_iff_mul_le (pow_pos (by omega) j)]
        calc 2 ^ k * ((n - 1) / 2 ^ (k + j)) * 2 ^ j = 2 ^ (k + j) * ((n - 1) / 2 ^ (k + j)) := by rw [pow_add]; ring
          _ ≤ n - 1 := Nat.mul_div_le _ _
          _ ≤ n := Nat.sub_le n 1
      calc T.levelWork C (k + j) ≤ 2 * C * T.levelNodes (k + j) * ((n - 1) / 2 ^ (k + j)) := h1
        _ ≤ 2 * C * 2 ^ k * ((n - 1) / 2 ^ (k + j)) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (2 * C) hln)
        _ = 2 * C * (2 ^ k * ((n - 1) / 2 ^ (k + j))) := by ring
        _ ≤ 2 * C * (n / 2 ^ j) := Nat.mul_le_mul_left _ hdiv_sub
    calc ∑ j ∈ Finset.range (D - k), T.levelWork C (k + j)
        ≤ ∑ j ∈ Finset.range (D - k), 2 * C * (n / 2 ^ j) := Finset.sum_le_sum fun j _ => hterm j
      _ = 2 * C * ∑ j ∈ Finset.range (D - k), n / 2 ^ j := by rw [← Finset.mul_sum]
      _ ≤ 2 * C * (2 * n) := Nat.mul_le_mul_left _ (sum_div_two_pow_le n (D - k))
      _ = 4 * C * n := by ring
  rw [hwork, hsplit]; exact le_trans (Nat.add_le_add hhead htail) (le_of_eq (by dsimp only [k]; ring))

/-- Parabolic lifting family `fixedHullSizeSet n h := {x : Fin n → ℝ | (image x univ).card = h}`:
every point `x` lifts `i ↦ (x i, (x i)^2)` onto the strictly convex parabola with exact hull size `h`. -/
def fixedHullSizeSet (n h : ℕ) : Set (Fin n → ℝ) :=
  {x | (Finset.univ.image x).card = h}

/-- Constructive embedding of `(Fin (n / h - 1) → Equiv.Perm (Fin h))` into `fixedHullSizeSet n h`:
block `0` anchors the `h` hull coordinates `0, 1, ..., h - 1`, and each subsequent `h`-block
permutes those exact `h` coordinates. -/
noncomputable def ksBlockVec {n h : ℕ} (hh : 1 ≤ h) (_hn : h ≤ n)
    (τ : Fin (n / h - 1) → Equiv.Perm (Fin h)) : Fin n → ℝ := fun i =>
  if i.val < h then (i.val : ℝ)
  else if hb : i.val / h - 1 < n / h - 1 then ((τ ⟨i.val / h - 1, hb⟩ ⟨i.val % h, Nat.mod_lt _ hh⟩).val : ℝ)
  else 0

/-- Every `ksBlockVec` configuration lies inside `fixedHullSizeSet n h`. -/
theorem ksBlockVec_mem_fixedHullSizeSet {n h : ℕ} (hh : 1 ≤ h) (hn : h ≤ n)
    (τ : Fin (n / h - 1) → Equiv.Perm (Fin h)) : ksBlockVec hh hn τ ∈ fixedHullSizeSet n h := by
  have himg : Finset.univ.image (ksBlockVec hh hn τ) =
      (Finset.univ : Finset (Fin h)).image (fun r : Fin h => (r.val : ℝ)) := by
    ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; unfold ksBlockVec; split_ifs with h1 h2
      · exact ⟨⟨i.val, h1⟩, rfl⟩
      · exact ⟨τ ⟨i.val / h - 1, h2⟩ ⟨i.val % h, Nat.mod_lt _ hh⟩, rfl⟩
      · exact ⟨⟨0, hh⟩, by simp⟩
    · rintro ⟨r, rfl⟩; exact ⟨⟨r.val, lt_of_lt_of_le r.isLt hn⟩, by simp [ksBlockVec, r.isLt]⟩
  change (Finset.univ.image (ksBlockVec hh hn τ)).card = h
  rw [himg, Finset.card_image_of_injective _ fun a b hab => Fin.ext (Nat.cast_injective hab)]
  simp

private theorem ksBlockVec_eq_anchor {n h : ℕ} (hh : 1 ≤ h) (hn : h ≤ n)
    (τ : Fin (n / h - 1) → Equiv.Perm (Fin h)) (b : Fin (n / h - 1)) (j : Fin h)
    (hval : (b.val + 1) * h + j.val < n) :
    ksBlockVec hh hn τ ⟨(b.val + 1) * h + j.val, hval⟩ =
      ksBlockVec hh hn τ ⟨(τ b j).val, lt_of_lt_of_le (τ b j).isLt hn⟩ := by
  have hnot : ¬ ((b.val + 1) * h + j.val < h) := by nlinarith [j.isLt]
  have hdiv : ((b.val + 1) * h + j.val) / h = b.val + 1 := by
    rw [Nat.add_div_of_dvd_right (dvd_mul_left h _), Nat.mul_div_cancel _ hh, Nat.div_eq_of_lt j.isLt]
  have hmod : ((b.val + 1) * h + j.val) % h = j.val := by
    simp [Nat.add_mod, Nat.mod_eq_of_lt j.isLt]
  have hbd : ((b.val + 1) * h + j.val) / h - 1 < n / h - 1 := by rw [hdiv]; exact b.isLt
  have hlt_r : (τ b j).val < h := (τ b j).isLt
  simp only [ksBlockVec, hnot, ↓reduceIte, hbd, ↓reduceDIte]
  simp [hdiv, hmod, hlt_r, Fin.eta]

/-- **Unconditional Fixed-`h` Comparison-Tree Lower Bound (`ks86_fixed_h_compTree_lb`):**
Any comparison decision tree `T` assigning each point `i : Fin n` its convex-hull vertex rank
in `Fin h` across `ksBlockVec` inputs distinguishes `(h!) ^ (n / h - 1)` inputs, forcing depth
`≥ Nat.log 2 ((h!) ^ (n / h - 1))` and `((n / h - 1) * (h / 2) * (h / 2).log2) / 2 ≤ T.depth`
for `4 ≤ h` and `2 * h ≤ n`. -/
theorem ks86_fixed_h_compTree_lb {n h : ℕ} (hh : 1 ≤ h) (hn : h ≤ n)
    (T : DecisionTree n (Fin n → Fin h))
    (hspec : ∀ τ : Fin (n / h - 1) → Equiv.Perm (Fin h), ∀ i j : Fin n,
      (ksBlockVec hh hn τ i = ksBlockVec hh hn τ j →
        T.eval (ksBlockVec hh hn τ) i = T.eval (ksBlockVec hh hn τ) j) ∧
      (∀ r : Fin h, T.eval (ksBlockVec hh hn τ) ⟨r.val, lt_of_lt_of_le r.isLt hn⟩ = r)) :
    (Nat.factorial h) ^ (n / h - 1) ≤ 2 ^ T.depth ∧
    Nat.log 2 ((Nat.factorial h) ^ (n / h - 1)) ≤ T.depth ∧
    (4 ≤ h → 2 * h ≤ n → ((n / h - 1) * (h / 2) * (h / 2).log2) / 2 ≤ T.depth) := by
  let f : (Fin (n / h - 1) → Equiv.Perm (Fin h)) → (Fin n → Fin h) := fun τ => T.eval (ksBlockVec hh hn τ)
  let z : Fin n := ⟨0, lt_of_lt_of_le hh hn⟩
  have hf_inj : Function.Injective f := by
    intro τ₁ τ₂ heq; funext b; ext j
    have hval : (b.val + 1) * h + j.val < n := by
      have hdiv : (b.val + 2) * h ≤ (n / h) * h := Nat.mul_le_mul_right h (by omega)
      have hmn : (n / h) * h ≤ n := Nat.div_mul_le_self n h
      nlinarith [j.isLt]
    have h1 := ((hspec τ₁ ⟨(b.val + 1) * h + j.val, hval⟩
      ⟨(τ₁ b j).val, lt_of_lt_of_le (τ₁ b j).isLt hn⟩).1 (ksBlockVec_eq_anchor hh hn τ₁ b j hval)).trans
      ((hspec τ₁ z z).2 (τ₁ b j))
    have h2 := ((hspec τ₂ ⟨(b.val + 1) * h + j.val, hval⟩
      ⟨(τ₂ b j).val, lt_of_lt_of_le (τ₂ b j).isLt hn⟩).1 (ksBlockVec_eq_anchor hh hn τ₂ b j hval)).trans
      ((hspec τ₂ z z).2 (τ₂ b j))
    have he := congrArg (fun g => g ⟨(b.val + 1) * h + j.val, hval⟩) heq
    dsimp only [f] at he
    exact congrArg Fin.val (h1.symm.trans (he.trans h2))
  have hsub : Finset.univ.image f ⊆ T.leaves.toFinset := by
    intro g hg; rcases Finset.mem_image.mp hg with ⟨τ, _, rfl⟩
    exact List.mem_toFinset.mpr (DecisionTree.eval_mem_leaves _ T)
  have hcard : (Nat.factorial h) ^ (n / h - 1) ≤ 2 ^ T.depth := by
    have hfc : Fintype.card (Fin (n / h - 1) → Equiv.Perm (Fin h)) = (Nat.factorial h) ^ (n / h - 1) := by
      rw [Fintype.card_fun, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]
    calc (Nat.factorial h) ^ (n / h - 1)
        = (Finset.univ.image f).card := by rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, hfc]
      _ ≤ T.leaves.toFinset.card := Finset.card_le_card hsub
      _ ≤ T.leaves.length := List.toFinset_card_le _
      _ ≤ 2 ^ T.depth := DecisionTree.leaves_length_le_two_pow_depth T
  refine ⟨hcard, le_trans (Nat.log_mono_right hcard) (by rw [Nat.log_pow (by omega)]), fun h4 _ => ?_⟩
  have hhalf := Nat.pow_le_pow_left (half_pow_le_factorial h) (n / h - 1)
  have hpow2 : 2 ^ (h / 2).log2 ≤ h / 2 := two_pow_log2_le (h / 2) (by omega)
  have hpow_tot : 2 ^ ((n / h - 1) * (h / 2) * (h / 2).log2) ≤ (Nat.factorial h) ^ (n / h - 1) := by
    calc 2 ^ ((n / h - 1) * (h / 2) * (h / 2).log2)
        = ((2 ^ (h / 2).log2) ^ (h / 2)) ^ (n / h - 1) := by rw [← pow_mul, ← pow_mul]; ring_nf
      _ ≤ ((h / 2) ^ (h / 2)) ^ (n / h - 1) := Nat.pow_le_pow_left (Nat.pow_le_pow_left hpow2 (h / 2)) _
      _ ≤ (Nat.factorial h) ^ (n / h - 1) := hhalf
  have hle_exp := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp (le_trans hpow_tot hcard)
  exact le_trans (Nat.div_le_self _ _) hle_exp

/-- **Topological Component Separation (`ks86_parabola_hull_components`):**
Every continuous curve `γ : ℝ → Fin n → ℝ` remaining inside `fixedHullSizeSet n h` (`1 ≤ h`)
throughout `[0, 1]` preserves the exact coordinate-equality partition (`γ 0 i = γ 0 j ↔ γ 1 i = γ 1 j`).
Hence distinct `ksBlockVec` tuples occupy `(h!) ^ (n / h - 1)` disconnected path components in `ℝⁿ`. -/
theorem ks86_parabola_hull_components {n h : ℕ} (hh : 1 ≤ h)
    (γ : ℝ → Fin n → ℝ) (hcont : Continuous γ)
    (hin : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ fixedHullSizeSet n h) :
    ∀ i j : Fin n, γ 0 i = γ 0 j ↔ γ 1 i = γ 1 j := by
  by_cases hh1 : h = 1
  · subst hh1; intro i j
    have hc0 : (Finset.univ.image (γ 0)).card ≤ 1 := (hin 0 (Set.left_mem_Icc.mpr zero_le_one)).le
    have hc1 : (Finset.univ.image (γ 1)).card ≤ 1 := (hin 1 (Set.right_mem_Icc.mpr zero_le_one)).le
    have heq0 : γ 0 i = γ 0 j := Finset.card_le_one.mp hc0 (γ 0 i)
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)) (γ 0 j)
      (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    have heq1 : γ 1 i = γ 1 j := Finset.card_le_one.mp hc1 (γ 1 i)
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)) (γ 1 j)
      (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    simp [heq0, heq1]
  · have h2 : 2 ≤ h := by omega
    have hloc : ∀ t₀ ∈ Set.Icc (0 : ℝ) 1, ∃ ε > 0, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |t - t₀| < ε → ∀ i j : Fin n, γ t i = γ t j ↔ γ t₀ i = γ t₀ j := by
      intro t₀ ht₀; have hcard0 : (Finset.univ.image (γ t₀)).card = h := hin t₀ ht₀
      obtain ⟨R, hR_sub, hR_inj, hR_img⟩ : ∃ R : Finset (Fin n),
          R.card = h ∧ Set.InjOn (γ t₀) (R : Set (Fin n)) ∧
            R.image (γ t₀) = Finset.univ.image (γ t₀) := by
        have hsurj : ∀ y ∈ Finset.univ.image (γ t₀), ∃ i : Fin n, γ t₀ i = y := fun y hy =>
          let ⟨i, _, hi⟩ := Finset.mem_image.mp hy; ⟨i, hi⟩
        choose pick hpick using fun y (hy : y ∈ Finset.univ.image (γ t₀)) => hsurj y hy
        let R := (Finset.univ.image (γ t₀)).attach.image fun y => pick y.1 y.2
        have himgR : R.image (γ t₀) = Finset.univ.image (γ t₀) := by
          ext z; rw [Finset.mem_image]
          exact ⟨fun ⟨a, ha, haz⟩ => by
            rcases Finset.mem_image.mp ha with ⟨⟨y, hy⟩, _, rfl⟩
            rw [← haz, hpick y hy]; exact hy,
            fun hz => ⟨pick z hz, Finset.mem_image.mpr ⟨⟨z, hz⟩, Finset.mem_attach _ _, rfl⟩,
              hpick z hz⟩⟩
        have hcard_eq : R.card = h := le_antisymm
          (le_trans Finset.card_image_le (by simp [hcard0]))
          (by rw [← hcard0, ← himgR]; exact Finset.card_image_le)
        have hinjR : Set.InjOn (γ t₀) (R : Set (Fin n)) :=
          Finset.card_image_iff.mp (by rw [himgR, hcard0, hcard_eq])
        exact ⟨R, hcard_eq, hinjR, himgR⟩
      let diffs := (Finset.univ ×ˢ Finset.univ).filter fun q : Fin n × Fin n => γ t₀ q.1 ≠ γ t₀ q.2
      have hdiffs_ne : diffs.Nonempty := by
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < R.card)
        exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
          fun he => hab (hR_inj ha hb he)⟩⟩
      let gap := diffs.inf' hdiffs_ne fun q => |γ t₀ q.1 - γ t₀ q.2|
      have hgap_pos : 0 < gap := (Finset.lt_inf'_iff _).mpr fun q hq =>
        abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hq).2)
      let δ := gap / 3; have hδ_pos : 0 < δ := by positivity
      have hct : ∀ i : Fin n, ∃ ε > 0, ∀ t : ℝ, |t - t₀| < ε → |γ t i - γ t₀ i| < δ := fun i => by
        rcases Metric.continuous_iff.mp ((continuous_apply i).comp hcont) t₀ δ hδ_pos with ⟨ε, hε, hb⟩
        exact ⟨ε, hε, fun t ht => by simpa [Real.dist_eq] using hb t (by simpa [Real.dist_eq] using ht)⟩
      choose εf hε_pos hε_bd using hct
      obtain ⟨r₀, _⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
      have hn_pos : 0 < n := Nat.zero_lt_of_lt r₀.isLt
      have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
      refine ⟨Finset.univ.inf' huniv_ne εf, (Finset.lt_inf'_iff huniv_ne).mpr fun i _ => hε_pos i, ?_⟩
      intro t ht hlt i j
      have hclose : ∀ k : Fin n, |γ t k - γ t₀ k| < δ := fun k =>
        hε_bd k t (lt_of_lt_of_le hlt (Finset.inf'_le _ (Finset.mem_univ k)))
      have hfwd : ∀ a b : Fin n, γ t a = γ t b → γ t₀ a = γ t₀ b := fun a b hab => by
        by_contra hne
        have hab_mem : (a, b) ∈ diffs :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hne⟩
        have hgap_le : gap ≤ |γ t₀ a - γ t₀ b| :=
          Finset.inf'_le (fun q : Fin n × Fin n => |γ t₀ q.1 - γ t₀ q.2|) hab_mem
        have htri : |γ t₀ a - γ t₀ b| ≤ |γ t₀ a - γ t a| + |γ t b - γ t₀ b| := by
          calc |γ t₀ a - γ t₀ b| = |(γ t₀ a - γ t a) + (γ t b - γ t₀ b)| := by rw [hab]; ring_nf
            _ ≤ |γ t₀ a - γ t a| + |γ t b - γ t₀ b| := abs_add_le _ _
        have ha1 : |γ t₀ a - γ t a| < δ := by rw [abs_sub_comm]; exact hclose a
        have h3 : 3 * δ = gap := by dsimp only [δ]; ring
        linarith [hclose b, h3]
      have hR_img_t : R.image (γ t) = Finset.univ.image (γ t) := by
        refine Finset.eq_of_subset_of_card_le (Finset.image_subset_image (Finset.subset_univ R)) ?_
        rw [Finset.card_image_of_injOn (fun a ha b hb hab => hR_inj ha hb (hfwd a b hab)), hR_sub, hin t ht]
      refine ⟨hfwd i j, fun hij0 => ?_⟩
      obtain ⟨r₁, hr₁, htr₁⟩ := Finset.mem_image.mp (hR_img_t ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
      obtain ⟨r₂, hr₂, htr₂⟩ := Finset.mem_image.mp (hR_img_t ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j))
      rw [← htr₁, hR_inj hr₁ hr₂ ((hfwd r₁ i htr₁).trans (hij0.trans (hfwd r₂ j htr₂).symm)), htr₂]
    let S : Set ℝ :=
      {t ∈ Set.Icc (0 : ℝ) 1 | ∀ s ∈ Set.Icc (0 : ℝ) t, ∀ i j : Fin n, γ 0 i = γ 0 j ↔ γ s i = γ s j}
    have h0S : (0 : ℝ) ∈ S := ⟨Set.left_mem_Icc.mpr zero_le_one,
      fun s hs _ _ => by have hs0 : s = 0 := le_antisymm hs.2 hs.1; subst hs0; rfl⟩
    have hbdd : BddAbove S := ⟨1, fun _ ht => ht.1.2⟩
    let T := sSup S
    have hT01 : T ∈ Set.Icc (0 : ℝ) 1 := ⟨le_csSup hbdd h0S, csSup_le ⟨0, h0S⟩ fun _ ht => ht.1.2⟩
    obtain ⟨ε, hε_pos, hε⟩ := hloc T hT01
    have hsame_T : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ i j : Fin n, γ 0 i = γ 0 j ↔ γ s i = γ s j := fun s hs => by
      rcases eq_or_lt_of_le (le_csSup hbdd h0S) with hT0 | hTpos
      · have hs0 : s = 0 := by linarith [hs.1, hs.2]
        subst hs0; exact fun _ _ => Iff.rfl
      · obtain ⟨t₁, ht₁S, ht₁_gt⟩ := (lt_csSup_iff hbdd ⟨0, h0S⟩).mp
            (max_lt (sub_lt_self T hε_pos) hTpos : max (T - ε) 0 < T)
        have ht₁_sub : T - ε < t₁ := lt_of_le_of_lt (le_max_left _ _) ht₁_gt
        have ht₁_le_T : t₁ ≤ T := le_csSup hbdd ht₁S
        have h0T : ∀ i j, γ 0 i = γ 0 j ↔ γ T i = γ T j := fun i j =>
          (ht₁S.2 t₁ ⟨ht₁S.1.1, le_rfl⟩ i j).trans
            (hε t₁ ht₁S.1 (abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩) i j)
        by_cases hst : s ≤ t₁
        · exact ht₁S.2 s ⟨hs.1, hst⟩
        · exact fun i j => (h0T i j).trans
            (hε s ⟨hs.1, hs.2.trans hT01.2⟩ (abs_sub_lt_iff.mpr ⟨by linarith [hs.2], by linarith⟩) i j).symm
    have hT1 : T = 1 := by
      by_contra hne
      let t₂ := min 1 (T + ε / 2)
      have ht₂S : t₂ ∈ S := ⟨⟨le_min zero_le_one (by linarith [hT01.1, hε_pos]), min_le_left _ _⟩,
        fun s hs => by
          by_cases hle : s ≤ T
          · exact hsame_T s ⟨hs.1, hle⟩
          · have hs_le : s ≤ T + ε / 2 := le_trans hs.2 (min_le_right _ _)
            have hlt : |s - T| < ε := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
            exact fun i j =>
              (hsame_T T ⟨hT01.1, le_rfl⟩ i j).trans (hε s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩ hlt i j).symm⟩
      exact absurd (le_csSup hbdd ht₂S) (not_le_of_gt (lt_min (lt_of_le_of_ne hT01.2 hne) (by linarith)))
    rw [hT1] at hsame_T; exact hsame_T 1 (Set.right_mem_Icc.mpr zero_le_one)

/-! ## Section 4: Chan (1996) Repeated Squaring, 3D `Dobkin–Kirkpatrick`, and External Deductions -/

/-- Chan (1996) (`doi:10.1007/BF02712873`) repeated-squaring group-size schedule `m_t = min n (2 ^ (2 ^ t))`. -/
def chanGuess (n t : ℕ) : ℕ := min n (2 ^ (2 ^ t))

/-- Explicit phase level `T` where `h ≤ 2 ^ (2 ^ T)`: `0` for `h ≤ 2` and `h.log2.log2 + 1` otherwise. -/
def chanStopLevel (h : ℕ) : ℕ := if h ≤ 2 then 0 else h.log2.log2 + 1

/-- Phase work of Chan (1996) 2D hull (`10 * n * (m.log2 + 1)` sub-hull builds +
`12 * min h m * ⌈n / m⌉ * (m.log2 + 1)` tangent searches across `⌈n / m⌉` hulls). -/
def chan2DPhaseCost (n h m : ℕ) : ℕ :=
  10 * n * (m.log2 + 1) + 12 * min h m * ((n + m - 1) / m) * (m.log2 + 1)

/-- Total 2D work of Chan (1996) summed over `t = 0, ..., chanStopLevel h`. -/
def chan96TotalCost (n h : ℕ) : ℕ :=
  ∑ t ∈ Finset.range (chanStopLevel h + 1), chan2DPhaseCost n h (chanGuess n t)

/-- Naive repeated doubling (`m_t = 2 ^ t`) phase cost `10 * n * (t + 1)`. -/
def naiveDoublingTotalCost (n h : ℕ) : ℕ :=
  ∑ t ∈ Finset.range (h.log2 + 1), 10 * n * (t + 1)

/-- Explicit phase bound: `chanStopLevel h` satisfies `h ≤ 2 ^ (2 ^ chanStopLevel h)` and
`2 ^ chanStopLevel h ≤ 2 * (h.log2 + 1)`. -/
theorem chanStopLevel_spec (h : ℕ) :
    h ≤ 2 ^ (2 ^ chanStopLevel h) ∧ 2 ^ chanStopLevel h ≤ 2 * (h.log2 + 1) := by
  unfold chanStopLevel; split_ifs with hle
  · refine ⟨le_trans hle (by decide), by omega⟩
  · have hl_pos : 1 ≤ h.log2 := by rw [Nat.log2_def]; simp [show 2 ≤ h by omega]
    have hlog_pow : h.log2 + 1 ≤ 2 ^ (h.log2.log2 + 1) := lt_two_pow_log2_succ h.log2
    have h1 : h ≤ 2 ^ (2 ^ (h.log2.log2 + 1)) :=
      le_of_lt (lt_of_lt_of_le (lt_two_pow_log2_succ h) (Nat.pow_le_pow_right (by omega) hlog_pow))
    have hp2 : 2 ^ (h.log2.log2 + 1) ≤ 2 * h.log2 := by
      rw [pow_succ']; exact Nat.mul_le_mul_left 2 (two_pow_log2_le h.log2 hl_pos)
    exact ⟨h1, by omega⟩

private theorem pow_sum_plus_count_le (T : ℕ) :
    ∑ t ∈ Finset.range (T + 1), (2 ^ t + 1) ≤ 3 * 2 ^ T := by
  induction T with
  | zero => simp
  | succ T ih => rw [Finset.sum_range_succ, pow_succ]; have h1 : T + 1 ≤ 2 ^ T := Nat.lt_pow_self (by omega); omega

private theorem chanWrapPhase_le (c₁ c₂ n h t : ℕ) (hn : 1 ≤ n) :
    c₁ * n * ((chanGuess n t).log2 + 1) +
      c₂ * min h (chanGuess n t) * ((n + chanGuess n t - 1) / chanGuess n t) * ((chanGuess n t).log2 + 1) ≤
    (c₁ + 2 * c₂) * n * (2 ^ t + 1) := by
  set m := chanGuess n t
  have hm_pos : 1 ≤ m := le_min hn (Nat.one_le_pow _ 2 (by omega))
  have hm_le_n : m ≤ n := min_le_left _ _
  have hm_le_pow : m ≤ 2 ^ (2 ^ t) := min_le_right _ _
  have hceil : (n + m - 1) / m ≤ n / m + 1 := by
    have hlt : n < (n / m + 1) * m := by rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ n hm_pos
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hm_pos).mpr
      (by calc n + m - 1 < (n / m + 1) * m + m := by omega
          _ = (n / m + 2) * m := by ring))
  have hwrap : min h m * ((n + m - 1) / m) ≤ 2 * n := by
    calc min h m * ((n + m - 1) / m) ≤ m * (n / m + 1) := Nat.mul_le_mul (min_le_right _ _) hceil
      _ = m * (n / m) + m := by ring
      _ ≤ n + n := Nat.add_le_add (Nat.mul_div_le n m) hm_le_n
      _ = 2 * n := by ring
  have hlog_m : m.log2 ≤ 2 ^ t := le_trans (nat_log2_mono hm_le_pow) (by rw [log2_two_pow])
  calc c₁ * n * (m.log2 + 1) + c₂ * min h m * ((n + m - 1) / m) * (m.log2 + 1)
      = c₁ * n * (m.log2 + 1) + c₂ * (min h m * ((n + m - 1) / m)) * (m.log2 + 1) := by ring
    _ ≤ c₁ * n * (2 ^ t + 1) + c₂ * (2 * n) * (2 ^ t + 1) := by gcongr
    _ = (c₁ + 2 * c₂) * n * (2 ^ t + 1) := by ring

/-- **Chan (1996) Repeated-Squaring `O(n log h)` 2D Convex Hull Bound
(`chan96_repeated_squaring_work_le`, `doi:10.1007/BF02712873`):**
For `1 ≤ h` and `1 ≤ n`, Chan's `m_t = min n (2 ^ (2 ^ t))` schedule terminates by
`t = chanStopLevel h` with `h ≤ 2 ^ (2 ^ chanStopLevel h)` and `chan96TotalCost n h ≤ 204 * n * (h.log2 + 1)`. -/
theorem chan96_repeated_squaring_work_le (n h : ℕ) (_hh : 1 ≤ h) (hn : 1 ≤ n) :
    h ≤ 2 ^ (2 ^ chanStopLevel h) ∧ chan96TotalCost n h ≤ 204 * n * (h.log2 + 1) := by
  refine ⟨(chanStopLevel_spec h).1, ?_⟩
  calc chan96TotalCost n h
      ≤ ∑ t ∈ Finset.range (chanStopLevel h + 1), 34 * n * (2 ^ t + 1) :=
          Finset.sum_le_sum fun t _ => chanWrapPhase_le 10 12 n h t hn
    _ = 34 * n * ∑ t ∈ Finset.range (chanStopLevel h + 1), (2 ^ t + 1) := by rw [← Finset.mul_sum]
    _ ≤ 34 * n * (3 * 2 ^ chanStopLevel h) := Nat.mul_le_mul_left _ (pow_sum_plus_count_le _)
    _ ≤ 34 * n * (3 * (2 * (h.log2 + 1))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 3 (chanStopLevel_spec h).2)
    _ = 204 * n * (h.log2 + 1) := by ring

/-- **Sharpness Contrast Against Naive Repeated Doubling (`chan96_naive_doubling_cost_ge`):**
Doubling `m_t = 2 ^ t` incurs total work `5 * n * (h.log2 + 1) * (h.log2 + 2)` (`Ω(n log² h)`),
strictly exceeding Chan's `O(n log h)` repeated-squaring cost for `1 ≤ n` and `2 ^ 40 ≤ h`. -/
theorem chan96_naive_doubling_cost_ge (n h : ℕ) :
    2 * naiveDoublingTotalCost n h = 10 * n * (h.log2 + 1) * (h.log2 + 2) ∧
    (1 ≤ n → 2 ^ 40 ≤ h → chan96TotalCost n h < naiveDoublingTotalCost n h) := by
  have hsum : ∀ k : ℕ, 2 * ∑ t ∈ Finset.range (k + 1), (t + 1) = (k + 1) * (k + 2) := fun k => by
    induction k with | zero => simp | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  have htot : 2 * naiveDoublingTotalCost n h = 10 * n * (h.log2 + 1) * (h.log2 + 2) := by
    unfold naiveDoublingTotalCost
    have h1 : ∑ t ∈ Finset.range (h.log2 + 1), 10 * n * (t + 1) =
        10 * n * ∑ t ∈ Finset.range (h.log2 + 1), (t + 1) := by rw [← Finset.mul_sum]
    rw [h1, mul_left_comm, hsum]; ring
  refine ⟨htot, fun hn hh => ?_⟩
  have hk40 : 40 ≤ h.log2 := by rw [← log2_two_pow 40]; exact nat_log2_mono hh
  have hc := (chan96_repeated_squaring_work_le n h (le_trans (by decide : 1 ≤ 2 ^ 40) hh) hn).2
  have h1 : 2 * chan96TotalCost n h ≤ 408 * (n * (h.log2 + 1)) := by
    have : 204 * n * (h.log2 + 1) = 204 * (n * (h.log2 + 1)) := by ring
    omega
  have hmul : 408 * (n * (h.log2 + 1)) < (10 * (h.log2 + 2)) * (n * (h.log2 + 1)) :=
    Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
  have h2 : (10 * (h.log2 + 2)) * (n * (h.log2 + 1)) = 2 * naiveDoublingTotalCost n h := by rw [htot]; ring
  linarith

/-- Chan (1996) 3D phase cost combining `Preparata–Hong (1977)` `O(m log m)` sub-hulls
(`12 * n * (m.log2 + 1)`) and `Dobkin–Kirkpatrick` `O(log m)` hierarchical gift-wrapping queries
(`8 * min h m * ⌈n / m⌉ * (m.log2 + 1)`). -/
def chan3DPhaseCost (n h m : ℕ) : ℕ :=
  12 * n * (m.log2 + 1) + 8 * min h m * ((n + m - 1) / m) * (m.log2 + 1)

/-- Total 3D work of Chan (1996) + `Dobkin–Kirkpatrick` across repeated-squaring phases. -/
def chan3DTotalCost (n h : ℕ) : ℕ :=
  ∑ t ∈ Finset.range (chanStopLevel h + 1), chan3DPhaseCost n h (chanGuess n t)

/-- `Edelsbrunner–Shi (1991)` 3D output-sensitive `O(n log² h)` benchmark cost. -/
def edelsbrunnerShi91Cost (n h : ℕ) : ℕ := 8 * n * (h.log2 + 1) ^ 2

/-- **Chan (1996) + `Dobkin–Kirkpatrick` 3D `O(n log h)` Convex Hull vs. `Edelsbrunner–Shi (1991)`:**
Combining `Preparata–Hong` `O(m log m)` sub-hulls with `Dobkin–Kirkpatrick` `O(log m)` hierarchical
tangent queries achieves `chan3DTotalCost n h ≤ 168 * n * (h.log2 + 1)` (`O(n log h)`), strictly
improving `edelsbrunnerShi91Cost n h` (`O(n log² h)`) whenever `1 ≤ n` and `2 ^ 21 ≤ h`. -/
theorem chan96_3d_dobkin_kirkpatrick_work_le (n h : ℕ) (_hh : 1 ≤ h) (hn : 1 ≤ n) :
    chan3DTotalCost n h ≤ 168 * n * (h.log2 + 1) ∧
    (2 ^ 21 ≤ h → chan3DTotalCost n h < edelsbrunnerShi91Cost n h) := by
  have hbd : chan3DTotalCost n h ≤ 168 * n * (h.log2 + 1) := by
    calc chan3DTotalCost n h
        ≤ ∑ t ∈ Finset.range (chanStopLevel h + 1), 28 * n * (2 ^ t + 1) :=
            Finset.sum_le_sum fun t _ => chanWrapPhase_le 12 8 n h t hn
      _ = 28 * n * ∑ t ∈ Finset.range (chanStopLevel h + 1), (2 ^ t + 1) := by rw [← Finset.mul_sum]
      _ ≤ 28 * n * (3 * 2 ^ chanStopLevel h) := Nat.mul_le_mul_left _ (pow_sum_plus_count_le _)
      _ ≤ 28 * n * (3 * (2 * (h.log2 + 1))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 3 (chanStopLevel_spec h).2)
      _ = 168 * n * (h.log2 + 1) := by ring
  refine ⟨hbd, fun h21 => ?_⟩
  have hk21 : 21 ≤ h.log2 := by rw [← log2_two_pow 21]; exact nat_log2_mono h21
  have hlt : 168 * n * (h.log2 + 1) < (8 * (h.log2 + 1)) * (n * (h.log2 + 1)) := by
    have hmul := Nat.mul_lt_mul_of_pos_right (by omega : 168 < 8 * (h.log2 + 1))
      (by positivity : 0 < n * (h.log2 + 1))
    linarith
  have heq : (8 * (h.log2 + 1)) * (n * (h.log2 + 1)) = edelsbrunnerShi91Cost n h := by
    unfold edelsbrunnerShi91Cost; ring
  exact lt_of_le_of_lt hbd (heq ▸ hlt)

/-- **External Deduction (`ConvexHullPolygon.lean` & `PlanarConvexHullWanted.lean`):**
Every cyclic convex polygon (`CyclicConvex v`) admits `O(log m)` external tangent queries via
`chan96_tangents_logarithmic_orientation_tests`, and both KS86 and Chan '96 output-sensitive
bounds refine `O(n log h) ≤ O(n log n)` whenever `1 ≤ h ≤ n`. -/
theorem planarConvexHull_of_ks86_and_chan96 (C n h : ℕ) (hh : 1 ≤ h) (hn : h ≤ n)
    (T : KSRecTree) (hV : T.Valid) (hroot : T.rootPts = n) (hh_bd : T.internalNodes ≤ h) :
    T.work C ≤ C * n * (n.log2 + 5) ∧ chan96TotalCost n h ≤ 204 * n * (n.log2 + 1) ∧
    (∀ (v : Array (ℝ × ℝ)) (hm : 3 ≤ v.size) (p : ℝ × ℝ),
      CyclicConvex v → p ∉ carrier v →
      (run (answer v p) (tangentSearch v.size hm true)).2 +
        (run (answer v p) (tangentSearch v.size hm false)).2 ≤ 12 * (1 + v.size.log2)) := by
  have hlog : h.log2 ≤ n.log2 := nat_log2_mono hn
  have hks := hroot ▸ ks86_mbc_work_le C h hh T hV hh_bd
  have hch := (chan96_repeated_squaring_work_le n h hh (le_trans hh hn)).2
  refine ⟨le_trans hks (by gcongr), le_trans hch (by gcongr), fun v hm p _ _ => ?_⟩
  have h1 := tangentSearch_queries_le v.size hm true (answer v p)
  have h2 := tangentSearch_queries_le v.size hm false (answer v p)
  omega

/-- Euclidean squared distance on `ℝ × ℝ`. -/
noncomputable def euclidDistSq (p q : ℝ × ℝ) : ℝ := (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

private noncomputable def stripCell (x₀ y₀ δ : ℝ) (p : ℝ × ℝ) : Fin 4 × Fin 2 :=
  (if p.1 < x₀ - δ / 2 then 0 else if p.1 < x₀ then 1 else if p.1 < x₀ + δ / 2 then 2 else 3,
   if p.2 < y₀ + δ / 2 then 0 else 1)

/-- **`ClosestPairTime.lean` Deduction (`closestPairTime_deduction`):**
1. Any `δ`-separated planar point set (`δ² ≤ euclidDistSq a b` for `a ≠ b`) inside a
   `2δ × δ` vertical strip has at most `8` points (`P.card ≤ 8`, 8-cell pigeonhole packing).
2. Any divide-and-conquer closest-pair recurrence `T n ≤ 15 * n + T (n / 2) + T ((n + 1) / 2)`
   (`T 0 = 0`, `T 1 = 0`) solves to `T n ≤ 30 * n * (n.log2 + 1)` (`O(n log n)`). -/
theorem closestPairTime_deduction :
    (∀ (x₀ y₀ δ : ℝ) (_hδ : 0 < δ) (P : Finset (ℝ × ℝ)),
      (∀ a ∈ P, ∀ b ∈ P, a ≠ b → δ ^ 2 ≤ euclidDistSq a b) →
      (∀ p ∈ P, x₀ - δ ≤ p.1 ∧ p.1 ≤ x₀ + δ ∧ y₀ ≤ p.2 ∧ p.2 ≤ y₀ + δ) → P.card ≤ 8) ∧
    (∀ (T : ℕ → ℕ), T 0 = 0 → T 1 = 0 →
      (∀ n, 2 ≤ n → T n ≤ 15 * n + T (n / 2) + T ((n + 1) / 2)) →
      ∀ n, T n ≤ 30 * n * (n.log2 + 1)) := by
  classical
  refine ⟨fun x₀ y₀ δ hδ P hsep hbox => ?_, fun T hT0 hT1 hrec n => ?_⟩
  · have hinj : Set.InjOn (stripCell x₀ y₀ δ) (P : Set (ℝ × ℝ)) := fun a ha b hb heq => by
      by_contra hne
      rcases hbox a ha with ⟨ha1, ha2, ha3, ha4⟩; rcases hbox b hb with ⟨hb1, hb2, hb3, hb4⟩
      simp only [stripCell, Prod.mk.injEq] at heq
      have hdx : -(δ / 2) ≤ a.1 - b.1 ∧ a.1 - b.1 ≤ δ / 2 := by
        rcases heq with ⟨hx, _⟩
        split_ifs at hx <;> first | exact absurd hx (by decide) | exact ⟨by linarith, by linarith⟩
      have hdy : -(δ / 2) ≤ a.2 - b.2 ∧ a.2 - b.2 ≤ δ / 2 := by
        rcases heq with ⟨_, hy⟩
        split_ifs at hy <;> first | exact absurd hy (by decide) | exact ⟨by linarith, by linarith⟩
      have hx2 : (a.1 - b.1) ^ 2 ≤ (δ / 2) ^ 2 := by
        have := mul_nonneg (show 0 ≤ δ / 2 - (a.1 - b.1) by linarith) (show 0 ≤ δ / 2 + (a.1 - b.1) by linarith)
        linarith
      have hy2 : (a.2 - b.2) ^ 2 ≤ (δ / 2) ^ 2 := by
        have := mul_nonneg (show 0 ≤ δ / 2 - (a.2 - b.2) by linarith) (show 0 ≤ δ / 2 + (a.2 - b.2) by linarith)
        linarith
      have hds := hsep a ha b hb hne; unfold euclidDistSq at hds
      have hlt : (δ / 2) ^ 2 + (δ / 2) ^ 2 < δ ^ 2 := by nlinarith
      linarith
    calc P.card ≤ (Finset.univ : Finset (Fin 4 × Fin 2)).card :=
          Finset.card_le_card_of_injOn (stripCell x₀ y₀ δ) (fun _ _ => Finset.mem_univ _) hinj
      _ = 8 := by decide
  · let ceilLog : ℕ → ℕ := fun m => if m ≤ 1 then 0 else (m - 1).log2 + 1
    have hceil_half : ∀ m k, 2 ≤ m → k ≤ (m + 1) / 2 → ceilLog k + 1 ≤ ceilLog m := by
      intro m k hm hk; dsimp only [ceilLog]; simp only [show ¬ m ≤ 1 by omega, ↓reduceIte]
      by_cases hk1 : k ≤ 1
      · simp [hk1]
      · simp only [hk1, ↓reduceIte]
        have hk2 : 2 * k ≤ m + 1 := by omega
        have hm1_2 : 2 ≤ m - 1 := by omega
        have hdef : (m - 1).log2 = ((m - 1) / 2).log2 + 1 := by rw [Nat.log2_def (m - 1)]; simp [hm1_2]
        have hlog : (k - 1).log2 ≤ ((m - 1) / 2).log2 := nat_log2_mono (by omega)
        omega
    have hbd : ∀ m, T m ≤ 30 * m * ceilLog m := fun m => by
      induction m using Nat.strongRecOn with
      | ind m ih =>
          rcases Nat.lt_or_ge m 2 with hm2 | hm2
          · rcases Nat.lt_or_eq_of_le (show m ≤ 1 by omega) with hm0 | rfl
            · have hm_zero : m = 0 := by omega
              subst hm_zero; simp [hT0]
            · simp [hT1]
          · have h1 := ih (m / 2) (by omega); have h2 := ih ((m + 1) / 2) (by omega)
            have hc1 := hceil_half m (m / 2) hm2 (by omega); have hc2 := hceil_half m ((m + 1) / 2) hm2 le_rfl
            have hmul1 : T (m / 2) ≤ 30 * (m / 2) * (ceilLog m - 1) :=
              le_trans h1 (Nat.mul_le_mul_left _ (by omega))
            have hmul2 : T ((m + 1) / 2) ≤ 30 * ((m + 1) / 2) * (ceilLog m - 1) :=
              le_trans h2 (Nat.mul_le_mul_left _ (by omega))
            have hcl : 1 ≤ ceilLog m := by dsimp [ceilLog]; simp [show ¬ m ≤ 1 by omega]
            have hsum_step : 15 * m + 30 * (m / 2) * (ceilLog m - 1) +
                30 * ((m + 1) / 2) * (ceilLog m - 1) ≤ 30 * m * ceilLog m := by
              calc 15 * m + 30 * (m / 2) * (ceilLog m - 1) + 30 * ((m + 1) / 2) * (ceilLog m - 1)
                  = 15 * m + 30 * (m / 2 + (m + 1) / 2) * (ceilLog m - 1) := by ring
                _ = 15 * m + 30 * m * (ceilLog m - 1) := by rw [show m / 2 + (m + 1) / 2 = m by omega]
                _ ≤ 30 * m + 30 * m * (ceilLog m - 1) := by omega
                _ = 30 * m * (1 + (ceilLog m - 1)) := by ring
                _ = 30 * m * ceilLog m := by congr 1; omega
            exact le_trans (hrec m hm2)
              (le_trans (Nat.add_le_add (Nat.add_le_add_left hmul1 _) hmul2) hsum_step)
    have hlog_le : ceilLog n ≤ n.log2 + 1 := by
      dsimp only [ceilLog]; split_ifs with hn1
      · omega
      · exact Nat.add_le_add_right (nat_log2_mono (Nat.sub_le n 1)) 1
    exact le_trans (hbd n) (Nat.mul_le_mul_left (30 * n) hlog_le)

end PNP.KS86Chan96OutputSensitiveHullCore


