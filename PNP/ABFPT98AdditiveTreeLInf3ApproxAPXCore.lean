/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FKW95KM86WCT99LInfVsL1UltrametricCore
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# `ABFPT '98` `ℓ_∞` Tree-Metric `3`-Approximation, Non-Metric Clamp, & `9/8` `APX`-Hardness

This core module formalizes the tight `ℓ_∞` additive tree-metric approximability boundary of
**Agarwala, Bafna, Farach, Paterson, and Thorup (1998)**, *"On the Approximability of Numerical
Taxonomy (Fitting Distances by Tree Metrics)"*, *SIAM Journal on Computing* **28**(3), 1073–1085
(`doi:10.1137/S0097539795296334`), building directly on the exact `ℓ_∞` ultrametric oracle of
Farach, Kannan, and Warnow (1995) (`doi:10.1007/BF01188585`) from
`PNP.FKW95KM86WCT99LInfVsL1UltrametricCore`:

1. **Pivot Reduction with Mandatory Non-Metric-Safe Bilateral Clamp (`Section 1`):**
   - Defines additive tree metrics `IsTreeMetric` via the Buneman four-point condition, derives
     the triangle inequality (`IsTreeMetric.triangle`) and weak-ultrametric inclusion
     (`IsTreeMetric.of_weakUltrametric`).
   - Defines the pivot transform `pivotTransform a D m`, applies the exact `FKW '95` oracle
     `fkwOptUltrametric`, and enforces the upper cap `Ũ(u, v) ≤ m` (`min(U_piv, m)`) together
     with the ultrametric lower floor `pivotLower a D m` before pivot inversion (`abfpt98Fit`).
   - Proves unconditionally for **every** symmetric nonnegative dissimilarity `D` (metric or
     non-metric!) that `abfpt98Fit a D` is a valid tree metric (`abfpt98Fit_isTreeMetric`) and
     achieves `lInfErr (abfpt98Fit a D) D ≤ 3 * lInfErr T* D` for every tree metric `T*`
     (`abfpt98Fit_three_approx`).
2. **Concrete Non-Metric Unclamped Failure & Tight `3x` Witness (`Section 2`):**
   - On `nonMetricCexDissim` (`Fin 4`, `D(1, 3) = 10`, all other off-diagonal entries `= 1`,
     pivot `a = 0`, `m = 2`), proves that unclamped pivot inversion yields `U_piv(1, 2) = 11 / 2 > 2`
     and violates the four-point/triangle condition (`¬ IsTreeMetric`), whereas clamping
     `min(U_piv, m)` restores `IsTreeMetric` and hits exact error `8 = 3 * (8 / 3) = 3 * OPT_{tree, ∞}`,
     simultaneously certifying necessity of the clamp and tightness of the `3`-approximation factor.
3. **Strong `7/6 > 9/8` `ℓ_∞` Tree-Metric `APX`-Hardness (`Section 3`):**
   - Constructs a polynomial-size strict positive metric `abfptHardDissim φ` from any `3-SAT`
     formula `φ : GJS3SAT n` via an `8`-vertex `(ℤ/2ℤ)³` hypercube clause gadget and opposite-literal
     bridge gadgets (`abfptHardDissim_isMetric`).
   - Proves completeness (`IsSat3SAT φ → ∃ T, IsTreeMetric T ∧ lInfErr T (abfptHardDissim φ) ≤ 1`)
     and soundness (`¬ IsSat3SAT φ → ∀ T, IsTreeMetric T → 7 / 6 ≤ lInfErr T (abfptHardDissim φ)`),
     yielding an explicit `7 / 6 > 9 / 8` `NP`-hardness gap (`abfpt98_apx_hardness_gap`).

## Credit to Prior External Formalizations
We explicitly credit and distinguish prior Lean 4 formalizations of Neighbor-Joining and
Buneman additive tree metrics:
- https://github.com/facebookresearch/atlas-lean (`@8f0192d6`,
  `CSLibExt/Bioinformatics/Phylogenetics/NeighborJoining.lean`, `NeighborJoiningBME.lean`,
  `NeighborJoiningRobustness.lean`);
- https://github.com/google-deepmind/formal-papers (`@91adefe6`,
  `PaperLib/Geometry/Metric/TreeMetric/Basic.lean`, `Buneman.lean`, `SteinerRemoval.lean`,
  `Surgery.lean`).
The `ℓ_∞` tree-metric `3`-approximation algorithm, non-metric bilateral clamp necessity/tightness
witness, and `7/6 > 9/8` `APX`-hardness reduction formalized here are complementary and novel.
-/

set_option autoImplicit false

namespace PNP.ABFPT98AdditiveTreeLInf3ApproxAPXCore

open PNP.FKW95KM86WCT99LInfVsL1UltrametricCore
open PNP.GJS76PlanarAndDegreeGraphCore

/-! ## Section 1: Additive Tree Metrics, Pivot Reduction, & Bilateral Clamp `3`-Approximation -/

/-- Additive tree metric predicate via the Buneman four-point condition on `Fin n`. -/
def IsTreeMetric {n : ℕ} (T : Fin n → Fin n → ℝ) : Prop :=
  IsSymmetricDissim T ∧
    ∀ w x y z : Fin n, T w x + T y z ≤ max (T w y + T x z) (T w z + T x y)

/-- Polymorphic four-point tree-metric predicate on an arbitrary vertex type `V`. -/
def IsTreeMetricOn {V : Type*} (T : V → V → ℝ) : Prop :=
  (∀ x, T x x = 0) ∧ (∀ x y, 0 ≤ T x y) ∧ (∀ x y, T x y = T y x) ∧
    ∀ w x y z : V, T w x + T y z ≤ max (T w y + T x z) (T w z + T x y)

/-- Transporting `IsTreeMetricOn` along an equivalence `V ≃ Fin n` yields `IsTreeMetric`. -/
theorem isTreeMetric_of_equiv {V : Type*} {n : ℕ} (e : V ≃ Fin n) {T : V → V → ℝ}
    (hT : IsTreeMetricOn T) :
    IsTreeMetric (fun i j => T (e.symm i) (e.symm j)) :=
  ⟨⟨fun _ => hT.1 _, fun _ _ => hT.2.1 _ _, fun _ _ => hT.2.2.1 _ _⟩,
   fun _ _ _ _ => hT.2.2.2 _ _ _ _⟩

/-- Every tree metric satisfies the metric triangle inequality (`T x z ≤ T x y + T y z`). -/
theorem IsTreeMetric.triangle {n : ℕ} {T : Fin n → Fin n → ℝ} (hT : IsTreeMetric T)
    (x y z : Fin n) : T x z ≤ T x y + T y z := by
  have h := hT.2 x z y y
  rw [hT.1.1 y, add_zero, hT.1.2.2 z y, max_self] at h
  exact h

/-- Every weak ultrametric is an additive tree metric. -/
theorem IsTreeMetric.of_weakUltrametric {n : ℕ} {u : Fin n → Fin n → ℝ}
    (hu : IsWeakUltrametric u) : IsTreeMetric u := by
  refine ⟨hu.1, fun w x y z => ?_⟩
  have h1 := hu.2 w y x; have h2 := hu.2 w z x
  have h3 := hu.2 y w z; have h4 := hu.2 y x z
  rw [hu.1.2.2 y x] at h1; rw [hu.1.2.2 z x] at h2
  rw [hu.1.2.2 y w] at h3; rw [hu.1.2.2 y x] at h4
  by_contra hlt
  have hlt1 : u w y + u x z < u w x + u y z := lt_of_le_of_lt (le_max_left _ _) (lt_of_not_ge hlt)
  have hlt2 : u w z + u x y < u w x + u y z := lt_of_le_of_lt (le_max_right _ _) (lt_of_not_ge hlt)
  rcases le_max_iff.mp h1 with h1a | h1b <;> rcases le_max_iff.mp h2 with h2a | h2b <;>
    rcases le_max_iff.mp h3 with h3a | h3b <;> rcases le_max_iff.mp h4 with h4a | h4b <;>
    linarith

/-- Symmetric real functions satisfying the ultrametric inequality on all triples (even non-zero
diagonal) satisfy the Buneman four-point inequality on any type `V`. -/
private theorem four_point_of_symm_ultra {V : Type*} (f : V → V → ℝ)
    (hsym : ∀ x y, f x y = f y x) (hult : ∀ x y z, f x z ≤ max (f x y) (f y z))
    (w x y z : V) :
    f w x + f y z ≤ max (f w y + f x z) (f w z + f x y) := by
  have h1 := hult w y x; have h2 := hult w z x
  have h3 := hult y w z; have h4 := hult y x z
  rw [hsym y x] at h1; rw [hsym z x] at h2
  rw [hsym y w] at h3; rw [hsym y x] at h4
  by_contra hlt
  have hlt1 : f w y + f x z < f w x + f y z := lt_of_le_of_lt (le_max_left _ _) (lt_of_not_ge hlt)
  have hlt2 : f w z + f x y < f w x + f y z := lt_of_le_of_lt (le_max_right _ _) (lt_of_not_ge hlt)
  rcases le_max_iff.mp h1 with h1a | h1b <;> rcases le_max_iff.mp h2 with h2a | h2b <;>
    rcases le_max_iff.mp h3 with h3a | h3b <;> rcases le_max_iff.mp h4 with h4a | h4b <;>
    linarith

/-- Pivot scale cap `m(a, D) := 2 * max_i D(a, i)`. -/
noncomputable def pivotCap {n : ℕ} (a : Fin n) (D : Fin n → Fin n → ℝ) : ℝ :=
  2 * matMax (fun _ i => D a i)

/-- Every pivot distance satisfies `2 * D a i ≤ pivotCap a D`. -/
theorem two_mul_le_pivotCap {n : ℕ} (a : Fin n) (D : Fin n → Fin n → ℝ) (i : Fin n) :
    2 * D a i ≤ pivotCap a D := by
  unfold pivotCap
  have h := le_matMax (fun (_ : Fin n) j => D a j) a i
  linarith

/-- Pivot-centered dissimilarity `C^{(a)}_m(D)(u, v) := m - D(a, u) - D(a, v) + D(u, v)` off
the diagonal (`0` on the diagonal). -/
noncomputable def pivotTransform {n : ℕ} (a : Fin n) (D : Fin n → Fin n → ℝ) (m : ℝ)
    (u v : Fin n) : ℝ :=
  if u = v then 0 else m - D a u - D a v + D u v

/-- `pivotTransform a D m` is always a symmetric nonnegative dissimilarity when `∀ i, 2 * D a i ≤ m`
(even if `D` is non-metric!). -/
theorem pivotTransform_isSymmetricDissim {n : ℕ} {a : Fin n} {D : Fin n → Fin n → ℝ} {m : ℝ}
    (hD : IsSymmetricDissim D) (hm : ∀ i, 2 * D a i ≤ m) :
    IsSymmetricDissim (pivotTransform a D m) := by
  refine ⟨fun u => by simp [pivotTransform], fun u v => ?_, fun u v => ?_⟩
  · unfold pivotTransform
    split_ifs
    · exact le_refl 0
    · linarith [hm u, hm v, hD.2.1 u v]
  · unfold pivotTransform
    by_cases huv : u = v
    · subst huv; simp
    · simp only [huv, Ne.symm huv, ↓reduceIte, hD.2.2 u v]; ring

/-- Ultrametric lower floor `L(u, v) := max(m - 2 D(a, u), m - 2 D(a, v))` off the diagonal
(`0` on the diagonal), ensuring nonnegativity and four-point validity under pivot inversion. -/
noncomputable def pivotLower {n : ℕ} (a : Fin n) (D : Fin n → Fin n → ℝ) (m : ℝ)
    (u v : Fin n) : ℝ :=
  if u = v then 0 else max (m - 2 * D a u) (m - 2 * D a v)

/-- Bilateral clamp `Ũ(u, v) := max(pivotLower a D m u v, min m (U u v))` off the diagonal
(`0` on the diagonal), enforcing both the mandatory upper cap `Ũ ≤ m` (`min(U_piv, m)`) and
nonnegativity of pivot inversion on arbitrary (metric or non-metric) dissimilarities. -/
noncomputable def pivotClamp {n : ℕ} (a : Fin n) (D : Fin n → Fin n → ℝ) (m : ℝ)
    (U : Fin n → Fin n → ℝ) (u v : Fin n) : ℝ :=
  if u = v then 0 else max (pivotLower a D m u v) (min m (U u v))

/-- Pivot inversion map `T(u, v) := D(a, u) + D(a, v) - m + U(u, v)` off the diagonal (`0` on the
diagonal). -/
noncomputable def pivotInvert {n : ℕ} (a : Fin n) (D : Fin n → Fin n → ℝ) (m : ℝ)
    (U : Fin n → Fin n → ℝ) (u v : Fin n) : ℝ :=
  if u = v then 0 else D a u + D a v - m + U u v

/-- **Clamped `ABFPT '98` `ℓ_∞` Additive Tree-Metric Fitting Algorithm (`abfpt98Fit`):**
Transforms `D` at pivot `a` with `m = pivotCap a D`, solves `ℓ_∞` ultrametric fitting exactly
via `FKW '95`, applies the bilateral clamp `pivotClamp` (enforcing `min(U_piv, m)`), and inverts
back to an additive tree metric. -/
noncomputable def abfpt98Fit {n : ℕ} (a : Fin n) (D : Fin n → Fin n → ℝ) :
    Fin n → Fin n → ℝ :=
  let m := pivotCap a D
  pivotInvert a D m (pivotClamp a D m (fkwOptUltrametric (pivotTransform a D m)))

/-- Unclamped `ABFPT '98` pivot inversion (keeping pivot-incident distances `D(a, v)` and inverting
`fkwOptUltrametric (pivotTransform a D m)` on non-pivot pairs without clamping `min(U_piv, m)`),
exposed to prove the concrete non-metric four-point failure witness in Section 2. -/
noncomputable def unclampedPivotFit {n : ℕ} (a : Fin n) (D : Fin n → Fin n → ℝ)
    (u v : Fin n) : ℝ :=
  let m := pivotCap a D
  if u = v then 0
  else if u = a ∨ v = a then D u v
  else D a u + D a v - m + fkwOptUltrametric (pivotTransform a D m) u v

/-- `pivotClamp` preserves weak ultrametricity for any symmetric ultrametric-inequality function `U`
(even if `U` takes values outside `[0, m]`). -/
theorem pivotClamp_isWeakUltrametric {n : ℕ} {a : Fin n} {D : Fin n → Fin n → ℝ} {m : ℝ}
    {U : Fin n → Fin n → ℝ} (hm : ∀ i, 2 * D a i ≤ m)
    (hUsym : ∀ u v, U u v = U v u) (hUult : ∀ x y z, U x z ≤ max (U x y) (U y z)) :
    IsWeakUltrametric (pivotClamp a D m U) := by
  refine ⟨⟨fun u => by simp [pivotClamp], fun u v => ?_, fun u v => ?_⟩, fun x y z => ?_⟩
  · unfold pivotClamp pivotLower
    split_ifs
    · exact le_refl 0
    · exact le_trans (le_trans (by linarith [hm u]) (le_max_left _ _)) (le_max_left _ _)
  · unfold pivotClamp pivotLower
    by_cases huv : u = v
    · subst huv; simp
    · simp only [huv, Ne.symm huv, ↓reduceIte, max_comm (m - 2 * D a u), hUsym u v]
  · by_cases hxz : x = z
    · subst hxz; simp only [pivotClamp, ↓reduceIte]
      by_cases hxy : x = y
      · subst hxy; simp
      · simp only [hxy, ↓reduceIte, pivotLower]
        exact le_trans (le_trans (le_trans (by linarith [hm x]) (le_max_left _ _))
          (le_max_left _ _)) (le_max_left _ _)
    · by_cases hxy : x = y
      · subst hxy; exact le_max_right _ _
      · by_cases hyz : y = z
        · subst hyz; exact le_max_left _ _
        · simp only [pivotClamp, pivotLower, hxz, hxy, hyz, ↓reduceIte]
          have hL : max (m - 2 * D a x) (m - 2 * D a z) ≤
              max (max (m - 2 * D a x) (m - 2 * D a y)) (max (m - 2 * D a y) (m - 2 * D a z)) :=
            max_le (le_trans (le_max_left _ _) (le_max_left _ _))
              (le_trans (le_max_right _ _) (le_max_right _ _))
          have hR : min m (U x z) ≤ max (min m (U x y)) (min m (U y z)) := by
            rcases max_cases (U x y) (U y z) with ⟨h, _⟩ | ⟨h, _⟩
            · have hle : U x z ≤ U x y := by linarith [hUult x y z]
              exact le_trans (min_le_min_left m hle) (le_max_left _ _)
            · have hle : U x z ≤ U y z := by linarith [hUult x y z]
              exact le_trans (min_le_min_left m hle) (le_max_right _ _)
          exact max_le
            (le_trans hL (max_le_max (le_max_left _ _) (le_max_left _ _)))
            (le_trans hR (max_le_max (le_max_right _ _) (le_max_right _ _)))

/-- **Unconditional Tree-Metric Validity of Clamped Pivot Inversion (`pivotInvert_clamp_isTreeMetric`):**
For any symmetric nonnegative dissimilarity `D` (metric or non-metric!) and any weak ultrametric `U`,
inverting `pivotClamp a D m U` ALWAYS produces a valid additive tree metric. -/
theorem pivotInvert_clamp_isTreeMetric {n : ℕ} {a : Fin n} {D : Fin n → Fin n → ℝ} {m : ℝ}
    {U : Fin n → Fin n → ℝ} (hm : ∀ i, 2 * D a i ≤ m)
    (hUsym : ∀ u v, U u v = U v u) (hUult : ∀ x y z, U x z ≤ max (U x y) (U y z)) :
    IsTreeMetric (pivotInvert a D m (pivotClamp a D m U)) := by
  let Uc := pivotClamp a D m U
  have hUc := pivotClamp_isWeakUltrametric hm hUsym hUult
  -- Extend `Uc` to the diagonal via `Uf u u := m - 2 * D a u` so `T u v = D a u + D a v - m + Uf u v`
  -- holds unconditionally for ALL `u, v` (including `u = v`), reducing 4-point to `four_point_of_symm_ultra`.
  let Uf (u v : Fin n) : ℝ := if u = v then m - 2 * D a u else Uc u v
  have hT_eq : ∀ u v : Fin n,
      pivotInvert a D m Uc u v = D a u + D a v - m + Uf u v := fun u v => by
    unfold pivotInvert; dsimp only [Uf]
    split_ifs with h
    · subst h; ring
    · rfl
  have hUf_sym : ∀ u v, Uf u v = Uf v u := fun u v => by
    dsimp only [Uf]; by_cases huv : u = v
    · subst huv; rfl
    · simp only [huv, Ne.symm huv, ↓reduceIte]; exact hUc.1.2.2 u v
  have hUf_ult : ∀ x y z, Uf x z ≤ max (Uf x y) (Uf y z) := fun x y z => by
    by_cases hxy : x = y
    · subst hxy; exact le_max_right _ _
    · by_cases hyz : y = z
      · subst hyz; exact le_max_left _ _
      · by_cases hxz : x = z
        · subst hxz
          dsimp only [Uf]; simp only [↓reduceIte, hxy, Uc, pivotClamp, pivotLower]
          exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
        · dsimp only [Uf]; simp only [hxz, hxy, hyz, ↓reduceIte]
          exact hUc.2 x y z
  refine ⟨⟨fun u => by simp [pivotInvert], fun u v => ?_, fun u v => ?_⟩, fun w x y z => ?_⟩
  · unfold pivotInvert; split_ifs with h
    · exact le_refl 0
    · have hL1 : m - 2 * D a u ≤ Uc u v := by
        dsimp only [Uc]; unfold pivotClamp pivotLower; simp only [h, ↓reduceIte]
        exact le_trans (le_max_left _ _) (le_max_left _ _)
      have hL2 : m - 2 * D a v ≤ Uc u v := by
        dsimp only [Uc]; unfold pivotClamp pivotLower; simp only [h, ↓reduceIte]
        exact le_trans (le_max_right _ _) (le_max_left _ _)
      linarith
  · unfold pivotInvert; by_cases huv : u = v
    · subst huv; simp
    · simp only [huv, Ne.symm huv, ↓reduceIte, hUc.1.2.2 u v]; ring
  · rw [hT_eq w x, hT_eq y z, hT_eq w y, hT_eq x z, hT_eq w z, hT_eq x y]
    have h4 := four_point_of_symm_ultra Uf hUf_sym hUf_ult w x y z
    rcases le_max_iff.mp h4 with h1 | h2
    · exact le_trans (by linarith) (le_max_left _ _)
    · exact le_trans (by linarith) (le_max_right _ _)

/-- **`abfpt98Fit a D` is ALWAYS a valid additive tree metric** for every symmetric nonnegative
dissimilarity `D` (metric or non-metric!). -/
theorem abfpt98Fit_isTreeMetric {n : ℕ} (a : Fin n) {D : Fin n → Fin n → ℝ}
    (hD : IsSymmetricDissim D) : IsTreeMetric (abfpt98Fit a D) := by
  have hm := two_mul_le_pivotCap a D
  have hC := pivotTransform_isSymmetricDissim hD hm
  have hU := (fkw95_halfShift_optimal hC).1
  exact pivotInvert_clamp_isTreeMetric hm hU.1.2.2 hU.2

/-- **Agarwala–Bafna–Farach–Paterson–Thorup (1998) `3`-Approximation Theorem
(`abfpt98Fit_three_approx`, `doi:10.1137/S0097539795296334`):**
For every symmetric nonnegative dissimilarity `D` (metric or non-metric!), every pivot `a`, and
every additive tree metric `T*`, `abfpt98Fit a D` is a valid tree metric with
`lInfErr (abfpt98Fit a D) D ≤ 3 * lInfErr T* D`. -/
theorem abfpt98Fit_three_approx {n : ℕ} (a : Fin n) {D : Fin n → Fin n → ℝ}
    (hD : IsSymmetricDissim D) {Tstar : Fin n → Fin n → ℝ} (hTstar : IsTreeMetric Tstar) :
    lInfErr (abfpt98Fit a D) D ≤ 3 * lInfErr Tstar D := by
  let m := pivotCap a D
  let C := pivotTransform a D m
  let δ := lInfErr Tstar D
  have hm : ∀ i, 2 * D a i ≤ m := two_mul_le_pivotCap a D
  have hC : IsSymmetricDissim C := pivotTransform_isSymmetricDissim hD hm
  have hδ : 0 ≤ δ := lInfErr_nonneg Tstar D
  have herr : ∀ u v : Fin n, |Tstar u v - D u v| ≤ δ := fun u v => abs_sub_le_lInfErr Tstar D u v
  have hL_le : ∀ u v : Fin n, u ≠ v → pivotLower a D m u v ≤ C u v + 3 * δ := by
    intro u v hne
    unfold pivotLower; dsimp only [C]; unfold pivotTransform; simp only [hne, ↓reduceIte]
    have h1 := (abs_le.mp (herr a u)).2; have h2 := (abs_le.mp (herr a v)).1
    have h3 := (abs_le.mp (herr u v)).2; have h4 := (abs_le.mp (herr a u)).1
    have h5 := (abs_le.mp (herr a v)).2
    have htr1 := hTstar.triangle a u v
    have htr2 := hTstar.triangle a v u; rw [hTstar.1.2.2 v u] at htr2
    exact max_le (by linarith) (by linarith)
  have hC_le_m : ∀ u v : Fin n, u ≠ v → C u v - 3 * δ ≤ m := by
    intro u v hne
    dsimp only [C]; unfold pivotTransform; simp only [hne, ↓reduceIte]
    have h1 := (abs_le.mp (herr a u)).2; have h2 := (abs_le.mp (herr a v)).2
    have h3 := (abs_le.mp (herr u v)).1
    have htr := hTstar.triangle u a v; rw [hTstar.1.2.2 u a] at htr
    linarith
  let Uraw (u v : Fin n) : ℝ := m - Tstar a u - Tstar a v + Tstar u v
  have hUraw_sym : ∀ u v, Uraw u v = Uraw v u := fun u v => by
    dsimp only [Uraw]; rw [hTstar.1.2.2 u v]; ring
  have hUraw_ult : ∀ x y z, Uraw x z ≤ max (Uraw x y) (Uraw y z) := fun x y z => by
    dsimp only [Uraw]
    have h4 := hTstar.2 a y x z
    rcases le_max_iff.mp h4 with h1 | h2
    · exact le_trans (by linarith) (le_max_right _ _)
    · rw [hTstar.1.2.2 y x] at h2
      exact le_trans (by linarith) (le_max_left _ _)
  let Ustar := pivotClamp a D m Uraw
  have hUstar_weak : IsWeakUltrametric Ustar :=
    pivotClamp_isWeakUltrametric hm hUraw_sym hUraw_ult
  have hUraw_close : ∀ u v : Fin n, u ≠ v → |Uraw u v - C u v| ≤ 3 * δ := by
    intro u v hne
    dsimp only [Uraw, C]; unfold pivotTransform; simp only [hne, ↓reduceIte]
    have h1 := abs_le.mp (herr a u); have h2 := abs_le.mp (herr a v); have h3 := abs_le.mp (herr u v)
    rw [abs_le]; constructor <;> linarith
  have hclamp_err : ∀ (U : Fin n → Fin n → ℝ) (B : ℝ), 3 * δ ≤ B →
      (∀ u v, u ≠ v → |U u v - C u v| ≤ B) →
      ∀ u v, |pivotClamp a D m U u v - C u v| ≤ B := by
    intro U B h3B hU u v
    by_cases huv : u = v
    · subst huv; simp only [pivotClamp, C, pivotTransform, ↓reduceIte, sub_self, abs_zero]; linarith
    · simp only [pivotClamp, huv, ↓reduceIte]
      have hUb := abs_le.mp (hU u v huv)
      have hLb := hL_le u v huv
      have hmb := hC_le_m u v huv
      rw [abs_le]
      constructor
      · have h1 : C u v - B ≤ min m (U u v) := le_min (by linarith) (by linarith)
        have h2 : min m (U u v) ≤ max (pivotLower a D m u v) (min m (U u v)) := le_max_right _ _
        linarith
      · have h1 : max (pivotLower a D m u v) (min m (U u v)) ≤ C u v + B :=
          max_le (by linarith) (le_trans (min_le_right _ _) (by linarith))
        linarith
  have hUstar_err : lInfErr Ustar C ≤ 3 * δ :=
    lInfErr_le (by linarith) (hclamp_err Uraw (3 * δ) (le_refl _) hUraw_close)
  have hfkw := fkw95_halfShift_optimal hC
  have hUpiv_err : lInfErr (fkwOptUltrametric C) C ≤ 3 * δ :=
    le_trans hfkw.2.1 (le_trans (hfkw.2.2 Ustar hUstar_weak) hUstar_err)
  have hUcl_err : ∀ u v, |pivotClamp a D m (fkwOptUltrametric C) u v - C u v| ≤ 3 * δ :=
    hclamp_err (fkwOptUltrametric C) (3 * δ) (le_refl _)
      (fun u v _ => le_trans (abs_sub_le_lInfErr _ _ u v) hUpiv_err)
  refine lInfErr_le (by linarith) fun u v => ?_
  by_cases huv : u = v
  · subst huv; simp only [abfpt98Fit, pivotInvert, ↓reduceIte, hD.1 u, sub_self, abs_zero]; linarith
  · have hdiff : abfpt98Fit a D u v - D u v =
        pivotClamp a D m (fkwOptUltrametric C) u v - C u v := by
      unfold abfpt98Fit pivotInvert; dsimp only [C]; unfold pivotTransform
      simp only [huv, ↓reduceIte]; ring
    rw [hdiff]
    exact hUcl_err u v

/-! ## Section 2: Concrete Non-Metric Unclamped Failure & Tight `3x` Witness (`Fin 4`) -/

/-- Concrete `4`-point non-metric dissimilarity (`D(1, 3) = D(3, 1) = 10`, all other off-diagonal
entries `= 1`, diagonal `= 0`), witnessing both the necessity of the `min(U_piv, m)` clamp on
non-metric inputs and exact tightness of the `ABFPT '98` `3`-approximation ratio. -/
def nonMetricCexDissim (i j : Fin 4) : ℝ :=
  if i = j then 0
  else if (i.val = 1 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 1) then 10
  else 1

/-- Exact `ℓ_∞`-optimal tree metric for `nonMetricCexDissim`: star on `{0, 2}` (`T*(0, 2) = 0`)
with leaves `1, 3` at distance `11 / 3` (`T*(1, 3) = 22 / 3`), attaining `OPT_{tree, ∞} = 8 / 3`. -/
noncomputable def nonMetricCexOptTree (i j : Fin 4) : ℝ :=
  if i = j then 0
  else if (i.val = 0 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 0) then 0
  else if (i.val = 1 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 1) then 22 / 3
  else 11 / 3

/-- `nonMetricCexDissim` is a symmetric nonnegative dissimilarity. -/
theorem nonMetricCexDissim_isSymmetricDissim : IsSymmetricDissim nonMetricCexDissim := by
  refine ⟨fun i => by simp [nonMetricCexDissim], fun i j => ?_, fun i j => ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [nonMetricCexDissim]
  · fin_cases i <;> fin_cases j <;> norm_num [nonMetricCexDissim]

/-- `nonMetricCexOptTree` is a valid additive tree metric. -/
theorem nonMetricCexOptTree_isTreeMetric : IsTreeMetric nonMetricCexOptTree := by
  refine ⟨⟨fun i => by simp [nonMetricCexOptTree],
    fun i j => by fin_cases i <;> fin_cases j <;> norm_num [nonMetricCexOptTree],
    fun i j => by fin_cases i <;> fin_cases j <;> norm_num [nonMetricCexOptTree]⟩,
    fun w x y z => ?_⟩
  let coord : Fin 4 → ℝ := fun i =>
    if i.val = 1 then -11 / 3 else if i.val = 3 then 11 / 3 else 0
  have hval : ∀ i j : Fin 4, nonMetricCexOptTree i j = |coord i - coord j| := fun i j => by
    fin_cases i <;> fin_cases j <;> norm_num [nonMetricCexOptTree, coord]
  rw [hval w x, hval y z, hval w y, hval x z, hval w z, hval x y]
  have hline : ∀ a b c d : ℝ, |a - b| + |c - d| ≤ max (|a - c| + |b - d|) (|a - d| + |b - c|) := by
    intro a b c d
    have h1 := le_abs_self (a - c); have h2 := neg_le_abs (a - c)
    have h3 := le_abs_self (b - d); have h4 := neg_le_abs (b - d)
    have h5 := le_abs_self (a - d); have h6 := neg_le_abs (a - d)
    have h7 := le_abs_self (b - c); have h8 := neg_le_abs (b - c)
    rcases abs_choice (a - b) with hab | hab <;> rcases abs_choice (c - d) with hcd | hcd
    · exact le_trans (by linarith) (le_max_right _ _)
    · exact le_trans (by linarith) (le_max_left _ _)
    · exact le_trans (by linarith) (le_max_left _ _)
    · exact le_trans (by linarith) (le_max_right _ _)
  exact hline (coord w) (coord x) (coord y) (coord z)

/-- **Clamp Necessity & Tight `3x` Witness (`abfpt98_f2_clamp_necessity_and_tightness`):**
On `nonMetricCexDissim` (`D(1, 3) = 10`, other off-diag `= 1`, pivot `a = 0`, `m = 2`):
1. `pivotCap 0 nonMetricCexDissim = 2`;
2. Unclamped `fkwOptUltrametric (pivotTransform 0 nonMetricCexDissim 2) 1 2 = 11 / 2 > 2`,
   causing `unclampedPivotFit 0 nonMetricCexDissim` to **violate the triangle / four-point condition**
   (`11 / 2 > 1 + 1 = 2`, so `¬ IsTreeMetric (unclampedPivotFit 0 nonMetricCexDissim)`);
3. Clamping `min(U_piv, m)` (`abfpt98Fit 0 nonMetricCexDissim`) restores `IsTreeMetric` and attains
   exact error `8 = 3 * (8 / 3)`;
4. `OPT_{tree, ∞}(nonMetricCexDissim) = 8 / 3` (attained by `nonMetricCexOptTree`, lower-bounded
   across all tree metrics `T*`), proving the `ABFPT '98` `3`-approximation ratio is tight. -/
theorem abfpt98_f2_clamp_necessity_and_tightness :
    pivotCap 0 nonMetricCexDissim = 2 ∧
    fkwOptUltrametric (pivotTransform 0 nonMetricCexDissim 2) 1 2 = 11 / 2 ∧
    ¬ IsTreeMetric (unclampedPivotFit 0 nonMetricCexDissim) ∧
    IsTreeMetric (abfpt98Fit 0 nonMetricCexDissim) ∧
    lInfErr (abfpt98Fit 0 nonMetricCexDissim) nonMetricCexDissim = 8 ∧
    lInfErr nonMetricCexOptTree nonMetricCexDissim = 8 / 3 ∧
    (∀ Tstar : Fin 4 → Fin 4 → ℝ, IsTreeMetric Tstar →
      8 / 3 ≤ lInfErr Tstar nonMetricCexDissim) := by
  have hD := nonMetricCexDissim_isSymmetricDissim
  have hm2 : pivotCap 0 nonMetricCexDissim = 2 := by
    unfold pivotCap
    have hge : (1 : ℝ) ≤ matMax (fun (_ : Fin 4) i => nonMetricCexDissim 0 i) := by
      have h := le_matMax (fun (_ : Fin 4) i => nonMetricCexDissim 0 i) 0 1
      have h01 : nonMetricCexDissim 0 1 = 1 := by simp [nonMetricCexDissim]
      linarith
    have hle : matMax (fun (_ : Fin 4) i => nonMetricCexDissim 0 i) ≤ 1 := by
      apply matMax_le (by norm_num)
      intro _ j; fin_cases j <;> simp [nonMetricCexDissim]
    linarith
  let C := pivotTransform 0 nonMetricCexDissim 2
  have hC_isD : IsSymmetricDissim C :=
    pivotTransform_isSymmetricDissim hD
      (fun i => by have h := two_mul_le_pivotCap 0 nonMetricCexDissim i; linarith)
  have hC_val : ∀ i j : Fin 4, C i j =
      if i = j then 0
      else if i.val = 0 ∨ j.val = 0 then 2
      else if (i.val = 1 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 1) then 10
      else 1 := fun i j => by
    fin_cases i <;> fin_cases j <;> simp [C, pivotTransform, nonMetricCexDissim] <;> norm_num
  let uSL_cand (i j : Fin 4) : ℝ :=
    if i = j then 0 else if i.val = 0 ∨ j.val = 0 then 2 else 1
  have huSL_weak : IsWeakUltrametric uSL_cand := by
    refine ⟨⟨fun i => by simp [uSL_cand],
      fun i j => by fin_cases i <;> fin_cases j <;> simp [uSL_cand],
      fun i j => by fin_cases i <;> fin_cases j <;> simp [uSL_cand]⟩,
      fun i j k => by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [uSL_cand]⟩
  have huSL_leC : ∀ i j, uSL_cand i j ≤ C i j := fun i j => by
    rw [hC_val i j]; fin_cases i <;> fin_cases j <;> simp [uSL_cand]
  have hsl_eq : ∀ i j : Fin 4, subdominantUltrametric C i j = uSL_cand i j := fun i j => by
    apply le_antisymm
    · have hsl := subdominantUltrametric_isWeakUltrametric hC_isD
      by_cases hij : i = j
      · subst hij; rw [hsl.1.1]; simp [uSL_cand]
      · by_cases h13 : (i.val = 1 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 1)
        · rcases h13 with ⟨hi, hj⟩ | ⟨hi, hj⟩
          · have hi' : i = 1 := Fin.ext hi; have hj' : j = 3 := Fin.ext hj; subst hi'; subst hj'
            have h12 := subdominantUltrametric_le C 1 2; rw [hC_val] at h12
            have h23 := subdominantUltrametric_le C 2 3; rw [hC_val] at h23
            simp [uSL_cand] at h12 h23 ⊢; exact le_trans (hsl.2 1 2 3) (max_le h12 h23)
          · have hi' : i = 3 := Fin.ext hi; have hj' : j = 1 := Fin.ext hj; subst hi'; subst hj'
            have h32 := subdominantUltrametric_le C 3 2; rw [hC_val] at h32
            have h21 := subdominantUltrametric_le C 2 1; rw [hC_val] at h21
            simp [uSL_cand] at h32 h21 ⊢; exact le_trans (hsl.2 3 2 1) (max_le h32 h21)
        · have h := subdominantUltrametric_le C i j; rw [hC_val] at h
          simp only [hij, h13, ↓reduceIte] at h
          simpa [uSL_cand, hij] using h
    · exact subdominantUltrametric_maximal huSL_weak huSL_leC i j
  have heps : fkwHalfShiftEps C = 9 / 2 := by
    unfold fkwHalfShiftEps
    have hge : (9 : ℝ) ≤ matMax (fun i j => C i j - subdominantUltrametric C i j) := by
      have := le_matMax (fun i j => C i j - subdominantUltrametric C i j) 1 3
      rw [hC_val 1 3, hsl_eq 1 3] at this; norm_num [uSL_cand] at this; linarith
    have hle : matMax (fun i j => C i j - subdominantUltrametric C i j) ≤ 9 := by
      apply matMax_le (by norm_num); intro i j
      rw [hC_val i j, hsl_eq i j]; fin_cases i <;> fin_cases j <;> norm_num [uSL_cand]
    linarith
  have hUpiv_val : ∀ i j : Fin 4, fkwOptUltrametric C i j =
      if i = j then 0 else if i.val = 0 ∨ j.val = 0 then 13 / 2 else 11 / 2 := fun i j => by
    unfold fkwOptUltrametric; rw [hsl_eq i j, heps]
    fin_cases i <;> fin_cases j <;> norm_num [uSL_cand]
  have hUpiv_12 : fkwOptUltrametric C 1 2 = 11 / 2 := by
    rw [hUpiv_val 1 2]; norm_num
  have huncl_fail : ¬ IsTreeMetric (unclampedPivotFit 0 nonMetricCexDissim) := by
    intro htm
    have htr := htm.triangle 1 0 2
    have h12 : unclampedPivotFit 0 nonMetricCexDissim 1 2 = 11 / 2 := by
      unfold unclampedPivotFit; simp only [hm2]
      have h1 : fkwOptUltrametric C 1 2 = 11 / 2 := hUpiv_12
      simp only [(by decide : (1 : Fin 4) ≠ 2), (by decide : ¬ ((1 : Fin 4) = 0 ∨ (2 : Fin 4) = 0)),
        ↓reduceIte]
      change nonMetricCexDissim 0 1 + nonMetricCexDissim 0 2 - 2 + fkwOptUltrametric C 1 2 = 11 / 2
      rw [h1]; norm_num [nonMetricCexDissim]
    have h10 : unclampedPivotFit 0 nonMetricCexDissim 1 0 = 1 := by
      unfold unclampedPivotFit; norm_num [nonMetricCexDissim]
    have h02 : unclampedPivotFit 0 nonMetricCexDissim 0 2 = 1 := by
      unfold unclampedPivotFit; norm_num [nonMetricCexDissim]
    linarith
  have hfit_val : ∀ i j : Fin 4, abfpt98Fit 0 nonMetricCexDissim i j =
      if i = j then 0 else if i.val = 0 ∨ j.val = 0 then 1 else 2 := fun i j => by
    unfold abfpt98Fit; simp only [hm2]
    change pivotInvert 0 nonMetricCexDissim 2
      (pivotClamp 0 nonMetricCexDissim 2 (fkwOptUltrametric C)) i j = _
    unfold pivotInvert pivotClamp pivotLower; rw [hUpiv_val i j]
    fin_cases i <;> fin_cases j <;> norm_num [nonMetricCexDissim]
  have hfit_err : lInfErr (abfpt98Fit 0 nonMetricCexDissim) nonMetricCexDissim = 8 := by
    apply le_antisymm
    · refine lInfErr_le (by norm_num) fun i j => ?_
      rw [hfit_val i j]; fin_cases i <;> fin_cases j <;> norm_num [nonMetricCexDissim]
    · have h13 := abs_sub_le_lInfErr (abfpt98Fit 0 nonMetricCexDissim) nonMetricCexDissim 1 3
      rw [hfit_val 1 3] at h13; norm_num [nonMetricCexDissim] at h13; linarith
  have hopt_err : lInfErr nonMetricCexOptTree nonMetricCexDissim = 8 / 3 := by
    apply le_antisymm
    · refine lInfErr_le (by norm_num) fun i j => ?_
      fin_cases i <;> fin_cases j <;> norm_num [nonMetricCexOptTree, nonMetricCexDissim]
    · have h13 := abs_sub_le_lInfErr nonMetricCexOptTree nonMetricCexDissim 1 3
      norm_num [nonMetricCexOptTree, nonMetricCexDissim] at h13; linarith
  have hopt_lb : ∀ Tstar : Fin 4 → Fin 4 → ℝ, IsTreeMetric Tstar →
      8 / 3 ≤ lInfErr Tstar nonMetricCexDissim := fun Tstar hT => by
    have h13 := (abs_le.mp (abs_sub_le_lInfErr Tstar nonMetricCexDissim 1 3)).1
    have h10 := (abs_le.mp (abs_sub_le_lInfErr Tstar nonMetricCexDissim 1 0)).2
    have h03 := (abs_le.mp (abs_sub_le_lInfErr Tstar nonMetricCexDissim 0 3)).2
    norm_num [nonMetricCexDissim] at h13 h10 h03
    have htr := hT.triangle 1 0 3
    linarith
  exact ⟨hm2, hUpiv_12, huncl_fail, abfpt98Fit_isTreeMetric 0 hD, hfit_err, hopt_err, hopt_lb⟩

/-! ## Section 3: Strong `7/6 > 9/8` `ℓ_∞` Tree-Metric `APX`-Hardness from `3-SAT` -/

/-- Literal-copy index `(clause, cubeVertex, literalSlot)` in the `ABFPT '98` hypercube gadget. -/
abbrev AbfptLitCopy (m : ℕ) := Fin m × Fin 8 × Fin 3

/-- Vertex type of the polynomial-size `3-SAT → ℓ_∞ Tree-Metric APX` reduction:
a root vertex `root`, `8` hypercube vertices `pV c b` per clause, `24` literal vertices `lV u`
per clause (subdividing the cube edges along the `3` literal directions), and bridge vertices
`qV u v` enforcing consistency between opposite-polarity copies of the same variable. -/
inductive AbfptVert (m : ℕ)
  | root
  | pV (c : Fin m) (b : Fin 8)
  | lV (u : AbfptLitCopy m)
  | qV (u v : AbfptLitCopy m)
  deriving DecidableEq

/-- Exact polynomial vertex count `1 + 32 * m + (24 * m)^2` of `AbfptVert m`. -/
def abfptVertCard (m : ℕ) : ℕ :=
  1 + 32 * m + (24 * m) * (24 * m)

/-- Extracts literal slot `k : Fin 3` from clause `c : Fin φ.length` of `φ : GJS3SAT n`. -/
def clauseLit {n : ℕ} (φ : GJS3SAT n) (c : Fin φ.length) (k : Fin 3) : GJS2Lit n :=
  let cl := φ[c.val]'c.isLt
  match k.val with
  | 0 => cl.1
  | 1 => cl.2.1
  | _ => cl.2.2

/-- Evaluates whether two literal copies carry opposite polarities of the same Boolean variable. -/
def isOppLit {n : ℕ} (φ : GJS3SAT n) (u v : AbfptLitCopy φ.length) : Bool :=
  let lu := clauseLit φ u.1 u.2.2
  let lv := clauseLit φ v.1 v.2.2
  (lu.var == lv.var) && (lu.neg != lv.neg)

/-- Flips bit `k ∈ {0, 1, 2}` of a `3`-bit cube coordinate `b : Fin 8`. -/
def flipCubeBit (k : Fin 3) (b : Fin 8) : Fin 8 :=
  let mask : ℕ := match k.val with | 0 => 1 | 1 => 2 | _ => 4
  ⟨Nat.xor b.val mask, by
    fin_cases k <;> fin_cases b <;> decide⟩

/-- Antipodal complement `b ⊕ 7` on the `3`-dimensional cube `Fin 8`. -/
def flipCubeAll (b : Fin 8) : Fin 8 :=
  ⟨7 - b.val, by omega⟩

/-- Reads bit `k ∈ {0, 1, 2}` of `b : Fin 8`. -/
def getCubeBit (k : Fin 3) (b : Fin 8) : Bool :=
  match k.val with
  | 0 => b.val % 2 == 1
  | 1 => (b.val / 2) % 2 == 1
  | _ => (b.val / 4) % 2 == 1

private theorem flipCubeBit_invol (k : Fin 3) (b : Fin 8) :
    flipCubeBit k (flipCubeBit k b) = b := by
  fin_cases k <;> fin_cases b <;> decide

private theorem flipCubeAll_invol (b : Fin 8) : flipCubeAll (flipCubeAll b) = b := by
  fin_cases b <;> decide

private theorem flipCubeAll_eq_three (b : Fin 8) :
    flipCubeBit 2 (flipCubeBit 1 (flipCubeBit 0 b)) = flipCubeAll b := by
  fin_cases b <;> decide

private theorem getCubeBit_flip_ne (k k' : Fin 3) (h : k ≠ k') (b : Fin 8) :
    getCubeBit k' (flipCubeBit k b) = getCubeBit k' b := by
  fin_cases k <;> fin_cases k' <;> fin_cases b <;> simp_all [getCubeBit, flipCubeBit]

private theorem getCubeBit_flipAll (k : Fin 3) (b : Fin 8) :
    getCubeBit k (flipCubeAll b) ≠ getCubeBit k b := by
  fin_cases k <;> fin_cases b <;> decide

/-- Explicit bijection `AbfptLitCopy m ≃ Fin (24 * m)`. -/
private def litCopyEquiv (m : ℕ) : AbfptLitCopy m ≃ Fin (24 * m) where
  toFun u := ⟨24 * u.1.val + 3 * u.2.1.val + u.2.2.val, by
    have h1 := u.1.isLt; have h2 := u.2.1.isLt; have h3 := u.2.2.isLt; omega⟩
  invFun i :=
    (⟨i.val / 24, by have := i.isLt; omega⟩,
     ⟨(i.val % 24) / 3, by omega⟩,
     ⟨i.val % 3, by omega⟩)
  left_inv u := by
    rcases u with ⟨⟨c, hc⟩, ⟨b, hb⟩, ⟨k, hk⟩⟩
    apply Prod.ext
    · apply Fin.ext; dsimp only; omega
    · apply Prod.ext <;> (apply Fin.ext; dsimp only; omega)
  right_inv i := by
    apply Fin.ext; dsimp only; omega

/-- Explicit polynomial-size bijection `AbfptVert m ≃ Fin (abfptVertCard m)`. -/
def abfptVertEquiv (m : ℕ) : AbfptVert m ≃ Fin (abfptVertCard m) where
  toFun
    | .root => ⟨0, by unfold abfptVertCard; omega⟩
    | .pV c b => ⟨1 + 8 * c.val + b.val, by
        unfold abfptVertCard; have := c.isLt; have := b.isLt; omega⟩
    | .lV u => ⟨1 + 8 * m + (litCopyEquiv m u).val, by
        unfold abfptVertCard; have := (litCopyEquiv m u).isLt; omega⟩
    | .qV u v => ⟨1 + 32 * m + (24 * m) * (litCopyEquiv m u).val + (litCopyEquiv m v).val, by
        unfold abfptVertCard
        have hu := (litCopyEquiv m u).isLt; have hv := (litCopyEquiv m v).isLt
        have hmul : (24 * m) * (litCopyEquiv m u).val + (24 * m) ≤ (24 * m) * (24 * m) := by
          have : (litCopyEquiv m u).val + 1 ≤ 24 * m := hu
          calc (24 * m) * (litCopyEquiv m u).val + (24 * m)
              = (24 * m) * ((litCopyEquiv m u).val + 1) := by ring
            _ ≤ (24 * m) * (24 * m) := Nat.mul_le_mul_left _ this
        omega⟩
  invFun i :=
    if h0 : i.val = 0 then .root
    else if h1 : i.val < 1 + 8 * m then
      .pV ⟨(i.val - 1) / 8, by omega⟩ ⟨(i.val - 1) % 8, by omega⟩
    else if h2 : i.val < 1 + 32 * m then
      .lV ((litCopyEquiv m).symm ⟨i.val - (1 + 8 * m), by omega⟩)
    else
      have hmpos : 0 < 24 * m := by
        have := i.isLt; unfold abfptVertCard at this
        cases m with
        | zero => omega
        | succ m' => omega
      let rem := i.val - (1 + 32 * m)
      have hrem : rem < (24 * m) * (24 * m) := by
        have := i.isLt; unfold abfptVertCard at this; dsimp only [rem]; omega
      .qV ((litCopyEquiv m).symm ⟨rem / (24 * m), Nat.div_lt_of_lt_mul hrem⟩)
          ((litCopyEquiv m).symm ⟨rem % (24 * m), Nat.mod_lt _ hmpos⟩)
  left_inv x := by
    cases x with
    | root => simp
    | pV c b =>
      have hc := c.isLt; have hb := b.isLt
      have h0 : ¬ (1 + 8 * c.val + b.val = 0) := by omega
      have h1 : 1 + 8 * c.val + b.val < 1 + 8 * m := by omega
      simp only [h0, h1, ↓reduceDIte]
      congr 1 <;> (apply Fin.ext; dsimp only; omega)
    | lV u =>
      have hu := (litCopyEquiv m u).isLt
      have h0 : ¬ (1 + 8 * m + (litCopyEquiv m u).val = 0) := by omega
      have h1 : ¬ (1 + 8 * m + (litCopyEquiv m u).val < 1 + 8 * m) := by omega
      have h2 : 1 + 8 * m + (litCopyEquiv m u).val < 1 + 32 * m := by omega
      simp only [h0, h1, h2, ↓reduceDIte]
      congr 1
      have hfin : (⟨1 + 8 * m + (litCopyEquiv m u).val - (1 + 8 * m), by omega⟩ : Fin (24 * m)) =
          litCopyEquiv m u := Fin.ext (by dsimp only; omega)
      rw [hfin, Equiv.symm_apply_apply]
    | qV u v =>
      have hu := (litCopyEquiv m u).isLt; have hv := (litCopyEquiv m v).isLt
      have hmpos : 0 < 24 * m := by omega
      have h0 : ¬ (1 + 32 * m + (24 * m) * (litCopyEquiv m u).val + (litCopyEquiv m v).val = 0) :=
        by omega
      have h1 : ¬ (1 + 32 * m + (24 * m) * (litCopyEquiv m u).val + (litCopyEquiv m v).val <
          1 + 8 * m) := by omega
      have h2 : ¬ (1 + 32 * m + (24 * m) * (litCopyEquiv m u).val + (litCopyEquiv m v).val <
          1 + 32 * m) := by omega
      simp only [h0, h1, h2, ↓reduceDIte]
      have hrem : 1 + 32 * m + (24 * m) * (litCopyEquiv m u).val + (litCopyEquiv m v).val -
          (1 + 32 * m) = (24 * m) * (litCopyEquiv m u).val + (litCopyEquiv m v).val := by omega
      have hdiv : ((24 * m) * (litCopyEquiv m u).val + (litCopyEquiv m v).val) / (24 * m) =
          (litCopyEquiv m u).val := by
        rw [Nat.mul_add_div hmpos, Nat.div_eq_of_lt hv, add_zero]
      have hmod : ((24 * m) * (litCopyEquiv m u).val + (litCopyEquiv m v).val) % (24 * m) =
          (litCopyEquiv m v).val := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hv]
      congr 1
      · apply (Equiv.symm_apply_eq (litCopyEquiv m)).mpr
        apply Fin.ext; dsimp only; rw [hrem, hdiv]
      · apply (Equiv.symm_apply_eq (litCopyEquiv m)).mpr
        apply Fin.ext; dsimp only; rw [hrem, hmod]
  right_inv i := by
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceDIte]; exact Fin.ext h0.symm
    · by_cases h1 : i.val < 1 + 8 * m
      · simp only [h0, h1, ↓reduceDIte]; apply Fin.ext; dsimp only; omega
      · by_cases h2 : i.val < 1 + 32 * m
        · simp only [h0, h1, h2, ↓reduceDIte]; apply Fin.ext; dsimp only
          rw [Equiv.apply_symm_apply]; dsimp only; omega
        · simp only [h0, h1, h2, ↓reduceDIte]; apply Fin.ext; dsimp only
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; dsimp only
          have hdm := Nat.div_add_mod (i.val - (1 + 32 * m)) (24 * m)
          omega

/-- Symmetric strict positive metric `abfptHardDissimOn φ` on `AbfptVert φ.length`:
- `D(root, v) = 30` for all `v ≠ root`;
- Antipodal cube pairs `(pV c b, pV c (flipCubeAll b))`: `41`;
- Clause hypercube edges `(pV c b, lV (c, b', k))` with `b = b' ∨ b = flipCubeBit k b'`: `38`;
- Opposite-polarity literal pairs `(lV u, lV v)` with `isOppLit φ u v = true`: `40`;
- Bridge edges `(qV u v, lV w)` when `isOppLit φ u v = true` and `w ∈ {u, v}`: `36`;
- Bridge-to-bridge `(qV, qV')` (distinct): `35`; bridge-to-other: `37`; all other pairs: `39`. -/
def abfptHardDissimOn {n : ℕ} (φ : GJS3SAT n) (x y : AbfptVert φ.length) : ℝ :=
  if x = y then 0
  else match x, y with
  | .root, _ => 30
  | _, .root => 30
  | .pV c1 b1, .pV c2 b2 => if c1 = c2 ∧ b2 = flipCubeAll b1 then 41 else 39
  | .pV c1 b1, .lV u =>
      if c1 = u.1 ∧ (b1 = u.2.1 ∨ b1 = flipCubeBit u.2.2 u.2.1) then 38 else 39
  | .lV u, .pV c1 b1 =>
      if c1 = u.1 ∧ (b1 = u.2.1 ∨ b1 = flipCubeBit u.2.2 u.2.1) then 38 else 39
  | .lV u, .lV v => if isOppLit φ u v then 40 else 39
  | .qV u v, .lV w => if isOppLit φ u v && (w == u || w == v) then 36 else 37
  | .lV w, .qV u v => if isOppLit φ u v && (w == u || w == v) then 36 else 37
  | .qV _ _, .qV _ _ => 35
  | .qV _ _, .pV _ _ => 37
  | .pV _ _, .qV _ _ => 37

/-- Indexed `Fin (abfptVertCard φ.length)` form of the `ABFPT '98` `APX`-hardness metric. -/
def abfptHardDissim {n : ℕ} (φ : GJS3SAT n) :
    Fin (abfptVertCard φ.length) → Fin (abfptVertCard φ.length) → ℝ :=
  fun i j => abfptHardDissimOn φ ((abfptVertEquiv φ.length).symm i)
    ((abfptVertEquiv φ.length).symm j)

private theorem isOppLit_symm {n : ℕ} (φ : GJS3SAT n) (u v : AbfptLitCopy φ.length) :
    isOppLit φ u v = isOppLit φ v u := by
  dsimp only [isOppLit]
  by_cases hv : (clauseLit φ u.1 u.2.2).var = (clauseLit φ v.1 v.2.2).var
  · rw [hv]; cases (clauseLit φ u.1 u.2.2).neg <;> cases (clauseLit φ v.1 v.2.2).neg <;> simp
  · have hv' : (clauseLit φ v.1 v.2.2).var ≠ (clauseLit φ u.1 u.2.2).var := Ne.symm hv
    simp [beq_false_of_ne hv, beq_false_of_ne hv']

private theorem abfptHardDissimOn_bounds {n : ℕ} (φ : GJS3SAT n)
    (x y : AbfptVert φ.length) (hxy : x ≠ y) :
    30 ≤ abfptHardDissimOn φ x y ∧ abfptHardDissimOn φ x y ≤ 41 := by
  unfold abfptHardDissimOn; simp only [hxy, ↓reduceIte]
  cases x <;> cases y <;> dsimp only
  all_goals first | exact absurd rfl hxy | (try split_ifs) <;> constructor <;> norm_num

/-- `abfptHardDissim φ` is a **strict positive metric** (zero diagonal, symmetric, `D(i, j) ≥ 30 > 0`
for all `i ≠ j`, and satisfying the triangle inequality everywhere). -/
theorem abfptHardDissim_isMetric {n : ℕ} (φ : GJS3SAT n) :
    IsSymmetricDissim (abfptHardDissim φ) ∧
    (∀ i j, i ≠ j → 0 < abfptHardDissim φ i j) ∧
    (∀ i j k, abfptHardDissim φ i k ≤ abfptHardDissim φ i j + abfptHardDissim φ j k) := by
  have hsymOn : ∀ x y, abfptHardDissimOn φ x y = abfptHardDissimOn φ y x := fun x y => by
    by_cases hxy : x = y
    · subst hxy; rfl
    · unfold abfptHardDissimOn; simp only [hxy, Ne.symm hxy, ↓reduceIte]
      cases x <;> cases y <;> dsimp only
      · rename_i c1 b1 c2 b2
        have hiff : (c1 = c2 ∧ b2 = flipCubeAll b1) ↔ (c2 = c1 ∧ b1 = flipCubeAll b2) := by
          constructor
          · rintro ⟨rfl, rfl⟩; exact ⟨rfl, (flipCubeAll_invol b1).symm⟩
          · rintro ⟨rfl, rfl⟩; exact ⟨rfl, (flipCubeAll_invol b2).symm⟩
        by_cases h : c1 = c2 ∧ b2 = flipCubeAll b1
        · have h2 := hiff.mp h
          rw [show (if c1 = c2 ∧ b2 = flipCubeAll b1 then (41 : ℝ) else 39) = 41 by simp [h],
              show (if c2 = c1 ∧ b1 = flipCubeAll b2 then (41 : ℝ) else 39) = 41 by simp [h2]]
        · have h' : ¬ (c2 = c1 ∧ b1 = flipCubeAll b2) := fun hc => h (hiff.mpr hc)
          rw [show (if c1 = c2 ∧ b2 = flipCubeAll b1 then (41 : ℝ) else 39) = 39 by simp [h],
              show (if c2 = c1 ∧ b1 = flipCubeAll b2 then (41 : ℝ) else 39) = 39 by simp [h']]
      · rw [isOppLit_symm]
  refine ⟨⟨fun i => by simp [abfptHardDissim, abfptHardDissimOn], fun i j => ?_, fun i j => ?_⟩,
    fun i j hij => ?_, fun i j k => ?_⟩
  · by_cases hij : i = j
    · subst hij; simp [abfptHardDissim, abfptHardDissimOn]
    · have hne : (abfptVertEquiv φ.length).symm i ≠ (abfptVertEquiv φ.length).symm j :=
        fun h => hij ((abfptVertEquiv φ.length).symm.injective h)
      dsimp only [abfptHardDissim]; linarith [(abfptHardDissimOn_bounds φ _ _ hne).1]
  · exact hsymOn _ _
  · have hne : (abfptVertEquiv φ.length).symm i ≠ (abfptVertEquiv φ.length).symm j :=
      fun h => hij ((abfptVertEquiv φ.length).symm.injective h)
    dsimp only [abfptHardDissim]; linarith [(abfptHardDissimOn_bounds φ _ _ hne).1]
  · by_cases hik : i = k
    · subst hik
      rw [show abfptHardDissim φ i i = 0 by simp [abfptHardDissim, abfptHardDissimOn]]
      have h1 : 0 ≤ abfptHardDissimOn φ ((abfptVertEquiv φ.length).symm i)
          ((abfptVertEquiv φ.length).symm j) := by
        by_cases hij : i = j
        · subst hij; simp [abfptHardDissimOn]
        · linarith [(abfptHardDissimOn_bounds φ _ _
            (fun h => hij ((abfptVertEquiv φ.length).symm.injective h))).1]
      have h2 : 0 ≤ abfptHardDissimOn φ ((abfptVertEquiv φ.length).symm j)
          ((abfptVertEquiv φ.length).symm i) := by
        rw [hsymOn]; exact h1
      dsimp only [abfptHardDissim]; linarith
    · by_cases hij : i = j
      · subst hij; simp only [abfptHardDissim, abfptHardDissimOn, ↓reduceIte, zero_add]; exact le_refl _
      · by_cases hjk : j = k
        · subst hjk; simp only [abfptHardDissim, abfptHardDissimOn, ↓reduceIte, add_zero]; exact le_refl _
        · have h1 := (abfptHardDissimOn_bounds φ _ _
            (fun h => hik ((abfptVertEquiv φ.length).symm.injective h))).2
          have h2 := (abfptHardDissimOn_bounds φ _ _
            (fun h => hij ((abfptVertEquiv φ.length).symm.injective h))).1
          have h3 := (abfptHardDissimOn_bounds φ _ _
            (fun h => hjk ((abfptVertEquiv φ.length).symm.injective h))).1
          dsimp only [abfptHardDissim]; linarith

private def abfptSatSlot {n : ℕ} (φ : GJS3SAT n) (a : Fin n → Bool) (c : Fin φ.length) : Fin 3 :=
  if evalGJS2Lit a (clauseLit φ c 0) then 0
  else if evalGJS2Lit a (clauseLit φ c 1) then 1
  else 2

private theorem abfptSatSlot_eval {n : ℕ} {φ : GJS3SAT n} {a : Fin n → Bool}
    (ha : ∀ cl ∈ φ, evalGJS3Clause a cl = true) (c : Fin φ.length) :
    evalGJS2Lit a (clauseLit φ c (abfptSatSlot φ a c)) = true := by
  have hc := ha (φ[c.val]'c.isLt) (List.getElem_mem c.isLt)
  dsimp only [abfptSatSlot]
  by_cases h0 : evalGJS2Lit a (clauseLit φ c 0) = true
  · simp [h0]
  · by_cases h1 : evalGJS2Lit a (clauseLit φ c 1) = true
    · simp [h0, h1]
    · simp only [h0, h1]
      have h0f : evalGJS2Lit a (φ[c.val]'c.isLt).1 = false := Bool.eq_false_iff.mpr h0
      have h1f : evalGJS2Lit a (φ[c.val]'c.isLt).2.1 = false := Bool.eq_false_iff.mpr h1
      unfold evalGJS3Clause at hc; rw [h0f, h1f] at hc; simpa [clauseLit] using hc

private theorem isOppLit_eval {n : ℕ} (φ : GJS3SAT n) (a : Fin n → Bool)
    (u v : AbfptLitCopy φ.length) (hopp : isOppLit φ u v = true) :
    evalGJS2Lit a (clauseLit φ u.1 u.2.2) = !(evalGJS2Lit a (clauseLit φ v.1 v.2.2)) := by
  dsimp only [isOppLit] at hopp
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hopp
  unfold evalGJS2Lit; rw [hopp.1]
  cases h1 : (clauseLit φ u.1 u.2.2).neg <;> cases h2 : (clauseLit φ v.1 v.2.2).neg
  · exact absurd (h1.trans h2.symm) hopp.2
  · simp
  · simp
  · exact absurd (h1.trans h2.symm) hopp.2

private def abfptDVal {n : ℕ} (φ : GJS3SAT n) (a : Fin n → Bool) : AbfptVert φ.length → ℝ
  | .root => -30
  | .pV _ _ => 1
  | .lV u => if evalGJS2Lit a (clauseLit φ u.1 u.2.2) then 0 else 1
  | .qV _ _ => -1

private theorem abfptDVal_range {n : ℕ} (φ : GJS3SAT n) (a : Fin n → Bool)
    (x : AbfptVert φ.length) (hx : x ≠ .root) :
    -1 ≤ abfptDVal φ a x ∧ abfptDVal φ a x ≤ 1 := by
  cases x with
  | root => exact absurd rfl hx
  | pV _ _ => dsimp only [abfptDVal]; constructor <;> norm_num
  | lV u => dsimp only [abfptDVal]; split_ifs <;> constructor <;> norm_num
  | qV _ _ => dsimp only [abfptDVal]; constructor <;> norm_num

private def abfptClsKey {n : ℕ} (φ : GJS3SAT n) (a : Fin n → Bool) :
    AbfptVert φ.length → (Fin φ.length × Bool) ⊕ AbfptVert φ.length
  | .root => Sum.inr .root
  | .pV c b => Sum.inl (c, getCubeBit (abfptSatSlot φ a c) b)
  | .lV u =>
      if evalGJS2Lit a (clauseLit φ u.1 u.2.2) then Sum.inr (.lV u)
      else Sum.inl (u.1, getCubeBit (abfptSatSlot φ a u.1) u.2.1)
  | .qV u v =>
      if isOppLit φ u v then
        if evalGJS2Lit a (clauseLit φ u.1 u.2.2) then
          Sum.inl (v.1, getCubeBit (abfptSatSlot φ a v.1) v.2.1)
        else
          Sum.inl (u.1, getCubeBit (abfptSatSlot φ a u.1) u.2.1)
      else Sum.inr (.qV u v)

private def abfptUf {n : ℕ} (φ : GJS3SAT n) (a : Fin n → Bool)
    (x y : AbfptVert φ.length) : ℝ :=
  if x = y then -2 * abfptDVal φ a x
  else if x = .root ∨ y = .root then 60
  else if abfptClsKey φ a x = abfptClsKey φ a y then 36 else 38

private def abfptTon {n : ℕ} (φ : GJS3SAT n) (a : Fin n → Bool)
    (x y : AbfptVert φ.length) : ℝ :=
  abfptDVal φ a x + abfptDVal φ a y + abfptUf φ a x y

private theorem abfptUf_sym {n : ℕ} (φ : GJS3SAT n) (a : Fin n → Bool)
    (x y : AbfptVert φ.length) : abfptUf φ a x y = abfptUf φ a y x := by
  unfold abfptUf
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, Ne.symm hxy, ↓reduceIte, or_comm, eq_comm]

private theorem abfptUf_ult {n : ℕ} (φ : GJS3SAT n) (a : Fin n → Bool)
    (x y z : AbfptVert φ.length) : abfptUf φ a x z ≤ max (abfptUf φ a x y) (abfptUf φ a y z) := by
  by_cases hxy : x = y
  · subst hxy; exact le_max_right _ _
  · by_cases hyz : y = z
    · subst hyz; exact le_max_left _ _
    · by_cases hxR : x = .root
      · subst hxR
        have h1 : abfptUf φ a .root z = 60 := by
          unfold abfptUf; by_cases hz : (.root : AbfptVert φ.length) = z
          · subst hz; dsimp only [abfptDVal]; norm_num
          · simp [hz]
        have h2 : abfptUf φ a .root y = 60 := by unfold abfptUf; simp [hxy]
        rw [h1, h2]; exact le_max_left _ _
      · by_cases hzR : z = .root
        · subst hzR
          have h1 : abfptUf φ a x .root = 60 := by unfold abfptUf; simp [hxR]
          have h2 : abfptUf φ a y .root = 60 := by unfold abfptUf; simp [hyz]
          rw [h1, h2]; exact le_max_right _ _
        · by_cases hyR : y = .root
          · subst hyR
            have h1 : abfptUf φ a x .root = 60 := by unfold abfptUf; simp [hxR]
            have hle : abfptUf φ a x z ≤ 60 := by
              unfold abfptUf; split_ifs
              · linarith [(abfptDVal_range φ a x hxR).1]
              · norm_num
              · norm_num
              · norm_num
            rw [h1]; exact le_trans hle (le_max_left _ _)
          · by_cases hxz : x = z
            · subst hxz
              have hl : abfptUf φ a x x ≤ 2 := by
                unfold abfptUf; simp only [↓reduceIte]; linarith [(abfptDVal_range φ a x hxR).1]
              have hr : 36 ≤ abfptUf φ a x y := by
                unfold abfptUf; simp only [hxy, hxR, hyR, or_self, ↓reduceIte]
                split_ifs <;> norm_num
              exact le_trans (by linarith) (le_max_left _ _)
            · unfold abfptUf
              simp only [hxz, hxy, hyz, hxR, hyR, hzR, or_self, ↓reduceIte]
              by_cases h1 : abfptClsKey φ a x = abfptClsKey φ a y
              · by_cases h2 : abfptClsKey φ a y = abfptClsKey φ a z
                · simp only [h1, h2, ↓reduceIte, max_self, le_refl]
                · simp only [h1, h2, ↓reduceIte]; norm_num
              · simp only [h1, ↓reduceIte]; split_ifs <;> norm_num

private theorem abfptTon_isTreeMetricOn {n : ℕ} (φ : GJS3SAT n) (a : Fin n → Bool) :
    IsTreeMetricOn (abfptTon φ a) := by
  refine ⟨fun x => by unfold abfptTon abfptUf; simp; ring, fun x y => ?_, fun x y => ?_,
    fun w x y z => ?_⟩
  · by_cases hxy : x = y
    · subst hxy; unfold abfptTon abfptUf; simp; linarith
    · unfold abfptTon abfptUf; simp only [hxy, ↓reduceIte]
      by_cases hxR : x = .root
      · subst hxR; simp only [true_or, ↓reduceIte]
        have h1 : abfptDVal φ a .root = -30 := rfl
        linarith [(abfptDVal_range φ a y (Ne.symm hxy)).1]
      · by_cases hyR : y = .root
        · subst hyR; simp only [or_true, ↓reduceIte]
          have h1 : abfptDVal φ a .root = -30 := rfl
          linarith [(abfptDVal_range φ a x hxR).1]
        · simp only [hxR, hyR, or_self, ↓reduceIte]
          have h1 := (abfptDVal_range φ a x hxR).1; have h2 := (abfptDVal_range φ a y hyR).1
          split_ifs <;> linarith
  · unfold abfptTon; rw [abfptUf_sym φ a x y]; ring
  · unfold abfptTon
    have h4 := four_point_of_symm_ultra (abfptUf φ a) (abfptUf_sym φ a) (abfptUf_ult φ a) w x y z
    rcases le_max_iff.mp h4 with h1 | h2
    · exact le_trans (by linarith) (le_max_left _ _)
    · exact le_trans (by linarith) (le_max_right _ _)

private theorem abfptUf_ne_root {n : ℕ} (φ : GJS3SAT n) (a : Fin n → Bool)
    {x y : AbfptVert φ.length} (hxy : x ≠ y) (hx : x ≠ .root) (hy : y ≠ .root) :
    abfptUf φ a x y = if abfptClsKey φ a x = abfptClsKey φ a y then 36 else 38 := by
  unfold abfptUf; simp [hxy, hx, hy]

private theorem abfptTon_err_pV_lV {n : ℕ} {φ : GJS3SAT n} {a : Fin n → Bool}
    (ha : ∀ cl ∈ φ, evalGJS3Clause a cl = true)
    (c1 : Fin φ.length) (b1 : Fin 8) (u : AbfptLitCopy φ.length) :
    |abfptTon φ a (.pV c1 b1) (.lV u) - abfptHardDissimOn φ (.pV c1 b1) (.lV u)| ≤ 1 := by
  have hxy : (AbfptVert.pV c1 b1) ≠ .lV u := by simp
  rw [show abfptTon φ a (.pV c1 b1) (.lV u) =
      1 + abfptDVal φ a (.lV u) + abfptUf φ a (.pV c1 b1) (.lV u) by rfl]
  rw [abfptUf_ne_root φ a hxy (by simp) (by simp)]
  unfold abfptHardDissimOn; simp only [hxy, ↓reduceIte]
  by_cases hev : evalGJS2Lit a (clauseLit φ u.1 u.2.2) = true
  · have hne : abfptClsKey φ a (.pV c1 b1) ≠ abfptClsKey φ a (.lV u) := by
      dsimp only [abfptClsKey]; simp [hev]
    dsimp only [abfptDVal]; simp only [hev, ↓reduceIte, hne]; split_ifs <;> norm_num
  · have hfalse : evalGJS2Lit a (clauseLit φ u.1 u.2.2) = false := Bool.eq_false_iff.mpr hev
    dsimp only [abfptDVal]; simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
    by_cases hedge : c1 = u.1 ∧ (b1 = u.2.1 ∨ b1 = flipCubeBit u.2.2 u.2.1)
    · rcases hedge with ⟨rfl, hb | hb⟩
      · subst hb
        have hcls : abfptClsKey φ a (.pV u.1 u.2.1) = abfptClsKey φ a (.lV u) := by
          dsimp only [abfptClsKey]; simp [hfalse]
        simp only [true_or, and_self, ↓reduceIte, hcls]; norm_num
      · subst hb
        have hne_slot : u.2.2 ≠ abfptSatSlot φ a u.1 := by
          intro he; rw [he] at hfalse; rw [abfptSatSlot_eval ha u.1] at hfalse; cases hfalse
        have hcls : abfptClsKey φ a (.pV u.1 (flipCubeBit u.2.2 u.2.1)) =
            abfptClsKey φ a (.lV u) := by
          dsimp only [abfptClsKey]; simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
          rw [getCubeBit_flip_ne u.2.2 (abfptSatSlot φ a u.1) hne_slot u.2.1]
        simp only [or_true, and_self, ↓reduceIte, hcls]; norm_num
    · simp only [hedge, ↓reduceIte]; split_ifs <;> norm_num

private theorem abfptTon_err_lV_qV {n : ℕ} (φ : GJS3SAT n) (a : Fin n → Bool)
    (u u' v' : AbfptLitCopy φ.length) :
    |abfptTon φ a (.lV u) (.qV u' v') - abfptHardDissimOn φ (.lV u) (.qV u' v')| ≤ 1 := by
  have hxy : (AbfptVert.lV u) ≠ .qV u' v' := by simp
  rw [show abfptTon φ a (.lV u) (.qV u' v') =
      abfptDVal φ a (.lV u) - 1 + abfptUf φ a (.lV u) (.qV u' v') by
        unfold abfptTon; dsimp only [abfptDVal]; ring]
  rw [abfptUf_ne_root φ a hxy (by simp) (by simp)]
  unfold abfptHardDissimOn; simp only [hxy, ↓reduceIte]
  by_cases hbr : (isOppLit φ u' v' && (u == u' || u == v')) = true
  · simp only [hbr, ↓reduceIte]
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hbr
    rcases hbr with ⟨hopp, rfl | rfl⟩
    · cases hu : evalGJS2Lit a (clauseLit φ u.1 u.2.2)
      · have hcls : abfptClsKey φ a (.lV u) = abfptClsKey φ a (.qV u v') := by
          dsimp only [abfptClsKey]; simp [hopp, hu]
        dsimp only [abfptDVal]; simp [hu, hcls]
      · have hne : abfptClsKey φ a (.lV u) ≠ abfptClsKey φ a (.qV u v') := by
          dsimp only [abfptClsKey]; simp [hopp, hu]
        dsimp only [abfptDVal]; simp [hu, hne]; norm_num
    · have hev := isOppLit_eval φ a u' u hopp
      cases hu : evalGJS2Lit a (clauseLit φ u.1 u.2.2)
      · rw [hu] at hev; simp only [Bool.not_false] at hev
        have hcls : abfptClsKey φ a (.lV u) = abfptClsKey φ a (.qV u' u) := by
          dsimp only [abfptClsKey]; simp [hopp, hu, hev]
        dsimp only [abfptDVal]; simp [hu, hcls]
      · rw [hu] at hev; simp only [Bool.not_true] at hev
        have hne : abfptClsKey φ a (.lV u) ≠ abfptClsKey φ a (.qV u' u) := by
          dsimp only [abfptClsKey]; simp [hopp, hu, hev]
        dsimp only [abfptDVal]; simp [hu, hne]; norm_num
  · have hbf : (isOppLit φ u' v' && (u == u' || u == v')) = false := Bool.eq_false_iff.mpr hbr
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    cases hu : evalGJS2Lit a (clauseLit φ u.1 u.2.2)
    · dsimp only [abfptDVal]; simp only [hu, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> norm_num
    · have hne : abfptClsKey φ a (.lV u) ≠ abfptClsKey φ a (.qV u' v') := by
        dsimp only [abfptClsKey]; simp only [hu, ↓reduceIte]
        split_ifs <;> simp
      dsimp only [abfptDVal]; simp [hu, hne]; norm_num

/-- **Completeness of `abfptHardDissim` (`abfpt98_apx_completeness`):**
Every satisfiable `3-SAT` instance `φ` admits an additive tree metric `T` approximating
`abfptHardDissim φ` within `ℓ_∞` error `≤ 1`. -/
theorem abfpt98_apx_completeness {n : ℕ} {φ : GJS3SAT n} (hsat : IsSat3SAT φ) :
    ∃ T : Fin (abfptVertCard φ.length) → Fin (abfptVertCard φ.length) → ℝ,
      IsTreeMetric T ∧ lInfErr T (abfptHardDissim φ) ≤ 1 := by
  rcases hsat with ⟨a, ha⟩
  have hTon_tree := abfptTon_isTreeMetricOn φ a
  have herrOn : ∀ x y : AbfptVert φ.length,
      |abfptTon φ a x y - abfptHardDissimOn φ x y| ≤ 1 := by
    intro x y
    by_cases hxy : x = y
    · subst hxy
      rw [hTon_tree.1 x, show abfptHardDissimOn φ x x = 0 by simp [abfptHardDissimOn],
        sub_self, abs_zero]; norm_num
    · cases x with
      | root =>
        have hT : abfptTon φ a .root y = 30 + abfptDVal φ a y := by
          unfold abfptTon abfptUf; dsimp only [abfptDVal]; simp only [hxy, true_or, ↓reduceIte]; ring
        have hD : abfptHardDissimOn φ .root y = 30 := by
          unfold abfptHardDissimOn; simp only [hxy, ↓reduceIte]
        rw [hT, hD, abs_le]
        constructor <;> linarith [(abfptDVal_range φ a y (Ne.symm hxy)).1,
          (abfptDVal_range φ a y (Ne.symm hxy)).2]
      | pV c1 b1 =>
        cases y with
        | root =>
          have hT : abfptTon φ a (.pV c1 b1) .root = 31 := by
            unfold abfptTon abfptUf; dsimp only [abfptDVal]
            simp only [hxy, or_true, ↓reduceIte]; norm_num
          have hD : abfptHardDissimOn φ (.pV c1 b1) .root = 30 := by
            unfold abfptHardDissimOn; simp only [hxy, ↓reduceIte]
          rw [hT, hD]; norm_num
        | pV c2 b2 =>
          rw [show abfptTon φ a (.pV c1 b1) (.pV c2 b2) = 2 + abfptUf φ a (.pV c1 b1) (.pV c2 b2) by
            unfold abfptTon; dsimp only [abfptDVal]; ring]
          rw [abfptUf_ne_root φ a hxy (by simp) (by simp)]
          unfold abfptHardDissimOn; simp only [hxy, ↓reduceIte]
          by_cases hant : c1 = c2 ∧ b2 = flipCubeAll b1
          · rcases hant with ⟨rfl, rfl⟩
            have hne : abfptClsKey φ a (.pV c1 b1) ≠
                abfptClsKey φ a (.pV c1 (flipCubeAll b1)) := by
              intro h; dsimp only [abfptClsKey] at h
              have hb : getCubeBit (abfptSatSlot φ a c1) b1 =
                  getCubeBit (abfptSatSlot φ a c1) (flipCubeAll b1) := by
                injection h with h'; exact congrArg Prod.snd h'
              exact getCubeBit_flipAll (abfptSatSlot φ a c1) b1 hb.symm
            simp only [and_self, ↓reduceIte, hne]; norm_num
          · simp only [hant, ↓reduceIte]; split_ifs <;> norm_num
        | lV u => exact abfptTon_err_pV_lV ha c1 b1 u
        | qV u v =>
          rw [show abfptTon φ a (.pV c1 b1) (.qV u v) = abfptUf φ a (.pV c1 b1) (.qV u v) by
            unfold abfptTon; dsimp only [abfptDVal]; ring]
          rw [abfptUf_ne_root φ a hxy (by simp) (by simp)]
          unfold abfptHardDissimOn; simp only [hxy, ↓reduceIte]; split_ifs <;> norm_num
      | lV u =>
        cases y with
        | root =>
          have hT : abfptTon φ a (.lV u) .root = 30 + abfptDVal φ a (.lV u) := by
            unfold abfptTon abfptUf; dsimp only [abfptDVal]; simp only [hxy, or_true, ↓reduceIte]; ring
          have hD : abfptHardDissimOn φ (.lV u) .root = 30 := by
            unfold abfptHardDissimOn; simp only [hxy, ↓reduceIte]
          rw [hT, hD, abs_le]
          constructor <;> linarith [(abfptDVal_range φ a (.lV u) (by simp)).1,
            (abfptDVal_range φ a (.lV u) (by simp)).2]
        | pV c1 b1 =>
          rw [hTon_tree.2.2.1, show abfptHardDissimOn φ (.lV u) (.pV c1 b1) =
              abfptHardDissimOn φ (.pV c1 b1) (.lV u) by
                unfold abfptHardDissimOn; simp [hxy, Ne.symm hxy]]
          exact abfptTon_err_pV_lV ha c1 b1 u
        | lV v =>
          rw [show abfptTon φ a (.lV u) (.lV v) =
              abfptDVal φ a (.lV u) + abfptDVal φ a (.lV v) + abfptUf φ a (.lV u) (.lV v) by rfl]
          rw [abfptUf_ne_root φ a hxy (by simp) (by simp)]
          unfold abfptHardDissimOn; simp only [hxy, ↓reduceIte]
          by_cases hopp : isOppLit φ u v = true
          · have hev := isOppLit_eval φ a u v hopp
            simp only [hopp, ↓reduceIte]
            cases hv : evalGJS2Lit a (clauseLit φ v.1 v.2.2)
            · rw [hv] at hev; simp only [Bool.not_false] at hev
              have hne : abfptClsKey φ a (.lV u) ≠ abfptClsKey φ a (.lV v) := by
                dsimp only [abfptClsKey]; simp [hev, hv]
              dsimp only [abfptDVal]; simp [hev, hv, hne]; norm_num
            · rw [hv] at hev; simp only [Bool.not_true] at hev
              have hne : abfptClsKey φ a (.lV u) ≠ abfptClsKey φ a (.lV v) := by
                dsimp only [abfptClsKey]; simp [hev, hv]
              dsimp only [abfptDVal]; simp [hev, hv, hne]; norm_num
          · have hof : isOppLit φ u v = false := Bool.eq_false_iff.mpr hopp
            simp only [hof, Bool.false_eq_true, ↓reduceIte]
            cases hu : evalGJS2Lit a (clauseLit φ u.1 u.2.2) <;>
              cases hv : evalGJS2Lit a (clauseLit φ v.1 v.2.2)
            · dsimp only [abfptDVal]; simp only [hu, hv, Bool.false_eq_true, ↓reduceIte]
              split_ifs <;> norm_num
            · have hne : abfptClsKey φ a (.lV u) ≠ abfptClsKey φ a (.lV v) := by
                dsimp only [abfptClsKey]; simp [hu, hv]
              dsimp only [abfptDVal]; simp [hu, hv, hne]; norm_num
            · have hne : abfptClsKey φ a (.lV u) ≠ abfptClsKey φ a (.lV v) := by
                dsimp only [abfptClsKey]; simp [hu, hv]
              dsimp only [abfptDVal]; simp [hu, hv, hne]; norm_num
            · have hne : abfptClsKey φ a (.lV u) ≠ abfptClsKey φ a (.lV v) := by
                dsimp only [abfptClsKey]; simp only [hu, hv, ↓reduceIte]
                intro he; exact hxy (by injection he)
              dsimp only [abfptDVal]; simp [hu, hv, hne]; norm_num
        | qV u' v' => exact abfptTon_err_lV_qV φ a u u' v'
      | qV u' v' =>
        cases y with
        | root =>
          have hT : abfptTon φ a (.qV u' v') .root = 29 := by
            unfold abfptTon abfptUf; dsimp only [abfptDVal]
            simp only [hxy, or_true, ↓reduceIte]; norm_num
          have hD : abfptHardDissimOn φ (.qV u' v') .root = 30 := by
            unfold abfptHardDissimOn; simp only [hxy, ↓reduceIte]
          rw [hT, hD]; norm_num
        | pV c1 b1 =>
          rw [show abfptTon φ a (.qV u' v') (.pV c1 b1) = abfptUf φ a (.qV u' v') (.pV c1 b1) by
            unfold abfptTon; dsimp only [abfptDVal]; ring]
          rw [abfptUf_ne_root φ a hxy (by simp) (by simp)]
          unfold abfptHardDissimOn; simp only [hxy, ↓reduceIte]; split_ifs <;> norm_num
        | lV u =>
          rw [hTon_tree.2.2.1, show abfptHardDissimOn φ (.qV u' v') (.lV u) =
              abfptHardDissimOn φ (.lV u) (.qV u' v') by
                unfold abfptHardDissimOn; simp [hxy, Ne.symm hxy]]
          exact abfptTon_err_lV_qV φ a u u' v'
        | qV u2 v2 =>
          rw [show abfptTon φ a (.qV u' v') (.qV u2 v2) = -2 + abfptUf φ a (.qV u' v') (.qV u2 v2) by
            unfold abfptTon; dsimp only [abfptDVal]; ring]
          rw [abfptUf_ne_root φ a hxy (by simp) (by simp)]
          unfold abfptHardDissimOn; simp only [hxy, ↓reduceIte]; split_ifs <;> norm_num
  refine ⟨fun i j => abfptTon φ a ((abfptVertEquiv φ.length).symm i)
      ((abfptVertEquiv φ.length).symm j),
    isTreeMetric_of_equiv (abfptVertEquiv φ.length) hTon_tree, ?_⟩
  exact lInfErr_le (by norm_num) fun i j => herrOn _ _

/-- **Soundness of `abfptHardDissim` (`abfpt98_apx_soundness`):**
If `φ : GJS3SAT n` is unsatisfiable, then EVERY additive tree metric `T` on
`Fin (abfptVertCard φ.length)` incurs `ℓ_∞` error at least `7 / 6` against `abfptHardDissim φ`. -/
theorem abfpt98_apx_soundness {n : ℕ} {φ : GJS3SAT n} (hunsat : ¬ IsSat3SAT φ)
    {T : Fin (abfptVertCard φ.length) → Fin (abfptVertCard φ.length) → ℝ}
    (hT : IsTreeMetric T) :
    (7 : ℝ) / 6 ≤ lInfErr T (abfptHardDissim φ) := by
  let e := abfptVertEquiv φ.length
  let ε := lInfErr T (abfptHardDissim φ)
  let Ton (x y : AbfptVert φ.length) : ℝ := T (e x) (e y)
  have hTon_err : ∀ x y, |Ton x y - abfptHardDissimOn φ x y| ≤ ε := fun x y => by
    have h := abs_sub_le_lInfErr T (abfptHardDissim φ) (e x) (e y)
    dsimp only [abfptHardDissim] at h
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
    exact h
  let d (x : AbfptVert φ.length) : ℝ := Ton .root x - 30
  have hd_abs : ∀ x, x ≠ .root → |d x| ≤ ε := fun x hx => by
    have h := hTon_err .root x
    have hD : abfptHardDissimOn φ .root x = 30 := by
      unfold abfptHardDissimOn; simp [Ne.symm hx]
    rw [hD] at h; exact h
  let U (x y : AbfptVert φ.length) : ℝ := Ton x y - d x - d y
  have hU_ult : ∀ x y z, U x z ≤ max (U x y) (U y z) := fun x y z => by
    dsimp only [U, d, Ton]
    have h4 := hT.2 (e .root) (e y) (e x) (e z)
    rcases le_max_iff.mp h4 with h1 | h2
    · exact le_trans (by linarith) (le_max_right _ _)
    · rw [hT.1.2.2 (e y) (e x)] at h2
      exact le_trans (by linarith) (le_max_left _ _)
  -- Step A: For opposite-polarity literal copies `u, v`, the bridge vertex `qV u v` forces
  -- `4 - 3 * ε ≤ d (lV u) ∨ 4 - 3 * ε ≤ d (lV v)`.
  have hopp_lb : ∀ u v : AbfptLitCopy φ.length, isOppLit φ u v = true →
      4 - 3 * ε ≤ d (.lV u) ∨ 4 - 3 * ε ≤ d (.lV v) := by
    intro u v hopp
    have huv_ne : u ≠ v := by
      intro he; subst he; unfold isOppLit at hopp; simp at hopp
    have hult := hU_ult (.lV u) (.qV u v) (.lV v)
    have hDuv : abfptHardDissimOn φ (.lV u) (.lV v) = 40 := by
      unfold abfptHardDissimOn; simp [huv_ne, hopp]
    have hDuq : abfptHardDissimOn φ (.lV u) (.qV u v) = 36 := by
      unfold abfptHardDissimOn; simp [hopp]
    have hDqv : abfptHardDissimOn φ (.qV u v) (.lV v) = 36 := by
      unfold abfptHardDissimOn; simp [hopp]
    have hTuv := (abs_le.mp (hTon_err (.lV u) (.lV v))).1; rw [hDuv] at hTuv
    have hTuq := (abs_le.mp (hTon_err (.lV u) (.qV u v))).2; rw [hDuq] at hTuq
    have hTqv := (abs_le.mp (hTon_err (.qV u v) (.lV v))).2; rw [hDqv] at hTqv
    have hdq := (abs_le.mp (hd_abs (.qV u v) (by simp))).1
    dsimp only [U] at hult
    rcases le_max_iff.mp hult with h1 | h2
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  -- Step B: Extract truth assignment `a` where every false literal copy has `4 - 3 * ε ≤ d (lV u)`.
  classical
  let a : Fin n → Bool := fun x =>
    decide (∃ u : AbfptLitCopy φ.length,
      (clauseLit φ u.1 u.2.2).var = x ∧ (clauseLit φ u.1 u.2.2).neg = false ∧
        d (.lV u) < 4 - 3 * ε)
  have hfalse_lb : ∀ u : AbfptLitCopy φ.length,
      evalGJS2Lit a (clauseLit φ u.1 u.2.2) = false → 4 - 3 * ε ≤ d (.lV u) := by
    intro u huf
    unfold evalGJS2Lit at huf
    cases hneg : (clauseLit φ u.1 u.2.2).neg
    · rw [hneg] at huf; simp only [Bool.false_eq_true, ↓reduceIte] at huf
      by_contra hlt
      have hlt' : d (.lV u) < 4 - 3 * ε := lt_of_not_ge hlt
      have htrue : a (clauseLit φ u.1 u.2.2).var = true :=
        decide_eq_true ⟨u, rfl, hneg, hlt'⟩
      rw [htrue] at huf; cases huf
    · rw [hneg] at huf; simp only [↓reduceIte, Bool.not_eq_false'] at huf
      obtain ⟨w, hwv, hwn, hwd⟩ := of_decide_eq_true huf
      have hopp : isOppLit φ w u = true := by
        unfold isOppLit; simp [hwv, hwn, hneg]
      rcases hopp_lb w u hopp with h1 | h2
      · linarith
      · exact h2
  -- Step C: Since `φ` is unsatisfiable, some clause `c` is falsified by `a`; its minimum `pV` vertex
  -- `b0` plus the 6-edge hypercube path `b0 → flipCubeAll b0` forces `6 * ε ≥ 7`.
  have hex_false : ∃ c : Fin φ.length, evalGJS3Clause a (φ[c.val]'c.isLt) = false := by
    by_contra hall
    apply hunsat; refine ⟨a, fun cl hcl => ?_⟩
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hcl
    cases he : evalGJS3Clause a (φ[idx]'hidx)
    · exact absurd ⟨⟨idx, hidx⟩, he⟩ hall
    · rfl
  rcases hex_false with ⟨c, hc_false⟩
  have hlit_false : ∀ k : Fin 3, evalGJS2Lit a (clauseLit φ c k) = false := by
    intro k
    unfold evalGJS3Clause at hc_false
    simp only [Bool.or_eq_false_iff] at hc_false
    fin_cases k
    · exact hc_false.1.1
    · exact hc_false.1.2
    · exact hc_false.2
  -- Pick `b0 : Fin 8` minimizing `b ↦ d (pV c b)`.
  obtain ⟨b0, _, hb0_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 8))
    (fun b => d (.pV c b)) (Finset.univ_nonempty)
  let b1 := flipCubeBit 0 b0
  let b2 := flipCubeBit 1 b1
  let b3 := flipCubeBit 2 b2
  have hb3_eq : b3 = flipCubeAll b0 := flipCubeAll_eq_three b0
  -- Upper bound `34 + 4 * ε - d (pV c b0)` for any hypercube edge `(pV c b, lV (c, b', k))`.
  have hedge_ub : ∀ (b b' : Fin 8) (k : Fin 3),
      (b = b' ∨ b = flipCubeBit k b') →
      U (.pV c b) (.lV (c, b', k)) ≤ 34 + 4 * ε - d (.pV c b0) ∧
      U (.lV (c, b', k)) (.pV c b) ≤ 34 + 4 * ε - d (.pV c b0) := by
    intro b b' k hor
    have hD1 : abfptHardDissimOn φ (.pV c b) (.lV (c, b', k)) = 38 := by
      unfold abfptHardDissimOn; simp [hor]
    have hD2 : abfptHardDissimOn φ (.lV (c, b', k)) (.pV c b) = 38 := by
      unfold abfptHardDissimOn; simp [hor]
    have hT1 := (abs_le.mp (hTon_err (.pV c b) (.lV (c, b', k)))).2; rw [hD1] at hT1
    have hT2 := (abs_le.mp (hTon_err (.lV (c, b', k)) (.pV c b))).2; rw [hD2] at hT2
    have hdp : d (.pV c b0) ≤ d (.pV c b) := hb0_min b (Finset.mem_univ b)
    have hdl : 4 - 3 * ε ≤ d (.lV (c, b', k)) := hfalse_lb (c, b', k) (hlit_false k)
    dsimp only [U]
    constructor <;> linarith
  have he1 := (hedge_ub b0 b0 0 (Or.inl rfl)).1
  have he2 := (hedge_ub b1 b0 0 (Or.inr rfl)).2
  have he3 := (hedge_ub b1 b1 1 (Or.inl rfl)).1
  have he4 := (hedge_ub b2 b1 1 (Or.inr rfl)).2
  have he5 := (hedge_ub b2 b2 2 (Or.inl rfl)).1
  have he6 := (hedge_ub b3 b2 2 (Or.inr rfl)).2
  -- Chain `hU_ult` along the 6-edge path `pV c b0 → lV → pV c b1 → lV → pV c b2 → lV → pV c b3`.
  have hpath1 : U (.pV c b0) (.pV c b1) ≤ 34 + 4 * ε - d (.pV c b0) :=
    le_trans (hU_ult _ (.lV (c, b0, 0)) _) (max_le he1 he2)
  have hpath2 : U (.pV c b1) (.pV c b2) ≤ 34 + 4 * ε - d (.pV c b0) :=
    le_trans (hU_ult _ (.lV (c, b1, 1)) _) (max_le he3 he4)
  have hpath3 : U (.pV c b2) (.pV c b3) ≤ 34 + 4 * ε - d (.pV c b0) :=
    le_trans (hU_ult _ (.lV (c, b2, 2)) _) (max_le he5 he6)
  have hpath_all : U (.pV c b0) (.pV c b3) ≤ 34 + 4 * ε - d (.pV c b0) :=
    le_trans (hU_ult _ (.pV c b2) _)
      (max_le (le_trans (hU_ult _ (.pV c b1) _) (max_le hpath1 hpath2)) hpath3)
  -- Lower bound on the antipodal pair `(pV c b0, pV c b3)` (`D = 41`).
  have hb03_ne : b0 ≠ b3 := by
    rw [hb3_eq]; intro he
    have := getCubeBit_flipAll 0 b0; rw [← he] at this; exact this rfl
  have hD03 : abfptHardDissimOn φ (.pV c b0) (.pV c b3) = 41 := by
    have hne : (AbfptVert.pV c b0) ≠ AbfptVert.pV c b3 := fun h => hb03_ne (by injection h)
    unfold abfptHardDissimOn
    simp only [hne, ↓reduceIte]
    simp [hb3_eq]
  have hT03 := (abs_le.mp (hTon_err (.pV c b0) (.pV c b3))).1; rw [hD03] at hT03
  have hd3 := (abs_le.mp (hd_abs (.pV c b3) (by simp))).2
  dsimp only [U] at hpath_all
  linarith

/-- **Agarwala–Bafna–Farach–Paterson–Thorup (1998) `APX`-Hardness Gap (`abfpt98_apx_hardness_gap`,
`doi:10.1137/S0097539795296334`):**
For every `3-SAT` instance `φ`, the polynomial-size strict positive metric `abfptHardDissim φ`
separates satisfiable instances (`OPT_{tree, ∞} ≤ 1`) from unsatisfiable instances
(`OPT_{tree, ∞} ≥ 7 / 6 > 9 / 8`), proving `NP`-hardness of approximating `ℓ_∞` additive
tree-metric fitting within any factor `< 7 / 6` (a fortiori `< 9 / 8`). -/
theorem abfpt98_apx_hardness_gap {n : ℕ} (φ : GJS3SAT n) :
    (IsSymmetricDissim (abfptHardDissim φ) ∧
      (∀ i j, i ≠ j → 0 < abfptHardDissim φ i j) ∧
      (∀ i j k, abfptHardDissim φ i k ≤ abfptHardDissim φ i j + abfptHardDissim φ j k)) ∧
    ((9 : ℝ) / 8 < 7 / 6) ∧
    (IsSat3SAT φ → ∃ T, IsTreeMetric T ∧ lInfErr T (abfptHardDissim φ) ≤ 1) ∧
    (¬ IsSat3SAT φ → ∀ T, IsTreeMetric T → (7 : ℝ) / 6 ≤ lInfErr T (abfptHardDissim φ)) :=
  ⟨abfptHardDissim_isMetric φ, by norm_num, abfpt98_apx_completeness,
   fun hu _ hT => abfpt98_apx_soundness hu hT⟩

end PNP.ABFPT98AdditiveTreeLInf3ApproxAPXCore
