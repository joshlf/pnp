/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KRWBlockCompositionCore
import Mathlib.Data.Rat.Lemmas

/-!
# Finite-Domain Rectangular Deficiency (`D_∞`), Predictability Calculus, & Protocol Splitting

This module formalizes finite-domain rectangular min-entropy deficiency, exact rational
density ratios, protocol-tree split conservation, and product-domain block predictability
over `PNP.KRWBlockCompositionCore` (`CommProtocol`, `DeMorganFormula`, `blockSlice`, `blockCoord`),
using elementary finite combinatorics in `Nat` and `ℚ`:

1. **Finite-Domain Density & Min-Entropy Deficiency (`Section 1`):**
   - Defines exact rational densities `setDensity`, `rectDensity` and exact integer
     deficiency `HasDeficiencyAtMost U A d` (`|U| ≤ 2^d · |A|`), computable `deficiencyCeil`,
     and rectangular deficiency `HasRectDeficiencyAtMost UX UY A B d`.
   - Proves exact equivalences between `HasDeficiencyAtMost`, `deficiencyCeil`, and `ℚ` density
     lower bounds (`hasDeficiencyAtMost_iff_deficiencyCeil_le`,
     `hasDeficiencyAtMost_iff_rat_density`), additivity on product rectangles
     (`hasRectDeficiency_of_factors`), and projection monotonicity (`hasDeficiency_image_le`).
2. **Protocol Leaf-Rectangle Splitting & Deficiency Conservation (`Section 2`):**
   - Defines `leafRects p A B` and `rectWeight w A B`, proving exact area, rational-density,
     and fooling-weight conservation across every `CommProtocol X Y Out` tree
     (`sum_leafRects_area`, `sum_leafRects_rectDensity`, `sum_leafRects_rectWeight`).
   - Proves the **Protocol Split / Deficiency Conservation Lemma**: at every Alice or Bob step,
     the heavier child loses at most a factor of `2` in density (`+1` bit of deficiency),
     yielding the full-tree heavier-leaf theorem (`exists_leafRect_depth_deficiency`) and
     general **Rectangle-Density / Fooling-Distribution Depth Lower Bounds**
     (`commProtocol_leafCount_ge_of_leafWeight_le`,
     `commProtocol_depth_ge_of_rectangle_density`, `commProtocol_depth_ge_of_rat_density`).
3. **Predictability & Product-Domain Deficiency Tracking (`Section 3`):**
   - Defines `bitBias`, `bitPredictability`, coordinate-fixation deficiency lower bounds
     (`coord_subset_determined_deficiency_lb`), and block-wise projections/fibers
     (`maskRow`, `singleBlockProj`, `dropBlockProj`, `rowFiber`, `colFiber`, `projBlocks`).
   - Proves marginal deficiency preservation (`deficiency_dropBlockProj_le`,
     `deficiency_singleBlockProj_le`, `deficiency_projBlocks_le`), the **Conditioning on a
     `c`-Predictable Block Lemma** (`conditioning_reduces_deficiency_of_predictable_block`),
     and **Product-Domain Sub-Additivity / Dense-Fiber Extraction**
     (`product_domain_deficiency_subadditive`, `exists_dense_colFiber_of_deficiency`).

## Literature Attribution & Prior Art

- Gavinsky, Meir, Weinstein, & Wigderson (*STOC* 2014 / *SIAM J. Comput.* 46(1):114–131, 2018)
  introduced rectangular deficiency `D_∞` and block-predictability conditioning for `R_f ⋄ U_n`.
- Dinur & Meir (*CCC* 2016 / *Theory Comput.* 14(1):1–28, 2018) and Meir (*STOC* 2020 /
  *SIAM J. Comput.* 2023) developed top-down deficiency/predictability tracking for `KRW`
  composition.
- Independent Lean prior art: `cslib-frontier` (`Computability/Circuit/Boolean/KarchmerWigderson.lean`)
  formalizes basic Karchmer–Wigderson depth duality; the deficiency, predictability, and
  protocol-conservation calculus here is tailored directly to `PNP.KRWBlockCompositionCore`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.PredictabilityAndDeficiencyCore

open PNP.FiniteSearch (Assignment)
open PNP.MonotoneKWAndRazborovBarrier (allAssignments)
open PNP.KRWBlockCompositionCore

/-! ## Section 1: Finite-Domain Density & Min-Entropy Deficiency (`D_∞`) -/

/-- Exact rational density `|A| / |U|` of a finite set `A` relative to universe `U` (`0` when `|U| = 0`). -/
def setDensity {α : Type*} (A U : Finset α) : ℚ :=
  if U.card = 0 then 0 else (A.card : ℚ) / (U.card : ℚ)

/-- Exact rational rectangle density `(|A| / |UX|) * (|B| / |UY|)` of `A × B` inside `UX × UY`. -/
def rectDensity {α β : Type*} (A : Finset α) (B : Finset β)
    (UX : Finset α) (UY : Finset β) : ℚ :=
  setDensity A UX * setDensity B UY

/-- Non-negativity of `setDensity`. -/
theorem setDensity_nonneg {α : Type*} (A U : Finset α) : 0 ≤ setDensity A U := by
  dsimp only [setDensity]
  split_ifs
  · exact le_rfl
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Non-negativity of `rectDensity`. -/
theorem rectDensity_nonneg {α β : Type*} (A : Finset α) (B : Finset β)
    (UX : Finset α) (UY : Finset β) : 0 ≤ rectDensity A B UX UY :=
  mul_nonneg (setDensity_nonneg A UX) (setDensity_nonneg B UY)

/-- `setDensity A U ≤ 1` whenever `A ⊆ U`. -/
theorem setDensity_le_one_of_subset {α : Type*} {A U : Finset α} (hAU : A ⊆ U) :
    setDensity A U ≤ 1 := by
  dsimp only [setDensity]
  split_ifs with h0
  · exact zero_le_one
  · have hpos : (0 : ℚ) < (U.card : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    have hle : (A.card : ℚ) ≤ (U.card : ℚ) := Nat.cast_le.mpr (Finset.card_le_card hAU)
    exact (div_le_iff₀ hpos).mpr (by simpa only [one_mul] using hle)

/-- `rectDensity A B UX UY ≤ 1` whenever `A ⊆ UX` and `B ⊆ UY`. -/
theorem rectDensity_le_one_of_subset {α β : Type*} {A UX : Finset α} {B UY : Finset β}
    (hA : A ⊆ UX) (hB : B ⊆ UY) : rectDensity A B UX UY ≤ 1 := by
  have h1 := setDensity_le_one_of_subset hA
  have h2 := setDensity_le_one_of_subset hB
  have h2nn := setDensity_nonneg B UY
  calc
    setDensity A UX * setDensity B UY ≤ 1 * setDensity B UY := mul_le_mul_of_nonneg_right h1 h2nn
    _ = setDensity B UY := one_mul _
    _ ≤ 1 := h2

/-- Additivity of `setDensity` across a disjoint partition `A = A₀ ∪ A₁`. -/
theorem setDensity_disj_union {α : Type*} [DecidableEq α] {A₀ A₁ U : Finset α}
    (hdisj : Disjoint A₀ A₁) :
    setDensity (A₀ ∪ A₁) U = setDensity A₀ U + setDensity A₁ U := by
  dsimp only [setDensity]
  split_ifs
  · simp
  · rw [Finset.card_union_of_disjoint hdisj, Nat.cast_add, add_div]

/-- Additivity of `rectDensity` across a left disjoint split `A = A₀ ∪ A₁`. -/
theorem rectDensity_split_left {α β : Type*} [DecidableEq α] {A₀ A₁ UX : Finset α}
    (B UY : Finset β) (hdisj : Disjoint A₀ A₁) :
    rectDensity (A₀ ∪ A₁) B UX UY = rectDensity A₀ B UX UY + rectDensity A₁ B UX UY := by
  dsimp only [rectDensity]
  rw [setDensity_disj_union hdisj, add_mul]

/-- Additivity of `rectDensity` across a right disjoint split `B = B₀ ∪ B₁`. -/
theorem rectDensity_split_right {α β : Type*} [DecidableEq β] (A UX : Finset α)
    {B₀ B₁ UY : Finset β} (hdisj : Disjoint B₀ B₁) :
    rectDensity A (B₀ ∪ B₁) UX UY = rectDensity A B₀ UX UY + rectDensity A B₁ UX UY := by
  dsimp only [rectDensity]
  rw [setDensity_disj_union hdisj, mul_add]

/-- Min-entropy deficiency upper bound `D_∞(A ‖ U) ≤ d`, expressed in exact `Nat` form
`|U| ≤ 2 ^ d * |A|`. -/
def HasDeficiencyAtMost {α : Type*} (U A : Finset α) (d : Nat) : Prop :=
  U.card ≤ 2 ^ d * A.card

/-- Computable integer ceiling `⌈log₂(|U| / |A|)⌉` of the min-entropy deficiency `D_∞(A ‖ U)`
(returning `|U|` when `|A| = 0`). -/
def deficiencyCeil {α : Type*} (U A : Finset α) : Nat :=
  if A.card = 0 then U.card else Nat.clog 2 ((U.card + A.card - 1) / A.card)

private theorem le_mul_iff_ceil_div_le {u a m : Nat} (ha : 0 < a) :
    u ≤ m * a ↔ (u + a - 1) / a ≤ m := by
  have hdiv : u = (u / a) * a + u % a := by
    simpa [Nat.mul_comm] using (Nat.div_add_mod u a).symm
  have hmod : u % a < a := Nat.mod_lt u ha
  rcases Nat.eq_zero_or_pos (u % a) with hr0 | hrpos
  · have hq : (u + a - 1) / a = u / a := by
      let q := u / a
      have hdiv_q : u = a * q + u % a := by
        simpa [q, Nat.mul_comm] using hdiv
      have hu_eq : u = a * q := by rw [hdiv_q, hr0, Nat.add_zero]
      have hnum : u + a - 1 = a * q + (a - 1) := by
        rw [hu_eq, Nat.add_sub_assoc ha]
      rw [hnum, Nat.mul_add_div ha, Nat.div_eq_of_lt (by omega), Nat.add_zero]
    rw [hq]
    constructor
    · intro hle
      have hu_eq : u = (u / a) * a := by omega
      rw [hu_eq] at hle
      exact Nat.le_of_mul_le_mul_right hle ha
    · intro hle
      have hu_eq : u = (u / a) * a := by omega
      rw [hu_eq]
      exact Nat.mul_le_mul_right a hle
  · have hq : (u + a - 1) / a = u / a + 1 := by
      let q := u / a
      let r := u % a
      have hdiv_q : u = a * q + r := by
        simpa [q, r, Nat.mul_comm] using hdiv
      have hnum : u + a - 1 = a * (q + 1) + (r - 1) := by
        have hstep : a * q + r + a - 1 = a * q + a + (r - 1) := by omega
        rw [hdiv_q, hstep, Nat.mul_add, Nat.mul_one]
      rw [hnum, Nat.mul_add_div ha, Nat.div_eq_of_lt (by omega), Nat.add_zero]
    rw [hq]
    constructor
    · intro hle
      by_contra hgt
      have hle_m : m ≤ u / a := by omega
      have : m * a ≤ (u / a) * a := Nat.mul_le_mul_right a hle_m
      omega
    · intro hle
      calc
        u = (u / a) * a + u % a := hdiv
        _ ≤ (u / a) * a + a := by omega
        _ = (u / a + 1) * a := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ m * a := Nat.mul_le_mul_right a hle

/-- Exact equivalence between `HasDeficiencyAtMost U A d` and `deficiencyCeil U A ≤ d`
whenever `A` is non-empty (`0 < A.card`). -/
theorem hasDeficiencyAtMost_iff_deficiencyCeil_le {α : Type*} {U A : Finset α}
    (hA : 0 < A.card) (d : Nat) :
    HasDeficiencyAtMost U A d ↔ deficiencyCeil U A ≤ d := by
  have hne : A.card ≠ 0 := Nat.ne_of_gt hA
  dsimp only [HasDeficiencyAtMost, deficiencyCeil]
  simp only [hne, ↓reduceIte]
  rw [le_mul_iff_ceil_div_le hA, Nat.clog_le_iff_le_pow (by decide : 1 < 2)]

/-- Exact equivalence between `HasDeficiencyAtMost U A d` and rational density lower bound
`(1 : ℚ) / 2 ^ d ≤ setDensity A U` whenever `0 < U.card`. -/
theorem hasDeficiencyAtMost_iff_rat_density {α : Type*} {U A : Finset α}
    (hU : 0 < U.card) (d : Nat) :
    HasDeficiencyAtMost U A d ↔ (1 : ℚ) / (2 ^ d : ℚ) ≤ setDensity A U := by
  have hU0 : U.card ≠ 0 := Nat.ne_of_gt hU
  have hUq : (0 : ℚ) < (U.card : ℚ) := Nat.cast_pos.mpr hU
  have h2q : (0 : ℚ) < (2 : ℚ) ^ d := pow_pos (by norm_num) d
  dsimp only [HasDeficiencyAtMost, setDensity]
  simp only [hU0, ↓reduceIte]
  rw [div_le_div_iff₀ h2q hUq, one_mul]
  norm_cast
  constructor <;> intro h <;> simpa [Nat.mul_comm] using h

/-- Monotonicity of `HasDeficiencyAtMost` in the deficiency bound `d`. -/
theorem HasDeficiencyAtMost.mono {α : Type*} {U A : Finset α} {d₁ d₂ : Nat}
    (h : HasDeficiencyAtMost U A d₁) (hd : d₁ ≤ d₂) : HasDeficiencyAtMost U A d₂ :=
  Nat.le_trans h (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hd))

/-- Superset monotonicity: enlarging `A` to `A'` cannot increase deficiency. -/
theorem HasDeficiencyAtMost.subset_mono {α : Type*} {U A A' : Finset α} {d : Nat}
    (h : HasDeficiencyAtMost U A d) (hsub : A ⊆ A') : HasDeficiencyAtMost U A' d :=
  Nat.le_trans h (Nat.mul_le_mul_left _ (Finset.card_le_card hsub))

/-- Rectangular min-entropy deficiency upper bound `D_∞(A × B ‖ UX × UY) ≤ d`:
`|UX| · |UY| ≤ 2 ^ d · (|A| · |B|)`. -/
def HasRectDeficiencyAtMost {α β : Type*} (UX : Finset α) (UY : Finset β)
    (A : Finset α) (B : Finset β) (d : Nat) : Prop :=
  UX.card * UY.card ≤ 2 ^ d * (A.card * B.card)

/-- Additivity of deficiency on product rectangles: if `D_∞(A ‖ UX) ≤ dA` and `D_∞(B ‖ UY) ≤ dB`,
then `D_∞(A × B ‖ UX × UY) ≤ dA + dB`. -/
theorem hasRectDeficiency_of_factors {α β : Type*} {UX A : Finset α} {UY B : Finset β}
    {dA dB : Nat} (hA : HasDeficiencyAtMost UX A dA) (hB : HasDeficiencyAtMost UY B dB) :
    HasRectDeficiencyAtMost UX UY A B (dA + dB) := by
  dsimp only [HasRectDeficiencyAtMost]
  calc
    UX.card * UY.card ≤ (2 ^ dA * A.card) * (2 ^ dB * B.card) := Nat.mul_le_mul hA hB
    _ = 2 ^ (dA + dB) * (A.card * B.card) := by
        rw [Nat.pow_add]
        ring

/-- Equivalence between `HasRectDeficiencyAtMost` and rational `rectDensity` lower bound when both
universes are non-empty. -/
theorem hasRectDeficiencyAtMost_iff_rat_density {α β : Type*} {UX A : Finset α}
    {UY B : Finset β} (hUX : 0 < UX.card) (hUY : 0 < UY.card) (d : Nat) :
    HasRectDeficiencyAtMost UX UY A B d ↔ (1 : ℚ) / (2 ^ d : ℚ) ≤ rectDensity A B UX UY := by
  have hUX0 : UX.card ≠ 0 := Nat.ne_of_gt hUX
  have hUY0 : UY.card ≠ 0 := Nat.ne_of_gt hUY
  have hUXq : (0 : ℚ) < (UX.card : ℚ) := Nat.cast_pos.mpr hUX
  have hUYq : (0 : ℚ) < (UY.card : ℚ) := Nat.cast_pos.mpr hUY
  have hprod_pos : (0 : ℚ) < (UX.card : ℚ) * (UY.card : ℚ) := mul_pos hUXq hUYq
  have h2q : (0 : ℚ) < (2 : ℚ) ^ d := pow_pos (by norm_num) d
  dsimp only [HasRectDeficiencyAtMost, rectDensity, setDensity]
  simp only [hUX0, hUY0, ↓reduceIte]
  rw [div_mul_div_comm, div_le_div_iff₀ h2q hprod_pos, one_mul]
  norm_cast
  constructor <;> intro h <;> simpa [Nat.mul_comm, Nat.mul_assoc] using h

/-- Projection monotonicity for deficiency: if `π : α → β` has fiber size at most `F` on `A`
and `|U| ≤ F · |V|`, then `HasDeficiencyAtMost U A d` implies `HasDeficiencyAtMost V (A.image π) d`
whenever `0 < F`. -/
theorem hasDeficiency_image_le {α β : Type*} [DecidableEq α] [DecidableEq β] (π : α → β)
    {U A : Finset α} {V : Finset β} {F d : Nat} (hF : 0 < F)
    (hUV : F * V.card ≤ U.card)
    (hfiber : ∀ y ∈ A.image π, (A.filter (fun x => π x = y)).card ≤ F)
    (hdef : HasDeficiencyAtMost U A d) :
    HasDeficiencyAtMost V (A.image π) d := by
  have hA_le : A.card ≤ (A.image π).card * F := by
    have hpart : A.card = ∑ y ∈ A.image π, (A.filter (fun x => π x = y)).card := by
      have hbi : A = (A.image π).biUnion (fun y => A.filter (fun x => π x = y)) := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
        constructor
        · intro hx
          exact ⟨π x, ⟨x, hx, rfl⟩, hx, rfl⟩
        · rintro ⟨_, _, hx, _⟩
          exact hx
      have hdisj : Set.PairwiseDisjoint (A.image π : Set β)
          (fun y => A.filter (fun x => π x = y)) := by
        intro y₁ _ y₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        have h1 := (Finset.mem_filter.mp hx₁).2
        have h2 := (Finset.mem_filter.mp hx₂).2
        exact hne (h1.symm.trans h2)
      conv_lhs => rw [hbi]
      exact Finset.card_biUnion hdisj
    rw [hpart]
    calc
      ∑ y ∈ A.image π, (A.filter (fun x => π x = y)).card
          ≤ ∑ _y ∈ A.image π, F := Finset.sum_le_sum hfiber
      _ = (A.image π).card * F := by simp
  have hmul : F * V.card ≤ F * (2 ^ d * (A.image π).card) := by
    calc
      F * V.card ≤ U.card := hUV
      _ ≤ 2 ^ d * A.card := hdef
      _ ≤ 2 ^ d * ((A.image π).card * F) := Nat.mul_le_mul_left _ hA_le
      _ = F * (2 ^ d * (A.image π).card) := by ring
  exact Nat.le_of_mul_le_mul_left hmul hF

/-! ## Section 2: Protocol Leaf-Rectangle Splitting & Deficiency Conservation -/

/-- Choice-free list of `(output, A_leaf, B_leaf)` leaf rectangles induced by running
protocol `p` on input rectangle `A × B`. -/
def leafRects {X Y Out : Type} :
    CommProtocol X Y Out → Finset X → Finset Y → List (Out × Finset X × Finset Y)
  | .leaf o, A, B => [(o, A, B)]
  | .alice bit l r, A, B =>
      leafRects l (A.filter (fun x => !bit x)) B ++ leafRects r (A.filter (fun x => bit x)) B
  | .bob bit l r, A, B =>
      leafRects l A (B.filter (fun y => !bit y)) ++ leafRects r A (B.filter (fun y => bit y))

/-- `(leafRects p A B).length = p.leafCount`. -/
theorem leafRects_length {X Y Out : Type} (p : CommProtocol X Y Out)
    (A : Finset X) (B : Finset Y) :
    (leafRects p A B).length = p.leafCount := by
  induction p generalizing A B with
  | leaf _ => rfl
  | alice _ l r ihl ihr =>
      simp only [leafRects, List.length_append, CommProtocol.leafCount, ihl, ihr]
  | bob _ l r ihl ihr =>
      simp only [leafRects, List.length_append, CommProtocol.leafCount, ihl, ihr]

private theorem card_filter_not_add_card_filter {α : Type*} (S : Finset α) (f : α → Bool) :
    (S.filter (fun x => !f x)).card + (S.filter (fun x => f x)).card = S.card := by
  have hnot : S.filter (fun x => !f x) = S.filter (fun x => ¬ (f x = true)) := by
    ext x
    simp
  rw [hnot, Nat.add_comm]
  exact Finset.card_filter_add_card_filter_not (p := fun x => f x = true)

/-- **Exact Rectangle Area Conservation:** the areas of the leaf rectangles in `leafRects p A B`
sum identically to `A.card * B.card`. -/
theorem sum_leafRects_area {X Y Out : Type} (p : CommProtocol X Y Out)
    (A : Finset X) (B : Finset Y) :
    ((leafRects p A B).map (fun r => r.2.1.card * r.2.2.card)).sum = A.card * B.card := by
  induction p generalizing A B with
  | leaf _ =>
      simp [leafRects]
  | alice bit l r ihl ihr =>
      simp only [leafRects, List.map_append, List.sum_append, ihl, ihr, ← Nat.add_mul]
      rw [card_filter_not_add_card_filter]
  | bob bit l r ihl ihr =>
      simp only [leafRects, List.map_append, List.sum_append, ihl, ihr, ← Nat.mul_add]
      rw [card_filter_not_add_card_filter]

/-- **Exact Rational Density Conservation:** the `rectDensity` values of all leaf rectangles in
`leafRects p A B` sum identically to `rectDensity A B UX UY`. -/
theorem sum_leafRects_rectDensity {X Y Out : Type} [DecidableEq X] [DecidableEq Y]
    (p : CommProtocol X Y Out) (A UX : Finset X) (B UY : Finset Y) :
    ((leafRects p A B).map (fun r => rectDensity r.2.1 r.2.2 UX UY)).sum =
      rectDensity A B UX UY := by
  induction p generalizing A B with
  | leaf _ =>
      simp [leafRects]
  | alice bit l r ihl ihr =>
      simp only [leafRects, List.map_append, List.sum_append, ihl, ihr]
      have hdisj : Disjoint (A.filter (fun x => !bit x)) (A.filter (fun x => bit x)) := by
        rw [Finset.disjoint_left]
        intro x h1 h2
        have hb1 := (Finset.mem_filter.mp h1).2
        have hb2 := (Finset.mem_filter.mp h2).2
        simp [hb2] at hb1
      have hpart : A.filter (fun x => !bit x) ∪ A.filter (fun x => bit x) = A := by
        ext x
        simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
        · intro hx
          cases hbx : bit x <;> simp [hx, hbx]
      have hdens := rectDensity_split_left (UX := UX) B UY hdisj
      rw [hpart] at hdens
      exact hdens.symm
  | bob bit l r ihl ihr =>
      simp only [leafRects, List.map_append, List.sum_append, ihl, ihr]
      have hdisj : Disjoint (B.filter (fun y => !bit y)) (B.filter (fun y => bit y)) := by
        rw [Finset.disjoint_left]
        intro y h1 h2
        have hb1 := (Finset.mem_filter.mp h1).2
        have hb2 := (Finset.mem_filter.mp h2).2
        simp [hb2] at hb1
      have hpart : B.filter (fun y => !bit y) ∪ B.filter (fun y => bit y) = B := by
        ext y
        simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
        · intro hy
          cases hby : bit y <;> simp [hy, hby]
      have hdens := rectDensity_split_right (UY := UY) A UX hdisj
      rw [hpart] at hdens
      exact hdens.symm

/-- Total non-negative weight of rectangle `A × B` under pair weight function `w : X → Y → Nat`. -/
def rectWeight {X Y : Type} (w : X → Y → Nat) (A : Finset X) (B : Finset Y) : Nat :=
  ∑ x ∈ A, ∑ y ∈ B, w x y

private theorem sum_filter_not_add_sum_filter {α : Type*} (S : Finset α)
    (f : α → Bool) (g : α → Nat) :
    (∑ x ∈ S.filter (fun x => !f x), g x) + (∑ x ∈ S.filter (fun x => f x), g x) =
      ∑ x ∈ S, g x := by
  have hnot : S.filter (fun x => !f x) = S.filter (fun x => ¬ (f x = true)) := by
    ext x
    simp
  rw [hnot, Nat.add_comm]
  exact Finset.sum_filter_add_sum_filter_not S (fun x => f x = true) g

/-- **Fooling-Distribution Weight Conservation:** `rectWeight w` is preserved identically across
every leaf partition `leafRects p A B`. -/
theorem sum_leafRects_rectWeight {X Y Out : Type} (w : X → Y → Nat)
    (p : CommProtocol X Y Out) (A : Finset X) (B : Finset Y) :
    ((leafRects p A B).map (fun r => rectWeight w r.2.1 r.2.2)).sum = rectWeight w A B := by
  induction p generalizing A B with
  | leaf _ =>
      simp [leafRects]
  | alice bit l r ihl ihr =>
      simp only [leafRects, List.map_append, List.sum_append]
      rw [ihl, ihr]
      dsimp only [rectWeight]
      exact sum_filter_not_add_sum_filter A bit (fun x => ∑ y ∈ B, w x y)
  | bob bit l r ihl ihr =>
      simp only [leafRects, List.map_append, List.sum_append]
      rw [ihl, ihr]
      dsimp only [rectWeight]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      exact sum_filter_not_add_sum_filter B bit (w x)

/-- Soundness of `leafRects`: every pair `(x, y) ∈ A' × B'` in any leaf `(o, A', B') ∈ leafRects p A B`
belongs to `A × B` and produces output `p.run x y = o`. -/
theorem leafRects_mem_spec {X Y Out : Type} :
    ∀ (p : CommProtocol X Y Out) {A : Finset X} {B : Finset Y}
      {o : Out} {A' : Finset X} {B' : Finset Y},
      (o, A', B') ∈ leafRects p A B →
      A' ⊆ A ∧ B' ⊆ B ∧ ∀ x ∈ A', ∀ y ∈ B', p.run x y = o
  | .leaf o₀, A, B, o, A', B', hmem => by
      simp only [leafRects, List.mem_singleton] at hmem
      cases hmem
      exact ⟨Finset.Subset.rfl, Finset.Subset.rfl, fun _ _ _ _ => rfl⟩
  | .alice bit l r, A, B, o, A', B', hmem => by
      dsimp only [leafRects] at hmem
      rcases List.mem_append.mp hmem with hL | hR
      · obtain ⟨hA', hB', hrun⟩ := leafRects_mem_spec l hL
        refine ⟨hA'.trans (Finset.filter_subset _ _), hB', fun x hx y hy => ?_⟩
        have hbx : bit x = false := by
          have hb := (Finset.mem_filter.mp (hA' hx)).2
          cases h : bit x <;> simp_all
        dsimp only [CommProtocol.run]
        simp only [hbx, Bool.false_eq_true, ↓reduceIte]
        exact hrun x hx y hy
      · obtain ⟨hA', hB', hrun⟩ := leafRects_mem_spec r hR
        refine ⟨hA'.trans (Finset.filter_subset _ _), hB', fun x hx y hy => ?_⟩
        have hbx : bit x = true := (Finset.mem_filter.mp (hA' hx)).2
        dsimp only [CommProtocol.run]
        simp only [hbx, ↓reduceIte]
        exact hrun x hx y hy
  | .bob bit l r, A, B, o, A', B', hmem => by
      dsimp only [leafRects] at hmem
      rcases List.mem_append.mp hmem with hL | hR
      · obtain ⟨hA', hB', hrun⟩ := leafRects_mem_spec l hL
        refine ⟨hA', hB'.trans (Finset.filter_subset _ _), fun x hx y hy => ?_⟩
        have hby : bit y = false := by
          have hb := (Finset.mem_filter.mp (hB' hy)).2
          cases h : bit y <;> simp_all
        dsimp only [CommProtocol.run]
        simp only [hby, Bool.false_eq_true, ↓reduceIte]
        exact hrun x hx y hy
      · obtain ⟨hA', hB', hrun⟩ := leafRects_mem_spec r hR
        refine ⟨hA', hB'.trans (Finset.filter_subset _ _), fun x hx y hy => ?_⟩
        have hby : bit y = true := (Finset.mem_filter.mp (hB' hy)).2
        dsimp only [CommProtocol.run]
        simp only [hby, ↓reduceIte]
        exact hrun x hx y hy

/-- Completeness of `leafRects`: every `(x, y) ∈ A × B` lies in some leaf rectangle `(o, A', B')`
of `leafRects p A B` with `o = p.run x y`. -/
theorem exists_leafRect_of_mem {X Y Out : Type} :
    ∀ (p : CommProtocol X Y Out) {A : Finset X} {B : Finset Y} {x : X} {y : Y},
      x ∈ A → y ∈ B →
      ∃ r ∈ leafRects p A B, x ∈ r.2.1 ∧ y ∈ r.2.2 ∧ p.run x y = r.1
  | .leaf o, _, _, x, y, hx, hy =>
      ⟨(o, _, _), List.mem_singleton_self _, hx, hy, rfl⟩
  | .alice bit l r, A, B, x, y, hx, hy => by
      dsimp only [leafRects, CommProtocol.run]
      cases hbx : bit x with
      | false =>
          have hxF : x ∈ A.filter (fun x => !bit x) :=
            Finset.mem_filter.mpr ⟨hx, by simp [hbx]⟩
          obtain ⟨leaf, hmem, hxL, hyL, hrun⟩ := exists_leafRect_of_mem l hxF hy
          exact ⟨leaf, List.mem_append_left _ hmem, hxL, hyL, by simpa [hbx] using hrun⟩
      | true =>
          have hxT : x ∈ A.filter (fun x => bit x) :=
            Finset.mem_filter.mpr ⟨hx, hbx⟩
          obtain ⟨leaf, hmem, hxL, hyL, hrun⟩ := exists_leafRect_of_mem r hxT hy
          exact ⟨leaf, List.mem_append_right _ hmem, hxL, hyL, by simpa [hbx] using hrun⟩
  | .bob bit l r, A, B, x, y, hx, hy => by
      dsimp only [leafRects, CommProtocol.run]
      cases hby : bit y with
      | false =>
          have hyF : y ∈ B.filter (fun y => !bit y) :=
            Finset.mem_filter.mpr ⟨hy, by simp [hby]⟩
          obtain ⟨leaf, hmem, hxL, hyL, hrun⟩ := exists_leafRect_of_mem l hx hyF
          exact ⟨leaf, List.mem_append_left _ hmem, hxL, hyL, by simpa [hby] using hrun⟩
      | true =>
          have hyT : y ∈ B.filter (fun y => bit y) :=
            Finset.mem_filter.mpr ⟨hy, hby⟩
          obtain ⟨leaf, hmem, hxL, hyL, hrun⟩ := exists_leafRect_of_mem r hx hyT
          exact ⟨leaf, List.mem_append_right _ hmem, hxL, hyL, by simpa [hby] using hrun⟩

/-- **Alice-Step Deficiency Conservation Lemma:** splitting `A` along `bit : X → Bool` into
`A₀ = A.filter (!bit)` and `A₁ = A.filter bit` preserves area sum and drops the heavier child's
density by at most a factor of `2` (increasing deficiency by at most `+1` bit). -/
theorem alice_split_deficiency_conservation {X Y : Type} [DecidableEq X]
    (bit : X → Bool) (A UX : Finset X) (B UY : Finset Y) :
    let A₀ := A.filter (fun x => !bit x)
    let A₁ := A.filter (fun x => bit x)
    A₀.card * B.card + A₁.card * B.card = A.card * B.card ∧
    A.card * B.card ≤ 2 * max (A₀.card * B.card) (A₁.card * B.card) ∧
    rectDensity A B UX UY / 2 ≤ max (rectDensity A₀ B UX UY) (rectDensity A₁ B UX UY) ∧
    (∀ d : Nat, HasRectDeficiencyAtMost UX UY A B d →
      HasRectDeficiencyAtMost UX UY A₀ B (d + 1) ∨
        HasRectDeficiencyAtMost UX UY A₁ B (d + 1)) := by
  intro A₀ A₁
  have hsum_A : A₀.card + A₁.card = A.card := card_filter_not_add_card_filter A bit
  have hsum : A₀.card * B.card + A₁.card * B.card = A.card * B.card := by
    rw [← Nat.add_mul, hsum_A]
  have hmax : A.card * B.card ≤ 2 * max (A₀.card * B.card) (A₁.card * B.card) := by
    have h0 := Nat.le_max_left (A₀.card * B.card) (A₁.card * B.card)
    have h1 := Nat.le_max_right (A₀.card * B.card) (A₁.card * B.card)
    omega
  refine ⟨hsum, hmax, ?_, ?_⟩
  · have hsum_rat : rectDensity A B UX UY = rectDensity A₀ B UX UY + rectDensity A₁ B UX UY := by
      have hdisj : Disjoint A₀ A₁ := by
        rw [Finset.disjoint_left]
        intro x h1 h2
        have hb1 := (Finset.mem_filter.mp h1).2
        have hb2 := (Finset.mem_filter.mp h2).2
        simp [hb2] at hb1
      have hpart : A₀ ∪ A₁ = A := by
        ext x
        simp only [A₀, A₁, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
        · intro hx
          cases hbx : bit x <;> simp [hx, hbx]
      rw [← hpart]
      exact rectDensity_split_left B UY hdisj
    rw [hsum_rat]
    have h0 := le_max_left (rectDensity A₀ B UX UY) (rectDensity A₁ B UX UY)
    have h1 := le_max_right (rectDensity A₀ B UX UY) (rectDensity A₁ B UX UY)
    linarith
  · intro d hdef
    rcases le_or_gt (A₀.card * B.card) (A₁.card * B.card) with hle | hlt
    · right
      dsimp only [HasRectDeficiencyAtMost] at hdef ⊢
      rw [Nat.pow_succ, Nat.mul_assoc]
      calc
        UX.card * UY.card ≤ 2 ^ d * (A.card * B.card) := hdef
        _ ≤ 2 ^ d * (2 * (A₁.card * B.card)) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 ^ d * (2 * (A₁.card * B.card)) := rfl
    · left
      dsimp only [HasRectDeficiencyAtMost] at hdef ⊢
      rw [Nat.pow_succ, Nat.mul_assoc]
      calc
        UX.card * UY.card ≤ 2 ^ d * (A.card * B.card) := hdef
        _ ≤ 2 ^ d * (2 * (A₀.card * B.card)) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 ^ d * (2 * (A₀.card * B.card)) := rfl

/-- **Bob-Step Deficiency Conservation Lemma:** splitting `B` along `bit : Y → Bool` into
`B₀ = B.filter (!bit)` and `B₁ = B.filter bit` preserves area sum and drops the heavier child's
density by at most a factor of `2` (increasing deficiency by at most `+1` bit). -/
theorem bob_split_deficiency_conservation {X Y : Type} [DecidableEq Y]
    (bit : Y → Bool) (A UX : Finset X) (B UY : Finset Y) :
    let B₀ := B.filter (fun y => !bit y)
    let B₁ := B.filter (fun y => bit y)
    A.card * B₀.card + A.card * B₁.card = A.card * B.card ∧
    A.card * B.card ≤ 2 * max (A.card * B₀.card) (A.card * B₁.card) ∧
    rectDensity A B UX UY / 2 ≤ max (rectDensity A B₀ UX UY) (rectDensity A B₁ UX UY) ∧
    (∀ d : Nat, HasRectDeficiencyAtMost UX UY A B d →
      HasRectDeficiencyAtMost UX UY A B₀ (d + 1) ∨
        HasRectDeficiencyAtMost UX UY A B₁ (d + 1)) := by
  intro B₀ B₁
  have hsum_B : B₀.card + B₁.card = B.card := card_filter_not_add_card_filter B bit
  have hsum : A.card * B₀.card + A.card * B₁.card = A.card * B.card := by
    rw [← Nat.mul_add, hsum_B]
  have hmax : A.card * B.card ≤ 2 * max (A.card * B₀.card) (A.card * B₁.card) := by
    omega
  refine ⟨hsum, hmax, ?_, ?_⟩
  · have hsum_rat : rectDensity A B UX UY = rectDensity A B₀ UX UY + rectDensity A B₁ UX UY := by
      have hdisj : Disjoint B₀ B₁ := by
        rw [Finset.disjoint_left]
        intro y h1 h2
        have hb1 := (Finset.mem_filter.mp h1).2
        have hb2 := (Finset.mem_filter.mp h2).2
        simp [hb2] at hb1
      have hpart : B₀ ∪ B₁ = B := by
        ext y
        simp only [B₀, B₁, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
        · intro hy
          cases hby : bit y <;> simp [hy, hby]
      rw [← hpart]
      exact rectDensity_split_right A UX hdisj
    rw [hsum_rat]
    have h0 := le_max_left (rectDensity A B₀ UX UY) (rectDensity A B₁ UX UY)
    have h1 := le_max_right (rectDensity A B₀ UX UY) (rectDensity A B₁ UX UY)
    linarith
  · intro d hdef
    rcases le_or_gt (A.card * B₀.card) (A.card * B₁.card) with hle | hlt
    · right
      dsimp only [HasRectDeficiencyAtMost] at hdef ⊢
      rw [Nat.pow_succ, Nat.mul_assoc]
      calc
        UX.card * UY.card ≤ 2 ^ d * (A.card * B.card) := hdef
        _ ≤ 2 ^ d * (2 * (A.card * B₁.card)) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 ^ d * (2 * (A.card * B₁.card)) := rfl
    · left
      dsimp only [HasRectDeficiencyAtMost] at hdef ⊢
      rw [Nat.pow_succ, Nat.mul_assoc]
      calc
        UX.card * UY.card ≤ 2 ^ d * (A.card * B.card) := hdef
        _ ≤ 2 ^ d * (2 * (A.card * B₀.card)) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 ^ d * (2 * (A.card * B₀.card)) := rfl

/-- **Full-Tree Heavier-Leaf / Deficiency Conservation Theorem:** for any non-empty input
rectangle `A × B`, protocol `p` contains a non-empty leaf rectangle `(o, A', B') ∈ leafRects p A B`
whose area shrinks by at most `2 ^ p.depth` (and whose deficiency grows by at most `p.depth`). -/
theorem exists_leafRect_depth_deficiency {X Y Out : Type} :
    ∀ (p : CommProtocol X Y Out) (A : Finset X) (B : Finset Y),
      A.Nonempty → B.Nonempty →
      ∃ r ∈ leafRects p A B,
        r.2.1.Nonempty ∧ r.2.2.Nonempty ∧
        A.card * B.card ≤ 2 ^ p.depth * (r.2.1.card * r.2.2.card) ∧
        (∀ UX UY d, HasRectDeficiencyAtMost UX UY A B d →
          HasRectDeficiencyAtMost UX UY r.2.1 r.2.2 (d + p.depth))
  | .leaf o, A, B, hA, hB =>
      ⟨(o, A, B), List.mem_singleton_self _, hA, hB, by simp [CommProtocol.depth],
        fun _ _ _ h => by simpa [CommProtocol.depth] using h⟩
  | .alice bit l r, A, B, hA, hB => by
      let A₀ := A.filter (fun x => !bit x)
      let A₁ := A.filter (fun x => bit x)
      have hsum : A₀.card * B.card + A₁.card * B.card = A.card * B.card := by
        rw [← Nat.add_mul, card_filter_not_add_card_filter]
      rcases le_or_gt (A₀.card * B.card) (A₁.card * B.card) with hle | hlt
      · have hpos : 0 < A₁.card * B.card := by
          have hAB : 0 < A.card * B.card := Nat.mul_pos hA.card_pos hB.card_pos
          omega
        have hA₁ : A₁.Nonempty := Finset.card_pos.mp (Nat.pos_of_mul_pos_right hpos)
        obtain ⟨leaf, hmem, hL1, hL2, harea, hdef⟩ :=
          exists_leafRect_depth_deficiency r A₁ B hA₁ hB
        refine ⟨leaf, List.mem_append_right _ hmem, hL1, hL2, ?_, ?_⟩
        · have hdep_le : r.depth ≤ max l.depth r.depth := Nat.le_max_right _ _
          have hpow : 2 ^ r.depth ≤ 2 ^ max l.depth r.depth :=
            Nat.pow_le_pow_right (by decide : 0 < 2) hdep_le
          dsimp only [CommProtocol.depth]
          rw [Nat.pow_succ, Nat.mul_comm (2 ^ max l.depth r.depth) 2, Nat.mul_assoc]
          calc
            A.card * B.card ≤ 2 * (A₁.card * B.card) := by omega
            _ ≤ 2 * (2 ^ r.depth * (leaf.2.1.card * leaf.2.2.card)) :=
                Nat.mul_le_mul_left 2 harea
            _ ≤ 2 * (2 ^ max l.depth r.depth * (leaf.2.1.card * leaf.2.2.card)) :=
                Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hpow)
        · intro UX UY d hUX
          dsimp only [HasRectDeficiencyAtMost] at hUX ⊢
          have hdep_le : r.depth ≤ max l.depth r.depth := Nat.le_max_right _ _
          have hpow : 2 ^ (r.depth + 1) ≤ 2 ^ (max l.depth r.depth + 1) :=
            Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ hdep_le)
          have h2 : 2 ^ d * (A.card * B.card) ≤
              2 ^ (d + (max l.depth r.depth + 1)) * (leaf.2.1.card * leaf.2.2.card) := by
            calc
              2 ^ d * (A.card * B.card)
                  ≤ 2 ^ d * (2 * (2 ^ r.depth * (leaf.2.1.card * leaf.2.2.card))) := by
                    apply Nat.mul_le_mul_left
                    calc
                      A.card * B.card ≤ 2 * (A₁.card * B.card) := by omega
                      _ ≤ 2 * (2 ^ r.depth * (leaf.2.1.card * leaf.2.2.card)) :=
                          Nat.mul_le_mul_left 2 harea
              _ = 2 ^ d * (2 ^ (r.depth + 1) * (leaf.2.1.card * leaf.2.2.card)) := by
                  rw [Nat.pow_succ, Nat.mul_comm (2 ^ r.depth) 2, Nat.mul_assoc]
              _ ≤ 2 ^ d * (2 ^ (max l.depth r.depth + 1) * (leaf.2.1.card * leaf.2.2.card)) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow)
              _ = 2 ^ (d + (max l.depth r.depth + 1)) * (leaf.2.1.card * leaf.2.2.card) := by
                  rw [Nat.pow_add]; ring
          exact Nat.le_trans hUX h2
      · have hpos : 0 < A₀.card * B.card := by
          have hAB : 0 < A.card * B.card := Nat.mul_pos hA.card_pos hB.card_pos
          omega
        have hA₀ : A₀.Nonempty := Finset.card_pos.mp (Nat.pos_of_mul_pos_right hpos)
        obtain ⟨leaf, hmem, hL1, hL2, harea, hdef⟩ :=
          exists_leafRect_depth_deficiency l A₀ B hA₀ hB
        refine ⟨leaf, List.mem_append_left _ hmem, hL1, hL2, ?_, ?_⟩
        · have hdep_le : l.depth ≤ max l.depth r.depth := Nat.le_max_left _ _
          have hpow : 2 ^ l.depth ≤ 2 ^ max l.depth r.depth :=
            Nat.pow_le_pow_right (by decide : 0 < 2) hdep_le
          dsimp only [CommProtocol.depth]
          rw [Nat.pow_succ, Nat.mul_comm (2 ^ max l.depth r.depth) 2, Nat.mul_assoc]
          calc
            A.card * B.card ≤ 2 * (A₀.card * B.card) := by omega
            _ ≤ 2 * (2 ^ l.depth * (leaf.2.1.card * leaf.2.2.card)) :=
                Nat.mul_le_mul_left 2 harea
            _ ≤ 2 * (2 ^ max l.depth r.depth * (leaf.2.1.card * leaf.2.2.card)) :=
                Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hpow)
        · intro UX UY d hUX
          dsimp only [HasRectDeficiencyAtMost] at hUX ⊢
          have hdep_le : l.depth ≤ max l.depth r.depth := Nat.le_max_left _ _
          have hpow : 2 ^ (l.depth + 1) ≤ 2 ^ (max l.depth r.depth + 1) :=
            Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ hdep_le)
          have h2 : 2 ^ d * (A.card * B.card) ≤
              2 ^ (d + (max l.depth r.depth + 1)) * (leaf.2.1.card * leaf.2.2.card) := by
            calc
              2 ^ d * (A.card * B.card)
                  ≤ 2 ^ d * (2 * (2 ^ l.depth * (leaf.2.1.card * leaf.2.2.card))) := by
                    apply Nat.mul_le_mul_left
                    calc
                      A.card * B.card ≤ 2 * (A₀.card * B.card) := by omega
                      _ ≤ 2 * (2 ^ l.depth * (leaf.2.1.card * leaf.2.2.card)) :=
                          Nat.mul_le_mul_left 2 harea
              _ = 2 ^ d * (2 ^ (l.depth + 1) * (leaf.2.1.card * leaf.2.2.card)) := by
                  rw [Nat.pow_succ, Nat.mul_comm (2 ^ l.depth) 2, Nat.mul_assoc]
              _ ≤ 2 ^ d * (2 ^ (max l.depth r.depth + 1) * (leaf.2.1.card * leaf.2.2.card)) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow)
              _ = 2 ^ (d + (max l.depth r.depth + 1)) * (leaf.2.1.card * leaf.2.2.card) := by
                  rw [Nat.pow_add]; ring
          exact Nat.le_trans hUX h2
  | .bob bit l r, A, B, hA, hB => by
      let B₀ := B.filter (fun y => !bit y)
      let B₁ := B.filter (fun y => bit y)
      have hsum : A.card * B₀.card + A.card * B₁.card = A.card * B.card := by
        rw [← Nat.mul_add, card_filter_not_add_card_filter]
      rcases le_or_gt (A.card * B₀.card) (A.card * B₁.card) with hle | hlt
      · have hpos : 0 < A.card * B₁.card := by
          have hAB : 0 < A.card * B.card := Nat.mul_pos hA.card_pos hB.card_pos
          omega
        have hB₁ : B₁.Nonempty := Finset.card_pos.mp (Nat.pos_of_mul_pos_left hpos)
        obtain ⟨leaf, hmem, hL1, hL2, harea, hdef⟩ :=
          exists_leafRect_depth_deficiency r A B₁ hA hB₁
        refine ⟨leaf, List.mem_append_right _ hmem, hL1, hL2, ?_, ?_⟩
        · have hdep_le : r.depth ≤ max l.depth r.depth := Nat.le_max_right _ _
          have hpow : 2 ^ r.depth ≤ 2 ^ max l.depth r.depth :=
            Nat.pow_le_pow_right (by decide : 0 < 2) hdep_le
          dsimp only [CommProtocol.depth]
          rw [Nat.pow_succ, Nat.mul_comm (2 ^ max l.depth r.depth) 2, Nat.mul_assoc]
          calc
            A.card * B.card ≤ 2 * (A.card * B₁.card) := by omega
            _ ≤ 2 * (2 ^ r.depth * (leaf.2.1.card * leaf.2.2.card)) :=
                Nat.mul_le_mul_left 2 harea
            _ ≤ 2 * (2 ^ max l.depth r.depth * (leaf.2.1.card * leaf.2.2.card)) :=
                Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hpow)
        · intro UX UY d hUX
          dsimp only [HasRectDeficiencyAtMost] at hUX ⊢
          have hdep_le : r.depth ≤ max l.depth r.depth := Nat.le_max_right _ _
          have hpow : 2 ^ (r.depth + 1) ≤ 2 ^ (max l.depth r.depth + 1) :=
            Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ hdep_le)
          have h2 : 2 ^ d * (A.card * B.card) ≤
              2 ^ (d + (max l.depth r.depth + 1)) * (leaf.2.1.card * leaf.2.2.card) := by
            calc
              2 ^ d * (A.card * B.card)
                  ≤ 2 ^ d * (2 * (2 ^ r.depth * (leaf.2.1.card * leaf.2.2.card))) := by
                    apply Nat.mul_le_mul_left
                    calc
                      A.card * B.card ≤ 2 * (A.card * B₁.card) := by omega
                      _ ≤ 2 * (2 ^ r.depth * (leaf.2.1.card * leaf.2.2.card)) :=
                          Nat.mul_le_mul_left 2 harea
              _ = 2 ^ d * (2 ^ (r.depth + 1) * (leaf.2.1.card * leaf.2.2.card)) := by
                  rw [Nat.pow_succ, Nat.mul_comm (2 ^ r.depth) 2, Nat.mul_assoc]
              _ ≤ 2 ^ d * (2 ^ (max l.depth r.depth + 1) * (leaf.2.1.card * leaf.2.2.card)) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow)
              _ = 2 ^ (d + (max l.depth r.depth + 1)) * (leaf.2.1.card * leaf.2.2.card) := by
                  rw [Nat.pow_add]; ring
          exact Nat.le_trans hUX h2
      · have hpos : 0 < A.card * B₀.card := by
          have hAB : 0 < A.card * B.card := Nat.mul_pos hA.card_pos hB.card_pos
          omega
        have hB₀ : B₀.Nonempty := Finset.card_pos.mp (Nat.pos_of_mul_pos_left hpos)
        obtain ⟨leaf, hmem, hL1, hL2, harea, hdef⟩ :=
          exists_leafRect_depth_deficiency l A B₀ hA hB₀
        refine ⟨leaf, List.mem_append_left _ hmem, hL1, hL2, ?_, ?_⟩
        · have hdep_le : l.depth ≤ max l.depth r.depth := Nat.le_max_left _ _
          have hpow : 2 ^ l.depth ≤ 2 ^ max l.depth r.depth :=
            Nat.pow_le_pow_right (by decide : 0 < 2) hdep_le
          dsimp only [CommProtocol.depth]
          rw [Nat.pow_succ, Nat.mul_comm (2 ^ max l.depth r.depth) 2, Nat.mul_assoc]
          calc
            A.card * B.card ≤ 2 * (A.card * B₀.card) := by omega
            _ ≤ 2 * (2 ^ l.depth * (leaf.2.1.card * leaf.2.2.card)) :=
                Nat.mul_le_mul_left 2 harea
            _ ≤ 2 * (2 ^ max l.depth r.depth * (leaf.2.1.card * leaf.2.2.card)) :=
                Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hpow)
        · intro UX UY d hUX
          dsimp only [HasRectDeficiencyAtMost] at hUX ⊢
          have hdep_le : l.depth ≤ max l.depth r.depth := Nat.le_max_left _ _
          have hpow : 2 ^ (l.depth + 1) ≤ 2 ^ (max l.depth r.depth + 1) :=
            Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ hdep_le)
          have h2 : 2 ^ d * (A.card * B.card) ≤
              2 ^ (d + (max l.depth r.depth + 1)) * (leaf.2.1.card * leaf.2.2.card) := by
            calc
              2 ^ d * (A.card * B.card)
                  ≤ 2 ^ d * (2 * (2 ^ l.depth * (leaf.2.1.card * leaf.2.2.card))) := by
                    apply Nat.mul_le_mul_left
                    calc
                      A.card * B.card ≤ 2 * (A.card * B₀.card) := by omega
                      _ ≤ 2 * (2 ^ l.depth * (leaf.2.1.card * leaf.2.2.card)) :=
                          Nat.mul_le_mul_left 2 harea
              _ = 2 ^ d * (2 ^ (l.depth + 1) * (leaf.2.1.card * leaf.2.2.card)) := by
                  rw [Nat.pow_succ, Nat.mul_comm (2 ^ l.depth) 2, Nat.mul_assoc]
              _ ≤ 2 ^ d * (2 ^ (max l.depth r.depth + 1) * (leaf.2.1.card * leaf.2.2.card)) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow)
              _ = 2 ^ (d + (max l.depth r.depth + 1)) * (leaf.2.1.card * leaf.2.2.card) := by
                  rw [Nat.pow_add]; ring
          exact Nat.le_trans hUX h2

private theorem list_sum_map_le_length_mul {α : Type} (xs : List α) (f : α → Nat) (M : Nat)
    (h : ∀ a ∈ xs, f a ≤ M) : (xs.map f).sum ≤ xs.length * M := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have ha := h a List.mem_cons_self
      have htl := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
      omega

/-- **Fooling-Distribution / Weight Lower Bound on Protocol Leaves and Depth:**
if every non-empty leaf rectangle `(o, A', B') ∈ leafRects p A B` has `rectWeight w A' B' ≤ W`,
then `rectWeight w A B ≤ p.leafCount * W` and `rectWeight w A B ≤ 2 ^ p.depth * W`. -/
theorem commProtocol_leafCount_ge_of_leafWeight_le {X Y Out : Type} (w : X → Y → Nat)
    (p : CommProtocol X Y Out) (A : Finset X) (B : Finset Y) (W : Nat)
    (hleaf : ∀ r ∈ leafRects p A B, r.2.1.Nonempty → r.2.2.Nonempty →
      rectWeight w r.2.1 r.2.2 ≤ W) :
    rectWeight w A B ≤ p.leafCount * W ∧ rectWeight w A B ≤ 2 ^ p.depth * W := by
  have hbound : ∀ r ∈ leafRects p A B, rectWeight w r.2.1 r.2.2 ≤ W := by
    intro r hr
    by_cases hA' : r.2.1.Nonempty
    · by_cases hB' : r.2.2.Nonempty
      · exact hleaf r hr hA' hB'
      · have he : r.2.2 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB'
        simp [rectWeight, he]
    · have he : r.2.1 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA'
      simp [rectWeight, he]
  have hsum := sum_leafRects_rectWeight w p A B
  have h1 : rectWeight w A B ≤ (leafRects p A B).length * W := by
    rw [← hsum]
    exact list_sum_map_le_length_mul _ _ W hbound
  rw [leafRects_length] at h1
  exact ⟨h1, Nat.le_trans h1 (Nat.mul_le_mul_right W p.leafCount_le_two_pow_depth)⟩

/-- **Rectangle-Density Depth Lower Bound (`commProtocol_depth_ge_of_rectangle_density`):**
if `A × B ⊆ UX × UY` has deficiency at most `d` (`|UX| · |UY| ≤ 2^d · |A| · |B|`) and every
non-empty monochromatic leaf `(o, A', B')` produced by `p` on `A × B` has deficiency at least `K`
(`2^K · |A'| · |B'| ≤ |UX| · |UY|`), then `K ≤ d + p.depth`. -/
theorem commProtocol_depth_ge_of_rectangle_density {X Y Out : Type}
    (p : CommProtocol X Y Out) (A UX : Finset X) (B UY : Finset Y)
    (d K : Nat) (hA : A.Nonempty) (hB : B.Nonempty)
    (hinit : HasRectDeficiencyAtMost UX UY A B d)
    (hleaf : ∀ r ∈ leafRects p A B, r.2.1.Nonempty → r.2.2.Nonempty →
      2 ^ K * (r.2.1.card * r.2.2.card) ≤ UX.card * UY.card) :
    K ≤ d + p.depth := by
  obtain ⟨r, hmem, hA', hB', _, hdef⟩ := exists_leafRect_depth_deficiency p A B hA hB
  have hleaf_def := hdef UX UY d hinit
  have hK := hleaf r hmem hA' hB'
  have harea_pos : 0 < r.2.1.card * r.2.2.card := Nat.mul_pos hA'.card_pos hB'.card_pos
  have hpow : 2 ^ K * (r.2.1.card * r.2.2.card) ≤
      2 ^ (d + p.depth) * (r.2.1.card * r.2.2.card) :=
    Nat.le_trans hK hleaf_def
  have hpow2 : 2 ^ K ≤ 2 ^ (d + p.depth) := Nat.le_of_mul_le_mul_right hpow harea_pos
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow2

/-- Rational-density form of `commProtocol_depth_ge_of_rectangle_density`:
if `rectDensity A B UX UY ≥ 2^{-d}` and every non-empty leaf has `rectDensity A' B' UX UY ≤ 2^{-K}`,
then `K ≤ d + p.depth`. -/
theorem commProtocol_depth_ge_of_rat_density {X Y Out : Type}
    (p : CommProtocol X Y Out) (A UX : Finset X) (B UY : Finset Y)
    (d K : Nat) (hA : A.Nonempty) (hB : B.Nonempty)
    (hUX : 0 < UX.card) (hUY : 0 < UY.card)
    (hinit : (1 : ℚ) / (2 ^ d : ℚ) ≤ rectDensity A B UX UY)
    (hleaf : ∀ r ∈ leafRects p A B, r.2.1.Nonempty → r.2.2.Nonempty →
      rectDensity r.2.1 r.2.2 UX UY ≤ (1 : ℚ) / (2 ^ K : ℚ)) :
    K ≤ d + p.depth := by
  have hinit' : HasRectDeficiencyAtMost UX UY A B d :=
    (hasRectDeficiencyAtMost_iff_rat_density hUX hUY d).mpr hinit
  refine commProtocol_depth_ge_of_rectangle_density p A UX B UY d K hA hB hinit' ?_
  intro r hr hA' hB'
  have hrat := hleaf r hr hA' hB'
  have hUX0 : UX.card ≠ 0 := Nat.ne_of_gt hUX
  have hUY0 : UY.card ≠ 0 := Nat.ne_of_gt hUY
  have hprod_pos : (0 : ℚ) < (UX.card : ℚ) * (UY.card : ℚ) :=
    mul_pos (Nat.cast_pos.mpr hUX) (Nat.cast_pos.mpr hUY)
  have h2q : (0 : ℚ) < (2 : ℚ) ^ K := pow_pos (by norm_num) K
  dsimp only [rectDensity, setDensity] at hrat
  simp only [hUX0, hUY0, ↓reduceIte] at hrat
  rw [div_mul_div_comm, div_le_div_iff₀ hprod_pos h2q, one_mul] at hrat
  norm_cast at hrat
  simpa [Nat.mul_comm] using hrat

/-! ## Section 3: Predictability & Product-Domain Deficiency Tracking -/

/-- Worst-case guessing count `max(|{x ∈ A | bit x = true}|, |{x ∈ A | bit x = false}|)`
for predicting Boolean observable `bit` on finite set `A`. -/
def bitBias {α : Type*} (A : Finset α) (bit : α → Bool) : Nat :=
  max (A.filter (fun x => bit x = true)).card (A.filter (fun x => bit x = false)).card

/-- Rational predictability `bitBias A bit / |A| ∈ [1/2, 1]` on non-empty `A`. -/
def bitPredictability {α : Type*} (A : Finset α) (bit : α → Bool) : ℚ :=
  if A.card = 0 then 0 else (bitBias A bit : ℚ) / (A.card : ℚ)

/-- Every Boolean observable has `A.card ≤ 2 * bitBias A bit` (`bitPredictability ≥ 1/2`). -/
theorem card_le_two_mul_bitBias {α : Type*} (A : Finset α) (bit : α → Bool) :
    A.card ≤ 2 * bitBias A bit := by
  have hsum : (A.filter (fun x => bit x = false)).card +
      (A.filter (fun x => bit x = true)).card = A.card := by
    have h := card_filter_not_add_card_filter A bit
    have heq : A.filter (fun x => !bit x) = A.filter (fun x => bit x = false) := by
      ext x
      simp
    have heq' : A.filter (fun x => bit x) = A.filter (fun x => bit x = true) := by
      ext x
      simp
    rwa [heq, heq'] at h
  dsimp only [bitBias]
  omega

/-- If `bit` is constant on `A`, then `bitBias A bit = A.card`. -/
theorem bitBias_eq_card_of_const {α : Type*} {A : Finset α} {bit : α → Bool} {b : Bool}
    (hc : ∀ x ∈ A, bit x = b) : bitBias A bit = A.card := by
  dsimp only [bitBias]
  cases b
  · have hT : A.filter (fun x => bit x = true) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have ⟨hxA, hbt⟩ := Finset.mem_filter.mp hx
      have hbf := hc x hxA
      rw [hbf] at hbt
      cases hbt
    have hF : A.filter (fun x => bit x = false) = A := by
      ext x
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      exact hc x
    rw [hT, hF, Finset.card_empty]
    exact Nat.max_eq_right (Nat.zero_le _)
  · have hF : A.filter (fun x => bit x = false) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have ⟨hxA, hbf⟩ := Finset.mem_filter.mp hx
      have hbt := hc x hxA
      rw [hbt] at hbf
      cases hbf
    have hT : A.filter (fun x => bit x = true) = A := by
      ext x
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      exact hc x
    rw [hT, hF, Finset.card_empty]
    exact Nat.max_eq_left (Nat.zero_le _)

/-- A balanced observable (`|U₀| = |U₁| = |U| / 2`) cannot be constant on any `A ⊆ U` with
`|U| < 2 · |A|` (`D_∞(A ‖ U) < 1`); equivalently, determining a balanced bit costs at least
`1` bit of deficiency (`2 · |A| ≤ |U|`). -/
theorem balanced_bit_unpredictable_of_deficiency {α : Type*} {U A : Finset α}
    (bit : α → Bool) (hAU : A ⊆ U)
    (hbal : 2 * (U.filter (fun x => bit x = true)).card = U.card ∧
      2 * (U.filter (fun x => bit x = false)).card = U.card)
    (hconst : ∃ b : Bool, ∀ x ∈ A, bit x = b) :
    2 * A.card ≤ U.card := by
  rcases hconst with ⟨b, hb⟩
  cases b
  · have hsub : A ⊆ U.filter (fun x => bit x = false) := by
      intro x hx
      exact Finset.mem_filter.mpr ⟨hAU hx, hb x hx⟩
    have hle := Finset.card_le_card hsub
    omega
  · have hsub : A ⊆ U.filter (fun x => bit x = true) := by
      intro x hx
      exact Finset.mem_filter.mpr ⟨hAU hx, hb x hx⟩
    have hle := Finset.card_le_card hsub
    omega

/-- Fixing `|J|` Boolean coordinates on `A ⊆ Assignment n` bounds `|A| ≤ 2 ^ (n - |J|)`, forcing
`deficiencyCeil Finset.univ A ≥ |J|` (`2 ^ |J| · |A| ≤ 2 ^ n`). -/
theorem coord_subset_determined_deficiency_lb {n : Nat} [DecidableEq (Assignment n)]
    (A : Finset (Assignment n)) (J : Finset (Fin n)) (c : Fin n → Bool)
    (hfix : ∀ x ∈ A, ∀ i ∈ J, x i = c i) :
    2 ^ J.card * A.card ≤ 2 ^ n := by
  let rest : Finset (Fin n) := Finset.univ \ J
  let inj : Assignment n → (rest → Bool) := fun x i => x i.1
  have hinj : Set.InjOn inj (A : Set (Assignment n)) := by
    intro x hx y hy heq
    funext i
    by_cases hi : i ∈ J
    · exact (hfix x hx i hi).trans (hfix y hy i hi).symm
    · have hir : i ∈ rest := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
      exact congrFun heq ⟨i, hir⟩
  have hcardA : A.card ≤ Fintype.card (rest → Bool) := by
    calc
      A.card = (A.image inj).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Finset.univ.card := Finset.card_le_univ _
      _ = Fintype.card (rest → Bool) := Finset.card_univ
  have hrest_card : Fintype.card (rest → Bool) = 2 ^ (n - J.card) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    have hsdiff : rest.card = n - J.card := by
      dsimp only [rest]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ J), Finset.card_univ, Fintype.card_fin]
    rw [hsdiff]
  have hJle : J.card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ J
  calc
    2 ^ J.card * A.card ≤ 2 ^ J.card * 2 ^ (n - J.card) :=
        Nat.mul_le_mul_left _ (hcardA.trans hrest_card.le)
    _ = 2 ^ (J.card + (n - J.card)) := (Nat.pow_add 2 _ _).symm
    _ = 2 ^ n := by rw [Nat.add_sub_of_le hJle]

/-- Mask row `i : Fin m` of a matrix `X : Fin m → Assignment k` to the all-false assignment. -/
def maskRow {m k : Nat} (i : Fin m) (X : Fin m → Assignment k) : Fin m → Assignment k :=
  fun j => if j = i then fun _ => false else X j

/-- Single-block projection of `S : Finset (Fin m → Assignment k)` onto row `i`. -/
def singleBlockProj {m k : Nat} [DecidableEq (Assignment k)]
    (S : Finset (Fin m → Assignment k)) (i : Fin m) : Finset (Assignment k) :=
  S.image (fun X => X i)

/-- Complement projection of `S : Finset (Fin m → Assignment k)` obtained by masking row `i`. -/
def dropBlockProj {m k : Nat} [DecidableEq (Fin m → Assignment k)]
    (S : Finset (Fin m → Assignment k)) (i : Fin m) : Finset (Fin m → Assignment k) :=
  S.image (maskRow i)

/-- Row-`i` fiber of matrices `X ∈ S` with `X i = u`. -/
def rowFiber {m k : Nat} [DecidableEq (Assignment k)]
    (S : Finset (Fin m → Assignment k))
    (i : Fin m) (u : Assignment k) : Finset (Fin m → Assignment k) :=
  S.filter (fun X => X i = u)

/-- Column/complement fiber of row-`i` assignments occurring in `S` alongside masked prefix `M`. -/
def colFiber {m k : Nat} [DecidableEq (Fin m → Assignment k)] [DecidableEq (Assignment k)]
    (S : Finset (Fin m → Assignment k)) (i : Fin m) (M : Fin m → Assignment k) :
    Finset (Assignment k) :=
  (S.filter (fun X => maskRow i X = M)).image (fun X => X i)

/-- Mask all coordinates outside a subset of blocks `J : Finset (Fin m)`. -/
def maskOutside {m k : Nat} (J : Finset (Fin m))
    (X : Fin m → Assignment k) : Fin m → Assignment k :=
  fun j => if j ∈ J then X j else fun _ => false

/-- Projection of `S` onto block subset `J : Finset (Fin m)`. -/
def projBlocks {m k : Nat} [DecidableEq (Fin m → Assignment k)]
    (S : Finset (Fin m → Assignment k)) (J : Finset (Fin m)) :
    Finset (Fin m → Assignment k) :=
  S.image (maskOutside J)

private theorem maskOutside_fiber_card_le {m k : Nat} [DecidableEq (Fin m → Assignment k)]
    (S : Finset (Fin m → Assignment k)) (J : Finset (Fin m)) (M : Fin m → Assignment k) :
    (S.filter (fun X => maskOutside J X = M)).card ≤ 2 ^ ((m - J.card) * k) := by
  classical
  let rest : Finset (Fin m) := Finset.univ \ J
  let inj : (Fin m → Assignment k) → (rest → Assignment k) := fun X j => X j.1
  have hinj : Set.InjOn inj ((S.filter (fun X => maskOutside J X = M)) :
      Set (Fin m → Assignment k)) := by
    intro X hX Y hY heq
    have hMX := (Finset.mem_filter.mp hX).2
    have hMY := (Finset.mem_filter.mp hY).2
    funext j
    by_cases hj : j ∈ J
    · have hxj := congrFun hMX j
      have hyj := congrFun hMY j
      dsimp only [maskOutside] at hxj hyj
      simp only [hj, ↓reduceIte] at hxj hyj
      exact hxj.trans hyj.symm
    · have hjr : j ∈ rest := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
      exact congrFun heq ⟨j, hjr⟩
  have hle : (S.filter (fun X => maskOutside J X = M)).card ≤
      Fintype.card (rest → Assignment k) := by
    calc
      (S.filter (fun X => maskOutside J X = M)).card
          = ((S.filter (fun X => maskOutside J X = M)).image inj).card :=
            (Finset.card_image_of_injOn hinj).symm
      _ ≤ Finset.univ.card := Finset.card_le_univ _
      _ = Fintype.card (rest → Assignment k) := Finset.card_univ
  have hcard : Fintype.card (rest → Assignment k) = 2 ^ ((m - J.card) * k) := by
    rw [Fintype.card_fun, Fintype.card_coe]
    have hrest : rest.card = m - J.card := by
      dsimp only [rest]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ J), Finset.card_univ, Fintype.card_fin]
    rw [hrest]
    simp [Assignment, ← Nat.pow_mul, Nat.mul_comm]
  exact hle.trans hcard.le

private theorem card_allMats (m k : Nat) :
    (Finset.univ : Finset (Fin m → Assignment k)).card = 2 ^ (m * k) := by
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  simp [Assignment, ← Nat.pow_mul, Nat.mul_comm]

/-- **Block-Subset Projection Deficiency Conservation:** projecting `S ⊆ (Fin m → Assignment k)`
onto any block subset `J : Finset (Fin m)` never increases min-entropy deficiency:
if `2 ^ d · |S| ≥ 2 ^ (m · k)`, then `2 ^ d · |projBlocks S J| ≥ 2 ^ (|J| · k)`. -/
theorem deficiency_projBlocks_le {m k d : Nat}
    [DecidableEq (Fin m → Assignment k)]
    (S : Finset (Fin m → Assignment k)) (J : Finset (Fin m))
    (hdef : HasDeficiencyAtMost Finset.univ S d) :
    2 ^ (J.card * k) ≤ 2 ^ d * (projBlocks S J).card := by
  have hS_le : S.card ≤ (projBlocks S J).card * 2 ^ ((m - J.card) * k) := by
    have hpart : S.card = ∑ M ∈ projBlocks S J,
        (S.filter (fun X => maskOutside J X = M)).card := by
      have hbi : S = (projBlocks S J).biUnion (fun M => S.filter (fun X => maskOutside J X = M)) := by
        ext X
        simp only [projBlocks, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
        constructor
        · intro hX
          exact ⟨maskOutside J X, ⟨X, hX, rfl⟩, hX, rfl⟩
        · rintro ⟨_, _, hX, _⟩
          exact hX
      have hdisj : Set.PairwiseDisjoint (projBlocks S J : Set (Fin m → Assignment k))
          (fun M => S.filter (fun X => maskOutside J X = M)) := by
        intro M₁ _ M₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro X h1 h2
        exact hne (((Finset.mem_filter.mp h1).2).symm.trans (Finset.mem_filter.mp h2).2)
      conv_lhs => rw [hbi]
      exact Finset.card_biUnion hdisj
    rw [hpart]
    calc
      ∑ M ∈ projBlocks S J, (S.filter (fun X => maskOutside J X = M)).card
          ≤ ∑ _M ∈ projBlocks S J, 2 ^ ((m - J.card) * k) :=
            Finset.sum_le_sum (fun M _ => maskOutside_fiber_card_le S J M)
      _ = (projBlocks S J).card * 2 ^ ((m - J.card) * k) := by simp
  have hJle : J.card ≤ m := by
    simpa [Fintype.card_fin] using Finset.card_le_univ J
  have hpow_split : 2 ^ (m * k) = 2 ^ (J.card * k) * 2 ^ ((m - J.card) * k) := by
    rw [← Nat.pow_add, ← Nat.add_mul, Nat.add_sub_of_le hJle]
  have hdef' : 2 ^ (m * k) ≤ 2 ^ d * S.card := by
    have h := hdef
    dsimp only [HasDeficiencyAtMost] at h
    rwa [card_allMats] at h
  have hmul : 2 ^ (J.card * k) * 2 ^ ((m - J.card) * k) ≤
      (2 ^ d * (projBlocks S J).card) * 2 ^ ((m - J.card) * k) := by
    calc
      2 ^ (J.card * k) * 2 ^ ((m - J.card) * k) = 2 ^ (m * k) := hpow_split.symm
      _ ≤ 2 ^ d * S.card := hdef'
      _ ≤ 2 ^ d * ((projBlocks S J).card * 2 ^ ((m - J.card) * k)) :=
          Nat.mul_le_mul_left _ hS_le
      _ = (2 ^ d * (projBlocks S J).card) * 2 ^ ((m - J.card) * k) := by ring
  exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by decide : 0 < 2))

/-- **Single-Block Marginal Deficiency Conservation:** projecting `S` onto block `i : Fin m`
never increases deficiency (`2 ^ k ≤ 2 ^ d · |singleBlockProj S i|`). -/
theorem deficiency_singleBlockProj_le {m k d : Nat}
    [DecidableEq (Fin m → Assignment k)] [DecidableEq (Assignment k)]
    (S : Finset (Fin m → Assignment k)) (i : Fin m)
    (hdef : HasDeficiencyAtMost Finset.univ S d) :
    2 ^ k ≤ 2 ^ d * (singleBlockProj S i).card := by
  have hproj := deficiency_projBlocks_le S {i} hdef
  have hcard_eq : (projBlocks S {i}).card = (singleBlockProj S i).card := by
    refine Finset.card_bij (fun M _ => M i) ?_ ?_ ?_
    · intro M hM
      obtain ⟨X, hXS, rfl⟩ := Finset.mem_image.mp hM
      refine Finset.mem_image.mpr ⟨X, hXS, ?_⟩
      simp [maskOutside]
    · intro M₁ hM₁ M₂ hM₂ heq
      obtain ⟨X₁, _, rfl⟩ := Finset.mem_image.mp hM₁
      obtain ⟨X₂, _, rfl⟩ := Finset.mem_image.mp hM₂
      funext j
      dsimp only [maskOutside]
      by_cases hj : j = i
      · subst hj
        simpa [maskOutside] using heq
      · simp [hj]
    · intro u hu
      obtain ⟨X, hXS, rfl⟩ := Finset.mem_image.mp hu
      refine ⟨maskOutside {i} X, Finset.mem_image.mpr ⟨X, hXS, rfl⟩, ?_⟩
      simp [maskOutside]
  rw [Finset.card_singleton, Nat.one_mul, hcard_eq] at hproj
  exact hproj

/-- **Complement-Block Marginal Deficiency Conservation:** masking row `i : Fin m` never increases
deficiency (`2 ^ ((m - 1) * k) ≤ 2 ^ d · |dropBlockProj S i|`). -/
theorem deficiency_dropBlockProj_le {m k d : Nat}
    [DecidableEq (Fin m → Assignment k)]
    (S : Finset (Fin m → Assignment k)) (i : Fin m)
    (hdef : HasDeficiencyAtMost Finset.univ S d) :
    2 ^ ((m - 1) * k) ≤ 2 ^ d * (dropBlockProj S i).card := by
  have hproj := deficiency_projBlocks_le S (Finset.univ.erase i) hdef
  have hcard_J : (Finset.univ.erase i : Finset (Fin m)).card = m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have heq : dropBlockProj S i = projBlocks S (Finset.univ.erase i) := by
    ext M
    simp only [dropBlockProj, projBlocks, Finset.mem_image]
    constructor <;> rintro ⟨X, hX, rfl⟩ <;> refine ⟨X, hX, ?_⟩ <;>
      · funext j; dsimp only [maskRow, maskOutside]; split_ifs <;> simp_all
  rw [hcard_J, ← heq] at hproj
  exact hproj

/-- **Exact Decomposition of `S.card` Over Complement Fibers:**
`S.card = ∑ M ∈ dropBlockProj S i, (colFiber S i M).card`. -/
theorem card_eq_sum_colFiber {m k : Nat} [DecidableEq (Fin m → Assignment k)]
    [DecidableEq (Assignment k)] (S : Finset (Fin m → Assignment k)) (i : Fin m) :
    S.card = ∑ M ∈ dropBlockProj S i, (colFiber S i M).card := by
  have hpart : S.card = ∑ M ∈ dropBlockProj S i,
      (S.filter (fun X => maskRow i X = M)).card := by
    have hbi : S = (dropBlockProj S i).biUnion (fun M => S.filter (fun X => maskRow i X = M)) := by
      ext X
      simp only [dropBlockProj, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
      constructor
      · intro hX; exact ⟨maskRow i X, ⟨X, hX, rfl⟩, hX, rfl⟩
      · rintro ⟨_, _, hX, _⟩; exact hX
    have hdisj : Set.PairwiseDisjoint (dropBlockProj S i : Set (Fin m → Assignment k))
        (fun M => S.filter (fun X => maskRow i X = M)) := by
      intro M₁ _ M₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro X h1 h2
      exact hne (((Finset.mem_filter.mp h1).2).symm.trans (Finset.mem_filter.mp h2).2)
    conv_lhs => rw [hbi]
    exact Finset.card_biUnion hdisj
  rw [hpart]
  refine Finset.sum_congr rfl fun M _ => ?_
  dsimp only [colFiber]
  refine (Finset.card_image_of_injOn ?_).symm
  intro X₁ hX₁ X₂ hX₂ heq
  have hM₁ := (Finset.mem_filter.mp hX₁).2
  have hM₂ := (Finset.mem_filter.mp hX₂).2
  funext j
  by_cases hj : j = i
  · subst hj; exact heq
  · have h1 := congrFun hM₁ j
    have h2 := congrFun hM₂ j
    dsimp only [maskRow] at h1 h2
    simp only [hj, ↓reduceIte] at h1 h2
    exact h1.trans h2.symm

/-- **Exact Decomposition of `S.card` Over Row Fibers:**
`S.card = ∑ u ∈ singleBlockProj S i, (rowFiber S i u).card`. -/
theorem card_eq_sum_rowFiber {m k : Nat} [DecidableEq (Assignment k)]
    (S : Finset (Fin m → Assignment k)) (i : Fin m) :
    S.card = ∑ u ∈ singleBlockProj S i, (rowFiber S i u).card := by
  have hbi : S = (singleBlockProj S i).biUnion (fun u => rowFiber S i u) := by
    ext X
    simp only [singleBlockProj, rowFiber, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
    constructor
    · intro hX; exact ⟨X i, ⟨X, hX, rfl⟩, hX, rfl⟩
    · rintro ⟨_, _, hX, _⟩; exact hX
  have hdisj : Set.PairwiseDisjoint (singleBlockProj S i : Set (Assignment k))
      (fun u => rowFiber S i u) := by
    intro u₁ _ u₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro X h1 h2
    exact hne (((Finset.mem_filter.mp h1).2).symm.trans (Finset.mem_filter.mp h2).2)
  conv_lhs => rw [hbi]
  exact Finset.card_biUnion hdisj

/-- **GMWW Conditioning Lemma on a `c`-Predictable Block:**
if `S ⊆ (Fin m → Assignment k)` has deficiency at most `d` (`2 ^ (m · k) ≤ 2 ^ d · |S|`) and
some row `i` takes value `u` with probability at least `2 ^ (-(k - c))` (`c ≤ k`, i.e.
`S.card ≤ 2 ^ (k - c) * (rowFiber S i u).card`), then conditioning on `X i = u` and projecting
onto the remaining `m - 1` blocks strictly reduces deficiency by `c` bits
(`2 ^ c · 2 ^ ((m - 1) · k) ≤ 2 ^ d · |(rowFiber S i u).image (maskRow i)|`, and in particular
`2 ^ ((m - 1) · k) ≤ 2 ^ (d - c) · |(rowFiber S i u).image (maskRow i)|` when `c ≤ d`, while
`d < c` is impossible). -/
theorem conditioning_reduces_deficiency_of_predictable_block {m k d c : Nat}
    [DecidableEq (Fin m → Assignment k)] [DecidableEq (Assignment k)]
    (hm : 1 ≤ m) (hck : c ≤ k)
    (S : Finset (Fin m → Assignment k)) (i : Fin m) (u : Assignment k)
    (hdef : HasDeficiencyAtMost Finset.univ S d)
    (hpred : S.card ≤ 2 ^ (k - c) * (rowFiber S i u).card) :
    ((rowFiber S i u).image (maskRow i)).card = (rowFiber S i u).card ∧
    2 ^ c * 2 ^ ((m - 1) * k) ≤ 2 ^ d * ((rowFiber S i u).image (maskRow i)).card := by
  have hinj : Set.InjOn (maskRow i) ((rowFiber S i u) : Set (Fin m → Assignment k)) := by
    intro X hX Y hY heq
    have hXu := (Finset.mem_filter.mp hX).2
    have hYu := (Finset.mem_filter.mp hY).2
    funext j
    by_cases hj : j = i
    · subst hj; exact hXu.trans hYu.symm
    · have hj_eq := congrFun heq j
      dsimp only [maskRow] at hj_eq
      simp only [hj, ↓reduceIte] at hj_eq
      exact hj_eq
  have hcard_eq : ((rowFiber S i u).image (maskRow i)).card = (rowFiber S i u).card :=
    Finset.card_image_of_injOn hinj
  refine ⟨hcard_eq, ?_⟩
  rw [hcard_eq]
  have hdef' : 2 ^ (m * k) ≤ 2 ^ d * S.card := by
    have h := hdef
    dsimp only [HasDeficiencyAtMost] at h
    rwa [card_allMats] at h
  have hpow_m : 2 ^ (m * k) = 2 ^ (k - c) * (2 ^ c * 2 ^ ((m - 1) * k)) := by
    have hm_eq : m * k = (k - c) + (c + (m - 1) * k) := by
      have h1 : m * k = k + (m - 1) * k := by
        obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
        simp [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      omega
    rw [hm_eq, Nat.pow_add, Nat.pow_add]
  have hmul : 2 ^ (k - c) * (2 ^ c * 2 ^ ((m - 1) * k)) ≤
      2 ^ (k - c) * (2 ^ d * (rowFiber S i u).card) := by
    calc
      2 ^ (k - c) * (2 ^ c * 2 ^ ((m - 1) * k)) = 2 ^ (m * k) := hpow_m.symm
      _ ≤ 2 ^ d * S.card := hdef'
      _ ≤ 2 ^ d * (2 ^ (k - c) * (rowFiber S i u).card) := Nat.mul_le_mul_left _ hpred
      _ = 2 ^ (k - c) * (2 ^ d * (rowFiber S i u).card) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by decide : 0 < 2))

/-- **Product-Domain Sub-Additive Deficiency Bound:**
if `dropBlockProj S i` has deficiency at least `d₁` (`2 ^ d₁ · |dropBlockProj S i| ≤ 2 ^ ((m-1)·k)`)
and every conditional fiber `colFiber S i M` has deficiency at least `d₂`
(`2 ^ d₂ · |colFiber S i M| ≤ 2 ^ k`), then `S` has deficiency at least `d₁ + d₂`
(`2 ^ (d₁ + d₂) · |S| ≤ 2 ^ (m · k)`). -/
theorem product_domain_deficiency_subadditive {m k d₁ d₂ : Nat}
    [DecidableEq (Fin m → Assignment k)] [DecidableEq (Assignment k)]
    (hm : 1 ≤ m) (S : Finset (Fin m → Assignment k)) (i : Fin m)
    (h1 : 2 ^ d₁ * (dropBlockProj S i).card ≤ 2 ^ ((m - 1) * k))
    (h2 : ∀ M ∈ dropBlockProj S i, 2 ^ d₂ * (colFiber S i M).card ≤ 2 ^ k) :
    2 ^ (d₁ + d₂) * S.card ≤ 2 ^ (m * k) := by
  have hsum := card_eq_sum_colFiber S i
  have hmul : 2 ^ (d₁ + d₂) * S.card =
      2 ^ d₁ * (∑ M ∈ dropBlockProj S i, 2 ^ d₂ * (colFiber S i M).card) := by
    rw [hsum, Nat.pow_add, Nat.mul_assoc, Finset.mul_sum]
  rw [hmul]
  have hsum_le : ∑ M ∈ dropBlockProj S i, 2 ^ d₂ * (colFiber S i M).card ≤
      (dropBlockProj S i).card * 2 ^ k := by
    calc
      ∑ M ∈ dropBlockProj S i, 2 ^ d₂ * (colFiber S i M).card
          ≤ ∑ _M ∈ dropBlockProj S i, 2 ^ k := Finset.sum_le_sum h2
      _ = (dropBlockProj S i).card * 2 ^ k := by simp
  have hstep : 2 ^ d₁ * ∑ M ∈ dropBlockProj S i, 2 ^ d₂ * (colFiber S i M).card ≤
      (2 ^ d₁ * (dropBlockProj S i).card) * 2 ^ k := by
    calc
      2 ^ d₁ * ∑ M ∈ dropBlockProj S i, 2 ^ d₂ * (colFiber S i M).card
          ≤ 2 ^ d₁ * ((dropBlockProj S i).card * 2 ^ k) := Nat.mul_le_mul_left _ hsum_le
      _ = (2 ^ d₁ * (dropBlockProj S i).card) * 2 ^ k := (Nat.mul_assoc _ _ _).symm
  have hm_eq : (m - 1) * k + k = m * k := by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    simp [Nat.add_mul, Nat.one_mul]
  calc
    2 ^ d₁ * ∑ M ∈ dropBlockProj S i, 2 ^ d₂ * (colFiber S i M).card
        ≤ (2 ^ d₁ * (dropBlockProj S i).card) * 2 ^ k := hstep
    _ ≤ 2 ^ ((m - 1) * k) * 2 ^ k := Nat.mul_le_mul_right _ h1
    _ = 2 ^ (m * k) := by rw [← Nat.pow_add, hm_eq]

/-- **Dense Fiber Existence (`exists_dense_colFiber_of_deficiency`):**
if `S ⊆ (Fin m → Assignment k)` has deficiency at most `d` (`2 ^ (m · k) ≤ 2 ^ d · |S|`),
then there exists a complement prefix `M ∈ dropBlockProj S i` whose conditional block-`i` fiber
`colFiber S i M` has deficiency at most `d` (`2 ^ k ≤ 2 ^ d · |colFiber S i M|`, hence when
`d < k`, `colFiber S i M` contains at least `2 ^ (k - d) ≥ 2` distinct block assignments). -/
theorem exists_dense_colFiber_of_deficiency {m k d : Nat}
    [DecidableEq (Fin m → Assignment k)] [DecidableEq (Assignment k)]
    (hm : 1 ≤ m) (S : Finset (Fin m → Assignment k)) (i : Fin m)
    (hdef : HasDeficiencyAtMost Finset.univ S d) :
    ∃ M ∈ dropBlockProj S i, 2 ^ k ≤ 2 ^ d * (colFiber S i M).card := by
  by_contra hno
  have hlt : ∀ M ∈ dropBlockProj S i, 2 ^ d * (colFiber S i M).card < 2 ^ k := by
    intro M hM
    exact Nat.lt_of_not_ge (fun hge => hno ⟨M, hM, hge⟩)
  have hsum := card_eq_sum_colFiber S i
  have hdrop_le : (dropBlockProj S i).card ≤ 2 ^ ((m - 1) * k) := by
    let rest : Finset (Fin m) := Finset.univ.erase i
    let proj : (Fin m → Assignment k) → (rest → Assignment k) := fun M j => M j.1
    have hproj_inj : Set.InjOn proj (dropBlockProj S i : Set (Fin m → Assignment k)) := by
      intro M₁ hM₁ M₂ hM₂ heq
      obtain ⟨X₁, _, rfl⟩ := Finset.mem_image.mp hM₁
      obtain ⟨X₂, _, rfl⟩ := Finset.mem_image.mp hM₂
      funext j
      dsimp only [maskRow]
      by_cases hj : j = i
      · subst hj; simp
      · have hjr : j ∈ rest := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
        simpa [proj, maskRow, hj] using congrFun heq ⟨j, hjr⟩
    have hcard : (dropBlockProj S i).card ≤ Fintype.card (rest → Assignment k) := by
      calc
        (dropBlockProj S i).card = ((dropBlockProj S i).image proj).card :=
          (Finset.card_image_of_injOn hproj_inj).symm
        _ ≤ Finset.univ.card := Finset.card_le_univ _
        _ = Fintype.card (rest → Assignment k) := Finset.card_univ
    have hrest_card : Fintype.card (rest → Assignment k) = 2 ^ ((m - 1) * k) := by
      rw [Fintype.card_fun, Fintype.card_coe]
      have hrc : rest.card = m - 1 := by
        dsimp only [rest]
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      rw [hrc]
      simp [Assignment, ← Nat.pow_mul, Nat.mul_comm]
    exact hcard.trans hrest_card.le
  have hS_pos : 0 < S.card := by
    have hdef' : 2 ^ (m * k) ≤ 2 ^ d * S.card := by
      have h := hdef
      dsimp only [HasDeficiencyAtMost] at h
      rwa [card_allMats] at h
    have h2 : 0 < 2 ^ (m * k) := Nat.pow_pos (by decide)
    exact Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le h2 hdef')
  have hdrop_ne : (dropBlockProj S i).Nonempty := by
    obtain ⟨X, hX⟩ := Finset.card_pos.mp hS_pos
    exact ⟨maskRow i X, Finset.mem_image.mpr ⟨X, hX, rfl⟩⟩
  have hsum_strict : ∑ M ∈ dropBlockProj S i, 2 ^ d * (colFiber S i M).card <
      ∑ _M ∈ dropBlockProj S i, 2 ^ k :=
    Finset.sum_lt_sum (fun M hM => (hlt M hM).le)
      (let ⟨M₀, hM₀⟩ := hdrop_ne; ⟨M₀, hM₀, hlt M₀ hM₀⟩)
  have hmul_strict : 2 ^ d * S.card < (dropBlockProj S i).card * 2 ^ k := by
    rw [hsum, Finset.mul_sum]
    simpa using hsum_strict
  have hm_eq : (m - 1) * k + k = m * k := by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    simp [Nat.add_mul, Nat.one_mul]
  have hcontra : 2 ^ (m * k) < 2 ^ (m * k) := by
    have hdef' : 2 ^ (m * k) ≤ 2 ^ d * S.card := by
      have h := hdef
      dsimp only [HasDeficiencyAtMost] at h
      rwa [card_allMats] at h
    calc
      2 ^ (m * k) ≤ 2 ^ d * S.card := hdef'
      _ < (dropBlockProj S i).card * 2 ^ k := hmul_strict
      _ ≤ 2 ^ ((m - 1) * k) * 2 ^ k := Nat.mul_le_mul_right _ hdrop_le
      _ = 2 ^ (m * k) := by rw [← Nat.pow_add, hm_eq]
  exact Nat.lt_irrefl _ hcontra

end PNP.PredictabilityAndDeficiencyCore
