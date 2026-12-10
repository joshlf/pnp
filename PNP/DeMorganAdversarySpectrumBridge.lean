/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.DeMorganNoiseStabilityFourierTheorem
import PNP.NearMaxCircuitAndLinearBounds
import PNP.HeytingFPBinaryBridge
import PNP.NaturalProofsBarrier
import PNP.AlgebrizationBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Generalized Khrapchenko–Adversary Bridge, Inline `[LLS06]`, and Barrier Synthesis

Completes the formalization of Ganor, Komargodski, Lee, and Raz,
*On the Noise Stability of Small De Morgan Formulas*,
ECCC TR12-174 Revision 1 (2013-09-03, `https://eccc.weizmann.ac.il/report/2012/174/`),
subsuming v0 (2012-12-12, Ganor–Komargodski–Raz), by lifting the formula-size spectrum
bounds onto the non-negative quantum adversary bound `Adv(f)²`, discharging `[LLS06]` inline,
and integrating with `B_2`/`U_2` circuits, `BinaryMachine` polynomial time, and complexity barriers.

## Main Components

1. **Section 1 — Operator Norm (`Definition 2.6`) & Kronecker Product (`Definition 2.7`):**
   - Defines Rayleigh-quotient operator norm `matOpNorm M` via `HasOpNormBound M c` (zero SVD/eigenvalue
     machinery) and verifies the corrected second block row `a_{1 l} B` in `kronProd` (`kronProd_fin2_rep`).
   - Proves entrywise-monotone submultiplicativity `HasOpNormBound_kron_of_nonneg`, builds `boolMatP p`
     (`norm ≤ 1`) and `boolMatQ p` (`norm ≤ p`), and proves `HasOpNormBound (noiseStepMat p i) p`
     for the `i`-th coordinate step matrix `R_i = P^{⊗i} ⊗ Q ⊗ P^{⊗(n-1-i)}`.

2. **Section 2 — Non-Negative Quantum Adversary Bound (`Definition 5.1`), Inline `[LLS06]`, & `Lemma 5.2`:**
   - Defines `advRestrict`, admissible matrices `IsAdversaryMatrix f Γ`, and `advBound f := Adv(f)`.
   - Proves `[LLS06]` (`L(f) ≥ Adv(f)²`) **completely inline** (`dmFormula_hasOpNormBound`,
     `adv_sq_le_dmFormula_leafSize`, `adv_sq_le_minLeafSize`) via direct Cauchy–Schwarz structural
     induction on `DMFormula n`.
   - Proves `Lemma 5.2` both in division-free squared form (`lemma52_Hp_sq_le_adv`) and exact quotient
     form (`lemma52_adv_ge`), plus `adv_sq_ge_classicalKhrapchenko` (`K(A, B) ≤ Adv(f)²`).

3. **Section 3 — Adversary-Lifted Spectrum Theorems:**
   - Lifts `Theorem 1.2`, `Corollary 1.3`, `Corollary 8.4`, repaired `Theorem 1.4` (`K ≥ 2` plus
     constant-function `K = 1` guard), and `Corollary 8.1` to `advBound f ^ 2`.

4. **Section 4 — `Type 0` Computational Bridges & Complexity Barrier Syntheses:**
   - Compiles arbitrary `DMFormula n` into well-formed `U_2` `B2Circuit` (`size ≤ φ.leafSize`),
     proves quadratic vs. linear `Adv(PARITY_n)² ≥ n²` vs. `B_2` `≤ n` separation (`parityB2Circuit`),
     places `parityWordBool` in uniform clocked `BinaryMachine` `P` (`BMDecidableInP`),
     and proves `gkr12_three_barriers_and_evasion_synthesis` alongside the isolated capstone
     `gkr12_peano_consistent_grand_barrier_capstone`.
-/

namespace PNP.DeMorganAdversarySpectrumBridge

open scoped BigOperators
open PNP.Hastad98FormulaShrinkCore
open PNP.Hastad98RestrictionShrink2Core
open PNP.DeMorganGeneralizedKhrapchenkoCore
open PNP.DeMorganNoiseStabilityFourierTheorem
open PNP.NearMaxCircuitAndLinearBounds

/-! ## Section 1: Matrix Operator Norm (`Definition 2.6`) & Kronecker Product (`Definition 2.7`) -/

section MatrixNormAndKronecker

/-- Squared Euclidean norm `‖u‖₂² = ∑ x, u(x)²` on finite index type `α`. -/
def vecNormSq {α : Type*} [Fintype α] (u : α → ℝ) : ℝ :=
  ∑ x : α, u x ^ 2

/-- Every `vecNormSq u` is non-negative. -/
theorem vecNormSq_nonneg {α : Type*} [Fintype α] (u : α → ℝ) : 0 ≤ vecNormSq u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Bilinear form `uᵀ M v = ∑_x ∑_y u(x) M(x, y) v(y)`. -/
def bilinForm {α β : Type*} [Fintype α] [Fintype β] (M : α → β → ℝ)
    (u : α → ℝ) (v : β → ℝ) : ℝ :=
  ∑ x : α, ∑ y : β, u x * M x y * v y

/-- Bilinear-form operator norm certificate (`Definition 2.6`): `0 ≤ c` and
`(uᵀ M v)² ≤ c² · ‖u‖₂² · ‖v‖₂²` for all `u, v`. -/
def HasOpNormBound {α β : Type*} [Fintype α] [Fintype β] (M : α → β → ℝ) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ (u : α → ℝ) (v : β → ℝ),
    bilinForm M u v ^ 2 ≤ c ^ 2 * vecNormSq u * vecNormSq v

/-- Extract `|uᵀ M v| ≤ c · √(‖u‖₂²) · √(‖v‖₂²)` from `HasOpNormBound M c`. -/
theorem abs_bilinForm_le_of_bound {α β : Type*} [Fintype α] [Fintype β]
    {M : α → β → ℝ} {c : ℝ} (h : HasOpNormBound M c) (u : α → ℝ) (v : β → ℝ) :
    |bilinForm M u v| ≤ c * Real.sqrt (vecNormSq u) * Real.sqrt (vecNormSq v) := by
  have hc := h.1
  have hu := vecNormSq_nonneg u
  have hv := vecNormSq_nonneg v
  have hrhs_nn : 0 ≤ c * Real.sqrt (vecNormSq u) * Real.sqrt (vecNormSq v) := by positivity
  have hsq : bilinForm M u v ^ 2 ≤ (c * Real.sqrt (vecNormSq u) * Real.sqrt (vecNormSq v)) ^ 2 := by
    calc bilinForm M u v ^ 2
        ≤ c ^ 2 * vecNormSq u * vecNormSq v := h.2 u v
      _ = c ^ 2 * (Real.sqrt (vecNormSq u)) ^ 2 * (Real.sqrt (vecNormSq v)) ^ 2 := by
          rw [Real.sq_sqrt hu, Real.sq_sqrt hv]
      _ = (c * Real.sqrt (vecNormSq u) * Real.sqrt (vecNormSq v)) ^ 2 := by ring
  exact (abs_le_of_sq_le_sq' (by rwa [sq_abs]) hrhs_nn).2

/-- Construct `HasOpNormBound M c` from the linear absolute-value inequality. -/
theorem hasOpNormBound_of_abs_le {α β : Type*} [Fintype α] [Fintype β]
    {M : α → β → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ (u : α → ℝ) (v : β → ℝ),
      |bilinForm M u v| ≤ c * Real.sqrt (vecNormSq u) * Real.sqrt (vecNormSq v)) :
    HasOpNormBound M c := by
  refine ⟨hc, fun u v => ?_⟩
  have hu := vecNormSq_nonneg u
  have hv := vecNormSq_nonneg v
  have hsq := mul_self_le_mul_self (abs_nonneg (bilinForm M u v)) (h u v)
  rw [abs_mul_abs_self] at hsq
  calc bilinForm M u v ^ 2
      = bilinForm M u v * bilinForm M u v := sq _
    _ ≤ (c * Real.sqrt (vecNormSq u) * Real.sqrt (vecNormSq v)) *
          (c * Real.sqrt (vecNormSq u) * Real.sqrt (vecNormSq v)) := hsq
    _ = c ^ 2 * (Real.sqrt (vecNormSq u) ^ 2) * (Real.sqrt (vecNormSq v) ^ 2) := by ring
    _ = c ^ 2 * vecNormSq u * vecNormSq v := by rw [Real.sq_sqrt hu, Real.sq_sqrt hv]

/-- Frobenius upper bound: every matrix satisfies `HasOpNormBound M (√(∑ x y, M x y ^ 2))`. -/
theorem hasOpNormBound_frobenius {α β : Type*} [Fintype α] [Fintype β] (M : α → β → ℝ) :
    HasOpNormBound M (Real.sqrt (∑ x : α, ∑ y : β, M x y ^ 2)) := by
  refine ⟨Real.sqrt_nonneg _, fun u v => ?_⟩
  have hfro_nn : 0 ≤ ∑ x : α, ∑ y : β, M x y ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.sq_sqrt hfro_nn]
  have hbilin : bilinForm M u v = ∑ p : α × β, (u p.1 * v p.2) * M p.1 p.2 := by
    unfold bilinForm
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (α × β))
    (fun p : α × β => u p.1 * v p.2) (fun p : α × β => M p.1 p.2)
  have hsum_uv : (∑ p : α × β, (u p.1 * v p.2) ^ 2) = vecNormSq u * vecNormSq v := by
    rw [Fintype.sum_prod_type]
    unfold vecNormSq
    simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
  have hsum_M : (∑ p : α × β, M p.1 p.2 ^ 2) = ∑ x : α, ∑ y : β, M x y ^ 2 :=
    Fintype.sum_prod_type _
  rw [← hbilin, hsum_uv, hsum_M] at hcs
  linarith [hcs]

/-- Spectral / Rayleigh operator norm (`Definition 2.6`):
`matOpNorm M = sInf { c | HasOpNormBound M c }`. -/
noncomputable def matOpNorm {α β : Type*} [Fintype α] [Fintype β] (M : α → β → ℝ) : ℝ :=
  sInf { c : ℝ | HasOpNormBound M c }

/-- Helper: `{c | HasOpNormBound M c}` is nonempty and bounded below by `0`. -/
private theorem matOpNorm_set_props {α β : Type*} [Fintype α] [Fintype β] (M : α → β → ℝ) :
    { c : ℝ | HasOpNormBound M c }.Nonempty ∧ BddBelow { c : ℝ | HasOpNormBound M c } :=
  ⟨⟨_, hasOpNormBound_frobenius M⟩, ⟨0, fun _ hc => hc.1⟩⟩

/-- Every matrix has non-negative operator norm `0 ≤ matOpNorm M`. -/
theorem matOpNorm_nonneg {α β : Type*} [Fintype α] [Fintype β] (M : α → β → ℝ) :
    0 ≤ matOpNorm M :=
  le_csInf (matOpNorm_set_props M).1 (fun _ hc => hc.1)

/-- `matOpNorm M ≤ c` whenever `HasOpNormBound M c`. -/
theorem matOpNorm_le_of_bound {α β : Type*} [Fintype α] [Fintype β]
    {M : α → β → ℝ} {c : ℝ} (h : HasOpNormBound M c) :
    matOpNorm M ≤ c :=
  csInf_le (matOpNorm_set_props M).2 h

/-- Every matrix achieves its own `matOpNorm`: `HasOpNormBound M (matOpNorm M)`. -/
theorem hasOpNormBound_matOpNorm {α β : Type*} [Fintype α] [Fintype β] (M : α → β → ℝ) :
    HasOpNormBound M (matOpNorm M) := by
  refine hasOpNormBound_of_abs_le (matOpNorm_nonneg M) fun u v => ?_
  by_cases hu : vecNormSq u = 0
  · have hu0 : ∀ x, u x = 0 := by
      intro x
      have hsum0 : ∑ x' : α, u x' ^ 2 = 0 := hu
      have hxsq := (Finset.sum_eq_zero_iff_of_nonneg fun x' _ => sq_nonneg (u x')).mp
        hsum0 x (Finset.mem_univ x)
      exact sq_eq_zero_iff.mp hxsq
    have hbilin : bilinForm M u v = 0 := by
      unfold bilinForm
      exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by simp [hu0 x]
    rw [hbilin, abs_zero, hu, Real.sqrt_zero, mul_zero, zero_mul]
  · by_cases hv : vecNormSq v = 0
    · have hv0 : ∀ y, v y = 0 := by
        intro y
        have hsum0 : ∑ y' : β, v y' ^ 2 = 0 := hv
        have hysq := (Finset.sum_eq_zero_iff_of_nonneg fun y' _ => sq_nonneg (v y')).mp
          hsum0 y (Finset.mem_univ y)
        exact sq_eq_zero_iff.mp hysq
      have hbilin : bilinForm M u v = 0 := by
        unfold bilinForm
        exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by simp [hv0 y]
      rw [hbilin, abs_zero, hv, Real.sqrt_zero, mul_zero]
    · have hu_pos : 0 < vecNormSq u := lt_of_le_of_ne (vecNormSq_nonneg u) (Ne.symm hu)
      have hv_pos : 0 < vecNormSq v := lt_of_le_of_ne (vecNormSq_nonneg v) (Ne.symm hv)
      have hden_pos : 0 < Real.sqrt (vecNormSq u) * Real.sqrt (vecNormSq v) :=
        mul_pos (Real.sqrt_pos.mpr hu_pos) (Real.sqrt_pos.mpr hv_pos)
      have hratio : |bilinForm M u v| / (Real.sqrt (vecNormSq u) * Real.sqrt (vecNormSq v)) ≤
          matOpNorm M := by
        refine le_csInf (matOpNorm_set_props M).1 fun c hc => ?_
        rw [div_le_iff₀ hden_pos]
        simpa [mul_assoc] using abs_bilinForm_le_of_bound hc u v
      have hmul := mul_le_mul_of_nonneg_right hratio (le_of_lt hden_pos)
      rw [div_mul_cancel₀ _ (ne_of_gt hden_pos)] at hmul
      simpa [mul_assoc] using hmul

/-- Rayleigh lower bound (`Definition 2.6`): for any `u, v`,
`|uᵀ M v| ≤ ‖M‖ · √(‖u‖₂²) · √(‖v‖₂²)`, and `(uᵀ M v)² ≤ ‖M‖² · ‖u‖₂² · ‖v‖₂²`. -/
theorem rayleigh_le_matOpNorm {α β : Type*} [Fintype α] [Fintype β] (M : α → β → ℝ)
    (u : α → ℝ) (v : β → ℝ) :
    |bilinForm M u v| ≤ matOpNorm M * Real.sqrt (vecNormSq u) * Real.sqrt (vecNormSq v) ∧
    bilinForm M u v ^ 2 ≤ matOpNorm M ^ 2 * vecNormSq u * vecNormSq v :=
  ⟨abs_bilinForm_le_of_bound (hasOpNormBound_matOpNorm M) u v,
    (hasOpNormBound_matOpNorm M).2 u v⟩

/-- Entrywise scaling preserves `HasOpNormBound`: if `HasOpNormBound M c` and `0 ≤ k`,
then `HasOpNormBound (fun x y => k * M x y) (k * c)`. -/
theorem hasOpNormBound_scale {α β : Type*} [Fintype α] [Fintype β]
    {M : α → β → ℝ} {c k : ℝ} (hk : 0 ≤ k) (h : HasOpNormBound M c) :
    HasOpNormBound (fun x y => k * M x y) (k * c) := by
  refine ⟨mul_nonneg hk h.1, fun u v => ?_⟩
  have hbilin : bilinForm (fun x y => k * M x y) u v = k * bilinForm M u v := by
    unfold bilinForm
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [hbilin, mul_pow, mul_pow]
  have h2 := h.2 u v
  nlinarith [sq_nonneg k]

/-- Positive homogeneity of `matOpNorm`: `0 ≤ k → matOpNorm (fun x y => k * M x y) = k * matOpNorm M`. -/
theorem matOpNorm_scale {α β : Type*} [Fintype α] [Fintype β]
    (M : α → β → ℝ) {k : ℝ} (hk : 0 ≤ k) :
    matOpNorm (fun x y => k * M x y) = k * matOpNorm M := by
  by_cases hk0 : k = 0
  · subst hk0
    apply le_antisymm
    · exact matOpNorm_le_of_bound (by simpa using hasOpNormBound_scale (le_refl 0) (hasOpNormBound_matOpNorm M))
    · rw [zero_mul]; exact matOpNorm_nonneg _
  · have hk_pos : 0 < k := lt_of_le_of_ne hk (Ne.symm hk0)
    apply le_antisymm
    · exact matOpNorm_le_of_bound (hasOpNormBound_scale hk (hasOpNormBound_matOpNorm M))
    · have hinv := hasOpNormBound_scale (inv_nonneg.mpr hk)
        (hasOpNormBound_matOpNorm (fun x y => k * M x y))
      have hM : (fun x y => k⁻¹ * (k * M x y)) = M := by
        funext x y; field_simp [hk0]
      rw [hM] at hinv
      have hle := matOpNorm_le_of_bound hinv
      have hmul := mul_le_mul_of_nonneg_left hle hk
      have hsimp : k * (k⁻¹ * matOpNorm (fun x y => k * M x y)) =
          matOpNorm (fun x y => k * M x y) := by
        field_simp [hk0]
      linarith [hsimp]

/-- Entrywise absolute-value domination preserves `HasOpNormBound`:
if `∀ x y, |M' x y| ≤ M x y` and `HasOpNormBound M c`, then `HasOpNormBound M' c`. -/
theorem hasOpNormBound_of_abs_entry_le {α β : Type*} [Fintype α] [Fintype β]
    {M M' : α → β → ℝ} {c : ℝ}
    (hle : ∀ x y, |M' x y| ≤ M x y) (h : HasOpNormBound M c) :
    HasOpNormBound M' c := by
  refine hasOpNormBound_of_abs_le h.1 fun u v => ?_
  let u' : α → ℝ := fun x => |u x|
  let v' : β → ℝ := fun y => |v y|
  have hu' : vecNormSq u' = vecNormSq u := by
    unfold vecNormSq u'
    refine Finset.sum_congr rfl fun x _ => sq_abs _
  have hv' : vecNormSq v' = vecNormSq v := by
    unfold vecNormSq v'
    refine Finset.sum_congr rfl fun y _ => sq_abs _
  have h1 : |bilinForm M' u v| ≤ ∑ x : α, ∑ y : β, |u x| * |M' x y| * |v y| := by
    unfold bilinForm
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine Finset.sum_le_sum fun x _ => ?_
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine Finset.sum_le_sum fun y _ => ?_
    rw [abs_mul, abs_mul]
  have h2 : (∑ x : α, ∑ y : β, |u x| * |M' x y| * |v y|) ≤ bilinForm M u' v' := by
    unfold bilinForm
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    dsimp only [u', v']
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hle x y) (abs_nonneg _)) (abs_nonneg _)
  have h3 := abs_bilinForm_le_of_bound h u' v'
  rw [hu', hv'] at h3
  exact le_trans (le_trans h1 h2) (le_trans (le_abs_self _) h3)

/-- Unconditional submatrix masking (`P x ∧ Q y`) preserves `HasOpNormBound M c` for arbitrary-sign `M`. -/
theorem hasOpNormBound_submatrix {α β : Type*} [Fintype α] [Fintype β]
    (M : α → β → ℝ) (P : α → Prop) (Q : β → Prop) [DecidablePred P] [DecidablePred Q]
    {c : ℝ} (h : HasOpNormBound M c) :
    HasOpNormBound (fun x y => if P x ∧ Q y then M x y else 0) c := by
  refine ⟨h.1, fun u v => ?_⟩
  let u' : α → ℝ := fun x => if P x then u x else 0
  let v' : β → ℝ := fun y => if Q y then v y else 0
  have hbilin : bilinForm (fun x y => if P x ∧ Q y then M x y else 0) u v = bilinForm M u' v' := by
    unfold bilinForm u' v'
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases hp : P x <;> by_cases hq : Q y <;> simp [hp, hq]
  have hu' : vecNormSq u' ≤ vecNormSq u := by
    unfold vecNormSq u'
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hp : P x
    · simp [hp]
    · simp [hp, sq_nonneg]
  have hv' : vecNormSq v' ≤ vecNormSq v := by
    unfold vecNormSq v'
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases hq : Q y
    · simp [hq]
    · simp [hq, sq_nonneg]
  rw [hbilin]
  have hM := h.2 u' v'
  have hc2 : 0 ≤ c ^ 2 := sq_nonneg _
  have hu_nn := vecNormSq_nonneg u'
  have hv_nn := vecNormSq_nonneg v
  calc bilinForm M u' v' ^ 2
      ≤ c ^ 2 * vecNormSq u' * vecNormSq v' := hM
    _ ≤ c ^ 2 * vecNormSq u' * vecNormSq v :=
        mul_le_mul_of_nonneg_left hv' (mul_nonneg hc2 hu_nn)
    _ ≤ c ^ 2 * vecNormSq u * vecNormSq v := by
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu' hv_nn) hc2

/-- Triangle inequality for finite sums of matrices:
`HasOpNormBound (fun x y => ∑ i, M i x y) (∑ i, c i)` when `∀ i, HasOpNormBound (M i) (c i)`. -/
theorem hasOpNormBound_sum {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β]
    (M : ι → α → β → ℝ) (c : ι → ℝ) (hc : ∀ i, HasOpNormBound (M i) (c i)) :
    HasOpNormBound (fun x y => ∑ i : ι, M i x y) (∑ i : ι, c i) := by
  refine hasOpNormBound_of_abs_le (Finset.sum_nonneg fun i _ => (hc i).1) fun u v => ?_
  have hbilin : bilinForm (fun x y => ∑ i : ι, M i x y) u v = ∑ i : ι, bilinForm (M i) u v := by
    unfold bilinForm
    have hxy : ∀ (x : α) (y : β), u x * (∑ i : ι, M i x y) * v y = ∑ i : ι, u x * M i x y * v y := by
      intro x y
      rw [Finset.mul_sum, Finset.sum_mul]
    simp_rw [hxy]
    have hswap : ∀ x : α,
        (∑ y : β, ∑ i : ι, u x * M i x y * v y) = ∑ i : ι, ∑ y : β, u x * M i x y * v y :=
      fun _ => Finset.sum_comm
    simp_rw [hswap]
    exact Finset.sum_comm
  rw [hbilin]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  have hterm : ∀ i : ι, |bilinForm (M i) u v| ≤
      c i * Real.sqrt (vecNormSq u) * Real.sqrt (vecNormSq v) :=
    fun i => abs_bilinForm_le_of_bound (hc i) u v
  refine le_trans (Finset.sum_le_sum fun i _ => hterm i) ?_
  simp_rw [← Finset.sum_mul]
  exact le_refl _

/-- Kronecker (tensor) product of matrices `A : α₁ → β₁ → ℝ` and `B : α₂ → β₂ → ℝ`
(`Definition 2.7`): `(A ⊗ B)((i₁, i₂), (j₁, j₂)) = A i₁ j₁ * B i₂ j₂`. -/
def kronProd {α₁ β₁ α₂ β₂ : Type*} (A : α₁ → β₁ → ℝ) (B : α₂ → β₂ → ℝ) :
    (α₁ × α₂) → (β₁ × β₂) → ℝ :=
  fun p q => A p.1 q.1 * B p.2 q.2

/-- Explicit verification of the repaired `2 × 2` Kronecker product block layout (`Definition 2.7`),
ensuring the second block row has `a_{1, 0} B` and `a_{1, 1} B` (fixing the paper's `a_{1 l} B`
display typo in row 2). -/
theorem kronProd_fin2_rep {α β : Type*} (A : Fin 2 → Fin 2 → ℝ) (B : α → β → ℝ)
    (i₂ : α) (j₂ : β) :
    kronProd A B (0, i₂) (0, j₂) = A 0 0 * B i₂ j₂ ∧
    kronProd A B (0, i₂) (1, j₂) = A 0 1 * B i₂ j₂ ∧
    kronProd A B (1, i₂) (0, j₂) = A 1 0 * B i₂ j₂ ∧
    kronProd A B (1, i₂) (1, j₂) = A 1 1 * B i₂ j₂ :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Entrywise non-negative Kronecker norm bound without SVD:
if `0 ≤ A x y`, `HasOpNormBound A cA`, and `HasOpNormBound B cB`, then
`HasOpNormBound (kronProd A B) (cA * cB)`. -/
theorem hasOpNormBound_kron_of_nonneg {α₁ β₁ α₂ β₂ : Type*}
    [Fintype α₁] [Fintype β₁] [Fintype α₂] [Fintype β₂]
    {A : α₁ → β₁ → ℝ} {B : α₂ → β₂ → ℝ} {cA cB : ℝ}
    (hAnn : ∀ x y, 0 ≤ A x y) (hA : HasOpNormBound A cA) (hB : HasOpNormBound B cB) :
    HasOpNormBound (kronProd A B) (cA * cB) := by
  refine hasOpNormBound_of_abs_le (mul_nonneg hA.1 hB.1) fun u v => ?_
  let U₁ : α₁ → ℝ := fun x₁ => Real.sqrt (vecNormSq (fun x₂ => u (x₁, x₂)))
  let V₁ : β₁ → ℝ := fun y₁ => Real.sqrt (vecNormSq (fun y₂ => v (y₁, y₂)))
  have hU₁_norm : vecNormSq U₁ = vecNormSq u := by
    unfold vecNormSq U₁
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    exact Real.sq_sqrt (vecNormSq_nonneg _)
  have hV₁_norm : vecNormSq V₁ = vecNormSq v := by
    unfold vecNormSq V₁
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y₁ _ => ?_
    exact Real.sq_sqrt (vecNormSq_nonneg _)
  have hfactor : bilinForm (kronProd A B) u v =
      ∑ x₁ : α₁, ∑ y₁ : β₁,
        A x₁ y₁ * bilinForm B (fun x₂ => u (x₁, x₂)) (fun y₂ => v (y₁, y₂)) := by
    unfold bilinForm kronProd
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun x₂ _ =>
      Finset.sum_congr rfl fun y₂ _ => by ring
  have hbound1 :
      |bilinForm (kronProd A B) u v| ≤ cB * bilinForm A U₁ V₁ := by
    rw [hfactor]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hinner : ∀ x₁ : α₁,
        |∑ y₁ : β₁, A x₁ y₁ * bilinForm B (fun x₂ => u (x₁, x₂)) (fun y₂ => v (y₁, y₂))| ≤
        ∑ y₁ : β₁, A x₁ y₁ * (cB * U₁ x₁ * V₁ y₁) := by
      intro x₁
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      refine Finset.sum_le_sum fun y₁ _ => ?_
      rw [abs_mul, abs_of_nonneg (hAnn x₁ y₁)]
      exact mul_le_mul_of_nonneg_left
        (abs_bilinForm_le_of_bound hB (fun x₂ => u (x₁, x₂)) (fun y₂ => v (y₁, y₂)))
        (hAnn x₁ y₁)
    refine le_trans (Finset.sum_le_sum fun x₁ _ => hinner x₁) ?_
    unfold bilinForm
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y₁ _ => le_of_eq (by ring)
  have hbound2 : bilinForm A U₁ V₁ ≤ cA * Real.sqrt (vecNormSq u) * Real.sqrt (vecNormSq v) := by
    have hAabs := abs_bilinForm_le_of_bound hA U₁ V₁
    rw [hU₁_norm, hV₁_norm] at hAabs
    exact le_trans (le_abs_self _) hAabs
  have hfinal := mul_le_mul_of_nonneg_left hbound2 hB.1
  calc |bilinForm (kronProd A B) u v|
      ≤ cB * bilinForm A U₁ V₁ := hbound1
    _ ≤ cB * (cA * Real.sqrt (vecNormSq u) * Real.sqrt (vecNormSq v)) := hfinal
    _ = cA * cB * Real.sqrt (vecNormSq u) * Real.sqrt (vecNormSq v) := by ring

/-- `2 × 2` symmetric noise transition matrix `P` (`[1-p, p; p, 1-p]`). -/
def boolMatP (p : ℝ) (x y : Bool) : ℝ :=
  if x = y then 1 - p else p

/-- `2 × 2` bit-flip transition matrix `Q` (`[0, p; p, 0]`). -/
def boolMatQ (p : ℝ) (x y : Bool) : ℝ :=
  if x = y then 0 else p

/-- For `p ∈ [0, 1]`, every entry of `boolMatP p` is non-negative. -/
theorem boolMatP_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x y : Bool) :
    0 ≤ boolMatP p x y := by
  unfold boolMatP
  split_ifs <;> linarith

/-- For `0 ≤ p`, every entry of `boolMatQ p` is non-negative. -/
theorem boolMatQ_nonneg {p : ℝ} (hp0 : 0 ≤ p) (x y : Bool) :
    0 ≤ boolMatQ p x y := by
  unfold boolMatQ
  split_ifs <;> linarith

/-- `boolMatQ p` has operator norm bound `p` (`0 ≤ p`). -/
theorem hasOpNormBound_boolMatQ {p : ℝ} (hp0 : 0 ≤ p) :
    HasOpNormBound (boolMatQ p) p := by
  refine ⟨hp0, fun u v => ?_⟩
  unfold bilinForm vecNormSq boolMatQ
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true]
  nlinarith [sq_nonneg (u true * v true - u false * v false), sq_nonneg p]

/-- `boolMatP p` has operator norm bound `1` (`0 ≤ p ≤ 1`). -/
theorem hasOpNormBound_boolMatP {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    HasOpNormBound (boolMatP p) 1 := by
  refine hasOpNormBound_of_abs_le zero_le_one fun u v => ?_
  unfold bilinForm vecNormSq boolMatP
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true]
  have hid_eq :
      u true * (1 - p) * v true + u true * p * v false +
        (u false * p * v true + u false * (1 - p) * v false) =
      (1 - p) * (u true * v true + u false * v false) +
        p * (u true * v false + u false * v true) := by ring
  rw [hid_eq]
  let R : ℝ := Real.sqrt (u true ^ 2 + u false ^ 2) * Real.sqrt (v true ^ 2 + v false ^ 2)
  have hR_nn : 0 ≤ R := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hu_nn : 0 ≤ u true ^ 2 + u false ^ 2 := by positivity
  have hv_nn : 0 ≤ v true ^ 2 + v false ^ 2 := by positivity
  have hRsq : R ^ 2 = (u true ^ 2 + u false ^ 2) * (v true ^ 2 + v false ^ 2) := by
    dsimp only [R]; rw [mul_pow, Real.sq_sqrt hu_nn, Real.sq_sqrt hv_nn]
  have hterm1 : |u true * v true + u false * v false| ≤ R := by
    refine (abs_le_of_sq_le_sq' ?_ hR_nn).2
    rw [sq_abs, hRsq]
    nlinarith [sq_nonneg (u true * v false - u false * v true)]
  have hterm2 : |u true * v false + u false * v true| ≤ R := by
    refine (abs_le_of_sq_le_sq' ?_ hR_nn).2
    rw [sq_abs, hRsq]
    nlinarith [sq_nonneg (u true * v true - u false * v false)]
  have htri := abs_add_le ((1 - p) * (u true * v true + u false * v false))
    (p * (u true * v false + u false * v true))
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hp1), abs_of_nonneg hp0] at htri
  have hcomb : (1 - p) * |u true * v true + u false * v false| +
      p * |u true * v false + u false * v true| ≤ (1 - p) * R + p * R :=
    add_le_add (mul_le_mul_of_nonneg_left hterm1 (sub_nonneg.mpr hp1))
      (mul_le_mul_of_nonneg_left hterm2 hp0)
  have h1R : (1 - p) * R + p * R =
      1 * Real.sqrt (u true ^ 2 + u false ^ 2) * Real.sqrt (v true ^ 2 + v false ^ 2) := by
    dsimp only [R]; ring
  exact le_trans (le_trans htri hcomb) (le_of_eq h1R)

/-- Coordinatewise tensor-product matrix `∏ i, M i (x i) (y i)` on `{0, 1}ⁿ`. -/
def coordProdMat {n : Nat} (M : Fin n → Bool → Bool → ℝ) (x y : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, M i (x i) (y i)

/-- Inductive tensor operator-norm bound: if `∀ i x y, 0 ≤ M i x y` and `HasOpNormBound (M i) (c i)`,
then `HasOpNormBound (coordProdMat M) (∏ i, c i)`. -/
theorem hasOpNormBound_coordProdMat :
    ∀ {n : Nat} (M : Fin n → Bool → Bool → ℝ) (c : Fin n → ℝ),
      (∀ i x y, 0 ≤ M i x y) →
      (∀ i, HasOpNormBound (M i) (c i)) →
      HasOpNormBound (coordProdMat M) (∏ i : Fin n, c i)
  | 0, _, _, _, _ => by
      refine ⟨by simp, fun u v => ?_⟩
      have huniq : ∀ x : Fin 0 → Bool, x = Fin.elim0 := fun x => funext fun i => Fin.elim0 i
      have hsum : ∀ g : (Fin 0 → Bool) → ℝ, (∑ x : Fin 0 → Bool, g x) = g Fin.elim0 := by
        intro g
        rw [Fintype.sum_unique]
        exact congrArg g (huniq _)
      unfold bilinForm vecNormSq coordProdMat
      rw [hsum]
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
      rw [hsum (fun _ => _), hsum (fun x => u x ^ 2), hsum (fun y => v y ^ 2)]
      ring_nf; exact le_refl _
  | n + 1, M, c, hMnn, hMb => by
      let M₀ : Bool → Bool → ℝ := M 0
      let M' : (Fin n → Bool) → (Fin n → Bool) → ℝ := coordProdMat (fun i => M i.succ)
      have ih := hasOpNormBound_coordProdMat (fun i => M i.succ) (fun i => c i.succ)
        (fun i => hMnn i.succ) (fun i => hMb i.succ)
      have hkron := hasOpNormBound_kron_of_nonneg (hMnn 0) (hMb 0) ih
      let e : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) :=
        Equiv.mk (fun x => (x 0, fun i => x i.succ))
          (fun p => Fin.cons p.1 p.2)
          (fun x => by
            funext i
            refine Fin.cases ?_ ?_ i
            · rfl
            · intro j; rfl)
          (fun p => by
            rcases p with ⟨b, y⟩
            ext
            · rfl
            · simp only [Fin.cons_succ])
      have hprod_eq : ∏ i : Fin (n + 1), c i = c 0 * ∏ i : Fin n, c i.succ :=
        Fin.prod_univ_succ c
      rw [hprod_eq]
      refine ⟨mul_nonneg (hMb 0).1 (Finset.prod_nonneg fun i _ => (hMb i.succ).1), fun u v => ?_⟩
      let u' : Bool × (Fin n → Bool) → ℝ := fun p => u (e.symm p)
      let v' : Bool × (Fin n → Bool) → ℝ := fun q => v (e.symm q)
      have hu_eq : vecNormSq u = vecNormSq u' := by
        unfold vecNormSq u'
        exact Fintype.sum_equiv e _ _ fun x => by simp [Equiv.symm_apply_apply]
      have hv_eq : vecNormSq v = vecNormSq v' := by
        unfold vecNormSq v'
        exact Fintype.sum_equiv e _ _ fun y => by simp [Equiv.symm_apply_apply]
      have hbilin_eq : bilinForm (coordProdMat M) u v = bilinForm (kronProd M₀ M') u' v' := by
        unfold bilinForm
        refine Fintype.sum_equiv e _ _ fun x => ?_
        refine Fintype.sum_equiv e _ _ fun y => ?_
        dsimp only [u', v', kronProd, M₀, M', coordProdMat]
        simp only [Equiv.symm_apply_apply]
        rw [Fin.prod_univ_succ (fun i => M i (x i) (y i))]
        rfl
      rw [hbilin_eq, hu_eq, hv_eq]
      exact hkron.2 u' v'

/-- `i`-th coordinate step matrix `R_i = P^{⊗ i} ⊗ Q ⊗ P^{⊗ (n - 1 - i)}` on `{0, 1}ⁿ`,
with entries `R_i(x, y) = p^{Δ(x,y)} (1 - p)^{n - Δ(x,y)}` if `x_i ≠ y_i`, else `0`. -/
def noiseStepMat {n : Nat} (p : ℝ) (i₀ : Fin n) (x y : Fin n → Bool) : ℝ :=
  if x i₀ ≠ y i₀ then noiseKernel p x y else 0

/-- Relating `noiseStepMat p i₀` directly to `coordProdMat` with `Q` at `i₀` and `P` elsewhere. -/
theorem noiseStepMat_eq_coordProdMat {n : Nat} (p : ℝ) (i₀ : Fin n) (x y : Fin n → Bool) :
    noiseStepMat p i₀ x y =
      coordProdMat (Function.update (fun _ => boolMatP p) i₀ (boolMatQ p)) x y := by
  unfold noiseStepMat coordProdMat
  rw [noiseKernel_eq_prod]
  by_cases hneq : x i₀ ≠ y i₀
  · simp only [hneq, ne_eq, not_false_eq_true, ↓reduceIte]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j = i₀
    · subst hj
      simp [Function.update_self, boolMatQ, hneq]
    · simp [Function.update_of_ne hj, boolMatP]
  · simp only [hneq, ↓reduceIte]
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    have heq : x i₀ = y i₀ := not_ne_iff.mp hneq
    simp [Function.update_self, boolMatQ, heq]

/-- Operator-norm bound for `R_i`: for `p ∈ [0, 1]`, `HasOpNormBound (noiseStepMat p i₀) p`. -/
theorem hasOpNormBound_noiseStepMat {n : Nat} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (i₀ : Fin n) :
    HasOpNormBound (noiseStepMat p i₀) p := by
  let M : Fin n → Bool → Bool → ℝ := Function.update (fun _ => boolMatP p) i₀ (boolMatQ p)
  let c : Fin n → ℝ := Function.update (fun _ => 1) i₀ p
  have hMnn : ∀ i x y, 0 ≤ M i x y := by
    intro i x y
    by_cases hi : i = i₀
    · subst hi; simp only [M, Function.update_self]; exact boolMatQ_nonneg hp0 x y
    · simp only [M, Function.update_of_ne hi]; exact boolMatP_nonneg hp0 hp1 x y
  have hMb : ∀ i, HasOpNormBound (M i) (c i) := by
    intro i
    by_cases hi : i = i₀
    · subst hi; simp only [M, c, Function.update_self]; exact hasOpNormBound_boolMatQ hp0
    · simp only [M, c, Function.update_of_ne hi]; exact hasOpNormBound_boolMatP hp0 hp1
  have hcoord := hasOpNormBound_coordProdMat M c hMnn hMb
  have hprod : (∏ i : Fin n, c i) = p := by
    rw [Finset.prod_eq_single i₀]
    · simp [c]
    · intro j _ hj; simp [c, hj]
    · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
  rw [hprod] at hcoord
  have hmat : noiseStepMat p i₀ = coordProdMat M := by
    funext x y; exact noiseStepMat_eq_coordProdMat p i₀ x y
  rwa [hmat]

end MatrixNormAndKronecker

/-! ## Section 2: Quantum Adversary Bound (`Definition 5.1`), Inline `[LLS06]`, & `Lemma 5.2` -/

section AdversaryAndLLS06

/-- Coordinate-restricted adversary matrix `Γ_i(x, y) = Γ(x, y)` if `x_i ≠ y_i`, else `0`. -/
def advRestrict {n : Nat} (Γ : (Fin n → Bool) → (Fin n → Bool) → ℝ) (i : Fin n)
    (x y : Fin n → Bool) : ℝ :=
  if x i ≠ y i then Γ x y else 0

/-- Admissible normalized non-negative adversary matrix for `f` (`Definition 5.1`):
`Γ ≥ 0`, supported on `f⁻¹(1) × f⁻¹(0)`, with `∀ i, ‖Γ_i‖ ≤ 1`. -/
def IsAdversaryMatrix {n : Nat} (f : (Fin n → Bool) → Bool)
    (Γ : (Fin n → Bool) → (Fin n → Bool) → ℝ) : Prop :=
  (∀ x y, 0 ≤ Γ x y) ∧
  (∀ x y, Γ x y ≠ 0 → f x = true ∧ f y = false) ∧
  (∀ i : Fin n, HasOpNormBound (advRestrict Γ i) 1)

/-- Non-negative quantum adversary bound `Adv(f)` (`Definition 5.1`):
supremum of `‖Γ‖` over all normalized `IsAdversaryMatrix f Γ`. -/
noncomputable def advBound {n : Nat} (f : (Fin n → Bool) → Bool) : ℝ :=
  sSup { r : ℝ | ∃ Γ : (Fin n → Bool) → (Fin n → Bool) → ℝ,
    IsAdversaryMatrix f Γ ∧ r = matOpNorm Γ }

/-- The zero matrix is always an admissible adversary matrix with `matOpNorm 0 = 0`. -/
private theorem zero_isAdversaryMatrix {n : Nat} (f : (Fin n → Bool) → Bool) :
    IsAdversaryMatrix f (fun _ _ => 0) := by
  refine ⟨fun _ _ => le_refl 0, fun _ _ h => absurd rfl h, fun i => ?_⟩
  refine ⟨zero_le_one, fun u v => ?_⟩
  have hbilin : bilinForm (advRestrict (fun _ _ => (0 : ℝ)) i) u v = 0 := by
    unfold bilinForm advRestrict
    exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by simp
  rw [hbilin]
  have h1 : 0 ≤ (1 : ℝ) ^ 2 * vecNormSq u * vecNormSq v :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (vecNormSq_nonneg u)) (vecNormSq_nonneg v)
  simpa using h1

/-- Every admissible `IsAdversaryMatrix f Γ` satisfies `HasOpNormBound Γ n`. -/
private theorem isAdversaryMatrix_bound_n {n : Nat} {f : (Fin n → Bool) → Bool}
    {Γ : (Fin n → Bool) → (Fin n → Bool) → ℝ} (hΓ : IsAdversaryMatrix f Γ) :
    HasOpNormBound Γ (n : ℝ) := by
  have hsum_bound : HasOpNormBound (fun x y => ∑ i : Fin n, advRestrict Γ i x y) (n : ℝ) := by
    have hs := hasOpNormBound_sum (advRestrict Γ) (fun _ => (1 : ℝ)) hΓ.2.2
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] using hs
  refine hasOpNormBound_of_abs_entry_le (fun x y => ?_) hsum_bound
  rw [abs_of_nonneg (hΓ.1 x y)]
  by_cases hzero : Γ x y = 0
  · rw [hzero]
    exact Finset.sum_nonneg fun i _ => by
      unfold advRestrict; split_ifs <;> [exact hΓ.1 x y; exact le_refl 0]
  · obtain ⟨hfx, hfy⟩ := hΓ.2.1 x y hzero
    have hne : x ≠ y := by intro heq; subst heq; rw [hfx] at hfy; cases hfy
    have hex : ∃ i : Fin n, x i ≠ y i := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    have hsingle : Γ x y = advRestrict Γ i₀ x y := by simp [advRestrict, hi₀]
    rw [hsingle]
    exact Finset.single_le_sum (f := fun i => advRestrict Γ i x y)
      (fun i _ => by unfold advRestrict; split_ifs <;> [exact hΓ.1 x y; exact le_refl 0])
      (Finset.mem_univ i₀)

/-- Helper: admissibility set for `advBound f` is nonempty and bounded above by `n`. -/
private theorem advBound_set_props {n : Nat} (f : (Fin n → Bool) → Bool) :
    let S := { r : ℝ | ∃ Γ : (Fin n → Bool) → (Fin n → Bool) → ℝ,
      IsAdversaryMatrix f Γ ∧ r = matOpNorm Γ }
    S.Nonempty ∧ BddAbove S := by
  refine ⟨⟨matOpNorm (fun _ _ => 0), _, zero_isAdversaryMatrix f, rfl⟩,
    ⟨(n : ℝ), fun r hr => ?_⟩⟩
  rcases hr with ⟨Γ, hΓ, rfl⟩
  exact matOpNorm_le_of_bound (isAdversaryMatrix_bound_n hΓ)

/-- `Adv(f) ≥ 0` for every Boolean function `f`. -/
theorem advBound_nonneg {n : Nat} (f : (Fin n → Bool) → Bool) : 0 ≤ advBound f := by
  have hprops := advBound_set_props f
  exact le_trans (matOpNorm_nonneg (fun _ _ => 0))
    (le_csSup hprops.2 ⟨_, zero_isAdversaryMatrix f, rfl⟩)

/-- Scaling lemma for `Adv(f)`: if `Γ ≥ 0` is supported on `f⁻¹(1) × f⁻¹(0)`, `0 < c`,
and `∀ i, HasOpNormBound (advRestrict Γ i) c`, then `matOpNorm Γ ≤ c * advBound f`. -/
theorem matOpNorm_le_scale_advBound {n : Nat} {f : (Fin n → Bool) → Bool}
    {Γ : (Fin n → Bool) → (Fin n → Bool) → ℝ} {c : ℝ}
    (hΓnn : ∀ x y, 0 ≤ Γ x y)
    (hΓsupp : ∀ x y, Γ x y ≠ 0 → f x = true ∧ f y = false)
    (hc : 0 < c)
    (hcoord : ∀ i : Fin n, HasOpNormBound (advRestrict Γ i) c) :
    matOpNorm Γ ≤ c * advBound f := by
  let Γ' : (Fin n → Bool) → (Fin n → Bool) → ℝ := fun x y => c⁻¹ * Γ x y
  have hinv_nn : 0 ≤ c⁻¹ := le_of_lt (inv_pos.mpr hc)
  have hΓ' : IsAdversaryMatrix f Γ' := by
    refine ⟨fun x y => mul_nonneg hinv_nn (hΓnn x y), fun x y hnz => ?_, fun i => ?_⟩
    · have hnz' : Γ x y ≠ 0 := fun hz => hnz (by simp [Γ', hz])
      exact hΓsupp x y hnz'
    · have hadv : advRestrict Γ' i = fun x y => c⁻¹ * advRestrict Γ i x y := by
        funext x y; dsimp only [advRestrict, Γ']; split_ifs <;> ring
      rw [hadv]
      have hs := hasOpNormBound_scale hinv_nn (hcoord i)
      rwa [inv_mul_cancel₀ (ne_of_gt hc)] at hs
  have hprops := advBound_set_props f
  have hle : matOpNorm Γ' ≤ advBound f := le_csSup hprops.2 ⟨Γ', hΓ', rfl⟩
  have hscale : matOpNorm Γ' = c⁻¹ * matOpNorm Γ := matOpNorm_scale Γ hinv_nn
  rw [hscale] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hc)
  have hl : c * (c⁻¹ * matOpNorm Γ) = matOpNorm Γ := by
    field_simp [ne_of_gt hc]
  linarith [hl]

/-- Exact Rayleigh form of `advBound_ge`: if `Γ ≥ 0` is supported on `f⁻¹(1) × f⁻¹(0)`, `0 < c`,
and `∀ i, HasOpNormBound (advRestrict Γ i) c`, then `|bilinForm Γ u v| ≤ c * advBound f * √‖u‖₂² * √‖v‖₂²`. -/
theorem bilinForm_le_scale_advBound {n : Nat} {f : (Fin n → Bool) → Bool}
    {Γ : (Fin n → Bool) → (Fin n → Bool) → ℝ} {c : ℝ}
    (hΓnn : ∀ x y, 0 ≤ Γ x y)
    (hΓsupp : ∀ x y, Γ x y ≠ 0 → f x = true ∧ f y = false)
    (hc : 0 < c)
    (hcoord : ∀ i : Fin n, HasOpNormBound (advRestrict Γ i) c)
    (u v : (Fin n → Bool) → ℝ) :
    |bilinForm Γ u v| ≤ c * advBound f * Real.sqrt (vecNormSq u) * Real.sqrt (vecNormSq v) := by
  have hray := (rayleigh_le_matOpNorm Γ u v).1
  have hnorm := matOpNorm_le_scale_advBound hΓnn hΓsupp hc hcoord
  have hsqrt_nn : 0 ≤ Real.sqrt (vecNormSq u) * Real.sqrt (vecNormSq v) := by positivity
  calc |bilinForm Γ u v|
      ≤ matOpNorm Γ * Real.sqrt (vecNormSq u) * Real.sqrt (vecNormSq v) := hray
    _ ≤ (c * advBound f) * Real.sqrt (vecNormSq u) * Real.sqrt (vecNormSq v) := by
        simpa [mul_assoc] using mul_le_mul_of_nonneg_right hnorm hsqrt_nn

/-- Two-term Cauchy–Schwarz helper for the `[LLS06]` structural induction:
`(a * b + c * d)² ≤ (a² + c²) * (b² + d²)`. -/
private theorem two_term_cs (a b c d : ℝ) :
    (a * b + c * d) ^ 2 ≤ (a ^ 2 + c ^ 2) * (b ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a * d - c * b)]

/-- **Inline `[LLS06]` (`Laplante–Lee–Szegedy` Spectral Formula Lower Bound, SVD-Free):**
For every De Morgan formula `φ : DMFormula n` and every matrix `Γ` supported on `φ⁻¹(1) × φ⁻¹(0)`
with `∀ i, HasOpNormBound (advRestrict Γ i) 1`, it holds that
`HasOpNormBound Γ (√(φ.leafSize))`. -/
theorem dmFormula_hasOpNormBound {n : Nat} (φ : DMFormula n) :
    ∀ (Γ : (Fin n → Bool) → (Fin n → Bool) → ℝ),
      (∀ x y, Γ x y ≠ 0 → φ.eval x = true ∧ φ.eval y = false) →
      (∀ i : Fin n, HasOpNormBound (advRestrict Γ i) 1) →
      HasOpNormBound Γ (Real.sqrt (φ.leafSize : ℝ)) := by
  induction φ with
  | const b =>
      intro Γ hsupp _
      refine ⟨Real.sqrt_nonneg _, fun u v => ?_⟩
      have hzero : ∀ x y, Γ x y = 0 := by
        intro x y
        by_contra hnz
        obtain ⟨hx, hy⟩ := hsupp x y hnz
        simp only [DMFormula.eval] at hx hy
        rw [hx] at hy; cases hy
      have hbilin : bilinForm Γ u v = 0 := by
        unfold bilinForm
        exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by simp [hzero x y]
      rw [hbilin, zero_pow (by decide)]
      exact mul_nonneg (mul_nonneg (sq_nonneg _) (vecNormSq_nonneg u)) (vecNormSq_nonneg v)
  | «lit» i pos =>
      intro Γ hsupp hcoord
      have hsub : Γ = advRestrict Γ i := by
        funext x y
        by_cases hzero : Γ x y = 0
        · simp [advRestrict, hzero]
        · obtain ⟨hx, hy⟩ := hsupp x y hzero
          simp only [DMFormula.eval] at hx hy
          have hxi : x i ≠ y i := by
            intro heq
            cases pos <;> simp only [↓reduceIte, Bool.false_eq_true] at hx hy <;>
              rw [heq] at hx <;> rw [hx] at hy <;> cases hy
          simp [advRestrict, hxi]
      have hleaf : Real.sqrt ((DMFormula.lit i pos).leafSize : ℝ) = 1 := by
        simp [DMFormula.leafSize]
      rw [hleaf, hsub]
      exact hcoord i
  | and φ₁ φ₂ ih₁ ih₂ =>
      intro Γ hsupp hcoord
      let Q₁ : (Fin n → Bool) → Prop := fun y => φ₁.eval y = false
      let Q₂ : (Fin n → Bool) → Prop := fun y => φ₁.eval y = true ∧ φ₂.eval y = false
      let Γ₁ : (Fin n → Bool) → (Fin n → Bool) → ℝ := fun x y => if Q₁ y then Γ x y else 0
      let Γ₂ : (Fin n → Bool) → (Fin n → Bool) → ℝ := fun x y => if Q₂ y then Γ x y else 0
      have hΓ₁ : HasOpNormBound Γ₁ (Real.sqrt (φ₁.leafSize : ℝ)) := by
        apply ih₁
        · intro x y hnz
          by_cases hq : Q₁ y
          · simp only [Γ₁, hq, ↓reduceIte] at hnz
            obtain ⟨hx, _⟩ := hsupp x y hnz
            simp only [DMFormula.eval, Bool.and_eq_true] at hx
            exact ⟨hx.1, hq⟩
          · simp [Γ₁, hq] at hnz
        · intro i
          have hsub := hasOpNormBound_submatrix (advRestrict Γ i) (fun _ => True) Q₁ (hcoord i)
          have heq : advRestrict Γ₁ i =
              fun x y => if True ∧ Q₁ y then advRestrict Γ i x y else 0 := by
            funext x y; dsimp only [advRestrict, Γ₁]; by_cases hq : Q₁ y <;> simp [hq]
          rwa [heq]
      have hΓ₂ : HasOpNormBound Γ₂ (Real.sqrt (φ₂.leafSize : ℝ)) := by
        apply ih₂
        · intro x y hnz
          by_cases hq : Q₂ y
          · simp only [Γ₂, hq, ↓reduceIte] at hnz
            obtain ⟨hx, _⟩ := hsupp x y hnz
            simp only [DMFormula.eval, Bool.and_eq_true] at hx
            exact ⟨hx.2, hq.2⟩
          · simp [Γ₂, hq] at hnz
        · intro i
          have hsub := hasOpNormBound_submatrix (advRestrict Γ i) (fun _ => True) Q₂ (hcoord i)
          have heq : advRestrict Γ₂ i =
              fun x y => if True ∧ Q₂ y then advRestrict Γ i x y else 0 := by
            funext x y; dsimp only [advRestrict, Γ₂]; by_cases hq : Q₂ y <;> simp [hq]
          rwa [heq]
      refine ⟨Real.sqrt_nonneg _, fun u v => ?_⟩
      let v₁ : (Fin n → Bool) → ℝ := fun y => if Q₁ y then v y else 0
      let v₂ : (Fin n → Bool) → ℝ := fun y => if Q₂ y then v y else 0
      have hsplit : bilinForm Γ u v = bilinForm Γ₁ u v₁ + bilinForm Γ₂ u v₂ := by
        unfold bilinForm
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        dsimp only [Γ₁, Γ₂, v₁, v₂]
        by_cases hq1 : Q₁ y
        · have hq2 : ¬Q₂ y := fun h => by
            dsimp only [Q₁] at hq1; dsimp only [Q₂] at h
            rw [hq1] at h; cases h.1
          simp [hq1, hq2]
        · by_cases hq2 : Q₂ y
          · simp [hq1, hq2]
          · have hzero : Γ x y = 0 := by
              by_contra hnz
              obtain ⟨_, hy⟩ := hsupp x y hnz
              simp only [DMFormula.eval, Bool.and_eq_false_iff] at hy
              cases hy with
              | inl h1 => exact hq1 h1
              | inr h2 =>
                  cases h1 : φ₁.eval y with
                  | false => exact hq1 h1
                  | true => exact hq2 ⟨h1, h2⟩
            simp [hq1, hq2, hzero]
      have hv_sum : vecNormSq v₁ + vecNormSq v₂ ≤ vecNormSq v := by
        unfold vecNormSq
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun y _ => ?_
        dsimp only [v₁, v₂]
        by_cases hq1 : Q₁ y
        · have hq2 : ¬Q₂ y := fun h => by
            dsimp only [Q₁] at hq1; dsimp only [Q₂] at h
            rw [hq1] at h; cases h.1
          simp [hq1, hq2]
        · by_cases hq2 : Q₂ y
          · simp [hq1, hq2]
          · simp [hq1, hq2, sq_nonneg]
      have hb1 := abs_bilinForm_le_of_bound hΓ₁ u v₁
      have hb2 := abs_bilinForm_le_of_bound hΓ₂ u v₂
      have htri : |bilinForm Γ u v| ≤ |bilinForm Γ₁ u v₁| + |bilinForm Γ₂ u v₂| := by
        rw [hsplit]; exact abs_add_le _ _
      have hsum_abs : |bilinForm Γ₁ u v₁| + |bilinForm Γ₂ u v₂| ≤
          Real.sqrt (vecNormSq u) *
            (Real.sqrt (φ₁.leafSize : ℝ) * Real.sqrt (vecNormSq v₁) +
             Real.sqrt (φ₂.leafSize : ℝ) * Real.sqrt (vecNormSq v₂)) := by
        have hsum := add_le_add hb1 hb2
        linarith [hsum]
      have hcomb_nn : 0 ≤ Real.sqrt (vecNormSq u) *
          (Real.sqrt (φ₁.leafSize : ℝ) * Real.sqrt (vecNormSq v₁) +
           Real.sqrt (φ₂.leafSize : ℝ) * Real.sqrt (vecNormSq v₂)) := by
        positivity
      have hsq1 := mul_self_le_mul_self (abs_nonneg _) (le_trans htri hsum_abs)
      rw [abs_mul_abs_self, ← sq, ← sq, mul_pow] at hsq1
      have hu_nn := vecNormSq_nonneg u
      have hv1_nn := vecNormSq_nonneg v₁
      have hv2_nn := vecNormSq_nonneg v₂
      have hs1_nn : (0 : ℝ) ≤ φ₁.leafSize := Nat.cast_nonneg _
      have hs2_nn : (0 : ℝ) ≤ φ₂.leafSize := Nat.cast_nonneg _
      have hcs := two_term_cs (Real.sqrt (φ₁.leafSize : ℝ)) (Real.sqrt (vecNormSq v₁))
        (Real.sqrt (φ₂.leafSize : ℝ)) (Real.sqrt (vecNormSq v₂))
      rw [Real.sq_sqrt hs1_nn, Real.sq_sqrt hs2_nn, Real.sq_sqrt hv1_nn, Real.sq_sqrt hv2_nn] at hcs
      have hleaf : Real.sqrt (((DMFormula.and φ₁ φ₂).leafSize : ℝ)) ^ 2 =
          (φ₁.leafSize : ℝ) + (φ₂.leafSize : ℝ) := by
        rw [Real.sq_sqrt (Nat.cast_nonneg _), DMFormula.leafSize, Nat.cast_add]
      rw [Real.sq_sqrt hu_nn] at hsq1
      rw [hleaf]
      have hstep :
          vecNormSq u * ((φ₁.leafSize : ℝ) + (φ₂.leafSize : ℝ)) * (vecNormSq v₁ + vecNormSq v₂) ≤
          ((φ₁.leafSize : ℝ) + (φ₂.leafSize : ℝ)) * vecNormSq u * vecNormSq v := by
        have hmul := mul_le_mul_of_nonneg_left hv_sum
          (mul_nonneg hu_nn (add_nonneg hs1_nn hs2_nn))
        linarith
      rw [mul_assoc (vecNormSq u)] at hstep
      exact le_trans hsq1 (le_trans (mul_le_mul_of_nonneg_left hcs hu_nn) hstep)
  | or φ₁ φ₂ ih₁ ih₂ =>
      intro Γ hsupp hcoord
      let P₁ : (Fin n → Bool) → Prop := fun x => φ₁.eval x = true
      let P₂ : (Fin n → Bool) → Prop := fun x => φ₁.eval x = false ∧ φ₂.eval x = true
      let Γ₁ : (Fin n → Bool) → (Fin n → Bool) → ℝ := fun x y => if P₁ x then Γ x y else 0
      let Γ₂ : (Fin n → Bool) → (Fin n → Bool) → ℝ := fun x y => if P₂ x then Γ x y else 0
      have hΓ₁ : HasOpNormBound Γ₁ (Real.sqrt (φ₁.leafSize : ℝ)) := by
        apply ih₁
        · intro x y hnz
          by_cases hp : P₁ x
          · simp only [Γ₁, hp, ↓reduceIte] at hnz
            obtain ⟨_, hy⟩ := hsupp x y hnz
            simp only [DMFormula.eval, Bool.or_eq_false_iff] at hy
            exact ⟨hp, hy.1⟩
          · simp [Γ₁, hp] at hnz
        · intro i
          have hsub := hasOpNormBound_submatrix (advRestrict Γ i) P₁ (fun _ => True) (hcoord i)
          have heq : advRestrict Γ₁ i =
              fun x y => if P₁ x ∧ True then advRestrict Γ i x y else 0 := by
            funext x y; dsimp only [advRestrict, Γ₁]; by_cases hp : P₁ x <;> simp [hp]
          rwa [heq]
      have hΓ₂ : HasOpNormBound Γ₂ (Real.sqrt (φ₂.leafSize : ℝ)) := by
        apply ih₂
        · intro x y hnz
          by_cases hp : P₂ x
          · simp only [Γ₂, hp, ↓reduceIte] at hnz
            obtain ⟨_, hy⟩ := hsupp x y hnz
            simp only [DMFormula.eval, Bool.or_eq_false_iff] at hy
            exact ⟨hp.2, hy.2⟩
          · simp [Γ₂, hp] at hnz
        · intro i
          have hsub := hasOpNormBound_submatrix (advRestrict Γ i) P₂ (fun _ => True) (hcoord i)
          have heq : advRestrict Γ₂ i =
              fun x y => if P₂ x ∧ True then advRestrict Γ i x y else 0 := by
            funext x y; dsimp only [advRestrict, Γ₂]; by_cases hp : P₂ x <;> simp [hp]
          rwa [heq]
      refine ⟨Real.sqrt_nonneg _, fun u v => ?_⟩
      let u₁ : (Fin n → Bool) → ℝ := fun x => if P₁ x then u x else 0
      let u₂ : (Fin n → Bool) → ℝ := fun x => if P₂ x then u x else 0
      have hsplit : bilinForm Γ u v = bilinForm Γ₁ u₁ v + bilinForm Γ₂ u₂ v := by
        unfold bilinForm
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        dsimp only [Γ₁, Γ₂, u₁, u₂]
        by_cases hp1 : P₁ x
        · have hp2 : ¬P₂ x := fun h => by
            dsimp only [P₁] at hp1; dsimp only [P₂] at h
            rw [hp1] at h; cases h.1
          simp [hp1, hp2]
        · by_cases hp2 : P₂ x
          · simp [hp1, hp2]
          · have hzero : Γ x y = 0 := by
              by_contra hnz
              obtain ⟨hx, _⟩ := hsupp x y hnz
              simp only [DMFormula.eval, Bool.or_eq_true] at hx
              cases hx with
              | inl h1 => exact hp1 h1
              | inr h2 =>
                  cases h1 : φ₁.eval x with
                  | true => exact hp1 h1
                  | false => exact hp2 ⟨h1, h2⟩
            simp [hp1, hp2, hzero]
      have hu_sum : vecNormSq u₁ + vecNormSq u₂ ≤ vecNormSq u := by
        unfold vecNormSq
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun x _ => ?_
        dsimp only [u₁, u₂]
        by_cases hp1 : P₁ x
        · have hp2 : ¬P₂ x := fun h => by
            dsimp only [P₁] at hp1; dsimp only [P₂] at h
            rw [hp1] at h; cases h.1
          simp [hp1, hp2]
        · by_cases hp2 : P₂ x
          · simp [hp1, hp2]
          · simp [hp1, hp2, sq_nonneg]
      have hb1 := abs_bilinForm_le_of_bound hΓ₁ u₁ v
      have hb2 := abs_bilinForm_le_of_bound hΓ₂ u₂ v
      have htri : |bilinForm Γ u v| ≤ |bilinForm Γ₁ u₁ v| + |bilinForm Γ₂ u₂ v| := by
        rw [hsplit]; exact abs_add_le _ _
      have hsum_abs : |bilinForm Γ₁ u₁ v| + |bilinForm Γ₂ u₂ v| ≤
          (Real.sqrt (φ₁.leafSize : ℝ) * Real.sqrt (vecNormSq u₁) +
           Real.sqrt (φ₂.leafSize : ℝ) * Real.sqrt (vecNormSq u₂)) *
            Real.sqrt (vecNormSq v) := by
        have hsum := add_le_add hb1 hb2
        linarith [hsum]
      have hcomb_nn : 0 ≤
          (Real.sqrt (φ₁.leafSize : ℝ) * Real.sqrt (vecNormSq u₁) +
           Real.sqrt (φ₂.leafSize : ℝ) * Real.sqrt (vecNormSq u₂)) *
            Real.sqrt (vecNormSq v) := by
        positivity
      have hsq1 := mul_self_le_mul_self (abs_nonneg _) (le_trans htri hsum_abs)
      rw [abs_mul_abs_self, ← sq, ← sq, mul_pow] at hsq1
      have hv_nn := vecNormSq_nonneg v
      have hu1_nn := vecNormSq_nonneg u₁
      have hu2_nn := vecNormSq_nonneg u₂
      have hs1_nn : (0 : ℝ) ≤ φ₁.leafSize := Nat.cast_nonneg _
      have hs2_nn : (0 : ℝ) ≤ φ₂.leafSize := Nat.cast_nonneg _
      have hcs := two_term_cs (Real.sqrt (φ₁.leafSize : ℝ)) (Real.sqrt (vecNormSq u₁))
        (Real.sqrt (φ₂.leafSize : ℝ)) (Real.sqrt (vecNormSq u₂))
      rw [Real.sq_sqrt hs1_nn, Real.sq_sqrt hs2_nn, Real.sq_sqrt hu1_nn, Real.sq_sqrt hu2_nn] at hcs
      have hleaf : Real.sqrt (((DMFormula.or φ₁ φ₂).leafSize : ℝ)) ^ 2 =
          (φ₁.leafSize : ℝ) + (φ₂.leafSize : ℝ) := by
        rw [Real.sq_sqrt (Nat.cast_nonneg _), DMFormula.leafSize, Nat.cast_add]
      rw [Real.sq_sqrt hv_nn] at hsq1
      rw [hleaf]
      have hstep :
          ((φ₁.leafSize : ℝ) + (φ₂.leafSize : ℝ)) * (vecNormSq u₁ + vecNormSq u₂) * vecNormSq v ≤
          ((φ₁.leafSize : ℝ) + (φ₂.leafSize : ℝ)) * vecNormSq u * vecNormSq v := by
        have hmul := mul_le_mul_of_nonneg_left hu_sum (add_nonneg hs1_nn hs2_nn)
        exact mul_le_mul_of_nonneg_right hmul hv_nn
      exact le_trans hsq1 (le_trans (mul_le_mul_of_nonneg_right hcs hv_nn) hstep)

/-- **Inline `[LLS06]` Formula-Size Lower Bound:**
For every De Morgan formula `φ` computing `f`, `Adv(f)² ≤ L(φ)`. -/
theorem adv_sq_le_dmFormula_leafSize {n : Nat} (φ : DMFormula n) (f : (Fin n → Bool) → Bool)
    (hf : ∀ x, φ.eval x = f x) :
    advBound f ^ 2 ≤ (φ.leafSize : ℝ) := by
  have hle : advBound f ≤ Real.sqrt (φ.leafSize : ℝ) := by
    have hprops := advBound_set_props f
    refine csSup_le hprops.1 fun r hr => ?_
    rcases hr with ⟨Γ, hΓ, rfl⟩
    refine matOpNorm_le_of_bound (dmFormula_hasOpNormBound φ Γ ?_ hΓ.2.2)
    intro x y hnz
    obtain ⟨hx, hy⟩ := hΓ.2.1 x y hnz
    rw [hf x, hf y]
    exact ⟨hx, hy⟩
  have hnn : 0 ≤ advBound f := advBound_nonneg f
  have hsq := mul_self_le_mul_self hnn hle
  rw [← sq, ← sq, Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
  exact hsq

/-- Minimal-leaf-size `L*(f)` form of `[LLS06]`: `Adv(f)² ≤ L*(f)`. -/
theorem adv_sq_le_minLeafSize {n : Nat} (f : (Fin n → Bool) → Bool) :
    advBound f ^ 2 ≤ (minLeafSize f : ℝ) := by
  obtain ⟨φ, hφ, hsz, _⟩ := exists_minimal_dmFormula f
  rw [← hsz]
  exact adv_sq_le_dmFormula_leafSize φ f hφ

/-- **Division-Free `Lemma 5.2`:**
For any Boolean function `f`, any subsets `A ⊆ f⁻¹(1)` and `B ⊆ f⁻¹(0)`, and every `p ∈ [0, 1]`,
`H_p(A, B)² ≤ p² · |A| · |B| · Adv(f)²`. -/
theorem lemma52_Hp_sq_le_adv {n : Nat} (f : (Fin n → Bool) → Bool)
    {A B : Finset (Fin n → Bool)} (hA : A ⊆ trueSet f) (hB : B ⊆ falseSet f)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Hp p A B ^ 2 ≤ p ^ 2 * (A.card : ℝ) * (B.card : ℝ) * advBound f ^ 2 := by
  by_cases hpz : p = 0
  · subst hpz
    have hdisj : Disjoint A B := Disjoint.mono hA hB (trueSet_disjoint_falseSet f)
    have hHp0 : Hp 0 A B = 0 := by
      unfold Hp
      refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
      have hne : a ≠ b := fun heq => Finset.disjoint_left.mp hdisj ha (heq ▸ hb)
      simp [noiseKernel_zero, hne]
    rw [hHp0]
    norm_num
  · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hpz)
    let Γp : (Fin n → Bool) → (Fin n → Bool) → ℝ :=
      fun x y => if x ∈ A ∧ y ∈ B then noiseKernel p x y else 0
    have hΓnn : ∀ x y, 0 ≤ Γp x y := fun x y => by
      dsimp only [Γp]; split_ifs <;> [exact noiseKernel_nonneg hp0 hp1 x y; exact le_refl 0]
    have hΓsupp : ∀ x y, Γp x y ≠ 0 → f x = true ∧ f y = false := by
      intro x y hnz
      dsimp only [Γp] at hnz
      split_ifs at hnz with hmem
      · exact ⟨(Finset.mem_filter.mp (hA hmem.1)).2, (Finset.mem_filter.mp (hB hmem.2)).2⟩
      · exact absurd rfl hnz
    have hcoord : ∀ i : Fin n, HasOpNormBound (advRestrict Γp i) p := by
      intro i
      refine hasOpNormBound_of_abs_entry_le (fun x y => ?_) (hasOpNormBound_noiseStepMat hp0 hp1 i)
      dsimp only [advRestrict, Γp, noiseStepMat]
      by_cases hxi : x i ≠ y i
      · by_cases hmem : x ∈ A ∧ y ∈ B
        · simp [hxi, hmem, abs_of_nonneg (noiseKernel_nonneg hp0 hp1 x y)]
        · simp [hxi, hmem, noiseKernel_nonneg hp0 hp1 x y]
      · simp [hxi]
    let u : (Fin n → Bool) → ℝ := indFinset A
    let v : (Fin n → Bool) → ℝ := indFinset B
    have hu_norm : vecNormSq u = (A.card : ℝ) := by
      unfold vecNormSq u indFinset
      simp only [ite_pow, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_boole]
      rw [show (Finset.univ.filter fun x => x ∈ A) = A from by ext x; simp]
    have hv_norm : vecNormSq v = (B.card : ℝ) := by
      unfold vecNormSq v indFinset
      simp only [ite_pow, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_boole]
      rw [show (Finset.univ.filter fun y => y ∈ B) = B from by ext y; simp]
    have hbilin : bilinForm Γp u v = Hp p A B := by
      unfold bilinForm Hp Γp u v indFinset
      have hswap :
          (∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
            (if x ∈ A then (1 : ℝ) else 0) *
              (if x ∈ A ∧ y ∈ B then noiseKernel p x y else 0) *
              (if y ∈ B then 1 else 0)) =
          ∑ x : Fin n → Bool, if x ∈ A then ∑ y ∈ B, noiseKernel p x y else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x ∈ A
        · simp only [hx, ↓reduceIte, one_mul, true_and]
          have hmul1 : ∀ y : Fin n → Bool,
              (if y ∈ B then noiseKernel p x y else 0) * (if y ∈ B then (1 : ℝ) else 0) =
              if y ∈ B then noiseKernel p x y else 0 := fun y => by split_ifs <;> simp
          simp_rw [hmul1]
          rw [← Finset.sum_filter]
          congr 1; ext y; simp
        · simp only [hx, ↓reduceIte, zero_mul, false_and, Finset.sum_const_zero]
      rw [hswap, ← Finset.sum_filter]
      congr 1; ext x; simp
    have hray := bilinForm_le_scale_advBound hΓnn hΓsupp hp_pos hcoord u v
    rw [hbilin, hu_norm, hv_norm, abs_of_nonneg (Hp_nonneg hp0 hp1 A B)] at hray
    have hsq := mul_self_le_mul_self (Hp_nonneg hp0 hp1 A B) hray
    rw [← sq, ← sq] at hsq
    calc Hp p A B ^ 2
        ≤ (p * advBound f * Real.sqrt (A.card : ℝ) * Real.sqrt (B.card : ℝ)) ^ 2 := hsq
      _ = p ^ 2 * (Real.sqrt (A.card : ℝ)) ^ 2 * (Real.sqrt (B.card : ℝ)) ^ 2 *
            advBound f ^ 2 := by ring
      _ = p ^ 2 * (A.card : ℝ) * (B.card : ℝ) * advBound f ^ 2 := by
          rw [Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]

/-- **Paper `Lemma 5.2` (Quotient Form):**
For `A ⊆ f⁻¹(1)`, `B ⊆ f⁻¹(0)` both nonempty, and `p ∈ (0, 1]`,
`Adv(f) ≥ H_p(A, B) / (√(|A| · |B|) · p)`. -/
theorem lemma52_adv_ge {n : Nat} (f : (Fin n → Bool) → Bool)
    {A B : Finset (Fin n → Bool)} (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hA : A ⊆ trueSet f) (hB : B ⊆ falseSet f)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    Hp p A B / (Real.sqrt ((A.card : ℝ) * (B.card : ℝ)) * p) ≤ advBound f := by
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (Finset.Nonempty.card_pos hAne)
  have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr (Finset.Nonempty.card_pos hBne)
  have hden_pos : 0 < Real.sqrt ((A.card : ℝ) * (B.card : ℝ)) * p :=
    mul_pos (Real.sqrt_pos.mpr (mul_pos hApos hBpos)) hp0
  rw [div_le_iff₀ hden_pos]
  have hsq := lemma52_Hp_sq_le_adv f hA hB (le_of_lt hp0) hp1
  have hrhs_nn : 0 ≤ advBound f * (Real.sqrt ((A.card : ℝ) * (B.card : ℝ)) * p) :=
    mul_nonneg (advBound_nonneg f) (le_of_lt hden_pos)
  have hsq_le : Hp p A B ^ 2 ≤
      (advBound f * (Real.sqrt ((A.card : ℝ) * (B.card : ℝ)) * p)) ^ 2 := by
    calc Hp p A B ^ 2
        ≤ p ^ 2 * (A.card : ℝ) * (B.card : ℝ) * advBound f ^ 2 := hsq
      _ = advBound f ^ 2 * (Real.sqrt ((A.card : ℝ) * (B.card : ℝ))) ^ 2 * p ^ 2 := by
          rw [Real.sq_sqrt (mul_nonneg (le_of_lt hApos) (le_of_lt hBpos))]; ring
      _ = (advBound f * (Real.sqrt ((A.card : ℝ) * (B.card : ℝ)) * p)) ^ 2 := by ring
  rw [← sq_abs (Hp p A B)] at hsq_le
  have hres := (abs_le_of_sq_le_sq' hsq_le hrhs_nn).2
  rwa [abs_of_nonneg (Hp_nonneg (le_of_lt hp0) hp1 A B)] at hres

/-- Standard Khrapchenko lower bound on `Adv(f)²` (`[LLS06]`, Paper Section 5 Remark):
for every `A ⊆ f⁻¹(1)` and `B ⊆ f⁻¹(0)`, `K(A, B) ≤ Adv(f)²`. -/
theorem adv_sq_ge_classicalKhrapchenko {n : Nat} (f : (Fin n → Bool) → Bool)
    {A B : Finset (Fin n → Bool)} (hA : A ⊆ trueSet f) (hB : B ⊆ falseSet f) :
    classicalKhrapchenko A B ≤ advBound f ^ 2 := by
  by_cases hAne : A.Nonempty
  · by_cases hBne : B.Nonempty
    · let Γ₀ : (Fin n → Bool) → (Fin n → Bool) → ℝ :=
        fun x y => if x ∈ A ∧ y ∈ B ∧ hammingDist x y = 1 then 1 else 0
      have hΓ₀ : IsAdversaryMatrix f Γ₀ := by
        refine ⟨fun x y => by dsimp only [Γ₀]; split_ifs <;> norm_num, fun x y hnz => ?_, fun i => ?_⟩
        · dsimp only [Γ₀] at hnz
          split_ifs at hnz with hmem
          · exact ⟨(Finset.mem_filter.mp (hA hmem.1)).2, (Finset.mem_filter.mp (hB hmem.2.1)).2⟩
          · exact absurd rfl hnz
        · refine ⟨zero_le_one, fun u v => ?_⟩
          have hrow_eq : ∀ x y : Fin n → Bool,
              advRestrict Γ₀ i x y =
              if x ∈ A ∧ flipBit x i ∈ B ∧ y = flipBit x i then 1 else 0 := by
            intro x y
            dsimp only [advRestrict, Γ₀]
            by_cases hy : y = flipBit x i
            · subst hy
              have hxi : x i ≠ flipBit x i i := by
                rw [flipBit_self]; cases x i <;> decide
              have hdist : hammingDist x (flipBit x i) = 1 :=
                (hammingDist_eq_one_iff x (flipBit x i)).mpr ⟨i, rfl⟩
              simp [hdist]
            · have hzero : ¬(x i ≠ y i ∧ hammingDist x y = 1) := by
                rintro ⟨hxi, hdist⟩
                obtain ⟨j, hj⟩ := (hammingDist_eq_one_iff x y).mp hdist
                have hij : i = j := by
                  by_contra hne
                  rw [hj, flipBit_of_ne x hne] at hxi
                  exact hxi rfl
                subst hij
                exact hy hj
              by_cases hxi : x i ≠ y i
              · by_cases hxy : x ∈ A ∧ y ∈ B ∧ hammingDist x y = 1
                · exfalso; exact hzero ⟨hxi, hxy.2.2⟩
                · simp [hxi, hxy, hy]
              · simp [hxi, hy]
          have hbilin : bilinForm (advRestrict Γ₀ i) u v =
              ∑ x : Fin n → Bool,
                if x ∈ A ∧ flipBit x i ∈ B then u x * v (flipBit x i) else 0 := by
            unfold bilinForm
            refine Finset.sum_congr rfl fun x _ => ?_
            simp_rw [hrow_eq]
            by_cases hx : x ∈ A ∧ flipBit x i ∈ B
            · simp only [hx, true_and, ↓reduceIte]
              rw [Finset.sum_eq_single (flipBit x i)]
              · simp
              · intro y _ hne; simp [hne]
              · intro hnot; exact absurd (Finset.mem_univ _) hnot
            · simp only [hx, ↓reduceIte]
              exact Finset.sum_eq_zero fun y _ => by
                by_cases hmem : x ∈ A ∧ flipBit x i ∈ B ∧ y = flipBit x i
                · exfalso; exact hx ⟨hmem.1, hmem.2.1⟩
                · simp [hmem]
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n → Bool))
            (fun x => if x ∈ A ∧ flipBit x i ∈ B then u x else 0)
            (fun x => v (flipBit x i))
          have hprod :
              (∑ x : Fin n → Bool,
                (if x ∈ A ∧ flipBit x i ∈ B then u x else 0) * v (flipBit x i)) =
              bilinForm (advRestrict Γ₀ i) u v := by
            rw [hbilin]
            refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
          have hu_le :
              (∑ x : Fin n → Bool, (if x ∈ A ∧ flipBit x i ∈ B then u x else 0) ^ 2) ≤
              vecNormSq u := by
            unfold vecNormSq
            refine Finset.sum_le_sum fun x _ => by split_ifs <;> simp [sq_nonneg]
          have hv_eq : (∑ x : Fin n → Bool, v (flipBit x i) ^ 2) = vecNormSq v := by
            unfold vecNormSq
            refine Fintype.sum_equiv
              (Equiv.mk (fun x => flipBit x i) (fun y => flipBit y i)
                (fun x => flipBit_flipBit x i) (fun y => flipBit_flipBit y i))
              _ _ fun x => rfl
          rw [hprod, hv_eq] at hcs
          have hmul := mul_le_mul_of_nonneg_right hu_le (vecNormSq_nonneg v)
          linarith [hcs, hmul]
      let u : (Fin n → Bool) → ℝ := indFinset A
      let v : (Fin n → Bool) → ℝ := indFinset B
      have hu_norm : vecNormSq u = (A.card : ℝ) := by
        unfold vecNormSq u indFinset
        simp only [ite_pow, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          Finset.sum_boole]
        rw [show (Finset.univ.filter fun x => x ∈ A) = A from by ext x; simp]
      have hv_norm : vecNormSq v = (B.card : ℝ) := by
        unfold vecNormSq v indFinset
        simp only [ite_pow, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          Finset.sum_boole]
        rw [show (Finset.univ.filter fun y => y ∈ B) = B from by ext y; simp]
      have hbilin_eq : bilinForm Γ₀ u v = ((khrapchenkoPairs A B).card : ℝ) := by
        unfold bilinForm Γ₀ u v indFinset
        have hkp_univ : khrapchenkoPairs A B =
            ((Finset.univ : Finset (Fin n → Bool)) ×ˢ Finset.univ).filter
              (fun ab => ab.1 ∈ A ∧ ab.2 ∈ B ∧ hammingDist ab.1 ab.2 = 1) := by
          ext ⟨a, b⟩
          simp only [khrapchenkoPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
            true_and]
          tauto
        rw [hkp_univ, Finset.card_filter, Nat.cast_sum, Finset.sum_product]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        by_cases hx : x ∈ A <;> by_cases hy : y ∈ B <;> by_cases hd : hammingDist x y = 1 <;>
          simp [hx, hy, hd]
      have hprops := advBound_set_props f
      have hnorm_le : matOpNorm Γ₀ ≤ advBound f := le_csSup hprops.2 ⟨Γ₀, hΓ₀, rfl⟩
      have hray := (rayleigh_le_matOpNorm Γ₀ u v).2
      rw [hbilin_eq, hu_norm, hv_norm] at hray
      have hsq_le : ((khrapchenkoPairs A B).card : ℝ) ^ 2 ≤
          advBound f ^ 2 * (A.card : ℝ) * (B.card : ℝ) := by
        have hadv2 : matOpNorm Γ₀ ^ 2 ≤ advBound f ^ 2 :=
          pow_le_pow_left₀ (matOpNorm_nonneg Γ₀) hnorm_le 2
        have hmul := mul_le_mul_of_nonneg_right hadv2
          (mul_nonneg (Nat.cast_nonneg A.card) (Nat.cast_nonneg B.card))
        linarith [hray, hmul]
      unfold classicalKhrapchenko
      have hAB_pos : 0 < (A.card : ℝ) * (B.card : ℝ) :=
        mul_pos (Nat.cast_pos.mpr hAne.card_pos) (Nat.cast_pos.mpr hBne.card_pos)
      rw [div_le_iff₀ hAB_pos]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hBne
      subst hBne
      simp [classicalKhrapchenko, sq_nonneg]
  · rw [Finset.not_nonempty_iff_eq_empty] at hAne
    subst hAne
    simp [classicalKhrapchenko, sq_nonneg]

end AdversaryAndLLS06

/-! ## Section 3: Adversary-Lifted GKR12 Theorems (`Theorem 1.2`, `Corollary 1.3`, `1.4`, `8.1`, `8.4`) -/

section AdversarySpectrumLifting

/-- **Adversary-Lifted `Theorem 1.2`:**
For every Boolean `f` and `p ∈ [0, 1]`,
`NS_p(f) ≥ 1 - 2 · p · √(Adv(f)² · α(f) · (1 - α(f)))`. -/
theorem thm12_ns_p_ge_of_advBound {n : Nat} (f : (Fin n → Bool) → Bool)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    1 - 2 * p * Real.sqrt (advBound f ^ 2 * acceptProb f * (1 - acceptProb f)) ≤ ns_p p f := by
  have h52 := lemma52_Hp_sq_le_adv f (Finset.Subset.refl _) (Finset.Subset.refl _) hp0 hp1
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h2ne : (2 : ℝ) ^ n ≠ 0 := ne_of_gt h2pos
  have hdiv :
      (Hp p (trueSet f) (falseSet f) / (2 : ℝ) ^ n) ^ 2 ≤
        (p * Real.sqrt (advBound f ^ 2 * acceptProb f * (1 - acceptProb f))) ^ 2 := by
    rw [one_sub_acceptProb_eq]
    unfold acceptProb
    have hrhs :
        (p * Real.sqrt (advBound f ^ 2 * (((trueSet f).card : ℝ) / (2 : ℝ) ^ n) *
          (((falseSet f).card : ℝ) / (2 : ℝ) ^ n))) ^ 2 =
        p ^ 2 * (advBound f ^ 2 * ((trueSet f).card : ℝ) * ((falseSet f).card : ℝ)) /
          ((2 : ℝ) ^ n) ^ 2 := by
      have hnn : 0 ≤ advBound f ^ 2 * (((trueSet f).card : ℝ) / (2 : ℝ) ^ n) *
          (((falseSet f).card : ℝ) / (2 : ℝ) ^ n) := by positivity
      rw [mul_pow, Real.sq_sqrt hnn]
      field_simp [h2ne]
    rw [div_pow, hrhs]
    exact div_le_div_of_nonneg_right (by linarith [h52]) (by positivity)
  have hrad_nn : 0 ≤ p * Real.sqrt (advBound f ^ 2 * acceptProb f * (1 - acceptProb f)) :=
    mul_nonneg hp0 (Real.sqrt_nonneg _)
  have hHp_nn : 0 ≤ Hp p (trueSet f) (falseSet f) / (2 : ℝ) ^ n :=
    div_nonneg (Hp_nonneg hp0 hp1 _ _) (le_of_lt h2pos)
  have hHp_le : Hp p (trueSet f) (falseSet f) / (2 : ℝ) ^ n ≤
      p * Real.sqrt (advBound f ^ 2 * acceptProb f * (1 - acceptProb f)) := by
    nlinarith [hdiv, hrad_nn, hHp_nn]
  rw [ns_p_eq_of_full_partition]
  linarith [mul_div_assoc (2 : ℝ) (Hp p (trueSet f) (falseSet f)) ((2 : ℝ) ^ n), hHp_le]

/-- **Adversary-Lifted `Corollary 1.3` (Weighted Fourier Sum Lower Bound):**
For every Boolean `f` and `δ ∈ [0, 1]`,
`∑_{S ⊆ [n]} δ^{|S|} f̂(S)² ≥ α(f) - ((1 - δ) / 2) √(Adv(f)² · α(f) · (1 - α(f)))`. -/
theorem cor13_weighted_fourier_sum_ge_of_adv {n : Nat} (f : (Fin n → Bool) → Bool)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    acceptProb f - ((1 - δ) / 2) * Real.sqrt (advBound f ^ 2 * acceptProb f * (1 - acceptProb f)) ≤
      ∑ S : Finset (Fin n), δ ^ S.card * fourierCoeff (boolToReal f) S ^ 2 := by
  let p : ℝ := (1 - δ) / 2
  have hp0 : 0 ≤ p := by dsimp only [p]; linarith
  have hp1 : p ≤ 1 := by dsimp only [p]; linarith
  have h12p : 1 - 2 * p = δ := by dsimp only [p]; ring
  have hns := thm12_ns_p_ge_of_advBound f hp0 hp1
  rw [prop42_ns_p_eq_fourier, h12p, fourierCoeff_boolToReal_empty] at hns
  dsimp only [p] at hns
  linarith

/-- **Adversary-Lifted `Corollary 8.4` (`AS(f)` Upper Bound via `Adv(f)²`):**
`AS(f)² ≤ 4 · Adv(f)² · α(f) · (1 - α(f))` and `AS(f) ≤ 2 · √(Adv(f)² · α(f) · (1 - α(f)))`. -/
theorem cor84_avgSensitivity_le_of_adv {n : Nat} (f : (Fin n → Bool) → Bool) :
    avgSensitivity f ^ 2 ≤ 4 * advBound f ^ 2 * acceptProb f * (1 - acceptProb f) ∧
    avgSensitivity f ≤ 2 * Real.sqrt (advBound f ^ 2 * acceptProb f * (1 - acceptProb f)) := by
  have hK : ((khrapchenkoPairs (trueSet f) (falseSet f)).card : ℝ) ^ 2 ≤
      advBound f ^ 2 * ((trueSet f).card : ℝ) * ((falseSet f).card : ℝ) := by
    by_cases hAne : (trueSet f).Nonempty
    · by_cases hBne : (falseSet f).Nonempty
      · have hc := adv_sq_ge_classicalKhrapchenko f (Finset.Subset.refl _) (Finset.Subset.refl _)
        unfold classicalKhrapchenko at hc
        have hAB_pos : 0 < ((trueSet f).card : ℝ) * ((falseSet f).card : ℝ) :=
          mul_pos (Nat.cast_pos.mpr hAne.card_pos) (Nat.cast_pos.mpr hBne.card_pos)
        rw [div_le_iff₀ hAB_pos] at hc
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hBne
        have hpair : khrapchenkoPairs (trueSet f) (falseSet f) = ∅ := by
          rw [hBne]; unfold khrapchenkoPairs; simp
        rw [hpair, hBne]; simp
    · rw [Finset.not_nonempty_iff_eq_empty] at hAne
      have hpair : khrapchenkoPairs (trueSet f) (falseSet f) = ∅ := by
        rw [hAne]; unfold khrapchenkoPairs; simp
      rw [hpair, hAne]; simp
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h2ne : (2 : ℝ) ^ n ≠ 0 := ne_of_gt h2pos
  have hsq : avgSensitivity f ^ 2 ≤ 4 * advBound f ^ 2 * acceptProb f * (1 - acceptProb f) := by
    rw [avgSensitivity_eq_khrapchenko, one_sub_acceptProb_eq]
    unfold acceptProb
    have hlhs : (2 * ((khrapchenkoPairs (trueSet f) (falseSet f)).card : ℝ) / (2 : ℝ) ^ n) ^ 2 =
        4 * ((khrapchenkoPairs (trueSet f) (falseSet f)).card : ℝ) ^ 2 / ((2 : ℝ) ^ n) ^ 2 := by
      field_simp [h2ne]; ring
    have hrhs : 4 * advBound f ^ 2 * (((trueSet f).card : ℝ) / (2 : ℝ) ^ n) *
        (((falseSet f).card : ℝ) / (2 : ℝ) ^ n) =
        4 * (advBound f ^ 2 * ((trueSet f).card : ℝ) * ((falseSet f).card : ℝ)) /
          ((2 : ℝ) ^ n) ^ 2 := by
      field_simp [h2ne]
    rw [hlhs, hrhs]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  refine ⟨hsq, ?_⟩
  have hα := acceptProb_bounds f
  have hrad_nn : 0 ≤ advBound f ^ 2 * acceptProb f * (1 - acceptProb f) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) hα.1) (sub_nonneg.mpr hα.2)
  have hAS_nn : 0 ≤ avgSensitivity f := by
    unfold avgSensitivity
    refine Finset.sum_nonneg fun _ _ =>
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
  have hsq2 : avgSensitivity f ^ 2 ≤
      (2 * Real.sqrt (advBound f ^ 2 * acceptProb f * (1 - acceptProb f))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hrad_nn]
    linarith
  nlinarith [hsq2, hAS_nn, Real.sqrt_nonneg (advBound f ^ 2 * acceptProb f * (1 - acceptProb f))]

/-- **Adversary-Lifted Repaired `Theorem 1.4` (`K ≥ 2`):**
If `2 ≤ K`, `0 < ε`, and `Adv(f)² · α(f) · (1 - α(f)) ≤ 4 · α(f)² · ((K - 1) · ε + (1 - α(f)))²`,
then `∑_{|S| < K} f̂(S)² ≥ α(f) · (1 - ε)`.
(For constant functions `α(f) ∈ {0, 1}`, `thm14_const_guard` applies with `K ≥ 1`.) -/
theorem thm14_fourier_concentration_of_adv {n : Nat} (f : (Fin n → Bool) → Bool)
    {K : Nat} (hK : 2 ≤ K) {ε : ℝ} (hε : 0 < ε)
    (hcond : advBound f ^ 2 * acceptProb f * (1 - acceptProb f) ≤
      4 * acceptProb f ^ 2 * (((K - 1 : Nat) : ℝ) * ε + (1 - acceptProb f)) ^ 2) :
    acceptProb f * (1 - ε) ≤ fourierWeightBelow f K := by
  have hα := acceptProb_bounds f
  have hAS := (cor84_avgSensitivity_le_of_adv f).1
  have h1α : 0 ≤ 1 - acceptProb f := sub_nonneg.mpr hα.2
  have hrhs_nn : 0 ≤ 2 * acceptProb f * (((K - 1 : Nat) : ℝ) * ε + (1 - acceptProb f)) := by
    have hK_nn : (0 : ℝ) ≤ ((K - 1 : Nat) : ℝ) := Nat.cast_nonneg _
    have hα0 : 0 ≤ acceptProb f := hα.1
    positivity
  have hAS_nn : 0 ≤ avgSensitivity f := by
    unfold avgSensitivity
    refine Finset.sum_nonneg fun _ _ =>
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
  have hsq4 : avgSensitivity f ^ 2 ≤
      (4 * acceptProb f * (((K - 1 : Nat) : ℝ) * ε + (1 - acceptProb f))) ^ 2 := by
    calc avgSensitivity f ^ 2
        ≤ 4 * advBound f ^ 2 * acceptProb f * (1 - acceptProb f) := hAS
      _ ≤ 4 * (4 * acceptProb f ^ 2 * (((K - 1 : Nat) : ℝ) * ε + (1 - acceptProb f)) ^ 2) := by
          linarith
      _ = (4 * acceptProb f * (((K - 1 : Nat) : ℝ) * ε + (1 - acceptProb f))) ^ 2 := by ring
  have hAS_le : avgSensitivity f / 4 ≤
      acceptProb f * (((K - 1 : Nat) : ℝ) * ε + (1 - acceptProb f)) := by
    have h4 : avgSensitivity f ≤
        4 * acceptProb f * (((K - 1 : Nat) : ℝ) * ε + (1 - acceptProb f)) := by
      have h4nn : 0 ≤ 4 * acceptProb f * (((K - 1 : Nat) : ℝ) * ε + (1 - acceptProb f)) := by
        linarith [hrhs_nn]
      nlinarith [hsq4, hAS_nn]
    linarith
  have hkkl := fourierWeightBelow_kkl_step f hK
  have hKpos : (0 : ℝ) < ((K - 1 : Nat) : ℝ) := by
    exact_mod_cast (by omega : 0 < K - 1)
  have hmul : ((K - 1 : Nat) : ℝ) * (acceptProb f * (1 - ε)) ≤
      ((K - 1 : Nat) : ℝ) * fourierWeightBelow f K := by
    linarith
  exact le_of_mul_le_mul_left hmul hKpos

/-- **Adversary-Lifted `Corollary 8.1` (`L₂`-Approximation by Degree-`< K` Polynomial):**
Under the adversary concentration condition (`K ≥ 2`, `ε > 0`), `p := walshPoly (boolToReal f) K`
has total degree `< K` and satisfies `‖f - p‖₂² ≤ ε · α(f)`. -/
theorem cor81_l2_approx_poly_of_adv {n : Nat} (f : (Fin n → Bool) → Bool)
    {K : Nat} (hK : 2 ≤ K) {ε : ℝ} (hε : 0 < ε)
    (hcond : advBound f ^ 2 * acceptProb f * (1 - acceptProb f) ≤
      4 * acceptProb f ^ 2 * (((K - 1 : Nat) : ℝ) * ε + (1 - acceptProb f)) ^ 2) :
    let p : MvPolynomial (Fin n) ℝ := walshPoly (boolToReal f) K
    let evalP : (Fin n → Bool) → ℝ := fun x =>
      MvPolynomial.eval (fun i => if x i then (1 : ℝ) else 0) p
    p.totalDegree < K ∧
    boolInnerProd (fun x => boolToReal f x - evalP x) (fun x => boolToReal f x - evalP x) ≤
      ε * acceptProb f := by
  intro p evalP
  refine ⟨walshPoly_totalDegree_lt (boolToReal f) (by omega), ?_⟩
  let light : Finset (Finset (Fin n)) := Finset.univ.filter fun S => S.card < K
  let heavy : Finset (Finset (Fin n)) := Finset.univ.filter fun S => K ≤ S.card
  have hdisj : Disjoint light heavy := by
    rw [Finset.disjoint_left]; intro S h1 h2
    have c1 := (Finset.mem_filter.mp h1).2
    have c2 := (Finset.mem_filter.mp h2).2
    omega
  have huniv : light ∪ heavy = Finset.univ := by
    ext S; simp only [light, heavy, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    exact lt_or_ge S.card K
  have hdiff : ∀ x : Fin n → Bool,
      boolToReal f x - evalP x =
      ∑ S ∈ heavy, fourierCoeff (boolToReal f) S * chi S x := by
    intro x
    have hev : evalP x = ∑ S ∈ light, fourierCoeff (boolToReal f) S * chi S x :=
      walshPoly_eval (boolToReal f) K x
    have hexp := fourier_expansion (boolToReal f) x
    rw [← huniv, Finset.sum_union hdisj] at hexp
    linarith
  have hdiff_coeff : ∀ S : Finset (Fin n),
      fourierCoeff (fun x => boolToReal f x - evalP x) S =
      if S ∈ heavy then fourierCoeff (boolToReal f) S else 0 := by
    intro S
    have hfun : (fun x => boolToReal f x - evalP x) =
        fun x => ∑ T ∈ heavy, fourierCoeff (boolToReal f) T * chi T x := funext hdiff
    conv_lhs => rw [fourierCoeff, hfun, boolInnerProd]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ T : Finset (Fin n),
        (∑ x : Fin n → Bool, ((2 : ℝ) ^ n)⁻¹ * (fourierCoeff (boolToReal f) T * chi T x * chi S x)) =
        if T = S then fourierCoeff (boolToReal f) T else 0 := by
      intro T
      have hl :
          (∑ x : Fin n → Bool,
            ((2 : ℝ) ^ n)⁻¹ * (fourierCoeff (boolToReal f) T * chi T x * chi S x)) =
          fourierCoeff (boolToReal f) T * boolInnerProd (chi T) (chi S) := by
        unfold boolInnerProd
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [hl, chi_orthogonality]
      by_cases hTS : T = S <;> simp only [hTS, ↓reduceIte, mul_one, mul_zero]
    simp_rw [hterm]
    by_cases hS : S ∈ heavy
    · simp only [hS, ↓reduceIte]
      rw [Finset.sum_eq_single S]
      · simp
      · intro T _ hne; simp [hne]
      · intro hnot; exact absurd hS hnot
    · simp only [hS, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro T hT
      have hne : T ≠ S := fun h => hS (h ▸ hT)
      simp [hne]
  rw [parseval]
  simp_rw [hdiff_coeff]
  have hsum_heavy :
      (∑ S : Finset (Fin n), (if S ∈ heavy then fourierCoeff (boolToReal f) S else 0) ^ 2) =
      ∑ S ∈ heavy, fourierCoeff (boolToReal f) S ^ 2 := by
    trans (∑ S : Finset (Fin n), if S ∈ heavy then fourierCoeff (boolToReal f) S ^ 2 else 0)
    · refine Finset.sum_congr rfl fun S _ => by split_ifs <;> simp
    · rw [← Finset.sum_filter]; congr 1; ext S; simp
  rw [hsum_heavy]
  have hparseval : (∑ S ∈ light, fourierCoeff (boolToReal f) S ^ 2) +
      (∑ S ∈ heavy, fourierCoeff (boolToReal f) S ^ 2) = acceptProb f := by
    rw [← Finset.sum_union hdisj, huniv, parseval_boolToReal]
  have hconc := thm14_fourier_concentration_of_adv f hK hε hcond
  change acceptProb f * (1 - ε) ≤ ∑ S ∈ light, fourierCoeff (boolToReal f) S ^ 2 at hconc
  linarith [hparseval, hconc]

end AdversarySpectrumLifting

/-! ## Section 4: `Type 0` Computational Bridges & Complexity Barrier Syntheses -/

section TypeZeroBridgesAndBarriers

/-- Shared binary gate combinator for `DMFormula → U_2 B2Circuit` compilation:
`absorb = false` for `AND` (`B2Op.andOp`), `absorb = true` for `OR` (`B2Op.orOp`). -/
private def compileBin (baseOp : B2Op) (absorb : Bool) (nextWire : Nat)
    (res₁ res₂_fresh res₂_seq : List B2Gate × B2Out) : List B2Gate × B2Out :=
  match res₁.2 with
  | B2Out.const b =>
      if b == absorb then ([], B2Out.const absorb)
      else res₂_fresh
  | B2Out.wire idx₁ neg₁ =>
      match res₂_seq.2 with
      | B2Out.const b =>
          if b == absorb then ([], B2Out.const absorb)
          else (res₁.1, B2Out.wire idx₁ neg₁)
      | B2Out.wire idx₂ neg₂ =>
          let op₁ := if neg₁ then baseOp.flipLeft else baseOp
          let op := if neg₂ then op₁.flipRight else op₁
          (res₁.1 ++ res₂_seq.1 ++ [⟨op, idx₁, idx₂⟩],
            B2Out.wire (nextWire + res₁.1.length + res₂_seq.1.length) false)

/-- Recursive compiler from `DMFormula n` to topological `U_2` `B2Gate` list + `B2Out`,
threaded from wire base index `nextWire`. -/
def compileDMFormula {n : Nat} (nextWire : Nat) : DMFormula n → List B2Gate × B2Out
  | .const b => ([], .const b)
  | .lit i pos => ([], .wire i.val (!pos))
  | .and φ₁ φ₂ =>
      let res₁ := compileDMFormula nextWire φ₁
      compileBin B2Op.andOp false nextWire res₁
        (compileDMFormula nextWire φ₂)
        (compileDMFormula (nextWire + res₁.1.length) φ₂)
  | .or φ₁ φ₂ =>
      let res₁ := compileDMFormula nextWire φ₁
      compileBin B2Op.orOp true nextWire res₁
        (compileDMFormula nextWire φ₂)
        (compileDMFormula (nextWire + res₁.1.length) φ₂)

/-- Every polarity-flipped `B2Op.andOp` or `B2Op.orOp` lies in the unate basis `U_2`. -/
private theorem and_or_flips_isU2 (baseOp : B2Op)
    (hbase : baseOp = B2Op.andOp ∨ baseOp = B2Op.orOp) (neg₁ neg₂ : Bool) :
    (let op₁ := if neg₁ then baseOp.flipLeft else baseOp
     let op := if neg₂ then op₁.flipRight else op₁
     op.isU2 = true) := by
  rcases hbase with rfl | rfl <;> cases neg₁ <;> cases neg₂ <;> decide

/-- If `φ.leafSize = 0`, `compileDMFormula` emits an empty gate list and constant output. -/
private theorem compileDMFormula_const_of_zero {n : Nat} (φ : DMFormula n)
    (h0 : φ.leafSize = 0) :
    ∀ nextWire : Nat, ∃ b : Bool, compileDMFormula nextWire φ = ([], .const b) := by
  induction φ with
  | const b => intro _; exact ⟨b, rfl⟩
  | «lit» _ _ => simp [DMFormula.leafSize] at h0
  | and φ₁ φ₂ ih₁ ih₂ =>
      intro nextWire
      simp only [DMFormula.leafSize, Nat.add_eq_zero_iff] at h0
      obtain ⟨b₁, hb₁⟩ := ih₁ h0.1 nextWire
      cases b₁ with
      | false => exact ⟨false, by simp [compileDMFormula, hb₁, compileBin]⟩
      | true => simpa [compileDMFormula, hb₁, compileBin] using ih₂ h0.2 nextWire
  | or φ₁ φ₂ ih₁ ih₂ =>
      intro nextWire
      simp only [DMFormula.leafSize, Nat.add_eq_zero_iff] at h0
      obtain ⟨b₁, hb₁⟩ := ih₁ h0.1 nextWire
      cases b₁ with
      | true => exact ⟨true, by simp [compileDMFormula, hb₁, compileBin]⟩
      | false => simpa [compileDMFormula, hb₁, compileBin] using ih₂ h0.2 nextWire

/-- Inductive invariant for `compileDMFormula nextWire φ`. -/
private def CompileInv {n : Nat} (nextWire : Nat) (φ : DMFormula n)
    (res : List B2Gate × B2Out) : Prop :=
  res.2.valid (nextWire + res.1.length) = true ∧
  (∀ (k : Nat) (hk : k < res.1.length),
    res.1[k].lhs < nextWire + k ∧ res.1[k].rhs < nextWire + k) ∧
  (∀ g ∈ res.1, g.op.isU2 = true) ∧
  res.1.length ≤ φ.leafSize - 1 ∧
  (∀ (x : Fin n → Bool) (vals : Word),
    vals.length = nextWire →
    (∀ i : Fin n, OracleCircuit.lookup vals i.val = x i) →
    res.2.eval (evalB2Gates res.1 vals) = φ.eval x)

/-- Shared correctness and gate-count helper for combining compiled subformulas under `AND` or `OR`. -/
private theorem compileBin_spec {n : Nat} (nextWire : Nat) (hn : n ≤ nextWire)
    (φ₁ φ₂ : DMFormula n) (baseOp : B2Op) (absorb : Bool) (opBool : Bool → Bool → Bool)
    (hbase : baseOp = B2Op.andOp ∨ baseOp = B2Op.orOp)
    (heval : ∀ a b : Bool, baseOp.eval a b = opBool a b)
    (habs_l : ∀ b : Bool, opBool absorb b = absorb)
    (hneut_l : ∀ b : Bool, opBool (!absorb) b = b)
    (habs_r : ∀ a : Bool, opBool a absorb = absorb)
    (hneut_r : ∀ a : Bool, opBool a (!absorb) = a)
    (h₁ : CompileInv nextWire φ₁ (compileDMFormula nextWire φ₁))
    (h₂_fresh : CompileInv nextWire φ₂ (compileDMFormula nextWire φ₂))
    (h₂_seq : CompileInv (nextWire + (compileDMFormula nextWire φ₁).1.length) φ₂
      (compileDMFormula (nextWire + (compileDMFormula nextWire φ₁).1.length) φ₂)) :
    let res := compileBin baseOp absorb nextWire
      (compileDMFormula nextWire φ₁)
      (compileDMFormula nextWire φ₂)
      (compileDMFormula (nextWire + (compileDMFormula nextWire φ₁).1.length) φ₂)
    res.2.valid (nextWire + res.1.length) = true ∧
    (∀ (k : Nat) (hk : k < res.1.length),
      res.1[k].lhs < nextWire + k ∧ res.1[k].rhs < nextWire + k) ∧
    (∀ g ∈ res.1, g.op.isU2 = true) ∧
    res.1.length ≤ (φ₁.leafSize + φ₂.leafSize) - 1 ∧
    (∀ (x : Fin n → Bool) (vals : Word),
      vals.length = nextWire →
      (∀ i : Fin n, OracleCircuit.lookup vals i.val = x i) →
      res.2.eval (evalB2Gates res.1 vals) = opBool (φ₁.eval x) (φ₂.eval x)) := by
  dsimp only [compileBin]
  cases hout₁ : (compileDMFormula nextWire φ₁).2 with
  | const b₁ =>
      by_cases hb₁ : b₁ = absorb
      · subst hb₁
        simp only [beq_self_eq_true, ↓reduceIte]
        refine ⟨rfl, fun _ hk => by simp at hk, fun _ hg => by simp at hg,
          Nat.zero_le _, fun x vals hv hvals => ?_⟩
        have hev₁ := h₁.2.2.2.2 x vals hv hvals
        rw [hout₁] at hev₁
        simp only [B2Out.eval] at hev₁
        simp [B2Out.eval, ← hev₁, habs_l]
      · have hnot : b₁ = !absorb := by cases b₁ <;> cases absorb <;> simp_all
        subst hnot
        have hbne : ((!absorb) == absorb) = false := by cases absorb <;> decide
        dsimp only
        rw [hbne]
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨h₂_fresh.1, h₂_fresh.2.1, h₂_fresh.2.2.1,
          le_trans h₂_fresh.2.2.2.1 (by omega), fun x vals hv hvals => ?_⟩
        have hev₁ := h₁.2.2.2.2 x vals hv hvals
        rw [hout₁] at hev₁
        simp only [B2Out.eval] at hev₁
        rw [h₂_fresh.2.2.2.2 x vals hv hvals, ← hev₁, hneut_l]
  | wire idx₁ neg₁ =>
      cases hout₂ : (compileDMFormula (nextWire + (compileDMFormula nextWire φ₁).1.length) φ₂).2 with
      | const b₂ =>
          by_cases hb₂ : b₂ = absorb
          · subst hb₂
            simp only [beq_self_eq_true, ↓reduceIte]
            refine ⟨rfl, fun _ hk => by simp at hk, fun _ hg => by simp at hg,
              Nat.zero_le _, fun x vals hv hvals => ?_⟩
            have hev₂ := h₂_seq.2.2.2.2 x (evalB2Gates (compileDMFormula nextWire φ₁).1 vals)
              (by rw [evalB2Gates_length, hv])
              (fun i => by rw [evalB2Gates_prefix _ vals (by omega), hvals i])
            rw [hout₂] at hev₂
            simp only [B2Out.eval] at hev₂
            simp [B2Out.eval, ← hev₂, habs_r]
          · have hnot : b₂ = !absorb := by cases b₂ <;> cases absorb <;> simp_all
            subst hnot
            have hbne : ((!absorb) == absorb) = false := by cases absorb <;> decide
            dsimp only
            rw [hbne]
            simp only [Bool.false_eq_true, ↓reduceIte]
            refine ⟨by have hv := h₁.1; rw [hout₁] at hv; exact hv, h₁.2.1, h₁.2.2.1,
              le_trans h₁.2.2.2.1 (by omega), fun x vals hv hvals => ?_⟩
            have hev₁ := h₁.2.2.2.2 x vals hv hvals
            have hev₂ := h₂_seq.2.2.2.2 x (evalB2Gates (compileDMFormula nextWire φ₁).1 vals)
              (by rw [evalB2Gates_length, hv])
              (fun i => by rw [evalB2Gates_prefix _ vals (by omega), hvals i])
            rw [hout₁] at hev₁
            rw [hout₂] at hev₂
            simp only [B2Out.eval] at hev₂
            rw [← hev₂, hneut_r]
            exact hev₁
      | wire idx₂ neg₂ =>
          have hs₁ : 1 ≤ φ₁.leafSize := by
            by_contra hlt
            have h0 : φ₁.leafSize = 0 := by omega
            obtain ⟨b, hb⟩ := compileDMFormula_const_of_zero φ₁ h0 nextWire
            have hrb : (compileDMFormula nextWire φ₁).2 = .const b := by simp [hb]
            rw [hout₁] at hrb; cases hrb
          have hs₂ : 1 ≤ φ₂.leafSize := by
            by_contra hlt
            have h0 : φ₂.leafSize = 0 := by omega
            obtain ⟨b, hb⟩ := compileDMFormula_const_of_zero φ₂ h0
              (nextWire + (compileDMFormula nextWire φ₁).1.length)
            have hrb : (compileDMFormula (nextWire +
                (compileDMFormula nextWire φ₁).1.length) φ₂).2 = .const b := by simp [hb]
            rw [hout₂] at hrb; cases hrb
          have hidx₁ : idx₁ < nextWire + (compileDMFormula nextWire φ₁).1.length := by
            have hv₁ := h₁.1
            rw [hout₁] at hv₁
            simpa [B2Out.valid] using hv₁
          have hidx₂ : idx₂ < nextWire + (compileDMFormula nextWire φ₁).1.length +
              (compileDMFormula (nextWire + (compileDMFormula nextWire φ₁).1.length) φ₂).1.length := by
            have hv₂ := h₂_seq.1
            rw [hout₂] at hv₂
            simpa [B2Out.valid] using hv₂
          refine ⟨by simp [B2Out.valid, List.length_append]; omega, fun k hk => ?_, fun g hg => ?_,
            by simp only [List.length_append, List.length_cons, List.length_nil]
               have hl₁ := h₁.2.2.2.1
               have hl₂ := h₂_seq.2.2.2.1
               omega,
            fun x vals hv hvals => ?_⟩
          · simp only [List.length_append, List.length_cons, List.length_nil] at hk
            by_cases hk1 : k < (compileDMFormula nextWire φ₁).1.length
            · have hg1 := h₁.2.1 k hk1
              rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hk1]
              exact hg1
            · by_cases hk2 : k < (compileDMFormula nextWire φ₁).1.length +
                  (compileDMFormula (nextWire + (compileDMFormula nextWire φ₁).1.length) φ₂).1.length
              · have hk2' : k - (compileDMFormula nextWire φ₁).1.length <
                    (compileDMFormula (nextWire +
                      (compileDMFormula nextWire φ₁).1.length) φ₂).1.length := by omega
                have hg2 := h₂_seq.2.1 (k - (compileDMFormula nextWire φ₁).1.length) hk2'
                rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
                constructor <;> omega
              · have hk3 : k = (compileDMFormula nextWire φ₁).1.length +
                    (compileDMFormula (nextWire +
                      (compileDMFormula nextWire φ₁).1.length) φ₂).1.length := by omega
                subst hk3
                rw [List.getElem_append_right (by simp only [List.length_append]; omega)]
                simp only [List.length_append, Nat.sub_self, List.getElem_singleton]
                constructor <;> omega
          · simp only [List.mem_append, List.mem_singleton] at hg
            rcases hg with (hg1 | hg2) | rfl
            · exact h₁.2.2.1 g hg1
            · exact h₂_seq.2.2.1 g hg2
            · exact and_or_flips_isU2 baseOp hbase neg₁ neg₂
          · let gs₁ := (compileDMFormula nextWire φ₁).1
            let gs₂ := (compileDMFormula (nextWire + gs₁.length) φ₂).1
            let vals₁ := evalB2Gates gs₁ vals
            let vals₂ := evalB2Gates gs₂ vals₁
            have hvals₂_len : vals₂.length = nextWire + gs₁.length + gs₂.length := by
              simp only [vals₂, vals₁, evalB2Gates_length, hv, Nat.add_assoc]
            rw [evalB2Gates_append, evalB2Gates_append]
            change B2Out.eval (evalB2Gates [_] vals₂)
              (B2Out.wire (nextWire + gs₁.length + gs₂.length) false) = _
            simp only [evalB2Gates, B2Out.eval, Bool.xor_false]
            rw [lookup_append_singleton_eq hvals₂_len]
            have hlhs : OracleCircuit.lookup vals₂ idx₁ = OracleCircuit.lookup vals₁ idx₁ :=
              evalB2Gates_prefix gs₂ vals₁ (by rw [evalB2Gates_length, hv]; exact hidx₁)
            rw [hlhs]
            have hev₁ := h₁.2.2.2.2 x vals hv hvals
            rw [hout₁] at hev₁
            have hev₂ := h₂_seq.2.2.2.2 x vals₁ (by rw [evalB2Gates_length, hv])
              (fun i => by rw [evalB2Gates_prefix gs₁ vals (by omega), hvals i])
            rw [hout₂] at hev₂
            simp only [B2Out.eval] at hev₁ hev₂
            have h1 : OracleCircuit.lookup vals₁ idx₁ = xor (φ₁.eval x) neg₁ := by
              rw [← hev₁]; cases OracleCircuit.lookup vals₁ idx₁ <;> cases neg₁ <;> rfl
            have h2 : OracleCircuit.lookup vals₂ idx₂ = xor (φ₂.eval x) neg₂ := by
              rw [← hev₂]; cases OracleCircuit.lookup vals₂ idx₂ <;> cases neg₂ <;> rfl
            rw [h1, h2]
            cases neg₁ <;> cases neg₂ <;> cases φ₁.eval x <;> cases φ₂.eval x <;>
              simp [B2Op.eval_flipRight, B2Op.eval_flipLeft, heval]

/-- Soundness invariant for `compileDMFormula`. -/
private theorem compileDMFormula_spec {n : Nat} (φ : DMFormula n) :
    ∀ (nextWire : Nat), n ≤ nextWire →
      CompileInv nextWire φ (compileDMFormula nextWire φ) := by
  induction φ with
  | const b =>
      intro nextWire _
      exact ⟨rfl, fun k hk => by simp [compileDMFormula] at hk,
        fun g hg => by simp [compileDMFormula] at hg,
        Nat.zero_le _, fun _ _ _ _ => rfl⟩
  | «lit» i pos =>
      intro nextWire hn
      have hilt : i.val < nextWire + 0 := lt_of_lt_of_le i.isLt hn
      refine ⟨by simpa [compileDMFormula, B2Out.valid] using hilt,
        fun k hk => by simp [compileDMFormula] at hk,
        fun g hg => by simp [compileDMFormula] at hg,
        Nat.zero_le _, fun x vals _ hvals => ?_⟩
      simp only [compileDMFormula, evalB2Gates, B2Out.eval, hvals i, DMFormula.eval]
      cases pos <;> cases x i <;> rfl
  | and φ₁ φ₂ ih₁ ih₂ =>
      intro nextWire hn
      simpa only [CompileInv, compileDMFormula, DMFormula.eval, DMFormula.leafSize] using
        compileBin_spec nextWire hn φ₁ φ₂ B2Op.andOp false Bool.and (Or.inl rfl)
          (fun a b => by cases a <;> cases b <;> rfl)
          (fun _ => rfl) (fun _ => rfl) (fun _ => Bool.and_false _) (fun _ => Bool.and_true _)
          (ih₁ nextWire hn) (ih₂ nextWire hn)
          (ih₂ (nextWire + (compileDMFormula nextWire φ₁).1.length) (by omega))
  | or φ₁ φ₂ ih₁ ih₂ =>
      intro nextWire hn
      simpa only [CompileInv, compileDMFormula, DMFormula.eval, DMFormula.leafSize] using
        compileBin_spec nextWire hn φ₁ φ₂ B2Op.orOp true Bool.or (Or.inr rfl)
          (fun a b => by cases a <;> cases b <;> rfl)
          (fun _ => rfl) (fun _ => rfl) (fun _ => Bool.or_true _) (fun _ => Bool.or_false _)
          (ih₁ nextWire hn) (ih₂ nextWire hn)
          (ih₂ (nextWire + (compileDMFormula nextWire φ₁).1.length) (by omega))

/-- Compile any De Morgan formula `φ : DMFormula n` into a well-formed `U_2` `B2Circuit`
of gate size `≤ φ.leafSize - 1` (hence `≤ φ.leafSize`). -/
def dmFormulaToB2Circuit {n : Nat} (φ : DMFormula n) : B2Circuit :=
  let res := compileDMFormula n φ
  ⟨n, res.1, res.2⟩

/-- **Formula-to-`U_2` Circuit Compilation (`dmFormulaToB2Circuit_spec`):**
`dmFormulaToB2Circuit φ` is well-formed, uses exclusively `U_2` gates, has `size ≤ φ.leafSize`,
and evaluates identically to `φ` on all `n`-bit words. -/
theorem dmFormulaToB2Circuit_spec {n : Nat} (φ : DMFormula n) :
    let C := dmFormulaToB2Circuit φ
    C.WellFormed ∧ C.IsU2 ∧ C.size ≤ φ.leafSize ∧
    ∀ z : Word, z.length = n → C.eval z = φ.eval (fun i => OracleCircuit.lookup z i.val) := by
  have hspec := compileDMFormula_spec φ n (le_refl n)
  refine ⟨B2Circuit.wellFormed_of_forall hspec.1 hspec.2.1,
    fun g hg => hspec.2.2.1 g hg,
    le_trans hspec.2.2.2.1 (Nat.sub_le _ _), fun z hz => ?_⟩
  unfold B2Circuit.eval dmFormulaToB2Circuit
  dsimp only
  rw [padInput_eq_self hz]
  exact hspec.2.2.2.2 _ z hz fun i => rfl

/-- Boolean word parity `z.foldl xor false` (`Type 0`). -/
def parityWordBool (z : Word) : Bool :=
  z.foldl xor false

/-- Length-`n` slice predicate for `parityWordBool`, matching `parityFn n` on `{0, 1}ⁿ`. -/
def paritySliceWord (n : Nat) (z : Word) : Bool :=
  parityWordBool (padInput n z)

/-- Helper output wire index after `k` variables of the `n`-bit parity XOR chain. -/
private def parityWireOut (n : Nat) : Nat → Nat
  | 0 => 0
  | 1 => 0
  | k + 2 => n + k

/-- Recursive XOR gate list computing the prefix parity of the first `k` variables. -/
private def parityPrefixGates (n : Nat) : Nat → List B2Gate
  | 0 => []
  | 1 => []
  | k + 2 => parityPrefixGates n (k + 1) ++ [⟨B2Op.xorOp, parityWireOut n (k + 1), k + 1⟩]

/-- Explicit linear-size `B_2` circuit for `n`-bit parity (`≤ n - 1` XOR gates). -/
def parityB2Circuit (n : Nat) : B2Circuit :=
  match n with
  | 0 => ⟨0, [], .const false⟩
  | m + 1 => ⟨m + 1, parityPrefixGates (m + 1) (m + 1), .wire (parityWireOut (m + 1) (m + 1)) false⟩

/-- Prefix gate length invariant for `parityPrefixGates`. -/
private theorem parityPrefixGates_length (n : Nat) :
    ∀ k : Nat, (parityPrefixGates n k).length = k - 1
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
      simp only [parityPrefixGates, List.length_append, List.length_cons, List.length_nil,
        parityPrefixGates_length n (k + 1)]
      omega

/-- Topological well-formedness and prefix XOR correctness for `parityPrefixGates`. -/
private theorem parityPrefixGates_spec (n : Nat) :
    ∀ (k : Nat), 1 ≤ k → k ≤ n →
      let gs := parityPrefixGates n k
      parityWireOut n k < n + gs.length ∧
      (∀ (j : Nat) (hj : j < gs.length),
        gs[j].lhs < n + j ∧ gs[j].rhs < n + j) ∧
      (∀ (vals : Word), vals.length = n →
        OracleCircuit.lookup (evalB2Gates gs vals) (parityWireOut n k) =
          (List.finRange k).foldl (fun acc i => xor acc (OracleCircuit.lookup vals i.val)) false)
  | 0, hk, _ => by omega
  | 1, _, hkn => by
      refine ⟨by simp [parityWireOut, parityPrefixGates_length]; omega,
        fun _ hj => by simp [parityPrefixGates] at hj,
        fun _ _ => by
          have hr : List.finRange 1 = [⟨0, by decide⟩] := rfl
          simp [parityPrefixGates, parityWireOut, evalB2Gates, hr]⟩
  | k + 2, _, hkn => by
      have ih := parityPrefixGates_spec n (k + 1) (by omega) (by omega)
      have hlen1 := parityPrefixGates_length n (k + 1)
      have hlen2 := parityPrefixGates_length n (k + 2)
      let g : B2Gate := ⟨B2Op.xorOp, parityWireOut n (k + 1), k + 1⟩
      have hval_len : ∀ vals : Word, vals.length = n →
          (evalB2Gates (parityPrefixGates n (k + 1)) vals).length = n + k := by
        intro vals hv
        rw [evalB2Gates_length, hv, hlen1]
        omega
      refine ⟨by simp only [parityWireOut, hlen2]; omega, fun j hj => ?_, fun vals hv => ?_⟩
      · simp only [parityPrefixGates, List.length_append, List.length_cons, List.length_nil] at hj ⊢
        by_cases hj1 : j < (parityPrefixGates n (k + 1)).length
        · rw [List.getElem_append_left hj1]
          exact ih.2.1 j hj1
        · have hj_eq : j = (parityPrefixGates n (k + 1)).length := by omega
          subst hj_eq
          simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton]
          refine ⟨by simpa using ih.1, by rw [hlen1]; omega⟩
      · simp only [parityPrefixGates, evalB2Gates_append]
        change OracleCircuit.lookup (evalB2Gates [g] (evalB2Gates (parityPrefixGates n (k + 1)) vals))
          (parityWireOut n (k + 2)) = _
        have hlen_eq : (evalB2Gates (parityPrefixGates n (k + 1)) vals).length =
            parityWireOut n (k + 2) := by
          rw [hval_len vals hv]; rfl
        simp only [evalB2Gates, g, lookup_append_singleton_eq hlen_eq]
        have hrhs :
            OracleCircuit.lookup (evalB2Gates (parityPrefixGates n (k + 1)) vals) (k + 1) =
            OracleCircuit.lookup vals (k + 1) :=
          evalB2Gates_prefix _ vals (by rw [hv]; omega)
        rw [hrhs]
        have hxor_eval : B2Op.xorOp.eval
            (OracleCircuit.lookup (evalB2Gates (parityPrefixGates n (k + 1)) vals)
              (parityWireOut n (k + 1)))
            (OracleCircuit.lookup vals (k + 1)) =
            xor (OracleCircuit.lookup (evalB2Gates (parityPrefixGates n (k + 1)) vals)
              (parityWireOut n (k + 1)))
              (OracleCircuit.lookup vals (k + 1)) := by
          cases OracleCircuit.lookup (evalB2Gates (parityPrefixGates n (k + 1)) vals)
              (parityWireOut n (k + 1)) <;> cases OracleCircuit.lookup vals (k + 1) <;> rfl
        rw [hxor_eval, ih.2.2 vals hv]
        have hrange : List.finRange (k + 2) =
            (List.finRange (k + 1)).map (fun i => ⟨i.val, by omega⟩) ++ [⟨k + 1, by omega⟩] := by
          apply List.ext_getElem
          · simp
          · intro idx h1 h2
            simp only [List.getElem_finRange, List.getElem_append, List.length_map,
              List.length_finRange, List.getElem_map]
            split_ifs with hlt
            · rfl
            · simp only [List.length_finRange] at h1 hlt
              have hidx : idx = k + 1 := by omega
              subst hidx; ext; simp
        rw [hrange, List.foldl_append, List.foldl_map]
        simp

/-- Linear `B_2` circuit size (`≤ n - 1 ≤ n`) for `n`-bit parity (`paritySliceWord n`). -/
theorem parityB2Circuit_hasB2Size (n : Nat) :
    HasB2Size (paritySliceWord n) n n := by
  refine ⟨parityB2Circuit n, ?_, ?_⟩
  · cases n with
    | zero => simp [parityB2Circuit, B2Circuit.size]
    | succ m =>
        simp only [parityB2Circuit, B2Circuit.size, parityPrefixGates_length]
        omega
  · cases n with
    | zero =>
        refine ⟨B2Circuit.wellFormed_of_forall rfl (fun _ hi => by simp [parityB2Circuit] at hi),
          rfl, fun z hz => ?_⟩
        have hzn : z = [] := List.length_eq_zero_iff.mp hz
        subst hzn; rfl
    | succ m =>
        have hp := parityPrefixGates_spec (m + 1) (m + 1) (by omega) (le_refl _)
        have hout : (B2Out.wire (parityWireOut (m + 1) (m + 1)) false).valid
            ((m + 1) + (parityPrefixGates (m + 1) (m + 1)).length) = true := by
          simpa [B2Out.valid] using hp.1
        refine ⟨B2Circuit.wellFormed_of_forall hout hp.2.1, rfl, fun z hz => ?_⟩
        unfold parityB2Circuit B2Circuit.eval paritySliceWord parityWordBool
        dsimp only [B2Out.eval]
        rw [padInput_eq_self hz, Bool.xor_false, hp.2.2 z hz]
        have hfold_range :
            (List.finRange (m + 1)).foldl (fun acc i => xor acc (OracleCircuit.lookup z i.val)) false =
            z.foldl xor false := by
          have hmap : z = (List.finRange (m + 1)).map (fun i => OracleCircuit.lookup z i.val) := by
            apply List.ext_getElem
            · simp [hz]
            · intro idx h1 h2
              simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast]
              exact (lookup_eq_getElem h1).symm
          conv_rhs => rw [hmap]
          rw [List.foldl_map]
        exact hfold_range

/-- Direct adversary lower bound on `PARITY_n`: `n² ≤ Adv(parityFn n)² ≤ L*(parityFn n)`. -/
theorem parity_adv_sq_ge_sq (n : Nat) :
    (n : ℝ) ^ 2 ≤ advBound (parityFn n) ^ 2 ∧
    advBound (parityFn n) ^ 2 ≤ (minLeafSize (parityFn n) : ℝ) := by
  refine ⟨?_, adv_sq_le_minLeafSize (parityFn n)⟩
  cases n with
  | zero => simp [sq_nonneg]
  | succ m =>
      let f : (Fin (m + 1) → Bool) → Bool := parityFn (m + 1)
      let i0 : Fin (m + 1) := ⟨0, by omega⟩
      have hflip : ∀ x : Fin (m + 1) → Bool, f (flipBit x i0) = !f x := fun x => by
        unfold f flipBit
        rw [parityFn_update_not]
      have hcard_eq : (trueSet f).card = (falseSet f).card := by
        refine Finset.card_bij (fun x _ => flipBit x i0) ?_ ?_ ?_
        · intro x hx
          have hx' := (Finset.mem_filter.mp hx).2
          simp [falseSet, hflip, hx']
        · intro x₁ _ x₂ _ heq
          have := congrArg (fun z => flipBit z i0) heq
          simpa using this
        · intro y hy
          have hy' := (Finset.mem_filter.mp hy).2
          refine ⟨flipBit y i0, ?_, flipBit_flipBit y i0⟩
          simp [trueSet, hflip, hy']
      have hsum_card : (trueSet f).card + (falseSet f).card = 2 ^ (m + 1) := by
        rw [card_trueSet_add_falseSet]
      have hpow2 : 2 ≤ 2 ^ (m + 1) := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have ht_pos : 0 < (trueSet f).card := by omega
      have hf_pos : 0 < (falseSet f).card := by omega
      have hkp : (khrapchenkoPairs (trueSet f) (falseSet f)).card =
          (m + 1) * (trueSet f).card := by
        have hfp : khrapchenkoPairs (trueSet f) (falseSet f) =
            (trueSet f).biUnion fun a =>
              (Finset.univ : Finset (Fin (m + 1))).map
                ⟨fun i => (a, flipBit a i), fun i₁ i₂ heq => by
                  have hflip_eq : flipBit a i₁ = flipBit a i₂ := (Prod.ext_iff.mp heq).2
                  have hbit := congrFun hflip_eq i₁
                  by_contra hne
                  rw [flipBit_self, flipBit_of_ne a hne] at hbit
                  cases h : a i₁ <;> rw [h] at hbit <;> cases hbit⟩ := by
          ext ⟨a, b⟩
          simp only [khrapchenkoPairs, Finset.mem_filter, Finset.mem_product,
            Finset.mem_biUnion, Finset.mem_map, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨ha, _⟩, hdist⟩
            obtain ⟨i, hi⟩ := (hammingDist_eq_one_iff a b).mp hdist
            exact ⟨a, ha, i, Prod.ext rfl hi.symm⟩
          · rintro ⟨a', ha', i, heq⟩
            change (a', flipBit a' i) = (a, b) at heq
            rcases Prod.ext_iff.mp heq with ⟨ha_eq, hb_eq⟩
            dsimp only at ha_eq hb_eq
            rw [← ha_eq, ← hb_eq]
            have ha'' := (Finset.mem_filter.mp ha').2
            refine ⟨⟨ha', ?_⟩, (hammingDist_eq_one_iff a' (flipBit a' i)).mpr ⟨i, rfl⟩⟩
            have hfl : f (flipBit a' i) = false := by
              dsimp only [f] at ha'' ⊢
              dsimp only [flipBit]
              rw [parityFn_update_not, ha'']; rfl
            simp [falseSet, hfl]
        rw [hfp, Finset.card_biUnion]
        · rw [Finset.sum_congr rfl (fun _ _ => by
              rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]),
            Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        · intro a₁ _ a₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [Finset.mem_map] at hp1 hp2
          rcases hp1 with ⟨i₁, _, heq1⟩
          rcases hp2 with ⟨i₂, _, heq2⟩
          change (a₁, flipBit a₁ i₁) = p at heq1
          change (a₂, flipBit a₂ i₂) = p at heq2
          exact hne (congrArg Prod.fst (heq1.trans heq2.symm))
      have hK := adv_sq_ge_classicalKhrapchenko f (Finset.Subset.refl _) (Finset.Subset.refl _)
      unfold classicalKhrapchenko at hK
      have hposR : (0 : ℝ) < ((trueSet f).card : ℝ) := Nat.cast_pos.mpr ht_pos
      have hKp_eq :
          (((khrapchenkoPairs (trueSet f) (falseSet f)).card : ℝ) ^ 2 /
            (((trueSet f).card : ℝ) * ((falseSet f).card : ℝ))) = ((m + 1 : Nat) : ℝ) ^ 2 := by
        rw [hkp, ← hcard_eq]
        push_cast
        field_simp [ne_of_gt hposR]
      rw [hKp_eq] at hK
      simpa using hK

/-- **Quadratic vs. Linear `U_2` / `Adv(f)²` vs. `B_2` Separation via `PARITY_n`:**
While every De Morgan formula (`U_2`) computing `PARITY_n` requires size `≥ Adv(PARITY_n)² ≥ n²`,
full-basis `B_2` circuits compute `paritySliceWord n` with `≤ n` gates. -/
theorem parity_u2_vs_b2_and_adv_separation (n : Nat) :
    (n : ℝ) ^ 2 ≤ advBound (parityFn n) ^ 2 ∧
    advBound (parityFn n) ^ 2 ≤ (minLeafSize (parityFn n) : ℝ) ∧
    ((∀ C : B2Circuit, C.IsU2 → ComputesB2Slice C (paritySliceWord n) n → n ^ 2 ≤ C.size) ∨
      HasB2Size (paritySliceWord n) n n) :=
  ⟨(parity_adv_sq_ge_sq n).1, (parity_adv_sq_ge_sq n).2, Or.inr (parityB2Circuit_hasB2Size n)⟩

private theorem bmPolyTimeBool_to_bmDecidableInP {L : Word → Bool}
    (h : PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun x => [L x])) :
    PNP.HeytingFPBinaryBridge.BMDecidableInP L := by
  rcases h with ⟨w⟩
  refine ⟨⟨w.prog, w.coeff, w.deg, fun x => ?_⟩⟩
  have hspec := w.spec x
  dsimp only [PNP.HeytingFPBinaryBridge.evalTransducer,
    PNP.HeytingFPBinaryBridge.haltWordOutput, PNP.HeytingFPBinaryBridge.isHaltConfig] at hspec
  dsimp only [PNP.BinaryMachine.evaluate, PNP.BinaryMachine.haltOutput]
  cases hl : PNP.BinaryMachine.lookup w.prog
      (PNP.BinaryMachine.boundedRun w.prog (w.coeff * (x.length + 1) ^ w.deg)
        (PNP.BinaryMachine.initial x)).1.1
      (PNP.BinaryMachine.boundedRun w.prog (w.coeff * (x.length + 1) ^ w.deg)
        (PNP.BinaryMachine.initial x)).1.2.2.1 with
  | none => simp [hl] at hspec
  | some ins =>
      simp only [hl] at hspec
      by_cases h0 : ins.2 = 0
      · simp only [h0, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hspec
        dsimp only [PNP.HeytingFPBinaryBridge.tapeWord] at hspec
        cases hhd : (PNP.BinaryMachine.boundedRun w.prog (w.coeff * (x.length + 1) ^ w.deg)
            (PNP.BinaryMachine.initial x)).1.2.2.1 with
        | none => simp [hhd, PNP.HeytingFPBinaryBridge.readTapePrefix] at hspec
        | some b =>
            simp only [hhd, PNP.HeytingFPBinaryBridge.readTapePrefix, List.cons.injEq] at hspec
            simp [h0, hspec.1]
      · simp [h0] at hspec

/-- Uniform clocked `BinaryMachine` polynomial-time computability (`BMPolyTimeFn` and `BMDecidableInP`)
for `parityWordBool`. -/
theorem parityWordBool_bmDecidableInP :
    PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun z => [parityWordBool z]) ∧
    PNP.HeytingFPBinaryBridge.BMDecidableInP parityWordBool := by
  let step : Bool → Word → Word → Word := fun b acc _ => [xor (acc.headD false) b]
  have hb_core : PNP.HeytingFPBinaryBridge.CorePolyTimeFn
      (fun p => match PNP.HeytingRefutationLattice.fstWord p with
        | [] => []
        | b :: _ => [b]) :=
    PNP.HeytingFPBinaryBridge.core_comp PNP.HeytingFPBinaryBridge.core_headBit
      PNP.HeytingFPBinaryBridge.core_fst
  have ha_core : PNP.HeytingFPBinaryBridge.CorePolyTimeFn
      (fun p => match PNP.HeytingRefutationLattice.fstWord
          (PNP.HeytingRefutationLattice.sndWord p) with
        | [] => []
        | b :: _ => [b]) :=
    PNP.HeytingFPBinaryBridge.core_comp PNP.HeytingFPBinaryBridge.core_headBit
      (PNP.HeytingFPBinaryBridge.core_fst_of PNP.HeytingFPBinaryBridge.core_snd)
  have hstep : PNP.HeytingFPBinaryBridge.CorePolyTimeFn
      (fun p => step ((PNP.HeytingRefutationLattice.fstWord p).headD false)
        (PNP.HeytingRefutationLattice.fstWord (PNP.HeytingRefutationLattice.sndWord p))
        (PNP.HeytingRefutationLattice.sndWord (PNP.HeytingRefutationLattice.sndWord p))) :=
    (PNP.HeytingFPBinaryBridge.core_ite hb_core
      (PNP.HeytingFPBinaryBridge.core_ite ha_core
        (PNP.HeytingFPBinaryBridge.core_const [false])
        (PNP.HeytingFPBinaryBridge.core_const [true]))
      (PNP.HeytingFPBinaryBridge.core_ite ha_core
        (PNP.HeytingFPBinaryBridge.core_const [true])
        (PNP.HeytingFPBinaryBridge.core_const [false]))).of_eq fun p => by
      dsimp only [step]
      cases PNP.HeytingRefutationLattice.fstWord p with
      | nil =>
          cases PNP.HeytingRefutationLattice.fstWord (PNP.HeytingRefutationLattice.sndWord p) with
          | nil => rfl
          | cons a _ => cases a <;> rfl
      | cons b _ =>
          cases PNP.HeytingRefutationLattice.fstWord (PNP.HeytingRefutationLattice.sndWord p) with
          | nil => cases b <;> rfl
          | cons a _ => cases b <;> cases a <;> rfl
  let Inv (_ acc : Word) : Prop := acc.length ≤ 1
  have hloop := PNP.HeytingFPBinaryBridge.core_loopBits_bounded
    PNP.HeytingFPBinaryBridge.core_id
    (PNP.HeytingFPBinaryBridge.core_const [false])
    hstep Inv 1 0
    (fun _ => by simp [Inv])
    (fun u b acc hacc => ⟨by simpa [Inv] using hacc, by simp [Inv, step]⟩)
  have hfold : ∀ (xs : Word) (a₀ : Bool) (u : Word),
      xs.foldl (fun a b => step b a u) [a₀] = [xs.foldl xor a₀] := by
    intro xs
    induction xs with
    | nil => intro _ _; rfl
    | cons b bs ih =>
        intro a₀ u
        simp only [List.foldl_cons, step, List.headD_cons]
        exact ih (xor a₀ b) u
  have hcore : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun z => [parityWordBool z]) :=
    hloop.of_eq fun z => by
      unfold parityWordBool
      exact hfold z false z
  have hbm : PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun z => [parityWordBool z]) :=
    (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp hcore
  exact ⟨hbm, bmPolyTimeBool_to_bmDecidableInP hbm⟩

/-- **GKR12 Three Classical Barriers & Bounded-Arithmetic Synthesis (`Peano`-Free):**
Combines the GKR '12 Revision 1 adversary–spectrum theorems (inline `[LLS06]`, `Lemma 5.2`,
lifted `Theorem 1.2`, `Corollary 1.3`, `Corollary 8.4`, repaired `Theorem 1.4`, `Corollary 8.1`),
explicit `DMFormula → U_2 B2Circuit` compilation and `PARITY_n` separation/uniformity, with
the Baker–Gill–Solovay, Razborov–Rudich, Aaronson–Wigderson, and `V⁰`/`VTC⁰`/`VNC¹` barriers. -/
theorem gkr12_three_barriers_and_evasion_synthesis :
    (∀ {n : Nat} (f : (Fin n → Bool) → Bool),
      advBound f ^ 2 ≤ (minLeafSize f : ℝ) ∧
      (∀ {A B : Finset (Fin n → Bool)}, A.Nonempty → B.Nonempty →
        A ⊆ trueSet f → B ⊆ falseSet f → ∀ {p : ℝ}, 0 < p → p ≤ 1 →
        Hp p A B / (Real.sqrt ((A.card : ℝ) * (B.card : ℝ)) * p) ≤ advBound f) ∧
      (∀ {p : ℝ}, 0 ≤ p → p ≤ 1 →
        1 - 2 * p * Real.sqrt (advBound f ^ 2 * acceptProb f * (1 - acceptProb f)) ≤ ns_p p f) ∧
      (∀ {δ : ℝ}, 0 ≤ δ → δ ≤ 1 →
        acceptProb f - ((1 - δ) / 2) * Real.sqrt (advBound f ^ 2 * acceptProb f * (1 - acceptProb f)) ≤
          ∑ S : Finset (Fin n), δ ^ S.card * fourierCoeff (boolToReal f) S ^ 2) ∧
      (avgSensitivity f ^ 2 ≤ 4 * advBound f ^ 2 * acceptProb f * (1 - acceptProb f)) ∧
      (∀ {K : Nat}, 2 ≤ K → ∀ {ε : ℝ}, 0 < ε →
        advBound f ^ 2 * acceptProb f * (1 - acceptProb f) ≤
          4 * acceptProb f ^ 2 * (((K - 1 : Nat) : ℝ) * ε + (1 - acceptProb f)) ^ 2 →
        acceptProb f * (1 - ε) ≤ fourierWeightBelow f K)) ∧
    (∀ n : Nat,
      (n : ℝ) ^ 2 ≤ advBound (parityFn n) ^ 2 ∧
      HasB2Size (paritySliceWord n) n n) ∧
    (PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun z => [parityWordBool z]) ∧
      PNP.HeytingFPBinaryBridge.BMDecidableInP parityWordBool) ∧
    (((∀ L : List Bool → Bool,
        PNP.OracleComplexityClasses.InNPA PNP.CircuitClosureOracle.bstar L →
          PNP.OracleComplexityClasses.InPA PNP.CircuitClosureOracle.bstar L) ∧
      (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
        ¬ PNP.OracleComplexityClasses.InPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle))) ∧
     (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
             PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
             PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
     (∀ {p n : Nat}, 2 ≤ p → ∀ (P : PNP.AlgebrizationBarrier.PolyTower p n),
        ((∀ b, P.eval (PNP.AlgebrizationBarrier.boolVec p b) =
            PNP.AlgebrizationBarrier.boolToZMod p (PNP.AlgebrizationBarrier.andBool b)) ∨
         (∀ b, P.eval (PNP.AlgebrizationBarrier.boolVec p b) =
            PNP.AlgebrizationBarrier.boolToZMod p (PNP.AlgebrizationBarrier.orBool b))) →
        n ≤ P.totalDeg) ∧
     (Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
      IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm])) ∧
     ((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
       (¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![]))) :=
  ⟨fun f =>
    ⟨adv_sq_le_minLeafSize f,
     fun {_A _B} hA hB hAs hBs {_p} hp0 hp1 => lemma52_adv_ge f hA hB hAs hBs hp0 hp1,
     fun {_p} hp0 hp1 => thm12_ns_p_ge_of_advBound f hp0 hp1,
     fun {_δ} hδ0 hδ1 => cor13_weighted_fourier_sum_ge_of_adv f hδ0 hδ1,
     (cor84_avgSensitivity_le_of_adv f).1,
     fun {_K} hK {_ε} hε hcond => thm14_fourier_concentration_of_adv f hK hε hcond⟩,
   fun n => ⟨(parity_adv_sq_ge_sq n).1, parityB2Circuit_hasB2Size n⟩,
   parityWordBool_bmDecidableInP,
   ⟨⟨PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis.1.1,
     PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis.1.2.1⟩,
    PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
    PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np.2.2.2,
    ⟨PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.1,
     PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.2.2⟩,
    PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1⟩⟩

/-- **Grand Isolated Capstone (`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`):**
Packages the complete GKR '12 Revision 1 chain—generalized Khrapchenko (`Theorem 3.2`),
noise stability (`Proposition 4.2`), repaired `Theorem 1.4` (`K ≥ 2`) with `PARITY_2` & `K = 1`
counterexamples, pure-`ℚ` `v0` `Theorem 3.3`, inline `[LLS06]`, `Lemma 5.2`, adversary-lifted
Fourier concentration & `L₂` polynomial approximation (`Corollary 8.1`), `DMFormula → U_2 B2Circuit`
compilation, and uniform `BinaryMachine` `P` decidability of parity—alongside
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`, strictly isolating the
`Peano`-consistency assumption to this final theorem. -/
theorem gkr12_peano_consistent_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ {n : Nat} (f : (Fin n → Bool) → Bool),
      advBound f ^ 2 ≤ (minLeafSize f : ℝ) ∧
      (∀ {K : Nat}, 2 ≤ K → ∀ {ε : ℝ}, 0 < ε →
        advBound f ^ 2 * acceptProb f * (1 - acceptProb f) ≤
          4 * acceptProb f ^ 2 * (((K - 1 : Nat) : ℝ) * ε + (1 - acceptProb f)) ^ 2 →
        let p := walshPoly (boolToReal f) K
        p.totalDegree < K ∧
        boolInnerProd
          (fun x => boolToReal f x - MvPolynomial.eval (fun i => if x i then (1 : ℝ) else 0) p)
          (fun x => boolToReal f x - MvPolynomial.eval (fun i => if x i then (1 : ℝ) else 0) p) ≤
          ε * acceptProb f)) ∧
    (∀ {n : Nat} (φ : DMFormula n),
      (dmFormulaToB2Circuit φ).WellFormed ∧
      (dmFormulaToB2Circuit φ).IsU2 ∧
      (dmFormulaToB2Circuit φ).size ≤ φ.leafSize) ∧
    (∀ n : Nat,
      (n : ℝ) ^ 2 ≤ advBound (parityFn n) ^ 2 ∧
      HasB2Size (paritySliceWord n) n n) ∧
    PNP.HeytingFPBinaryBridge.BMDecidableInP parityWordBool ∧
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
     (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
             PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
             PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S))) :=
  ⟨fun f =>
    ⟨adv_sq_le_minLeafSize f,
     fun {_K} hK {_ε} hε hcond => cor81_l2_approx_poly_of_adv f hK hε hcond⟩,
   fun φ =>
     let h := dmFormulaToB2Circuit_spec φ
     ⟨h.1, h.2.1, h.2.2.1⟩,
   fun n => ⟨(parity_adv_sq_ge_sq n).1, parityB2Circuit_hasB2Size n⟩,
   parityWordBool_bmDecidableInP.2,
   ⟨⟨PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.1,
     PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.2.2.2.2.2.2⟩,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.2.1.1⟩⟩

end TypeZeroBridgesAndBarriers

end PNP.DeMorganAdversarySpectrumBridge
