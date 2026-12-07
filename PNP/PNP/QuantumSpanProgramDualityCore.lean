/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Quantum Span Programs, Dual Adversary Solutions, and the Negative-Weight Adversary

This module develops the finite-dimensional linear algebra behind Reichardt's characterization
of quantum query complexity by span programs (B. W. Reichardt, *Span programs and quantum query
complexity: The general adversary bound is nearly tight for every Boolean function*, FOCS 2009,
`doi:10.1109/FOCS.2009.55`, `arXiv:0904.2759`) and the negative-weight adversary bound of Høyer,
Lee, and Špalek (*Negative weights make adversaries stronger*, STOC 2007,
`arXiv:quant-ph/0611054`). The spectral formulation of adversary bounds goes back to Laplante,
Lee, and Szegedy (CCC 2005, `doi:10.1109/ccc.2005.29`; *Comput. Complexity* 2006,
`doi:10.1007/s00037-006-0212-7`).

## Span programs

A `SpanProgram 𝕜 V α ι J` over `𝕜 ∈ {ℝ, ℂ}` has a target `τ ∈ 𝕜^ι` and columns `v_j ∈ 𝕜^ι`, each
either free or labelled by a literal `x_i = a` (inputs are `x : V → α`). On input `x` the
available columns are the free ones and those whose literal holds. A positive witness is a
combination `w` of available columns equal to `τ`, of size `‖w‖²`; a negative witness is a
functional `w'` with `w' ⬝ τ = 1` vanishing on available columns, of size `∑_j ‖w' ⬝ v_j‖²`.
`ComputesWithin P f A B` says that every `1`-input has a positive witness of size `≤ A` and
every `0`-input a negative witness of size `≤ B`; then `P` computes `f` in the span sense
(`ComputesWithin.iff_pos`), sizes satisfy `posSize · negSize ≥ 1`, and rescaling the target
balances both sides to `√(A B)` (`ComputesWithin.balance`).

## Main results

* `SpanProgram.dualWithin_toDual` and `computesWithin_ofDual`, packaged as
  `exists_span_iff_exists_dual`: **span programs and dual adversary solutions are equivalent**
  (Reichardt), with identical objective bounds; the converse construction is for Boolean
  inputs.
* `AdvCert.le_of_dual`, `AdvLowerBound.le_wsize_real`, `AdvLowerBound.le_wsize_complex`:
  **weak duality** `ADV^±(f) ≤ wsize(P)`. An adversary certificate consists of a matrix `Γ`
  vanishing on equal-value pairs, a test vector `δ` with `δᵀ Γ δ ≥ μ ‖δ‖²`, and a bound `lam` on
  the quadratic forms of all filtered matrices `Γ ∘ Δ_i`; its ratio `μ / lam` lower-bounds every
  span-program witness size.
* `AdvCert.le_card_mul`, `AdvLowerBound.le_card`: the **ceiling** `ADV^±(f) ≤ n`, proved by
  decomposing `Γ` along the first position where two inputs differ and using that pinching does
  not increase quadratic-form bounds (`QuadBound.pinch`).
* `SpanProgram.ComputesWithin.realify` and `naiveRealify_fails`: the **`2d × 2m`
  realification guard**. Realifying a complex span program must double both the rows (real and
  imaginary parts) and the columns (`v_j` and `i · v_j`); then witness sizes are preserved
  exactly. Doubling only the rows fails: the one-dimensional program with target `i` and free
  column `1` computes the constant-`true` function, while its `2 × 1` realification has no
  positive witness at all.
* `orFn_tight`: for `OR_n`, a span program of witness size `√n` and the matching adversary
  certificate `ADV^±(OR_n) ≥ √n`.
* `hls_gap_real`: the numerical gap `3 < 2 + 3√5/5` between the published Høyer–Lee–Špalek
  bounds `ADV(f₆) ≤ 3` and `ADV^±(f₆) ≥ 2 + 3√5/5`.

## Prior art

The `cslib-frontier` project (`https://github.com/cslib-community/cslib-frontier`) formalizes
the spectral adversary lower bound on quantum query complexity
(`Computability/QueryComplexity/Quantum/SpectralAdversary.lean`, the direction
`ADV^± ≤ O(Q)`) and span programs (`Circuit/SpanProgram/`). The present module is independent
of that development and treats the span-program side: witness sizes, the dual adversary, and the
span-program characterization of `ADV^±`.

## Scope

Only weak duality is proved: the strong-duality statement that the adversary bound *equals* the
minimum span-program witness size (an SDP duality argument) is not formalized, nor is the
composition theorem `ADV^±(f ∘ g) = ADV^±(f) · ADV^±(g)`. The six-bit Høyer–Lee–Špalek bounds are
cited, not formalized. The quantum algorithm matching `ADV^±` from above is in
`PNP.ReichardtTwoReflectionsUpperBound`.
-/

set_option linter.unusedSectionVars false

namespace PNP.QuantumSpanProgramDualityCore

open Finset

/-! ## Section 1: Span programs and witnesses -/

section SpanPrograms

/-- A span program. -/
structure SpanProgram (𝕜 V α ι J : Type*) where
  -- The target vector.
  target : ι → 𝕜
  -- The input vectors.
  vec : J → ι → 𝕜
  -- The label of each input vector.
  label : J → Option (V × α)

variable {𝕜 V α ι J : Type*}

namespace SpanProgram

/-- Column `j` is available on input `x`. -/
def Avail (P : SpanProgram 𝕜 V α ι J) (x : V → α) (j : J) : Prop :=
  ∀ p ∈ P.label j, x p.1 = p.2

instance [DecidableEq α] (P : SpanProgram 𝕜 V α ι J) (x : V → α) (j : J) :
    Decidable (P.Avail x j) := by
  unfold Avail; infer_instance

/-- The variable read by column `j`, if any. -/
def varOf (P : SpanProgram 𝕜 V α ι J) (j : J) : Option V := (P.label j).map Prod.fst

/-- A free column is available on every input. -/
theorem avail_of_label_none (P : SpanProgram 𝕜 V α ι J) {j : J} (h : P.label j = none)
    (x : V → α) : P.Avail x j := by
  intro p hp; simp [h] at hp

/-- A column labelled `(i, a)` is available on `x` exactly when `x i = a`. -/
theorem avail_of_label_some (P : SpanProgram 𝕜 V α ι J) {j : J} {i : V} {a : α}
    (h : P.label j = some (i, a)) (x : V → α) : P.Avail x j ↔ x i = a := by
  constructor
  · intro hx; exact hx (i, a) (by simp [h])
  · intro hx p hp; simp [h] at hp; subst hp; exact hx

variable [Fintype ι] [Fintype J] [RCLike 𝕜]

/-- A positive witness for `x`: a combination of available columns equal to the target. -/
def IsPosWitness (P : SpanProgram 𝕜 V α ι J) (x : V → α) (w : J → 𝕜) : Prop :=
  (∀ j, ¬ P.Avail x j → w j = 0) ∧ ∑ j, w j • P.vec j = P.target

/-- A negative witness for `x`: a functional that is `1` on the target and vanishes on
available columns. -/
def IsNegWitness (P : SpanProgram 𝕜 V α ι J) (x : V → α) (w : ι → 𝕜) : Prop :=
  w ⬝ᵥ P.target = 1 ∧ ∀ j, P.Avail x j → w ⬝ᵥ P.vec j = 0

/-- The size `∑ ‖w_j‖²` of a positive witness. -/
def posSize (w : J → 𝕜) : ℝ := ∑ j, ‖w j‖ ^ 2

/-- The size `∑_j ‖⟨w, v_j⟩‖²` of a negative witness. -/
def negSize (P : SpanProgram 𝕜 V α ι J) (w : ι → 𝕜) : ℝ := ∑ j, ‖w ⬝ᵥ P.vec j‖ ^ 2

/-- Positive witness sizes are nonnegative. -/
theorem posSize_nonneg (w : J → 𝕜) : 0 ≤ posSize w :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Negative witness sizes are nonnegative. -/
theorem negSize_nonneg (P : SpanProgram 𝕜 V α ι J) (w : ι → 𝕜) : 0 ≤ P.negSize w :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The pairing of a negative witness with a positive witness. -/
theorem pairing_eq_one {P : SpanProgram 𝕜 V α ι J} {x y : V → α} {w : J → 𝕜} {w' : ι → 𝕜}
    (hw : P.IsPosWitness x w) (hw' : P.IsNegWitness y w') :
    ∑ j, w j * (w' ⬝ᵥ P.vec j) = 1 := by
  rw [← hw'.1, ← hw.2, dotProduct_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dotProduct_smul, smul_eq_mul]

/-- **No input has both kinds of witness.** -/
theorem not_pos_and_neg {P : SpanProgram 𝕜 V α ι J} {x : V → α} {w : J → 𝕜} {w' : ι → 𝕜}
    (hw : P.IsPosWitness x w) (hw' : P.IsNegWitness x w') : False := by
  have h := pairing_eq_one hw hw'
  have h0 : ∑ j, w j * (w' ⬝ᵥ P.vec j) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : P.Avail x j
    · rw [hw'.2 j hj, mul_zero]
    · rw [hw.1 j hj, zero_mul]
  rw [h0] at h; exact zero_ne_one h

/-- `P` computes `f` with positive witness sizes at most `A` and negative witness sizes at
most `B`. -/
def ComputesWithin (P : SpanProgram 𝕜 V α ι J) (f : (V → α) → Bool) (A B : ℝ) : Prop :=
  ∀ x, (f x = true → ∃ w, P.IsPosWitness x w ∧ posSize w ≤ A) ∧
    (f x = false → ∃ w, P.IsNegWitness x w ∧ P.negSize w ≤ B)

/-- A span program with bounded witnesses computes `f` in the span sense: `f x = true` exactly
when the target is a combination of the available columns. -/
theorem ComputesWithin.iff_pos {P : SpanProgram 𝕜 V α ι J} {f : (V → α) → Bool} {A B : ℝ}
    (h : P.ComputesWithin f A B) (x : V → α) : f x = true ↔ ∃ w, P.IsPosWitness x w := by
  constructor
  · intro hx; obtain ⟨w, hw, -⟩ := (h x).1 hx; exact ⟨w, hw⟩
  · rintro ⟨w, hw⟩
    cases hfx : f x
    · obtain ⟨w', hw', -⟩ := (h x).2 hfx; exact (not_pos_and_neg hw hw').elim
    · rfl

/-- Witness-size bounds are monotone. -/
theorem ComputesWithin.mono {P : SpanProgram 𝕜 V α ι J} {f : (V → α) → Bool} {A B A' B' : ℝ}
    (h : P.ComputesWithin f A B) (hA : A ≤ A') (hB : B ≤ B') : P.ComputesWithin f A' B' :=
  fun x => ⟨fun hx => let ⟨w, hw, hs⟩ := (h x).1 hx; ⟨w, hw, hs.trans hA⟩,
    fun hx => let ⟨w, hw, hs⟩ := (h x).2 hx; ⟨w, hw, hs.trans hB⟩⟩

/-- Positive and negative witnesses on inputs with different values satisfy
`posSize · negSize ≥ 1` (Cauchy–Schwarz). -/
theorem one_le_posSize_mul_negSize {P : SpanProgram 𝕜 V α ι J} {x y : V → α} {w : J → 𝕜}
    {w' : ι → 𝕜} (hw : P.IsPosWitness x w) (hw' : P.IsNegWitness y w') :
    1 ≤ posSize w * P.negSize w' := by
  have h := pairing_eq_one hw hw'
  have h1 : (1 : ℝ) ≤ ∑ j, ‖w j‖ * ‖w' ⬝ᵥ P.vec j‖ := by
    calc (1 : ℝ) = ‖∑ j, w j * (w' ⬝ᵥ P.vec j)‖ := by rw [h, norm_one]
      _ ≤ ∑ j, ‖w j * (w' ⬝ᵥ P.vec j)‖ := norm_sum_le _ _
      _ = ∑ j, ‖w j‖ * ‖w' ⬝ᵥ P.vec j‖ := by simp_rw [norm_mul]
  have hsq : (1 : ℝ) ≤ (∑ j, ‖w j‖ * ‖w' ⬝ᵥ P.vec j‖) ^ 2 := by nlinarith
  calc (1 : ℝ) ≤ (∑ j, ‖w j‖ * ‖w' ⬝ᵥ P.vec j‖) ^ 2 := hsq
    _ ≤ (∑ j, ‖w j‖ ^ 2) * ∑ j, ‖w' ⬝ᵥ P.vec j‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = posSize w * P.negSize w' := rfl

/-- Rescale the target of a span program by a real factor `c`. -/
def scale (P : SpanProgram 𝕜 V α ι J) (c : ℝ) : SpanProgram 𝕜 V α ι J :=
  { P with target := (c : 𝕜) • P.target }

/-- **Rescaling trades positive for negative witness size**: scaling the target by `c ≠ 0`
multiplies positive sizes by `c²` and negative sizes by `c⁻²`. -/
theorem ComputesWithin.scale {P : SpanProgram 𝕜 V α ι J} {f : (V → α) → Bool} {A B : ℝ}
    (h : P.ComputesWithin f A B) {c : ℝ} (hc : c ≠ 0) :
    (P.scale c).ComputesWithin f (c ^ 2 * A) (B / c ^ 2) := by
  have hc' : (c : 𝕜) ≠ 0 := by exact_mod_cast hc
  intro x
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨w, ⟨hsupp, hspan⟩, hs⟩ := (h x).1 hx
    refine ⟨fun j => (c : 𝕜) * w j, ⟨fun j hj => by simp [hsupp j hj], ?_⟩, ?_⟩
    · simp only [SpanProgram.scale, ← hspan, Finset.smul_sum, mul_smul]
    · have : posSize (fun j => (c : 𝕜) * w j) = c ^ 2 * posSize w := by
        simp only [posSize, norm_mul, mul_pow, RCLike.norm_ofReal, sq_abs, Finset.mul_sum]
      rw [this]; exact mul_le_mul_of_nonneg_left hs (sq_nonneg c)
  · obtain ⟨w, ⟨htgt, hav⟩, hs⟩ := (h x).2 hx
    refine ⟨(c : 𝕜)⁻¹ • w, ⟨?_, fun j hj => ?_⟩, ?_⟩
    · simp only [SpanProgram.scale, smul_dotProduct, dotProduct_smul, htgt, smul_eq_mul,
        mul_one]
      exact mul_inv_cancel₀ hc'
    · simp only [smul_dotProduct, smul_eq_mul]
      rw [show (P.scale c).vec j = P.vec j from rfl, hav j hj, mul_zero]
    · have : (P.scale c).negSize ((c : 𝕜)⁻¹ • w) = P.negSize w / c ^ 2 := by
        simp only [negSize, SpanProgram.scale, smul_dotProduct, smul_eq_mul, norm_mul,
          norm_inv, RCLike.norm_ofReal, mul_pow, inv_pow, sq_abs]
        rw [div_eq_inv_mul, Finset.mul_sum]
      rw [this]; exact div_le_div_of_nonneg_right hs (sq_nonneg c)

/-- **Balancing.** A span program with positive sizes `≤ A` and negative sizes `≤ B`
(`A, B > 0`) rescales to one with witness size `≤ √(A B)` on both sides. -/
theorem ComputesWithin.balance {P : SpanProgram 𝕜 V α ι J} {f : (V → α) → Bool} {A B : ℝ}
    (h : P.ComputesWithin f A B) (hA : 0 < A) (hB : 0 < B) :
    ∃ c : ℝ, c ≠ 0 ∧ (P.scale c).ComputesWithin f (Real.sqrt (A * B)) (Real.sqrt (A * B)) := by
  set t := Real.sqrt (B / A) with ht
  have htpos : 0 < t := Real.sqrt_pos.2 (div_pos hB hA)
  have hc : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 htpos).ne'
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt htpos.le
  refine ⟨Real.sqrt t, hc, (h.scale hc).mono (le_of_eq ?_) (le_of_eq ?_)⟩
  · rw [hsq, ht, show A * B = B / A * A ^ 2 by field_simp,
      Real.sqrt_mul (div_pos hB hA).le, Real.sqrt_sq hA.le]
  · rw [hsq, ht, div_eq_iff (Real.sqrt_pos.2 (div_pos hB hA)).ne', ← Real.sqrt_mul
      (mul_pos hA hB).le, show A * B * (B / A) = B ^ 2 by field_simp, Real.sqrt_sq hB.le]

end SpanProgram

end SpanPrograms

/-! ## Section 2: Dual adversary solutions and span programs -/

section DualAdversary

variable {𝕜 V α K : Type*} [RCLike 𝕜] [Fintype V] [DecidableEq α] [Fintype K]

/-- The pairing `∑_{i : x_i ≠ y_i} ⟨u_{x,i}, u_{y,i}⟩` (bilinear, no conjugation). -/
def dualPairing (u : (V → α) → V → K → 𝕜) (x y : V → α) : 𝕜 :=
  ∑ i ∈ univ.filter (fun i => x i ≠ y i), ∑ k, u x i k * u y i k

/-- A (one-sided) dual adversary solution for `f`: vectors `u_{x,i} ∈ 𝕜^K` with
`∑_{i : x_i ≠ y_i} ⟨u_{x,i}, u_{y,i}⟩ = 1` whenever `f x = true` and `f y = false`. -/
def IsDualSol (f : (V → α) → Bool) (u : (V → α) → V → K → 𝕜) : Prop :=
  ∀ x y, f x = true → f y = false → dualPairing u x y = 1

/-- The objective value `∑_i ‖u_{x,i}‖²` of a dual solution at input `x`. -/
def dualNorm (u : (V → α) → V → K → 𝕜) (x : V → α) : ℝ := ∑ i, ∑ k, ‖u x i k‖ ^ 2

/-- Dual objective values are nonnegative. -/
theorem dualNorm_nonneg (u : (V → α) → V → K → 𝕜) (x : V → α) : 0 ≤ dualNorm u x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- `u` is a dual adversary solution for `f` with objective `≤ A` on `1`-inputs and `≤ B` on
`0`-inputs. -/
def DualWithin (f : (V → α) → Bool) (u : (V → α) → V → K → 𝕜) (A B : ℝ) : Prop :=
  IsDualSol f u ∧ (∀ x, f x = true → dualNorm u x ≤ A) ∧ (∀ x, f x = false → dualNorm u x ≤ B)

/-- Dual objective bounds are monotone. -/
theorem DualWithin.mono {f : (V → α) → Bool} {u : (V → α) → V → K → 𝕜} {A B A' B' : ℝ}
    (h : DualWithin f u A B) (hA : A ≤ A') (hB : B ≤ B') : DualWithin f u A' B' :=
  ⟨h.1, fun x hx => (h.2.1 x hx).trans hA, fun x hx => (h.2.2 x hx).trans hB⟩

end DualAdversary

/-! ## Section 3: From span programs to dual adversary solutions -/

section SpanToDual

variable {𝕜 V α ι J : Type*} [RCLike 𝕜] [Fintype V] [DecidableEq V] [DecidableEq α]
  [Fintype ι] [Fintype J]

namespace SpanProgram

/-- Splitting a sum over columns according to the variable each column reads. -/
theorem sum_filter_varOf {R : Type*} [AddCommMonoid R] (P : SpanProgram 𝕜 V α ι J)
    (s : Finset V) (g : J → R) (hg : ∀ j, g j ≠ 0 → ∃ i ∈ s, P.varOf j = some i) :
    ∑ i ∈ s, ∑ j, (if P.varOf j = some i then g j else 0) = ∑ j, g j := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases hv : P.varOf j with
  | none =>
    simp only [reduceCtorEq, ite_false, Finset.sum_const_zero]
    by_contra hne
    obtain ⟨i, -, hi⟩ := hg j (Ne.symm hne)
    rw [hv] at hi; exact absurd hi (by simp)
  | some i0 =>
    simp only [Option.some.injEq, Finset.sum_ite_eq]
    split_ifs with hi0
    · rfl
    · by_contra hne
      obtain ⟨i, hi, hvi⟩ := hg j (Ne.symm hne)
      rw [hv, Option.some.injEq] at hvi; subst hvi; exact hi0 hi

/-- Grouping a nonnegative column sum by variables never increases it. -/
theorem sum_varOf_le (P : SpanProgram 𝕜 V α ι J) (g : J → ℝ) (hg : ∀ j, 0 ≤ g j) :
    ∑ i, ∑ j, (if P.varOf j = some i then g j else 0) ≤ ∑ j, g j := by
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  cases P.varOf j with
  | none => simp only [reduceCtorEq, ite_false, Finset.sum_const_zero]; exact hg j
  | some i0 => simp

/-- A column that is available on `x` but not on `y` reads a variable on which `x` and `y`
differ. -/
theorem exists_var_of_avail_not_avail (P : SpanProgram 𝕜 V α ι J) {x y : V → α} {j : J}
    (hx : P.Avail x j) (hy : ¬ P.Avail y j) : ∃ i, x i ≠ y i ∧ P.varOf j = some i := by
  cases hl : P.label j with
  | none => exact (hy (P.avail_of_label_none hl y)).elim
  | some p =>
    obtain ⟨i, a⟩ := p
    refine ⟨i, ?_, by simp [varOf, hl]⟩
    rw [(P.avail_of_label_some hl x).1 hx]
    exact fun h => hy ((P.avail_of_label_some hl y).2 h.symm)

/-- A positive witness chosen for each `1`-input (zero on `0`-inputs). -/
noncomputable def posW (P : SpanProgram 𝕜 V α ι J) {f : (V → α) → Bool} {A B : ℝ}
    (h : P.ComputesWithin f A B) (x : V → α) : J → 𝕜 :=
  if hx : f x = true then Classical.choose ((h x).1 hx) else 0

/-- A negative witness chosen for each `0`-input (zero on `1`-inputs). -/
noncomputable def negW (P : SpanProgram 𝕜 V α ι J) {f : (V → α) → Bool} {A B : ℝ}
    (h : P.ComputesWithin f A B) (x : V → α) : ι → 𝕜 :=
  if hx : f x = false then Classical.choose ((h x).2 hx) else 0

/-- The chosen positive witnesses are valid and bounded. -/
theorem posW_spec (P : SpanProgram 𝕜 V α ι J) {f : (V → α) → Bool} {A B : ℝ}
    (h : P.ComputesWithin f A B) {x : V → α} (hx : f x = true) :
    P.IsPosWitness x (P.posW h x) ∧ posSize (P.posW h x) ≤ A := by
  unfold posW; split_ifs; exact Classical.choose_spec ((h x).1 hx)

/-- The chosen negative witnesses are valid and bounded. -/
theorem negW_spec (P : SpanProgram 𝕜 V α ι J) {f : (V → α) → Bool} {A B : ℝ}
    (h : P.ComputesWithin f A B) {x : V → α} (hx : f x = false) :
    P.IsNegWitness x (P.negW h x) ∧ P.negSize (P.negW h x) ≤ B := by
  unfold negW; split_ifs; exact Classical.choose_spec ((h x).2 hx)

/-- The dual adversary solution extracted from a span program with bounded witnesses:
`u_{x,i} = (w_x(j))_{j reads i}` on `1`-inputs and `u_{y,i} = (⟨w'_y, v_j⟩)_{j reads i}` on
`0`-inputs. -/
noncomputable def toDual (P : SpanProgram 𝕜 V α ι J) {f : (V → α) → Bool} {A B : ℝ}
    (h : P.ComputesWithin f A B) : (V → α) → V → J → 𝕜 := fun x i j =>
  if P.varOf j = some i then
    (if f x = true then P.posW h x j else P.negW h x ⬝ᵥ P.vec j)
  else 0

/-- **Span programs yield dual adversary solutions** (Reichardt). A span program computing
`f` with positive witness sizes `≤ A` and negative witness sizes `≤ B` gives a dual adversary
solution with the same objective bounds. -/
theorem dualWithin_toDual (P : SpanProgram 𝕜 V α ι J) {f : (V → α) → Bool} {A B : ℝ}
    (h : P.ComputesWithin f A B) : DualWithin f (P.toDual h) A B := by
  refine ⟨fun x y hx hy => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have hpos := (P.posW_spec h hx).1
    have hneg := (P.negW_spec h hy).1
    have hy' : ¬ f y = true := by simp [hy]
    have hrw : ∀ i j, P.toDual h x i j * P.toDual h y i j =
        if P.varOf j = some i then P.posW h x j * (P.negW h y ⬝ᵥ P.vec j) else 0 := by
      intro i j
      simp only [toDual, hx, hy, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> simp
    unfold dualPairing
    simp_rw [hrw]
    rw [P.sum_filter_varOf _ _ ?_, pairing_eq_one hpos hneg]
    intro j hj
    have hwj : P.posW h x j ≠ 0 := left_ne_zero_of_mul hj
    have hcj : P.negW h y ⬝ᵥ P.vec j ≠ 0 := right_ne_zero_of_mul hj
    have hax : P.Avail x j := by_contra fun hn => hwj (hpos.1 j hn)
    have hay : ¬ P.Avail y j := fun ha => hcj (hneg.2 j ha)
    obtain ⟨i, hi, hv⟩ := P.exists_var_of_avail_not_avail hax hay
    exact ⟨i, by simpa using hi, hv⟩
  · refine le_trans ?_ (P.posW_spec h hx).2
    have : ∀ i j, ‖P.toDual h x i j‖ ^ 2 =
        if P.varOf j = some i then ‖P.posW h x j‖ ^ 2 else 0 := by
      intro i j; simp only [toDual, hx, ↓reduceIte]; split_ifs <;> simp
    simp_rw [dualNorm, this]
    exact P.sum_varOf_le _ fun _ => sq_nonneg _
  · refine le_trans ?_ (P.negW_spec h hx).2
    have hx' : ¬ f x = true := by simp [hx]
    have : ∀ i j, ‖P.toDual h x i j‖ ^ 2 = if P.varOf j = some i then
        ‖P.negW h x ⬝ᵥ P.vec j‖ ^ 2 else 0 := by
      intro i j; simp only [toDual, hx, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> simp
    simp_rw [dualNorm, this]
    exact P.sum_varOf_le _ fun _ => sq_nonneg _

end SpanProgram

end SpanToDual

/-! ## Section 4: From dual adversary solutions to span programs (Boolean inputs) -/

section DualToSpan

variable {𝕜 V K : Type*} [RCLike 𝕜] [Fintype V] [DecidableEq V] [Fintype K]

/-- The span program built from a dual adversary solution: one row per `0`-input `y`, target
all-ones, and for each `(i, b, k)` the column `v_{i,b,k}(y) = [y_i ≠ b] · u_{y,i}(k)`, labelled
`x_i = b`. -/
def ofDual (f : (V → Bool) → Bool) (u : (V → Bool) → V → K → 𝕜) :
    SpanProgram 𝕜 V Bool {y : V → Bool // f y = false} (V × Bool × K) where
  target := fun _ => 1
  vec := fun p y => if y.1 p.1 ≠ p.2.1 then u y.1 p.1 p.2.2 else 0
  label := fun p => some (p.1, p.2.1)

/-- Summing over `V × Bool × K` as an iterated sum. -/
theorem sum_triple {R : Type*} [AddCommMonoid R] (g : V × Bool × K → R) :
    ∑ p, g p = ∑ i, ∑ b, ∑ k, g (i, b, k) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]

/-- In `Bool`, exactly one value differs from a given one. -/
theorem sum_bool_ne {R : Type*} [AddCommMonoid R] (c : Bool) (g : Bool → R) :
    ∑ b, (if c ≠ b then g b else 0) = g (!c) := by
  cases c <;> simp

/-- **Dual adversary solutions yield span programs** (Reichardt, Boolean inputs). The
program `ofDual f u` computes `f` with positive sizes `≤ A` and negative sizes `≤ B` whenever
`u` is a dual adversary solution with these objective bounds. -/
theorem computesWithin_ofDual {f : (V → Bool) → Bool} {u : (V → Bool) → V → K → 𝕜} {A B : ℝ}
    (h : DualWithin f u A B) : (ofDual f u).ComputesWithin f A B := by
  intro x
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · refine ⟨fun p => if p.2.1 = x p.1 then u x p.1 p.2.2 else 0, ⟨fun p hp => ?_, ?_⟩, ?_⟩
    · have : ¬ x p.1 = p.2.1 := fun h' =>
        hp ((SpanProgram.avail_of_label_some (ofDual f u) (rfl : _ = some (p.1, p.2.1)) x).2 h')
      simp [Ne.symm this]
    · funext y
      rw [Finset.sum_apply, sum_triple]
      have h1 := h.1 x y.1 hx y.2
      show _ = (1 : 𝕜)
      rw [← h1, dualPairing, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, ofDual]
      rw [Finset.sum_eq_single (x i)]
      · by_cases hne : x i = y.1 i
        · simp [hne]
        · simp [hne, Ne.symm hne]
      · intro b _ hb; simp [hb]
      · simp
    · unfold SpanProgram.posSize
      rw [sum_triple]
      refine le_trans (le_of_eq ?_) (h.2.1 x hx)
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single (x i)]
      · simp
      · intro b _ hb; simp [hb]
      · simp
  · refine ⟨Pi.single ⟨x, hx⟩ 1, ⟨?_, fun p hp => ?_⟩, ?_⟩
    · simp [ofDual, single_dotProduct]
    · have hxp : x p.1 = p.2.1 :=
        (SpanProgram.avail_of_label_some (ofDual f u) (rfl : _ = some (p.1, p.2.1)) x).1 hp
      simp [ofDual, single_dotProduct, hxp]
    · unfold SpanProgram.negSize
      rw [sum_triple]
      refine le_trans (le_of_eq ?_) (h.2.2 x hx)
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      have : ∀ b, ‖Pi.single (⟨x, hx⟩ : {y : V → Bool // f y = false}) (1 : 𝕜) ⬝ᵥ
          (ofDual f u).vec (i, b, k)‖ ^ 2 = if x i ≠ b then ‖u x i k‖ ^ 2 else 0 := by
        intro b; simp only [ofDual, single_dotProduct, one_mul]; split_ifs <;> simp
      simp_rw [this]
      rw [sum_bool_ne]

end DualToSpan

/-! ## Section 5: Span programs and dual solutions are equivalent -/

section Equivalence

variable {𝕜 : Type*} [RCLike 𝕜] {V : Type} [Fintype V] [DecidableEq V]

/-- **Reichardt's span program / dual adversary equivalence** (Boolean inputs). A span program
computing `f` with positive witness sizes `≤ A` and negative witness sizes `≤ B` exists if and
only if a dual adversary solution with objective `≤ A` on `1`-inputs and `≤ B` on `0`-inputs
exists. Both directions are explicit constructions (`toDual` and `ofDual`). -/
theorem exists_span_iff_exists_dual (f : (V → Bool) → Bool) (A B : ℝ) :
    (∃ (ι J : Type) (_ : Fintype ι) (_ : Fintype J) (P : SpanProgram 𝕜 V Bool ι J),
      P.ComputesWithin f A B) ↔
    ∃ (K : Type) (_ : Fintype K) (u : (V → Bool) → V → K → 𝕜), DualWithin f u A B := by
  constructor
  · rintro ⟨ι, J, _, _, P, hP⟩
    exact ⟨J, inferInstance, P.toDual hP, P.dualWithin_toDual hP⟩
  · rintro ⟨K, _, u, hu⟩
    exact ⟨_, _, inferInstance, inferInstance, ofDual f u, computesWithin_ofDual hu⟩

end Equivalence

/-! ## Section 6: The negative-weight adversary bound and weak duality -/

section WeakDuality

variable {V α K : Type*} [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α] [Fintype K]

/-- The quadratic form of `M` is bounded above by `lam · ‖z‖²`. For symmetric `M` with
nonnegative `lam` this is the bound `λ_max(M) ≤ lam`; applied to `±M` it is the spectral-norm
bound `‖M‖ ≤ lam`. -/
def QuadBound {X : Type*} [Fintype X] (M : X → X → ℝ) (lam : ℝ) : Prop :=
  ∀ z : X → ℝ, ∑ x, ∑ y, z x * M x y * z y ≤ lam * ∑ x, z x ^ 2

/-- The filtered matrix `Γ ∘ Δ_i`, keeping the entries with `x_i ≠ y_i`. -/
def filterMat (Γ : (V → α) → (V → α) → ℝ) (i : V) : (V → α) → (V → α) → ℝ :=
  fun x y => if x i ≠ y i then Γ x y else 0

/-- A certificate for the negative-weight adversary bound: an adversary matrix `Γ` (zero on
pairs with equal function value), a test vector `δ` with `δᵀ Γ δ ≥ μ ‖δ‖²`, and the bound
`lam` on the quadratic forms of every filtered matrix `Γ ∘ Δ_i`. The ratio `μ / lam` is a lower
bound on `ADV^±(f)`. -/
structure AdvCert (f : (V → α) → Bool) (Γ : (V → α) → (V → α) → ℝ) (δ : (V → α) → ℝ)
    (μ lam : ℝ) : Prop where
  -- `Γ` vanishes on pairs of inputs with the same value.
  zero_of_eq : ∀ x y, f x = f y → Γ x y = 0
  -- Every filtered matrix has quadratic form at most `lam`.
  quad : ∀ i, QuadBound (filterMat Γ i) lam
  -- The test vector witnesses `δᵀ Γ δ ≥ μ ‖δ‖²`.
  lower : μ * ∑ x, δ x ^ 2 ≤ ∑ x, ∑ y, δ x * Γ x y * δ y
  -- The test vector is nonzero.
  pos : 0 < ∑ x, δ x ^ 2

/-- `ADV^±(f) ≥ r`, witnessed by an adversary certificate with ratio `r`. -/
def AdvLowerBound (f : (V → α) → Bool) (r : ℝ) : Prop :=
  ∃ (Γ : (V → α) → (V → α) → ℝ) (δ : (V → α) → ℝ) (lam : ℝ), 0 < lam ∧ AdvCert f Γ δ (r * lam) lam

/-- Reordering a fourfold finite sum. -/
theorem sum_comm4 {X I : Type*} [Fintype X] [Fintype I] (F : X → X → I → K → ℝ) :
    ∑ x, ∑ y, ∑ i, ∑ k, F x y i k = ∑ i, ∑ k, ∑ x, ∑ y, F x y i k := by
  calc ∑ x, ∑ y, ∑ i, ∑ k, F x y i k = ∑ x, ∑ i, ∑ k, ∑ y, F x y i k := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.sum_comm]
    _ = ∑ i, ∑ k, ∑ x, ∑ y, F x y i k := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.sum_comm]

/-- The adversary bound `lam` is nonnegative as soon as some input exists. -/
theorem AdvCert.lam_nonneg {f : (V → α) → Bool} {Γ : (V → α) → (V → α) → ℝ}
    {δ : (V → α) → ℝ} {μ lam : ℝ} (h : AdvCert f Γ δ μ lam) [Nonempty V] : 0 ≤ lam := by
  obtain ⟨x0⟩ : Nonempty (V → α) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have := h.pos; simp at this
  set e : (V → α) → ℝ := Pi.single x0 1 with he
  have hq := h.quad (Classical.arbitrary V) e
  have h0 : ∑ x, ∑ y, e x * filterMat Γ (Classical.arbitrary V) x y * e y = 0 :=
    Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by
      by_cases hx : x = x0 <;> by_cases hy : y = x0 <;> simp [he, hx, hy, filterMat]
  have hs : ∑ x, e x ^ 2 = 1 := by simp [he, Pi.single_apply]
  rw [h0, hs, mul_one] at hq
  exact hq

/-- The dual pairing is symmetric over the reals. -/
theorem dualPairing_comm (u : (V → α) → V → K → ℝ) (x y : V → α) :
    dualPairing u x y = dualPairing u y x := by
  unfold dualPairing
  rw [show (univ.filter fun i => x i ≠ y i) = univ.filter fun i => y i ≠ x i by
    ext i; simp [ne_comm]]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- The entrywise decomposition `Γ = ∑_i Γ ∘ Δ_i ∘ G_i` along a dual solution. -/
theorem entry_decomp {f : (V → α) → Bool} {Γ : (V → α) → (V → α) → ℝ} {u : (V → α) → V → K → ℝ}
    (hΓ : ∀ x y, f x = f y → Γ x y = 0) (hu : IsDualSol f u) (δ : (V → α) → ℝ) (x y : V → α) :
    δ x * Γ x y * δ y = ∑ i, ∑ k, (δ x * u x i k) * filterMat Γ i x y * (δ y * u y i k) := by
  have key : ∑ i, ∑ k, (δ x * u x i k) * filterMat Γ i x y * (δ y * u y i k) =
      δ x * Γ x y * δ y * dualPairing u x y := by
    rw [dualPairing, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold filterMat
    split_ifs
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    · simp
  rw [key]
  by_cases hf : f x = f y
  · simp [hΓ x y hf]
  · cases hfx : f x <;> cases hfy : f y <;> simp_all
    · rw [dualPairing_comm, hu y x hfy hfx, mul_one]
    · rw [hu x y hfx hfy, mul_one]

/-- **Weak duality** `ADV^± ≤ dual objective` (Høyer–Lee–Špalek, Reichardt). If `Γ, δ` certify
`δᵀ Γ δ ≥ μ ‖δ‖²` with every filtered quadratic form bounded by `lam`, then every real dual
adversary solution with objective `≤ W` satisfies `μ ≤ lam · W`. -/
theorem AdvCert.le_of_dual [Nonempty V] {f : (V → α) → Bool} {Γ : (V → α) → (V → α) → ℝ}
    {δ : (V → α) → ℝ} {μ lam : ℝ} (h : AdvCert f Γ δ μ lam) {u : (V → α) → V → K → ℝ} {W : ℝ}
    (hu : DualWithin f u W W) : μ ≤ lam * W := by
  have hlam := h.lam_nonneg
  have hnorm : ∀ x, dualNorm u x ≤ W := fun x => by
    cases hfx : f x
    · exact hu.2.2 x hfx
    · exact hu.2.1 x hfx
  have hmain : ∑ x, ∑ y, δ x * Γ x y * δ y ≤ lam * W * ∑ x, δ x ^ 2 := by
    calc ∑ x, ∑ y, δ x * Γ x y * δ y
        = ∑ x, ∑ y, ∑ i, ∑ k, (δ x * u x i k) * filterMat Γ i x y * (δ y * u y i k) := by
          simp_rw [entry_decomp h.zero_of_eq hu.1 δ]
      _ = ∑ i, ∑ k, ∑ x, ∑ y, (δ x * u x i k) * filterMat Γ i x y * (δ y * u y i k) :=
          sum_comm4 _
      _ ≤ ∑ i, ∑ k, lam * ∑ x, (δ x * u x i k) ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
            h.quad i (fun x => δ x * u x i k)
      _ = ∑ i, ∑ k, ∑ x, lam * (δ x ^ 2 * ‖u x i k‖ ^ 2) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Real.norm_eq_abs, sq_abs]; ring
      _ = ∑ x, ∑ i, ∑ k, lam * (δ x ^ 2 * ‖u x i k‖ ^ 2) := by
          rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
      _ = lam * ∑ x, δ x ^ 2 * dualNorm u x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [dualNorm, Finset.mul_sum]
      _ ≤ lam * ∑ x, δ x ^ 2 * W := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) hlam
          exact mul_le_mul_of_nonneg_left (hnorm x) (sq_nonneg _)
      _ = lam * W * ∑ x, δ x ^ 2 := by rw [← Finset.sum_mul]; ring
  have := h.lower.trans hmain
  exact le_of_mul_le_mul_right this h.pos

/-- **The adversary bound lower-bounds dual solutions.** `ADV^±(f) ≥ r` and a real dual
solution with objective `≤ W` force `r ≤ W`. -/
theorem AdvLowerBound.le_of_dual [Nonempty V] {f : (V → α) → Bool} {r : ℝ}
    (h : AdvLowerBound f r) {u : (V → α) → V → K → ℝ} {W : ℝ} (hu : DualWithin f u W W) :
    r ≤ W := by
  obtain ⟨Γ, δ, lam, hlam, hc⟩ := h
  have := hc.le_of_dual hu
  rw [mul_comm] at this
  exact le_of_mul_le_mul_left this hlam

end WeakDuality

/-! ## Section 7: The ceiling `ADV^±(f) ≤ n` -/

section Ceiling

variable {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}

/-- The prefix of `x` strictly before position `i` (positions `≥ i` are blanked). -/
def prefixBefore (i : Fin n) (x : Fin n → α) : Fin n → Option α :=
  fun j => if j < i then some (x j) else none

/-- For distinct `x ≠ y`, exactly one position `i` is the first difference: `x` and `y` agree
before `i` and differ at `i`. -/
theorem sum_first_diff (x y : Fin n → α) (hxy : x ≠ y) (c : ℝ) :
    ∑ i, (if prefixBefore i x = prefixBefore i y then (if x i ≠ y i then c else 0) else 0) =
      c := by
  have hne : (univ.filter fun i => x i ≠ y i).Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hxy; exact ⟨i, by simpa using hi⟩
  set i0 := (univ.filter fun i => x i ≠ y i).min' hne
  have hi0 : x i0 ≠ y i0 := by
    have := Finset.min'_mem _ hne; simpa using this
  have hmin : ∀ j, j < i0 → x j = y j := by
    intro j hj; by_contra h
    have := Finset.min'_le (univ.filter fun i => x i ≠ y i) j (by simpa using h)
    exact absurd hj (not_lt.2 this)
  rw [Finset.sum_eq_single i0]
  · have : prefixBefore i0 x = prefixBefore i0 y := by
      funext j; simp only [prefixBefore]; split_ifs with hj
      · rw [hmin j hj]
      · rfl
    simp [this, hi0]
  · intro i _ hi
    rcases lt_or_gt_of_ne hi with h | h
    · simp [hmin i h]
    · have : prefixBefore i x ≠ prefixBefore i y := by
        intro heq; have := congrFun heq i0; simp [prefixBefore, h, hi0] at this
      simp [this]
  · simp

/-- **Pinching never increases a quadratic-form bound.** Restricting `M` to the blocks of a
partition (`g x = g y`) keeps the bound `lam`. -/
theorem QuadBound.pinch {X P : Type*} [Fintype X] [Fintype P] [DecidableEq P] {M : X → X → ℝ}
    {lam : ℝ} (hM : QuadBound M lam) (g : X → P) :
    QuadBound (fun x y => if g x = g y then M x y else 0) lam := by
  intro z
  have hent : ∀ x y, z x * (if g x = g y then M x y else 0) * z y =
      ∑ p, (if g x = p then z x else 0) * M x y * (if g y = p then z y else 0) := by
    intro x y
    rw [Finset.sum_eq_single (g x)]
    · by_cases h : g x = g y
      · simp [h]
      · simp [h, Ne.symm h]
    · intro p _ hp; simp [Ne.symm hp]
    · simp
  calc ∑ x, ∑ y, z x * (if g x = g y then M x y else 0) * z y
      = ∑ x, ∑ y, ∑ p, (if g x = p then z x else 0) * M x y * (if g y = p then z y else 0) := by
        simp_rw [hent]
    _ = ∑ p, ∑ x, ∑ y, (if g x = p then z x else 0) * M x y * (if g y = p then z y else 0) := by
        rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
    _ ≤ ∑ p, lam * ∑ x, (if g x = p then z x else 0) ^ 2 :=
        Finset.sum_le_sum fun p _ => hM _
    _ = lam * ∑ x, z x ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single (g x)]
        · simp
        · intro p _ hp; simp [Ne.symm hp]
        · simp

/-- **The `n` ceiling** `ADV^±(f) ≤ n`. Every adversary certificate for a function of `n`
variables has `μ ≤ n · lam`: decomposing `Γ` by the first position where two inputs differ
writes it as a sum of `n` pinchings of the filtered matrices `Γ ∘ Δ_i`. -/
theorem AdvCert.le_card_mul {f : (Fin n → α) → Bool} {Γ : (Fin n → α) → (Fin n → α) → ℝ}
    {δ : (Fin n → α) → ℝ} {μ lam : ℝ} (h : AdvCert f Γ δ μ lam) : μ ≤ n * lam := by
  have hent : ∀ x y, δ x * Γ x y * δ y = ∑ i, δ x *
      (if prefixBefore i x = prefixBefore i y then filterMat Γ i x y else 0) * δ y := by
    intro x y
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    by_cases hxy : x = y
    · subst hxy; simp [h.zero_of_eq x x rfl, filterMat]
    · congr 2
      unfold filterMat
      rw [sum_first_diff x y hxy]
  have hmain : ∑ x, ∑ y, δ x * Γ x y * δ y ≤ n * lam * ∑ x, δ x ^ 2 := by
    calc ∑ x, ∑ y, δ x * Γ x y * δ y
        = ∑ x, ∑ y, ∑ i, δ x *
            (if prefixBefore i x = prefixBefore i y then filterMat Γ i x y else 0) * δ y := by
          simp_rw [hent]
      _ = ∑ i, ∑ x, ∑ y, δ x *
            (if prefixBefore i x = prefixBefore i y then filterMat Γ i x y else 0) * δ y := by
          rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
      _ ≤ ∑ _i : Fin n, lam * ∑ x, δ x ^ 2 :=
          Finset.sum_le_sum fun i _ => (h.quad i).pinch (prefixBefore i) δ
      _ = n * lam * ∑ x, δ x ^ 2 := by simp [mul_assoc]
  exact le_of_mul_le_mul_right (h.lower.trans hmain) h.pos

/-- `ADV^±(f) ≤ n` for every function of `n` variables. -/
theorem AdvLowerBound.le_card {f : (Fin n → α) → Bool} {r : ℝ} (h : AdvLowerBound f r) :
    r ≤ n := by
  obtain ⟨Γ, δ, lam, hlam, hc⟩ := h
  exact le_of_mul_le_mul_right hc.le_card_mul hlam

end Ceiling

/-! ## Section 8: Realification of complex span programs (`2d × 2m`) -/

section Realification

variable {V α ι J : Type*} [Fintype ι] [Fintype J]

/-- Realify a complex vector `z ∈ ℂ^ι` to `(Re z, Im z) ∈ ℝ^{ι × Bool}`. -/
def realify (z : ι → ℂ) : ι × Bool → ℝ := fun p => if p.2 then (z p.1).im else (z p.1).re

/-- The real functional `(Re w, -Im w)` representing `z ↦ Re (w ⬝ z)`. -/
def realifyDual (w : ι → ℂ) : ι × Bool → ℝ := fun p => if p.2 then -(w p.1).im else (w p.1).re

/-- `realifyDual w` pairs with `realify z` to give `Re (w ⬝ z)`. -/
theorem realifyDual_dotProduct (w z : ι → ℂ) :
    realifyDual w ⬝ᵥ realify z = (w ⬝ᵥ z).re := by
  simp only [dotProduct, Fintype.sum_prod_type, Fintype.sum_bool, realifyDual, realify,
    Complex.re_sum, Complex.mul_re, Bool.false_eq_true, ↓reduceIte]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

namespace SpanProgram

/-- The **`2d × 2m` realification** of a complex span program: rows `ι × Bool` (real and
imaginary parts) and columns `J × Bool`, where column `(j, false)` is `v_j` and column
`(j, true)` is `i · v_j`, both carrying the label of `j`. -/
def realify (P : SpanProgram ℂ V α ι J) : SpanProgram ℝ V α (ι × Bool) (J × Bool) where
  target := PNP.QuantumSpanProgramDualityCore.realify P.target
  vec := fun q => if q.2 then PNP.QuantumSpanProgramDualityCore.realify (Complex.I • P.vec q.1)
    else PNP.QuantumSpanProgramDualityCore.realify (P.vec q.1)
  label := fun q => P.label q.1

/-- The naive `2d × m` realification, which keeps only the columns `v_j`. -/
def naiveRealify (P : SpanProgram ℂ V α ι J) : SpanProgram ℝ V α (ι × Bool) J where
  target := PNP.QuantumSpanProgramDualityCore.realify P.target
  vec := fun j => PNP.QuantumSpanProgramDualityCore.realify (P.vec j)
  label := P.label

/-- **The `2d × 2m` realification preserves witness sizes exactly.** If `P` computes `f` with
positive sizes `≤ A` and negative sizes `≤ B` over `ℂ`, so does `P.realify` over `ℝ`. A complex
positive witness `w` becomes `(Re w, Im w)` and a complex negative witness `w'` becomes
`(Re w', -Im w')`, with identical sizes. -/
theorem ComputesWithin.realify {P : SpanProgram ℂ V α ι J} {f : (V → α) → Bool} {A B : ℝ}
    (h : P.ComputesWithin f A B) : P.realify.ComputesWithin f A B := by
  intro x
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨w, ⟨hsupp, hspan⟩, hs⟩ := (h x).1 hx
    refine ⟨fun q => if q.2 then (w q.1).im else (w q.1).re, ⟨fun q hq => ?_, ?_⟩, ?_⟩
    · have : w q.1 = 0 := hsupp q.1 hq
      simp [this]
    · funext ⟨r, b⟩
      show _ = PNP.QuantumSpanProgramDualityCore.realify P.target (r, b)
      rw [← hspan]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type,
        Fintype.sum_bool, SpanProgram.realify, PNP.QuantumSpanProgramDualityCore.realify,
        Bool.false_eq_true, ↓reduceIte, Complex.re_sum, Complex.im_sum]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Complex.mul_re, Complex.I_re, Complex.I_im]; ring
      · simp only [↓reduceIte]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Complex.mul_im, Complex.I_re, Complex.I_im]; ring
    · refine le_trans (le_of_eq ?_) hs
      simp only [posSize, Fintype.sum_prod_type, Fintype.sum_bool,
        Bool.false_eq_true, ↓reduceIte, Real.norm_eq_abs, sq_abs]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
  · obtain ⟨w, ⟨htgt, hav⟩, hs⟩ := (h x).2 hx
    have hcol : ∀ q : J × Bool, realifyDual w ⬝ᵥ P.realify.vec q =
        if q.2 then -(w ⬝ᵥ P.vec q.1).im else (w ⬝ᵥ P.vec q.1).re := by
      rintro ⟨j, b⟩
      cases b
      · simp [SpanProgram.realify, realifyDual_dotProduct]
      · simp only [SpanProgram.realify, ↓reduceIte, realifyDual_dotProduct, dotProduct_smul,
          smul_eq_mul, Complex.mul_re, Complex.I_re, Complex.I_im]
        ring
    refine ⟨realifyDual w, ⟨?_, fun q hq => ?_⟩, ?_⟩
    · show realifyDual w ⬝ᵥ PNP.QuantumSpanProgramDualityCore.realify P.target = 1
      rw [realifyDual_dotProduct, htgt, Complex.one_re]
    · have : w ⬝ᵥ P.vec q.1 = 0 := hav q.1 hq
      rw [hcol, this]; simp
    · refine le_trans (le_of_eq ?_) hs
      simp only [negSize, Fintype.sum_prod_type, Fintype.sum_bool, hcol,
        Bool.false_eq_true, ↓reduceIte, Real.norm_eq_abs, sq_abs]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.sq_norm, Complex.normSq_apply]; ring

end SpanProgram

/-- The one-dimensional complex span program with target `i` and a single free column `1`. -/
def iTarget : SpanProgram ℂ Unit Bool Unit Unit where
  target := fun _ => Complex.I
  vec := fun _ _ => 1
  label := fun _ => none

/-- `iTarget` computes the constant-`true` function with witness size `1`. -/
theorem iTarget_computes : iTarget.ComputesWithin (fun _ => true) 1 1 := by
  intro x
  refine ⟨fun _ => ⟨fun _ => Complex.I, ⟨fun j hj => (hj (iTarget.avail_of_label_none rfl x)).elim,
    ?_⟩, ?_⟩, fun h => (Bool.noConfusion h)⟩
  · funext r; simp [iTarget]
  · simp [SpanProgram.posSize]

/-- **Sharpness of the `2d × 2m` guard.** The naive `2d × m` realification of `iTarget` has no
positive witness on any input (the real target `(0, 1)` is not a multiple of `(1, 0)`), so it
does not compute the function computed by `iTarget`; the full realification does. -/
theorem naiveRealify_fails :
    (∀ x w, ¬ iTarget.naiveRealify.IsPosWitness x w) ∧
      iTarget.realify.ComputesWithin (fun _ => true) 1 1 := by
  refine ⟨fun x w hw => ?_, iTarget_computes.realify⟩
  have := congrFun hw.2 ((), true)
  simp [SpanProgram.naiveRealify, iTarget, PNP.QuantumSpanProgramDualityCore.realify] at this

end Realification

/-! ## Section 9: `ADV^±` lower-bounds witness size, over `ℝ` and `ℂ` -/

section LowerBounds

variable {V α ι J : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype α] [DecidableEq α]
  [Fintype ι] [Fintype J]

/-- **`ADV^±(f) ≤ wsize(P)` for real span programs.** -/
theorem AdvLowerBound.le_wsize_real {f : (V → α) → Bool} {r : ℝ} (h : AdvLowerBound f r)
    {P : SpanProgram ℝ V α ι J} {W : ℝ} (hP : P.ComputesWithin f W W) : r ≤ W :=
  h.le_of_dual (P.dualWithin_toDual hP)

/-- **`ADV^±(f) ≤ wsize(P)` for complex span programs**, through the `2d × 2m`
realification. -/
theorem AdvLowerBound.le_wsize_complex {f : (V → α) → Bool} {r : ℝ} (h : AdvLowerBound f r)
    {P : SpanProgram ℂ V α ι J} {W : ℝ} (hP : P.ComputesWithin f W W) : r ≤ W :=
  h.le_wsize_real hP.realify

end LowerBounds

/-! ## Section 10: `OR_n` — witness size `√n` and `ADV^±(OR_n) ≥ √n` -/

section OrN

variable {n : ℕ}

/-- The `n`-bit `OR` function. -/
def orFn (n : ℕ) (x : Fin n → Bool) : Bool := decide (∃ i, x i = true)

/-- The span program for `OR_n`: target `1 ∈ ℝ¹` and one column `1` labelled `x_i = 1` per
variable. -/
def orProg (n : ℕ) : SpanProgram ℝ (Fin n) Bool Unit (Fin n) where
  target := fun _ => 1
  vec := fun _ _ => 1
  label := fun i => some (i, true)

/-- `orProg n` computes `OR_n` with positive sizes `≤ 1` and negative sizes `≤ n`. -/
theorem orProg_computes : (orProg n).ComputesWithin (orFn n) 1 n := by
  intro x
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨i, hi⟩ : ∃ i, x i = true := by simpa [orFn] using hx
    refine ⟨Pi.single i 1, ⟨fun j hj => ?_, ?_⟩, ?_⟩
    · have hji : j ≠ i := by
        rintro rfl
        exact hj (((orProg n).avail_of_label_some (rfl : _ = some (j, true)) x).2 hi)
      simp [hji]
    · funext r
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · simp [orProg]
      · intro j _ hj; simp [hj]
      · simp
    · simp [SpanProgram.posSize, Pi.single_apply]
  · have hall : ∀ i, x i = false := by simpa [orFn] using hx
    refine ⟨fun _ => 1, ⟨by simp [orProg, dotProduct], fun j hj => ?_⟩, ?_⟩
    · have := ((orProg n).avail_of_label_some (rfl : _ = some (j, true)) x).1 hj
      simp [hall j] at this
    · simp [SpanProgram.negSize, orProg, dotProduct]

/-- **`OR_n` has a span program of witness size `√n`** (the span-program form of Grover
search). -/
theorem orProg_balanced (hn : 0 < n) : ∃ c : ℝ, c ≠ 0 ∧
    ((orProg n).scale c).ComputesWithin (orFn n) (Real.sqrt n) (Real.sqrt n) := by
  have := (orProg_computes (n := n)).balance one_pos (by exact_mod_cast hn)
  simpa using this

/-- The all-zero input `0ⁿ`. -/
def zeroInput (n : ℕ) : Fin n → Bool := fun _ => false

/-- The unit vector `e_j ∈ {0,1}^n`. -/
def unitInput (j : Fin n) : Fin n → Bool := fun i => decide (i = j)

/-- The star adversary matrix for `OR_n`, joining `0ⁿ` to each `e_j`. -/
def orAdv (n : ℕ) (x y : Fin n → Bool) : ℝ :=
  ∑ j, ((if x = zeroInput n then 1 else 0) * (if y = unitInput j then 1 else 0) +
    (if x = unitInput j then 1 else 0) * (if y = zeroInput n then 1 else 0))

/-- The test vector `δ(0ⁿ) = √n`, `δ(e_j) = 1`. -/
noncomputable def orDelta (n : ℕ) (x : Fin n → Bool) : ℝ :=
  if x = zeroInput n then Real.sqrt n else if x ∈ Finset.univ.image (unitInput (n := n)) then 1 else 0

/-- Unit inputs are nonzero. -/
theorem unitInput_ne_zero (j : Fin n) : unitInput j ≠ zeroInput n := by
  intro h; have := congrFun h j; simp [unitInput, zeroInput] at this

/-- `e_j` has coordinate `i` equal to `1` exactly when `i = j`. -/
theorem unitInput_apply (j i : Fin n) : unitInput j i = decide (i = j) := rfl

/-- The filtered star matrix `orAdv ∘ Δ_i` keeps exactly the edge `0ⁿ — e_i`. -/
theorem filterMat_orAdv (i : Fin n) (x y : Fin n → Bool) :
    filterMat (orAdv n) i x y = (if x = zeroInput n then 1 else 0) * (if y = unitInput i then 1 else 0) +
      (if x = unitInput i then 1 else 0) * (if y = zeroInput n then 1 else 0) := by
  unfold filterMat orAdv
  by_cases hxi : x i = y i
  · simp only [hxi, ne_eq, not_true_eq_false, ↓reduceIte]
    symm
    by_cases hx0 : x = zeroInput n <;> by_cases hy0 : y = zeroInput n <;> by_cases hyu : y = unitInput i <;>
      by_cases hxu : x = unitInput i <;>
      simp_all [unitInput_ne_zero] <;> simp_all [unitInput, zeroInput]
  · simp only [ne_eq, hxi, not_false_eq_true, ↓reduceIte]
    rw [Finset.sum_eq_single i]
    · intro j _ hji
      have h1 : ¬ (x = zeroInput n ∧ y = unitInput j) := by
        rintro ⟨rfl, rfl⟩; exact hxi (by simp [unitInput, zeroInput, Ne.symm hji])
      have h2 : ¬ (x = unitInput j ∧ y = zeroInput n) := by
        rintro ⟨rfl, rfl⟩; exact hxi (by simp [unitInput, zeroInput, Ne.symm hji])
      rw [not_and_or] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]
    · simp

/-- **`ADV^±(OR_n) ≥ √n`**: the star adversary matrix has `δᵀ Γ δ ≥ √n ‖δ‖²` while every
filtered matrix is a single edge, with quadratic form at most `‖z‖²`. -/
theorem orFn_advLowerBound (hn : 0 < n) : AdvLowerBound (orFn n) (Real.sqrt n) := by
  refine ⟨orAdv n, orDelta n, 1, one_pos, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    unfold orAdv
    refine Finset.sum_eq_zero fun j _ => ?_
    have h0 : orFn n (zeroInput n) = false := by simp [orFn, zeroInput]
    have hu : orFn n (unitInput j) = true := by
      simp only [orFn, decide_eq_true_eq]; exact ⟨j, by simp [unitInput]⟩
    by_cases hx0 : x = zeroInput n <;> by_cases hy0 : y = zeroInput n <;> by_cases hyu : y = unitInput j <;>
      by_cases hxu : x = unitInput j <;> simp_all
  · intro i z
    have hne : zeroInput n ≠ unitInput i := (unitInput_ne_zero i).symm
    simp_rw [filterMat_orAdv]
    have hl : ∑ x, ∑ y, z x * ((if x = zeroInput n then (1 : ℝ) else 0) *
        (if y = unitInput i then 1 else 0) + (if x = unitInput i then 1 else 0) *
        (if y = zeroInput n then 1 else 0)) * z y = 2 * z (zeroInput n) * z (unitInput i) := by
      simp only [mul_add, add_mul, Finset.sum_add_distrib]
      simp [Finset.sum_ite_eq', ite_mul, mul_ite]; ring
    rw [hl, one_mul]
    have hpair : z (zeroInput n) ^ 2 + z (unitInput i) ^ 2 ≤ ∑ x, z x ^ 2 := by
      have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x => z x ^ 2)
        (Finset.subset_univ {zeroInput n, unitInput i}) (fun _ _ _ => sq_nonneg _)
      rwa [Finset.sum_pair hne] at this
    nlinarith [sq_nonneg (z (zeroInput n) - z (unitInput i))]
  · have hs : (0 : ℝ) ≤ Real.sqrt n := Real.sqrt_nonneg _
    have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
    have h0S : zeroInput n ∉ Finset.univ.image (unitInput (n := n)) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact fun j h => unitInput_ne_zero j h
    have hδsq : ∀ x, orDelta n x ^ 2 = (if x = zeroInput n then (n : ℝ) else 0) +
        (if x ∈ Finset.univ.image (unitInput (n := n)) then 1 else 0) := by
      intro x
      unfold orDelta
      by_cases hx : x = zeroInput n
      · subst hx; simp [h0S, hsq]
      · simp only [hx, ↓reduceIte, zero_add]; split_ifs <;> norm_num
    have hnorm : ∑ x, orDelta n x ^ 2 ≤ 2 * n := by
      simp_rw [hδsq]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (zeroInput n)]
      simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_boole]
      have : ((Finset.univ.filter fun x => x ∈ Finset.univ.image (unitInput (n := n))).card : ℝ)
          ≤ n := by
        rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
        exact_mod_cast (Finset.card_image_le).trans (by simp)
      linarith
    have hδu : ∀ j, orDelta n (unitInput j) = 1 := by
      intro j; simp [orDelta, unitInput_ne_zero]
    have hδ0 : orDelta n (zeroInput n) = Real.sqrt n := by simp [orDelta]
    have hquad : ∑ x, ∑ y, orDelta n x * orAdv n x y * orDelta n y = 2 * n * Real.sqrt n := by
      have : ∀ x y, orDelta n x * orAdv n x y * orDelta n y = ∑ j,
          (orDelta n x * (if x = zeroInput n then 1 else 0) * ((if y = unitInput j then 1 else 0) *
            orDelta n y) + orDelta n x * (if x = unitInput j then 1 else 0) *
            ((if y = zeroInput n then 1 else 0) * orDelta n y)) := by
        intro x y; rw [orAdv, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [this]
      rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
      simp only [Finset.sum_add_distrib, mul_ite, mul_one,
        mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        hδu, hδ0]
      simp; ring
    rw [hquad, mul_one]
    have : Real.sqrt n * ∑ x, orDelta n x ^ 2 ≤ Real.sqrt n * (2 * n) :=
      mul_le_mul_of_nonneg_left hnorm hs
    linarith
  · have : orDelta n (zeroInput n) ^ 2 ≤ ∑ x, orDelta n x ^ 2 :=
      Finset.single_le_sum (f := fun x => orDelta n x ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ _)
    have h0 : orDelta n (zeroInput n) ^ 2 = n := by
      simp [orDelta, Real.sq_sqrt (Nat.cast_nonneg n)]
    have : (0 : ℝ) < n := by exact_mod_cast hn
    linarith

/-- **Tightness for `OR_n`**: `ADV^±(OR_n) ≥ √n`, and `√n` is achieved as a span-program
witness size. -/
theorem orFn_tight (hn : 0 < n) : AdvLowerBound (orFn n) (Real.sqrt n) ∧
    ∃ c : ℝ, c ≠ 0 ∧ ((orProg n).scale c).ComputesWithin (orFn n) (Real.sqrt n) (Real.sqrt n) :=
  ⟨orFn_advLowerBound hn, orProg_balanced hn⟩

end OrN

/-! ## Section 11: The Høyer–Lee–Špalek gap, numerically -/

section HLSGap

/-- The integer form of the Høyer–Lee–Špalek gap `3 < 2 + 3√5/5`, namely `5² < 3² · 5`,
checked by `decide`. -/
theorem hls_gap_integer : 5 ^ 2 < 3 ^ 2 * 5 := by decide

/-- **The Høyer–Lee–Špalek gap** `3 < 2 + 3√5/5 ≈ 3.3416`, separating the published bounds
`ADV(f₆) ≤ 3` and `ADV^±(f₆) ≥ 2 + 3√5/5` for their six-bit function `f₆`. Only the numerical
comparison is proved here; the two adversary bounds themselves are not formalized. -/
theorem hls_gap_real : (3 : ℝ) < 2 + 3 * Real.sqrt 5 / 5 := by
  have h : (5 / 3 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  linarith

/-- The squared form `3² < (2 + 3√5/5)²` of the Høyer–Lee–Špalek gap. -/
theorem hls_gap_sq : (3 : ℝ) ^ 2 < (2 + 3 * Real.sqrt 5 / 5) ^ 2 := by
  have := hls_gap_real
  nlinarith

end HLSGap

end PNP.QuantumSpanProgramDualityCore
