/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GLWGVToNC0AvoidCore

/-!
# Tardos (`'08`) Single-Column Approximate-DP Fingerprinting Quadrature Core

This module establishes the finite weighted expectation infrastructure and Tardos's single-column
discrete 4-adic fingerprinting correlation and variance bounds (Tardos 2003/2008;
Bun–Ullman–Vadhan 2014/2018), feeding multi-column DP and adaptive SQ lower bounds in
`PNP.UV11NC0SyntheticDataHardnessCore`:

1. **Finite Weighted `ℚ`-Expectations, Layer-Cake DP Inequality, & Moments (Section 1):**
   - Exact finite sums `ratSum` over lists, Cauchy–Schwarz (`ratSum_cauchy_schwarz`), normalized
     finite distributions `FinDist`, Markov's inequality (`FinDist.markov_le`), and the finite
     layer-cake inequality for `(E, δ)`-differentially private pairs (`dp_bounded_expect_le`:
     `𝔼[φ(D₁)] ≤ E * 𝔼[φ(D₂)] + δ * T` whenever `0 ≤ φ ≤ T`).
2. **4-Adic Discrete Tardos Distribution & Algebraic Polynomial Quadrature (Section 2):**
   - Constructive univariate and Bernstein polynomial algebra (`PolyF`, `BPoly`) with exact
     algebraic Taylor remainder `polyF_taylor_remainder`, positive 3-square integration
     (`bpoly_int01_mul_sqLin_nonneg`), second-order interval quadrature (`tardos_interval_quad_error`),
     and single-column score bounds on the 4-adic grid `TardosPt n L` (`K = 4096 * n`):
     * Zero-mean coordinates (`tardosScore_mean_zero`);
     * Bounded per-coordinate and column variance (`tardos_variance_le`, `tardos_colScore_variance_le`);
     * Single-column correlation `≥ 1 / 2` for exact marking (`tardos_single_column_expectation`)
       and `≥ (f(1^n) - f(0^n)) - 5 / 16` generally (`tardos_single_column_expectation_approx`),
       plus choice-free `decide` witness `fingerprinting_small_agreement_decide`.

## Attribution & Prior Art

- Credits `https://github.com/cslib-community/cslib-frontier` (`Privacy/DifferentialPrivacy/Packing.lean`,
  `Privacy/DifferentialPrivacy/Reconstruction.lean`, `Privacy/DifferentialPrivacy/RandomReconstruction.lean`,
  and `StatisticalQuery/VStat.lean`) for pure-DP packing, subset-count reconstruction, and
  stateless statistical-query bounds, from which this module's approximate-DP fingerprinting
  bounds are disjoint.
- References Tardos (*STOC '03* / *J. ACM* '08, `doi:10.1145/1346330.1346335`) and
  Bun–Ullman–Vadhan (*STOC '14* `doi:10.1145/2591796.2591877`, *SICOMP* '18
  `doi:10.1137/15M1033587`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.TardosBUVDPFingerprintingCore

open PNP
open PNP.ResXorLinearAlgebraCore
open PNP.GLWGVToNC0AvoidCore
open PNP.AC0ParityLowerBound

/-! ## Section 1: Finite Weighted `ℚ`-Expectations, Layer-Cake DP Inequality, & Moments -/

/-- Rational sum of `f` across a finite list `l`. -/
def ratSum {α : Type} (l : List α) (f : α → ℚ) : ℚ :=
  l.foldl (fun acc a => acc + f a) 0

private theorem ratSum_shift {α : Type} (l : List α) (f : α → ℚ) (init : ℚ) :
    l.foldl (fun acc a => acc + f a) init = init + ratSum l f := by
  induction l generalizing init with
  | nil => exact (add_zero init).symm
  | cons a l ih => simp only [ratSum, List.foldl_cons, zero_add] at ih ⊢; rw [ih (init + f a), ih (f a), add_assoc]

/-- `ratSum` over the empty list is `0`. -/
@[simp] theorem ratSum_nil {α : Type} (f : α → ℚ) : ratSum [] f = 0 := rfl

/-- `ratSum` splits off the head element `a` of `a :: l`. -/
@[simp] theorem ratSum_cons {α : Type} (a : α) (l : List α) (f : α → ℚ) :
    ratSum (a :: l) f = f a + ratSum l f := by
  simp only [ratSum, List.foldl_cons, zero_add]; exact ratSum_shift l f (f a)

/-- `ratSum` distributes over list append. -/
theorem ratSum_append {α : Type} (l₁ l₂ : List α) (f : α → ℚ) :
    ratSum (l₁ ++ l₂) f = ratSum l₁ f + ratSum l₂ f := by
  induction l₁ with
  | nil => simp only [List.nil_append, ratSum_nil, zero_add]
  | cons _ _ ih => simp only [List.cons_append, ratSum_cons, ih, add_assoc]

/-- `ratSum` over `l.map g` equals summing `f ∘ g` over `l`. -/
theorem ratSum_map {α β : Type} (l : List α) (g : α → β) (f : β → ℚ) :
    ratSum (l.map g) f = ratSum l (fun a => f (g a)) := by
  induction l with | nil => rfl | cons _ _ ih => simp only [List.map_cons, ratSum_cons, ih]

/-- Extensionality for `ratSum`. -/
theorem ratSum_congr {α : Type} {l : List α} {f g : α → ℚ} (h : ∀ a ∈ l, f a = g a) :
    ratSum l f = ratSum l g := by
  induction l with | nil => rfl | cons a _ ih =>
    simp only [ratSum_cons, h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem a hb)]

/-- Additivity of `ratSum`. -/
theorem ratSum_add {α : Type} (l : List α) (f g : α → ℚ) :
    ratSum l (fun a => f a + g a) = ratSum l f + ratSum l g := by
  induction l with | nil => simp | cons _ _ ih => simp only [ratSum_cons, ih]; ring

/-- Subtraction linearity for `ratSum`. -/
theorem ratSum_sub {α : Type} (l : List α) (f g : α → ℚ) :
    ratSum l (fun a => f a - g a) = ratSum l f - ratSum l g := by
  induction l with | nil => simp | cons _ _ ih => simp only [ratSum_cons, ih]; ring

/-- Negation linearity for `ratSum`. -/
theorem ratSum_neg {α : Type} (l : List α) (f : α → ℚ) : ratSum l (fun a => -f a) = -ratSum l f := by
  induction l with | nil => simp | cons _ _ ih => simp only [ratSum_cons, ih]; ring

/-- Left scalar multiplication factors out of `ratSum`. -/
theorem ratSum_mul_left {α : Type} (l : List α) (c : ℚ) (f : α → ℚ) :
    c * ratSum l f = ratSum l (fun a => c * f a) := by
  induction l with | nil => simp only [ratSum_nil, mul_zero] | cons _ _ ih => simp only [ratSum_cons, mul_add, ih]

/-- Right scalar multiplication factors out of `ratSum`. -/
theorem ratSum_mul_right {α : Type} (l : List α) (c : ℚ) (f : α → ℚ) :
    ratSum l f * c = ratSum l (fun a => f a * c) := by
  rw [mul_comm, ratSum_mul_left]; exact ratSum_congr fun a _ => mul_comm c (f a)

/-- Constant `ratSum` equals length times constant. -/
theorem ratSum_const {α : Type} (l : List α) (c : ℚ) : ratSum l (fun _ => c) = (l.length : ℚ) * c := by
  induction l with | nil => simp | cons _ _ ih =>
    simp only [ratSum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]; ring

/-- Finite Fubini commutation for `ratSum`. -/
theorem ratSum_comm {α β : Type} (l₁ : List α) (l₂ : List β) (f : α → β → ℚ) :
    ratSum l₁ (fun a => ratSum l₂ (f a)) = ratSum l₂ (fun b => ratSum l₁ (fun a => f a b)) := by
  induction l₁ with
  | nil => simp [ratSum_nil, ratSum_const]
  | cons _ _ ih => simp only [ratSum_cons, ih, ratSum_add]

/-- Pointwise monotonicity for `ratSum`. -/
theorem ratSum_le_ratSum {α : Type} {l : List α} {f g : α → ℚ} (h : ∀ a ∈ l, f a ≤ g a) :
    ratSum l f ≤ ratSum l g := by
  induction l with | nil => exact le_refl 0 | cons a _ ih =>
    simp only [ratSum_cons]
    exact add_le_add (h a List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem a hb))

/-- Non-negativity of `ratSum`. -/
theorem ratSum_nonneg {α : Type} {l : List α} {f : α → ℚ} (h : ∀ a ∈ l, 0 ≤ f a) : 0 ≤ ratSum l f := by
  have h0 : ratSum l (fun _ => (0 : ℚ)) = 0 := by simp [ratSum_const]
  rw [← h0]; exact ratSum_le_ratSum h

/-- Triangle inequality for `ratSum`. -/
theorem abs_ratSum_le {α : Type} (l : List α) (f : α → ℚ) : |ratSum l f| ≤ ratSum l (fun a => |f a|) := by
  induction l with | nil => simp | cons a l ih =>
    simp only [ratSum_cons]
    exact le_trans (abs_add_le (f a) (ratSum l f)) (add_le_add (le_refl |f a|) ih)

/-- `ratSum` over `flatMap` expands into nested sums. -/
theorem ratSum_flatMap {α β : Type} (l : List α) (g : α → List β) (f : β → ℚ) :
    ratSum (l.flatMap g) f = ratSum l (fun a => ratSum (g a) f) := by
  induction l with | nil => rfl | cons a l ih => simp only [List.flatMap_cons, ratSum_append, ratSum_cons, ih]

/-- `ratSum` over `List.finRange n` splits off index `0` as `f 0 + sum_tail`. -/
theorem ratSum_finRange_succ (n : Nat) (f : Fin (n + 1) → ℚ) :
    ratSum (List.finRange (n + 1)) f = f 0 + ratSum (List.finRange n) (fun i => f i.succ) := by
  rw [List.finRange_succ, ratSum_cons, ratSum_map]

/-- Single-element lower bound for non-negative `ratSum`. -/
theorem single_le_ratSum_of_nonneg {α : Type} {l : List α} {f : α → ℚ}
    (hnonneg : ∀ a ∈ l, 0 ≤ f a) {x : α} (hx : x ∈ l) : f x ≤ ratSum l f := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
      simp only [ratSum_cons]
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact le_add_of_nonneg_right (ratSum_nonneg fun b hb => hnonneg b (List.mem_cons_of_mem x hb))
      · have ihx := ih (fun b hb => hnonneg b (List.mem_cons_of_mem a hb)) hmem
        calc f x = 0 + f x := (zero_add _).symm
          _ ≤ f a + ratSum l f := add_le_add (hnonneg a List.mem_cons_self) ihx

/-- Finite Cauchy–Schwarz inequality with non-negative weights `w`. -/
theorem ratSum_cauchy_schwarz {α : Type} (l : List α) (w f g : α → ℚ) (hw : ∀ a ∈ l, 0 ≤ w a) :
    (ratSum l (fun a => w a * f a * g a)) ^ 2 ≤
      ratSum l (fun a => w a * f a ^ 2) * ratSum l (fun a => w a * g a ^ 2) := by
  have hsq : 0 ≤ ratSum l (fun a => ratSum l (fun b => w a * w b * (f a * g b - f b * g a) ^ 2)) :=
    ratSum_nonneg fun a ha => ratSum_nonneg fun b hb => mul_nonneg (mul_nonneg (hw a ha) (hw b hb)) (sq_nonneg _)
  have hid : ratSum l (fun a => ratSum l (fun b => w a * w b * (f a * g b - f b * g a) ^ 2)) =
      2 * (ratSum l (fun a => w a * f a ^ 2) * ratSum l (fun a => w a * g a ^ 2) -
        (ratSum l (fun a => w a * f a * g a)) ^ 2) := by
    have hstep : ∀ a : α, ratSum l (fun b => w a * w b * (f a * g b - f b * g a) ^ 2) =
        w a * f a ^ 2 * ratSum l (fun b => w b * g b ^ 2) + w a * g a ^ 2 * ratSum l (fun b => w b * f b ^ 2) -
          2 * (w a * f a * g a) * ratSum l (fun b => w b * f b * g b) := fun a => by
      have hexp : ratSum l (fun b => w a * w b * (f a * g b - f b * g a) ^ 2) =
          ratSum l (fun b => (w a * f a ^ 2) * (w b * g b ^ 2) +
            ((w a * g a ^ 2) * (w b * f b ^ 2) - (2 * (w a * f a * g a)) * (w b * f b * g b))) :=
        ratSum_congr fun b _ => by ring
      rw [hexp, ratSum_add, ratSum_sub, ← ratSum_mul_left, ← ratSum_mul_left, ← ratSum_mul_left]; ring
    rw [ratSum_congr fun a _ => hstep a, ratSum_sub, ratSum_add, ← ratSum_mul_right, ← ratSum_mul_right]
    have hmid : ratSum l (fun a => 2 * (w a * f a * g a) * ratSum l (fun b => w b * f b * g b)) =
        (2 * ratSum l (fun b => w b * f b * g b)) * ratSum l (fun a => w a * f a * g a) := by
      rw [ratSum_mul_left]; exact ratSum_congr fun a _ => by ring
    rw [hmid]; ring
  rw [hid] at hsq
  exact sub_nonneg.mp (by simpa [mul_zero] using mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℚ) ≤ 1 / 2))

/-- Normalized finite probability distribution backed by weighted outcomes summing to `1`. -/
structure FinDist (α : Type) where
  -- Weighted outcome list `(outcome, probabilityMass)`.
  weights : List (α × ℚ)
  -- Non-negativity of all probability masses.
  nonneg : ∀ p ∈ weights, 0 ≤ p.2
  -- Total mass normalization.
  sum_eq_one : ratSum weights Prod.snd = 1

/-- Expectation of a rational observable under a finite distribution. -/
def FinDist.expect {α : Type} (D : FinDist α) (X : α → ℚ) : ℚ := ratSum D.weights fun p => p.2 * X p.1

/-- Probability of a Boolean predicate `E` under a finite distribution. -/
def FinDist.prob {α : Type} (D : FinDist α) (E : α → Bool) : ℚ := D.expect fun a => if E a then 1 else 0

/-- Dirac point-mass distribution at `x`. -/
def FinDist.pure {α : Type} (x : α) : FinDist α where
  weights := [(x, 1)]
  nonneg := by intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact zero_le_one
  sum_eq_one := by simp

/-- Independent product of two finite distributions. -/
def FinDist.prod {α β : Type} (D₁ : FinDist α) (D₂ : FinDist β) : FinDist (α × β) where
  weights := D₁.weights.flatMap fun p => D₂.weights.map fun q => ((p.1, q.1), p.2 * q.2)
  nonneg := by
    intro r hr; obtain ⟨p, hp, q, hq, rfl⟩ := by simpa only [List.mem_flatMap, List.mem_map] using hr
    exact mul_nonneg (D₁.nonneg p hp) (D₂.nonneg q hq)
  sum_eq_one := by
    rw [ratSum_flatMap]
    have hinner : ∀ p : α × ℚ, ratSum (D₂.weights.map fun q => ((p.1, q.1), p.2 * q.2)) Prod.snd = p.2 := fun p => by
      rw [ratSum_map]; dsimp only; rw [← ratSum_mul_left, D₂.sum_eq_one, mul_one]
    rw [ratSum_congr fun p _ => hinner p, D₁.sum_eq_one]

/-- Expectation linearity (addition) for `FinDist`. -/
theorem FinDist.expect_add {α : Type} (D : FinDist α) (X Y : α → ℚ) :
    D.expect (fun a => X a + Y a) = D.expect X + D.expect Y := by
  dsimp only [FinDist.expect]; rw [← ratSum_add]; exact ratSum_congr fun p _ => mul_add p.2 (X p.1) (Y p.1)

/-- Expectation linearity (scalar multiplication) for `FinDist`. -/
theorem FinDist.expect_smul {α : Type} (D : FinDist α) (c : ℚ) (X : α → ℚ) :
    D.expect (fun a => c * X a) = c * D.expect X := by
  dsimp only [FinDist.expect]; rw [ratSum_mul_left]; exact ratSum_congr fun p _ => by ring

/-- Constant expectation under `FinDist` equals the constant. -/
@[simp] theorem FinDist.expect_const {α : Type} (D : FinDist α) (c : ℚ) : D.expect (fun _ => c) = c := by
  dsimp only [FinDist.expect]; rw [← ratSum_mul_right, D.sum_eq_one, one_mul]

/-- Monotonicity of expectation over `FinDist` support. -/
theorem FinDist.expect_le_expect {α : Type} (D : FinDist α) {X Y : α → ℚ}
    (h : ∀ p ∈ D.weights, X p.1 ≤ Y p.1) : D.expect X ≤ D.expect Y :=
  ratSum_le_ratSum fun p hp => mul_le_mul_of_nonneg_left (h p hp) (D.nonneg p hp)

/-- Cauchy–Schwarz for `FinDist`: `(𝔼[X * Y])^2 ≤ 𝔼[X^2] * 𝔼[Y^2]`. -/
theorem FinDist.expect_cauchy_schwarz {α : Type} (D : FinDist α) (X Y : α → ℚ) :
    (D.expect fun a => X a * Y a) ^ 2 ≤ D.expect (fun a => X a ^ 2) * D.expect (fun a => Y a ^ 2) := by
  dsimp only [FinDist.expect]
  simpa only [mul_assoc] using ratSum_cauchy_schwarz D.weights Prod.snd (fun p => X p.1) (fun p => Y p.1) D.nonneg

/-- First-moment bound `(𝔼[X])^2 ≤ 𝔼[X^2]` for any finite distribution. -/
theorem FinDist.expect_sq_le {α : Type} (D : FinDist α) (X : α → ℚ) :
    (D.expect X) ^ 2 ≤ D.expect (fun a => X a ^ 2) := by
  simpa [FinDist.expect_const] using D.expect_cauchy_schwarz X (fun _ => 1)

/-- Markov's inequality for non-negative random variables on `FinDist`. -/
theorem FinDist.markov_le {α : Type} (D : FinDist α) (X : α → ℚ) (t : ℚ) (hX : ∀ p ∈ D.weights, 0 ≤ X p.1) :
    t * D.prob (fun a => decide (t ≤ X a)) ≤ D.expect X := by
  have hle : D.expect (fun a => t * (if decide (t ≤ X a) then 1 else 0)) ≤ D.expect X := by
    apply D.expect_le_expect; intro p hp; by_cases htp : t ≤ X p.1 <;> simp [htp, hX p hp]
  rw [FinDist.prob, ← D.expect_smul]; exact hle

/-- Approximate `(E, δ)`-differential-privacy relation between two output distributions. -/
def IsApproxDPPair {α : Type} (D₁ D₂ : FinDist α) (E δ : ℚ) : Prop :=
  ∀ P : α → Bool, D₁.prob P ≤ E * D₂.prob P + δ

/-- Every `(E, δ)`-DP pair satisfies `0 ≤ δ` (from the empty event). -/
theorem isApproxDPPair_delta_nonneg {α : Type} {D₁ D₂ : FinDist α} {E δ : ℚ}
    (h : IsApproxDPPair D₁ D₂ E δ) : 0 ≤ δ := by
  have h0 : ∀ (D : FinDist α), D.prob (fun _ => false) = 0 := fun D => by
    dsimp only [FinDist.prob, FinDist.expect]
    rw [ratSum_congr (g := fun _ => 0) (fun p _ => by simp), ratSum_const, mul_zero]
  simpa [h0 D₁, h0 D₂] using h (fun _ => false)

private def listMinPos {α : Type} (l : List α) (ψ : α → ℚ) (dflt : ℚ) : ℚ :=
  l.foldl (fun acc a => if ψ a < acc then ψ a else acc) dflt

private theorem listMinPos_le {α : Type} (l : List α) (ψ : α → ℚ) (dflt : ℚ) :
    listMinPos l ψ dflt ≤ dflt ∧ ∀ a ∈ l, listMinPos l ψ dflt ≤ ψ a := by
  induction l generalizing dflt with
  | nil => exact ⟨le_refl dflt, fun _ ha => by cases ha⟩
  | cons x l ih =>
      simp only [listMinPos, List.foldl_cons] at ih ⊢
      have h1 := ih (if ψ x < dflt then ψ x else dflt)
      constructor
      · refine le_trans h1.1 ?_
        split <;> [exact le_of_lt ‹_›; exact le_refl dflt]
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | hmem
        · refine le_trans h1.1 ?_
          split <;> [exact le_refl _; exact le_of_not_gt ‹_›]
        · exact h1.2 a hmem

private theorem listMinPos_mem_or_eq {α : Type} (l : List α) (ψ : α → ℚ) (dflt : ℚ) :
    listMinPos l ψ dflt = dflt ∨ ∃ a ∈ l, listMinPos l ψ dflt = ψ a := by
  induction l generalizing dflt with | nil => exact Or.inl rfl | cons x l ih =>
    have hstep : listMinPos (x :: l) ψ dflt = listMinPos l ψ (if ψ x < dflt then ψ x else dflt) := rfl
    rw [hstep]; by_cases hlt : ψ x < dflt
    · simp only [hlt, ↓reduceIte]
      rcases ih (ψ x) with h | ⟨a, ha, heq⟩
      · exact Or.inr ⟨x, List.mem_cons_self, h⟩
      · exact Or.inr ⟨a, List.mem_cons_of_mem x ha, heq⟩
    · simp only [hlt, ↓reduceIte]
      rcases ih dflt with h | ⟨a, ha, heq⟩
      · exact Or.inl h
      · exact Or.inr ⟨a, List.mem_cons_of_mem x ha, heq⟩

private theorem filter_length_le_of_imp {α : Type} (l : List α) (p q : α → Bool)
    (himp : ∀ a ∈ l, q a = true → p a = true) : (l.filter q).length ≤ (l.filter p).length := by
  induction l with | nil => simp | cons y l ih =>
    have himp2 : ∀ b ∈ l, q b = true → p b = true := fun b hb => himp b (List.mem_cons_of_mem y hb)
    have hxy := himp y List.mem_cons_self
    cases hqy : q y <;> cases hpy : p y
    · simp only [List.filter_cons, hqy, hpy, ↓reduceIte, Bool.false_eq_true]; exact ih himp2
    · simp only [List.filter_cons, hqy, hpy, ↓reduceIte, Bool.false_eq_true, List.length_cons]
      exact Nat.le_succ_of_le (ih himp2)
    · exact absurd (hxy hqy) (by simp [hpy])
    · simp only [List.filter_cons, hqy, hpy, ↓reduceIte, List.length_cons]; exact Nat.succ_le_succ (ih himp2)

private theorem filter_strictly_shorter {α : Type} (l : List α) (p q : α → Bool)
    (himp : ∀ a ∈ l, q a = true → p a = true)
    {a₀ : α} (ha₀ : a₀ ∈ l) (hp₀ : p a₀ = true) (hq₀ : q a₀ = false) :
    (l.filter q).length < (l.filter p).length := by
  induction l with | nil => cases ha₀ | cons x l ih =>
    rcases List.mem_cons.mp ha₀ with rfl | hmem
    · simp only [List.filter_cons, hp₀, hq₀, ↓reduceIte, Bool.false_eq_true, List.length_cons]
      have hsub := filter_length_le_of_imp l p q fun b hb => himp b (List.mem_cons_of_mem a₀ hb)
      omega
    · have ih' := ih (fun b hb => himp b (List.mem_cons_of_mem x hb)) hmem
      have hxp := himp x List.mem_cons_self
      cases hqx : q x <;> cases hpx : p x
      · simpa [hqx, hpx] using ih'
      · simp [hqx, hpx]; omega
      · exact absurd (hxp hqx) (by simp [hpx])
      · simpa [hqx, hpx] using Nat.succ_lt_succ ih'

/-- Finite layer-cake DP inequality: if `D₁, D₂` are `(E, δ)`-DP and `0 ≤ φ ≤ T` on
their supports, then `𝔼[φ(D₁)] ≤ E * 𝔼[φ(D₂)] + δ * T`. -/
theorem dp_bounded_expect_le {α : Type} (D₁ D₂ : FinDist α) (E δ T : ℚ)
    (hT : 0 ≤ T) (hdp : IsApproxDPPair D₁ D₂ E δ) :
    let supp := D₁.weights.map Prod.fst ++ D₂.weights.map Prod.fst
    ∀ (φ : α → ℚ), (∀ a ∈ supp, 0 ≤ φ a ∧ φ a ≤ T) → D₁.expect φ ≤ E * D₂.expect φ + δ * T := by
  intro supp
  have hδ : 0 ≤ δ := isApproxDPPair_delta_nonneg hdp
  have hmain : ∀ (k : Nat) (T' : ℚ) (φ : α → ℚ), 0 ≤ T' →
      (∀ a ∈ supp, 0 ≤ φ a ∧ φ a ≤ T') → (supp.filter (fun a => decide (0 < φ a))).length ≤ k →
      D₁.expect φ ≤ E * D₂.expect φ + δ * T' := by
    intro k; induction k with
    | zero =>
        intro T' φ hT' hφ hk
        have hzero : ∀ a ∈ supp, φ a = 0 := fun a ha => by
          have hnil : supp.filter (fun b => decide (0 < φ b)) = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hk)
          have hnotpos : ¬ (0 < φ a) := fun hlt => by
            have hmem : a ∈ supp.filter (fun b => decide (0 < φ b)) := List.mem_filter.mpr ⟨ha, decide_eq_true hlt⟩
            rw [hnil] at hmem; cases hmem
          exact le_antisymm (le_of_not_gt hnotpos) (hφ a ha).1
        have he1 : D₁.expect φ = 0 := by
          dsimp only [FinDist.expect]
          rw [ratSum_congr (g := fun _ => 0) (fun p hp => by
            simp [hzero p.1 (List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩))]), ratSum_const, mul_zero]
        have he2 : D₂.expect φ = 0 := by
          dsimp only [FinDist.expect]
          rw [ratSum_congr (g := fun _ => 0) (fun p hp => by
            simp [hzero p.1 (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩))]), ratSum_const, mul_zero]
        rw [he1, he2, mul_zero, zero_add]; exact mul_nonneg hδ hT'
    | succ k ih =>
        intro T' φ hT' hφ hk
        let posList := supp.filter (fun a => decide (0 < φ a))
        cases hpl : posList with
        | nil =>
            have hlen0 : (supp.filter (fun a => decide (0 < φ a))).length = 0 := by
              change posList.length = 0; rw [hpl]; rfl
            exact ih T' φ hT' hφ (by omega)
        | cons a₀ rest =>
            let v := listMinPos (a₀ :: rest) φ (φ a₀)
            have ha₀_mem : a₀ ∈ posList := by rw [hpl]; exact List.mem_cons_self
            have ha₀_supp : a₀ ∈ supp := (List.mem_filter.mp ha₀_mem).1
            have ha₀_pos : 0 < φ a₀ := decide_eq_true_eq.mp (List.mem_filter.mp ha₀_mem).2
            have hv_info := listMinPos_le (a₀ :: rest) φ (φ a₀)
            have hv_pos : 0 < v := by
              rcases listMinPos_mem_or_eq (a₀ :: rest) φ (φ a₀) with heq | ⟨b, hb, heqb⟩
              · change v = φ a₀ at heq; rw [heq]; exact ha₀_pos
              · have hb_mem : b ∈ posList := by rw [hpl]; exact hb
                have hb_pos : 0 < φ b := decide_eq_true_eq.mp (List.mem_filter.mp hb_mem).2
                change v = φ b at heqb; rw [heqb]; exact hb_pos
            have hv_le_T : v ≤ T' := le_trans hv_info.1 (hφ a₀ ha₀_supp).2
            let P : α → Bool := fun a => decide (v ≤ φ a)
            let φ' : α → ℚ := fun a => if v ≤ φ a then φ a - v else φ a
            have hφ' : ∀ a ∈ supp, 0 ≤ φ' a ∧ φ' a ≤ T' - v := fun a ha => by
              dsimp only [φ']; split
              · exact ⟨sub_nonneg.mpr ‹_›, sub_le_sub_right (hφ a ha).2 v⟩
              · have hnotpos : ¬ (0 < φ a) := fun hlt => ‹¬ (v ≤ φ a)›
                  (hv_info.2 a (by rw [← hpl]; exact List.mem_filter.mpr ⟨ha, decide_eq_true hlt⟩))
                rw [le_antisymm (le_of_not_gt hnotpos) (hφ a ha).1]; exact ⟨le_refl 0, sub_nonneg.mpr hv_le_T⟩
            have hdecomp : ∀ a : α, φ a = φ' a + v * (if P a then 1 else 0) := fun a => by
              dsimp only [φ', P]; by_cases hle : v ≤ φ a <;> simp [hle]
            obtain ⟨b_min, hb_min_mem, hv_eq⟩ : ∃ b ∈ posList, v = φ b := by
              rcases listMinPos_mem_or_eq (a₀ :: rest) φ (φ a₀) with heq | ⟨b, hb, heqb⟩
              · exact ⟨a₀, ha₀_mem, heq⟩
              · exact ⟨b, by rw [hpl]; exact hb, heqb⟩
            have hb_supp : b_min ∈ supp := (List.mem_filter.mp hb_min_mem).1
            have hb_pos : 0 < φ b_min := decide_eq_true_eq.mp (List.mem_filter.mp hb_min_mem).2
            have hlen_lt : (supp.filter (fun a => decide (0 < φ' a))).length <
                (supp.filter (fun a => decide (0 < φ a))).length := by
              apply filter_strictly_shorter supp (fun a => decide (0 < φ a)) (fun a => decide (0 < φ' a))
              · intro a ha hpos'; rw [decide_eq_true_eq] at hpos' ⊢; dsimp only [φ'] at hpos'
                split at hpos'
                · exact lt_trans hv_pos (sub_pos.mp hpos')
                · exact hpos'
              · exact hb_supp
              · exact decide_eq_true hb_pos
              · have hzero_b : φ' b_min = 0 := by simp [φ', le_of_eq hv_eq, ← hv_eq]
                rw [hzero_b]; decide
            have hih := ih (T' - v) φ' (sub_nonneg.mpr hv_le_T) hφ' (by omega)
            have hexp1 : D₁.expect φ = D₁.expect φ' + v * D₁.prob P := by
              rw [FinDist.prob, ← D₁.expect_smul, ← D₁.expect_add]
              exact ratSum_congr fun p _ => by rw [hdecomp p.1]
            have hexp2 : D₂.expect φ = D₂.expect φ' + v * D₂.prob P := by
              rw [FinDist.prob, ← D₂.expect_smul, ← D₂.expect_add]
              exact ratSum_congr fun p _ => by rw [hdecomp p.1]
            have hdpP : v * D₁.prob P ≤ v * (E * D₂.prob P + δ) :=
              mul_le_mul_of_nonneg_left (hdp P) (le_of_lt hv_pos)
            rw [hexp1, hexp2]
            calc D₁.expect φ' + v * D₁.prob P ≤ (E * D₂.expect φ' + δ * (T' - v)) + v * (E * D₂.prob P + δ) :=
                  add_le_add hih hdpP
              _ = E * (D₂.expect φ' + v * D₂.prob P) + δ * T' := by ring
  exact fun φ hφ => hmain (supp.filter (fun a => decide (0 < φ a))).length T φ hT hφ (Nat.le_refl _)

/-! ## Section 2: 4-Adic Discrete Tardos Distribution & Algebraic Quadrature -/

/-- Centered Boolean bit minus bias `p`. -/
def bitCentered (p : ℚ) (b : Bool) : ℚ := (if b then 1 else 0) - p

/-- Every binary vector has Hamming weight at most its dimension `n`. -/
theorem hammingWeight_le_dim {n : Nat} (x : F2Vec n) : hammingWeight x ≤ n := by
  dsimp only [hammingWeight]; exact le_trans (List.length_filter_le _ _) (by simp [List.length_finRange])

/-- Hamming weight of prepending bit `b` onto `x : F2Vec n`. -/
theorem hammingWeight_cases {n : Nat} (b : Bool) (x : F2Vec n) :
    hammingWeight (Fin.cases b x) = (if b then 1 else 0) + hammingWeight x := by
  dsimp only [hammingWeight]; rw [List.finRange_succ, List.filter_cons]
  have hrest : ((List.finRange n).map Fin.succ).filter (fun i => (Fin.cases b x : F2Vec (n + 1)) i) =
      ((List.finRange n).filter (fun i => x i)).map Fin.succ := by
    induction (List.finRange n) with | nil => rfl | cons j js ih =>
      simp only [List.map_cons, List.filter_cons, Fin.cases_succ]; by_cases hxj : x j = true <;> simp [hxj, ih]
  cases b <;> simp [hrest, Nat.add_comm]

/-- Exact `Bern(p)^n` probability weight of a binary vector `x : F2Vec n`. -/
def bernWeight (p : ℚ) {n : Nat} (x : F2Vec n) : ℚ := p ^ hammingWeight x * (1 - p) ^ (n - hammingWeight x)

/-- `bernWeight` is non-negative whenever `0 ≤ p ≤ 1`. -/
theorem bernWeight_nonneg {p : ℚ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {n : Nat} (x : F2Vec n) : 0 ≤ bernWeight p x :=
  mul_nonneg (pow_nonneg hp₀ _) (pow_nonneg (sub_nonneg.mpr hp₁) _)

/-- `bernWeight` factors across the leading coordinate `Fin.cases b x`. -/
theorem bernWeight_cases (p : ℚ) {n : Nat} (b : Bool) (x : F2Vec n) :
    bernWeight p (Fin.cases b x) = (if b then p else 1 - p) * bernWeight p x := by
  dsimp only [bernWeight]; have hwt := hammingWeight_cases b x; have hle := hammingWeight_le_dim x; rw [hwt]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    rw [show n + 1 - hammingWeight x = (n - hammingWeight x) + 1 from by omega, pow_succ]; ring
  · simp only [↓reduceIte]
    rw [show n + 1 - (1 + hammingWeight x) = n - hammingWeight x from by omega,
      Nat.add_comm 1 (hammingWeight x), pow_succ]; ring

/-- Splitting a weighted sum over `allF2Vecs (n + 1)` into leading `false` and `true` fibers. -/
theorem ratSum_allF2Vecs_succ (n : Nat) (f : F2Vec (n + 1) → ℚ) :
    ratSum (allF2Vecs (n + 1)) f =
      ratSum (allF2Vecs n) (fun x => f (Fin.cases false x)) +
      ratSum (allF2Vecs n) (fun x => f (Fin.cases true x)) := by
  dsimp only [allF2Vecs, TreeCPDensityCore.allFinFuns]
  rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil, ratSum_append, ratSum_map, ratSum_map]

/-- Total `Bern(p)^n` probability across `allF2Vecs n` equals `1`. -/
theorem bernWeight_sum_eq_one (n : Nat) (p : ℚ) : ratSum (allF2Vecs n) (bernWeight p) = 1 := by
  induction n with
  | zero =>
      have h0 : allF2Vecs 0 = [Fin.elim0] := by dsimp only [allF2Vecs, TreeCPDensityCore.allFinFuns]
      rw [h0, ratSum_cons, ratSum_nil, add_zero]; simp [bernWeight, hammingWeight]
  | succ n ih =>
      rw [ratSum_allF2Vecs_succ]
      have hf : ratSum (allF2Vecs n) (fun x => bernWeight p (Fin.cases false x)) =
          (1 - p) * ratSum (allF2Vecs n) (bernWeight p) := by
        rw [ratSum_mul_left]; exact ratSum_congr fun x _ => by simpa using bernWeight_cases p false x
      have ht : ratSum (allF2Vecs n) (fun x => bernWeight p (Fin.cases true x)) =
          p * ratSum (allF2Vecs n) (bernWeight p) := by
        rw [ratSum_mul_left]; exact ratSum_congr fun x _ => by simpa using bernWeight_cases p true x
      rw [hf, ht, ih]; ring

/-- Finite `Bern(p)^n` product distribution over `F2Vec n`. -/
def bernColDist (n : Nat) (p : ℚ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) : FinDist (F2Vec n) where
  weights := (allF2Vecs n).map fun x => (x, bernWeight p x)
  nonneg := by intro q hq; obtain ⟨x, _, rfl⟩ := List.mem_map.mp hq; exact bernWeight_nonneg hp₀ hp₁ x
  sum_eq_one := by rw [ratSum_map]; exact bernWeight_sum_eq_one n p

private theorem ratSum_bernWeight_bit (n : Nat) (p : ℚ) (b : Bool) (g : F2Vec n → ℚ) :
    ratSum (allF2Vecs n) (fun x => bernWeight p (Fin.cases b x) * g x) =
      (if b then p else 1 - p) * ratSum (allF2Vecs n) (fun x => bernWeight p x * g x) := by
  rw [ratSum_mul_left]; exact ratSum_congr fun x _ => by rw [bernWeight_cases]; ring

/-- Each centered coordinate `(x i - p)` has expectation `0` under `Bern(p)^n`. -/
theorem bernCol_coord_mean_zero (n : Nat) (p : ℚ) (i : Fin n) :
    ratSum (allF2Vecs n) (fun x => bernWeight p x * bitCentered p (x i)) = 0 := by
  induction n with | zero => exact Fin.elim0 i | succ n ih =>
    rw [ratSum_allF2Vecs_succ]; cases i using Fin.cases with
    | zero =>
        have hb : ∀ b : Bool, ratSum (allF2Vecs n) (fun x => bernWeight p x * bitCentered p b) = bitCentered p b :=
          fun b => by rw [← ratSum_mul_right, bernWeight_sum_eq_one, one_mul]
        dsimp only [Fin.cases_zero]
        rw [ratSum_bernWeight_bit n p false (fun _ => bitCentered p false),
          ratSum_bernWeight_bit n p true (fun _ => bitCentered p true), hb false, hb true]
        simp [bitCentered]; ring
    | succ j =>
        dsimp only [Fin.cases_succ]
        rw [ratSum_bernWeight_bit n p false (fun x => bitCentered p (x j)),
          ratSum_bernWeight_bit n p true (fun x => bitCentered p (x j)), ih j]
        simp only [Bool.false_eq_true, ↓reduceIte]; ring

/-- Each centered coordinate squared has expectation `p * (1 - p)` under `Bern(p)^n`. -/
theorem bernCol_coord_sq_expect (n : Nat) (p : ℚ) (i : Fin n) :
    ratSum (allF2Vecs n) (fun x => bernWeight p x * bitCentered p (x i) ^ 2) = p * (1 - p) := by
  induction n with | zero => exact Fin.elim0 i | succ n ih =>
    rw [ratSum_allF2Vecs_succ]; cases i using Fin.cases with
    | zero =>
        have hb : ∀ b : Bool, ratSum (allF2Vecs n) (fun x => bernWeight p x * bitCentered p b ^ 2) =
            bitCentered p b ^ 2 := fun b => by rw [← ratSum_mul_right, bernWeight_sum_eq_one, one_mul]
        dsimp only [Fin.cases_zero]
        rw [ratSum_bernWeight_bit n p false (fun _ => bitCentered p false ^ 2),
          ratSum_bernWeight_bit n p true (fun _ => bitCentered p true ^ 2), hb false, hb true]
        simp [bitCentered]; ring
    | succ j =>
        dsimp only [Fin.cases_succ]
        rw [ratSum_bernWeight_bit n p false (fun x => bitCentered p (x j) ^ 2),
          ratSum_bernWeight_bit n p true (fun x => bitCentered p (x j) ^ 2), ih j]
        simp only [Bool.false_eq_true, ↓reduceIte]; ring

/-- Distinct centered coordinates have zero covariance under `Bern(p)^n`. -/
theorem bernCol_distinct_coords_cov_zero (n : Nat) (p : ℚ) {i j : Fin n} (hij : i ≠ j) :
    ratSum (allF2Vecs n) (fun x => bernWeight p x * (bitCentered p (x i) * bitCentered p (x j))) = 0 := by
  induction n with | zero => exact Fin.elim0 i | succ n ih =>
    rw [ratSum_allF2Vecs_succ]; cases i using Fin.cases with
    | zero => cases j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j' =>
          have hz : ∀ b, ratSum (allF2Vecs n)
              (fun x => bernWeight p x * (bitCentered p b * bitCentered p (x j'))) = 0 := fun b => by
            have hc : ratSum (allF2Vecs n) (fun x => bernWeight p x * (bitCentered p b * bitCentered p (x j'))) =
                bitCentered p b * ratSum (allF2Vecs n) (fun x => bernWeight p x * bitCentered p (x j')) := by
              rw [ratSum_mul_left]; exact ratSum_congr fun x _ => by ring
            rw [hc, bernCol_coord_mean_zero, mul_zero]
          dsimp only [Fin.cases_zero, Fin.cases_succ]
          rw [ratSum_bernWeight_bit n p false _, ratSum_bernWeight_bit n p true _, hz false, hz true]; ring
    | succ i' => cases j using Fin.cases with
      | zero =>
          have hz : ∀ b, ratSum (allF2Vecs n)
              (fun x => bernWeight p x * (bitCentered p (x i') * bitCentered p b)) = 0 := fun b => by
            have hc : ratSum (allF2Vecs n) (fun x => bernWeight p x * (bitCentered p (x i') * bitCentered p b)) =
                bitCentered p b * ratSum (allF2Vecs n) (fun x => bernWeight p x * bitCentered p (x i')) := by
              rw [ratSum_mul_left]; exact ratSum_congr fun x _ => by ring
            rw [hc, bernCol_coord_mean_zero, mul_zero]
          dsimp only [Fin.cases_zero, Fin.cases_succ]
          rw [ratSum_bernWeight_bit n p false _, ratSum_bernWeight_bit n p true _, hz false, hz true]; ring
      | succ j' =>
          dsimp only [Fin.cases_succ]
          rw [ratSum_bernWeight_bit n p false _, ratSum_bernWeight_bit n p true _,
            ih fun h => hij (congrArg Fin.succ h)]; ring

/-- Exact second moment `𝔼[(wt(X) - n p)^2] = n p (1 - p)` under `Bern(p)^n`. -/
theorem bernCol_centered_weight_sq_expect (n : Nat) (p : ℚ) :
    ratSum (allF2Vecs n) (fun x =>
      bernWeight p x * ((hammingWeight x : ℚ) - (n : ℚ) * p) ^ 2) = (n : ℚ) * p * (1 - p) := by
  have hwt : ∀ (k : Nat) (x : F2Vec k),
      (hammingWeight x : ℚ) = ratSum (List.finRange k) (fun i => if x i then (1 : ℚ) else 0) := by
    intro k
    induction k with
    | zero => intro x; simp [hammingWeight]
    | succ k ih =>
        intro x
        have hfin : (Fin.cases (x 0) (fun i => x i.succ) : F2Vec (k + 1)) = x := by
          funext i; cases i using Fin.cases <;> rfl
        have hcases := hammingWeight_cases (x 0) (fun i => x i.succ)
        rw [hfin] at hcases
        rw [hcases, Nat.cast_add, ih (fun i => x i.succ), ratSum_finRange_succ]
        cases x 0 <;> simp
  have hsum_eq : ∀ x : F2Vec n,
      (hammingWeight x : ℚ) - (n : ℚ) * p = ratSum (List.finRange n) (fun i => bitCentered p (x i)) := by
    intro x
    rw [hwt n x]
    dsimp only [bitCentered]
    simp only [ratSum_sub, ratSum_const, List.length_finRange]
  have hexp :
      ratSum (allF2Vecs n) (fun x => bernWeight p x * ((hammingWeight x : ℚ) - (n : ℚ) * p) ^ 2) =
        ratSum (List.finRange n) (fun i => ratSum (List.finRange n) (fun j =>
          ratSum (allF2Vecs n) (fun x => bernWeight p x * (bitCentered p (x i) * bitCentered p (x j))))) := by
    have hpt :
        ratSum (allF2Vecs n) (fun x => bernWeight p x * ((hammingWeight x : ℚ) - (n : ℚ) * p) ^ 2) =
          ratSum (allF2Vecs n) (fun x => ratSum (List.finRange n) (fun i =>
            ratSum (List.finRange n) (fun j =>
              bernWeight p x * (bitCentered p (x i) * bitCentered p (x j))))) :=
      ratSum_congr fun x _ => by
        rw [hsum_eq x, sq, ratSum_mul_right, ratSum_mul_left]
        exact ratSum_congr fun i _ => by rw [← mul_assoc, ratSum_mul_left]; exact ratSum_congr fun j _ => by ring
    rw [hpt, ratSum_comm]
    exact ratSum_congr fun i _ => ratSum_comm _ _ _
  rw [hexp]
  have huniq : ∀ (l : List (Fin n)) (i : Fin n), i ∈ l → l.Nodup →
      ratSum l (fun j => if j = i then p * (1 - p) else 0) = p * (1 - p) := by
    intro l i hm hnd
    induction l with
    | nil => cases hm
    | cons a l ih =>
        simp only [ratSum_cons]
        rcases List.mem_cons.mp hm with rfl | hmem
        · have hnot : i ∉ l := (List.nodup_cons.mp hnd).1
          have h0 : ratSum l (fun j => if j = i then p * (1 - p) else 0) = 0 := by
            rw [ratSum_congr (g := fun _ => 0) (fun j hj => by
                have hne : j ≠ i := fun heq => hnot (heq ▸ hj)
                simp [hne]), ratSum_const, mul_zero]
          simp [h0]
        · simp only [show a ≠ i from fun heq => (List.nodup_cons.mp hnd).1 (heq ▸ hmem), ↓reduceIte, zero_add]
          exact ih hmem (List.nodup_cons.mp hnd).2
  have hinner : ∀ i : Fin n,
      ratSum (List.finRange n) (fun j =>
        ratSum (allF2Vecs n) (fun x => bernWeight p x * (bitCentered p (x i) * bitCentered p (x j)))) =
        p * (1 - p) := fun i => by
    rw [← huniq (List.finRange n) i (List.mem_finRange i) (List.nodup_finRange n)]
    refine ratSum_congr fun j _ => ?_
    by_cases hji : j = i
    · subst hji; simp only [↓reduceIte, ← sq]; exact bernCol_coord_sq_expect n p j
    · simp only [hji, ↓reduceIte]; exact bernCol_distinct_coords_cov_zero n p (fun h => hji h.symm)
  rw [ratSum_congr fun i _ => hinner i, ratSum_const, List.length_finRange]; ring

/-- Polynomial over `ℚ` represented by a degree bound and coefficient map. -/
structure PolyF where
  -- Degree upper bound.
  deg : Nat
  -- Coefficient sequence (entries beyond `deg` are ignored).
  coeff : Nat → ℚ

/-- Canonical truncated coefficient of `P : PolyF` (`0` above `P.deg`). -/
def PolyF.c (P : PolyF) (k : Nat) : ℚ :=
  if k ≤ P.deg then P.coeff k else 0

/-- Coefficient-wise equivalence of polynomials. -/
def PolyEq (P Q : PolyF) : Prop :=
  ∀ k : Nat, P.c k = Q.c k

/-- Evaluate `P : PolyF` at `x : ℚ`. -/
def PolyF.eval (P : PolyF) (x : ℚ) : ℚ :=
  ratSum (List.range (P.deg + 1)) fun k => P.c k * x ^ k

/-- Formal derivative of `P : PolyF`. -/
def PolyF.deriv (P : PolyF) : PolyF where
  deg := P.deg
  coeff k := ((k + 1 : Nat) : ℚ) * P.c (k + 1)

/-- Formal integral `∫₀¹ P(θ) dθ` of `P : PolyF`. -/
def PolyF.int01 (P : PolyF) : ℚ :=
  ratSum (List.range (P.deg + 1)) fun k => P.c k / ((k + 1 : Nat) : ℚ)

/-- Constant polynomial. -/
def PolyF.const (a : ℚ) : PolyF where
  deg := 0
  coeff _ := a

/-- Linear polynomial `a + b * X`. -/
def PolyF.lin (a b : ℚ) : PolyF where
  deg := 1
  coeff k := if k = 0 then a else b

/-- Polynomial addition. -/
def PolyF.add (P Q : PolyF) : PolyF where
  deg := max P.deg Q.deg
  coeff k := P.c k + Q.c k

/-- Polynomial subtraction. -/
def PolyF.sub (P Q : PolyF) : PolyF where
  deg := max P.deg Q.deg
  coeff k := P.c k - Q.c k

/-- Scalar multiplication of a polynomial. -/
def PolyF.smul (c : ℚ) (P : PolyF) : PolyF where
  deg := P.deg
  coeff k := c * P.c k

/-- Polynomial multiplication. -/
def PolyF.mul (P Q : PolyF) : PolyF where
  deg := P.deg + Q.deg
  coeff r := ratSum (List.range (r + 1)) fun i => P.c i * Q.c (r - i)

/-- Shift multiplication by `X`: `(X * P)(θ) = θ * P(θ)`. -/
def PolyF.mulX (P : PolyF) : PolyF where
  deg := P.deg + 1
  coeff k := if k = 0 then 0 else P.c (k - 1)

/-- Polynomial power `P ^ k`. -/
def PolyF.pow (P : PolyF) : Nat → PolyF
  | 0 => PolyF.const 1
  | k + 1 => PolyF.mul P (PolyF.pow P k)

/-- Decomposition of `List.range (a + b)` into prefix `0 .. a-1` and shifted suffix `a .. a+b-1`. -/
theorem list_range_add (a b : Nat) :
    List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
  induction b with
  | zero => simp
  | succ b ih =>
      rw [← Nat.add_assoc, List.range_succ, ih, List.range_succ, List.map_append,
        List.map_cons, List.map_nil, List.append_assoc]

/-- Front decomposition `List.range (m + 1) = 0 :: (List.range m).map Nat.succ`. -/
theorem list_range_succ_front (m : Nat) :
    List.range (m + 1) = 0 :: (List.range m).map Nat.succ := by
  rw [Nat.add_comm m 1, list_range_add 1 m]
  simp only [List.range_one, List.singleton_append, List.cons.injEq, true_and]
  exact List.map_congr_left fun k _ => Nat.add_comm 1 k

/-- Split the last term off `ratSum (List.range (n + 1)) f`. -/
theorem ratSum_range_succ (n : Nat) (f : Nat → ℚ) :
    ratSum (List.range (n + 1)) f = ratSum (List.range n) f + f n := by
  rw [List.range_succ, ratSum_append, ratSum_cons, ratSum_nil, add_zero]

/-- Extending a range sum by vanishing terms leaves the sum unchanged. -/
theorem ratSum_range_extend (n m : Nat) (hnm : n ≤ m) (f : Nat → ℚ)
    (hz : ∀ k, n ≤ k → f k = 0) :
    ratSum (List.range n) f = ratSum (List.range m) f := by
  have hdiff : List.range m = List.range n ++ (List.range (m - n)).map (n + ·) := by
    have heq := list_range_add n (m - n)
    have hsum : n + (m - n) = m := by omega
    rwa [hsum] at heq
  rw [hdiff, ratSum_append, ratSum_map]
  have h0 : ratSum (List.range (m - n)) (fun k => f (n + k)) = 0 := by
    rw [ratSum_congr (fun k _ => hz (n + k) (Nat.le_add_right n k)), ratSum_const, mul_zero]
  rw [h0, add_zero]

/-- Coefficient extraction for `PolyF.c` vanishes above `deg`. -/
theorem PolyF.c_eq_zero_of_gt {P : PolyF} {k : Nat} (hk : P.deg < k) : P.c k = 0 := by
  dsimp only [PolyF.c]; simp [show ¬(k ≤ P.deg) from by omega]

/-- `PolyF.deriv.c` satisfies the exact shifted-derivative coefficient law at all degrees. -/
@[simp] theorem PolyF.c_deriv (P : PolyF) (k : Nat) :
    P.deriv.c k = ((k + 1 : Nat) : ℚ) * P.c (k + 1) := by
  dsimp only [PolyF.deriv, PolyF.c]
  split
  · rfl
  · simp [show ¬(k + 1 ≤ P.deg) from by omega]

/-- `PolyF.add.c` is exact pointwise addition at every degree. -/
@[simp] theorem PolyF.c_add (P Q : PolyF) (k : Nat) : (P.add Q).c k = P.c k + Q.c k := by
  dsimp only [PolyF.add, PolyF.c]; by_cases hk : k ≤ max P.deg Q.deg
  · simp [hk]
  · simp [hk, show ¬(k ≤ P.deg) from by omega, show ¬(k ≤ Q.deg) from by omega]

/-- `PolyF.sub.c` is exact pointwise subtraction at every degree. -/
@[simp] theorem PolyF.c_sub (P Q : PolyF) (k : Nat) : (P.sub Q).c k = P.c k - Q.c k := by
  dsimp only [PolyF.sub, PolyF.c]; by_cases hk : k ≤ max P.deg Q.deg
  · simp [hk]
  · simp [hk, show ¬(k ≤ P.deg) from by omega, show ¬(k ≤ Q.deg) from by omega]

/-- `PolyF.smul.c` is exact scalar scaling at every degree. -/
@[simp] theorem PolyF.c_smul (a : ℚ) (P : PolyF) (k : Nat) : (P.smul a).c k = a * P.c k := by
  dsimp only [PolyF.smul, PolyF.c]; by_cases hk : k ≤ P.deg <;> simp [hk]

/-- `PolyF.mul.c` is the Cauchy convolution at every degree. -/
@[simp] theorem PolyF.c_mul (P Q : PolyF) (r : Nat) :
    (P.mul Q).c r = ratSum (List.range (r + 1)) fun i => P.c i * Q.c (r - i) := by
  have heq : (P.mul Q).c r =
      if r ≤ P.deg + Q.deg then ratSum (List.range (r + 1)) fun i => P.c i * Q.c (r - i) else 0 := rfl
  rw [heq]; by_cases hr : r ≤ P.deg + Q.deg
  · simp [hr]
  · simp only [hr, ↓reduceIte]; symm
    have h0 : ratSum (List.range (r + 1)) (fun i => P.c i * Q.c (r - i)) =
        ratSum (List.range (r + 1)) (fun _ => (0 : ℚ)) := ratSum_congr fun i _ => by
      by_cases hip : i ≤ P.deg
      · rw [PolyF.c_eq_zero_of_gt (by omega : Q.deg < r - i), mul_zero]
      · rw [PolyF.c_eq_zero_of_gt (by omega : P.deg < i), zero_mul]
    rw [h0, ratSum_const, mul_zero]

/-- `PolyF.mulX.c` shifts coefficients up by `1` at every degree. -/
@[simp] theorem PolyF.c_mulX (P : PolyF) (k : Nat) : P.mulX.c k = if k = 0 then 0 else P.c (k - 1) := by
  have heq : P.mulX.c k = if k ≤ P.deg + 1 then (if k = 0 then 0 else P.c (k - 1)) else 0 := rfl
  rw [heq]; by_cases hk : k ≤ P.deg + 1
  · simp [hk]
  · simp only [hk, ↓reduceIte]; by_cases hk0 : k = 0
    · simp [hk0]
    · simp [hk0, PolyF.c_eq_zero_of_gt (by omega : P.deg < k - 1)]

@[simp] private theorem PolyF.c_const (a : ℚ) (k : Nat) : (PolyF.const a).c k = if k = 0 then a else 0 := by
  dsimp [PolyF.const, PolyF.c]; cases k <;> simp

@[simp] private theorem PolyF.c_lin (a b : ℚ) (k : Nat) :
    (PolyF.lin a b).c k = if k = 0 then a else if k = 1 then b else 0 := by
  dsimp [PolyF.lin, PolyF.c]; rcases k with _ | _ | _ <;> simp

private theorem PolyF.c_mul_0 (P Q : PolyF) : (P.mul Q).c 0 = P.c 0 * Q.c 0 := by simp

private theorem PolyF.c_mul_1 (P Q : PolyF) : (P.mul Q).c 1 = P.c 0 * Q.c 1 + P.c 1 * Q.c 0 := by
  rw [PolyF.c_mul, show List.range 2 = [0, 1] from rfl, ratSum_cons, ratSum_cons, ratSum_nil]; ring

private theorem PolyF.c_mul_2 (P Q : PolyF) :
    (P.mul Q).c 2 = P.c 0 * Q.c 2 + P.c 1 * Q.c 1 + P.c 2 * Q.c 0 := by
  rw [PolyF.c_mul, show List.range 3 = [0, 1, 2] from rfl, ratSum_cons, ratSum_cons, ratSum_cons, ratSum_nil]; ring

/-- `PolyEq` preserves `PolyF.eval`. -/
theorem PolyEq.eval {P Q : PolyF} (h : PolyEq P Q) (x : ℚ) : P.eval x = Q.eval x := by
  dsimp only [PolyF.eval]; let M := max P.deg Q.deg
  rw [ratSum_range_extend (P.deg + 1) (M + 1) (by omega) _ (fun k hk => by
        rw [PolyF.c_eq_zero_of_gt (by omega), zero_mul]),
    ratSum_range_extend (Q.deg + 1) (M + 1) (by omega) _ (fun k hk => by
        rw [PolyF.c_eq_zero_of_gt (by omega), zero_mul])]
  exact ratSum_congr fun k _ => by rw [h k]

/-- `PolyEq` preserves `PolyF.int01`. -/
theorem PolyEq.int01 {P Q : PolyF} (h : PolyEq P Q) : P.int01 = Q.int01 := by
  dsimp only [PolyF.int01]; let M := max P.deg Q.deg
  rw [ratSum_range_extend (P.deg + 1) (M + 1) (by omega) _ (fun k hk => by
        rw [PolyF.c_eq_zero_of_gt (by omega), zero_div]),
    ratSum_range_extend (Q.deg + 1) (M + 1) (by omega) _ (fun k hk => by
        rw [PolyF.c_eq_zero_of_gt (by omega), zero_div])]
  exact ratSum_congr fun k _ => by rw [h k]

/-- `PolyEq` is a congruence for `PolyF.deriv`. -/
theorem PolyEq.deriv {P Q : PolyF} (h : PolyEq P Q) : PolyEq P.deriv Q.deriv := fun k => by simp [h (k + 1)]

/-- `PolyEq` congruence for addition. -/
theorem PolyEq.add {P₁ P₂ Q₁ Q₂ : PolyF} (h₁ : PolyEq P₁ Q₁) (h₂ : PolyEq P₂ Q₂) :
    PolyEq (P₁.add P₂) (Q₁.add Q₂) := fun k => by simp [h₁ k, h₂ k]

/-- `PolyEq` congruence for subtraction. -/
theorem PolyEq.sub {P₁ P₂ Q₁ Q₂ : PolyF} (h₁ : PolyEq P₁ Q₁) (h₂ : PolyEq P₂ Q₂) :
    PolyEq (P₁.sub P₂) (Q₁.sub Q₂) := fun k => by simp [h₁ k, h₂ k]

/-- `PolyEq` congruence for scalar multiplication. -/
theorem PolyEq.smul (a : ℚ) {P Q : PolyF} (h : PolyEq P Q) : PolyEq (P.smul a) (Q.smul a) :=
  fun k => by simp [h k]

/-- `PolyEq` congruence for multiplication. -/
theorem PolyEq.mul {P₁ P₂ Q₁ Q₂ : PolyF} (h₁ : PolyEq P₁ Q₁) (h₂ : PolyEq P₂ Q₂) :
    PolyEq (P₁.mul P₂) (Q₁.mul Q₂) :=
  fun r => by simp only [PolyF.c_mul]; exact ratSum_congr fun i _ => by rw [h₁ i, h₂ (r - i)]

/-- Evaluation of polynomial sum equals sum of evaluations. -/
theorem PolyF.eval_add (P Q : PolyF) (x : ℚ) : (P.add Q).eval x = P.eval x + Q.eval x := by
  dsimp only [PolyF.eval]; let M := max P.deg Q.deg
  rw [show (P.add Q).deg + 1 = M + 1 from rfl,
    ratSum_range_extend (P.deg + 1) (M + 1) (by omega) _ (fun k hk => by
      rw [PolyF.c_eq_zero_of_gt (by omega), zero_mul]),
    ratSum_range_extend (Q.deg + 1) (M + 1) (by omega) _ (fun k hk => by
      rw [PolyF.c_eq_zero_of_gt (by omega), zero_mul]),
    ← ratSum_add]
  exact ratSum_congr fun k _ => by simp [add_mul]

/-- Evaluation of polynomial difference equals difference of evaluations. -/
theorem PolyF.eval_sub (P Q : PolyF) (x : ℚ) : (P.sub Q).eval x = P.eval x - Q.eval x := by
  dsimp only [PolyF.eval]; let M := max P.deg Q.deg
  rw [show (P.sub Q).deg + 1 = M + 1 from rfl,
    ratSum_range_extend (P.deg + 1) (M + 1) (by omega) _ (fun k hk => by
      rw [PolyF.c_eq_zero_of_gt (by omega), zero_mul]),
    ratSum_range_extend (Q.deg + 1) (M + 1) (by omega) _ (fun k hk => by
      rw [PolyF.c_eq_zero_of_gt (by omega), zero_mul]),
    ← ratSum_sub]
  exact ratSum_congr fun k _ => by simp [sub_mul]

/-- Evaluation of scalar multiple. -/
theorem PolyF.eval_smul (a : ℚ) (P : PolyF) (x : ℚ) : (P.smul a).eval x = a * P.eval x := by
  dsimp only [PolyF.eval]; rw [ratSum_mul_left]; exact ratSum_congr fun k _ => by simp [mul_assoc]

/-- Integral `int01` is additive. -/
theorem PolyF.int01_add (P Q : PolyF) : (P.add Q).int01 = P.int01 + Q.int01 := by
  dsimp only [PolyF.int01]; let M := max P.deg Q.deg
  rw [show (P.add Q).deg + 1 = M + 1 from rfl,
    ratSum_range_extend (P.deg + 1) (M + 1) (by omega) _ (fun k hk => by
      rw [PolyF.c_eq_zero_of_gt (by omega), zero_div]),
    ratSum_range_extend (Q.deg + 1) (M + 1) (by omega) _ (fun k hk => by
      rw [PolyF.c_eq_zero_of_gt (by omega), zero_div]),
    ← ratSum_add]
  exact ratSum_congr fun k _ => by simp [add_div]

/-- Integral `int01` is subtractive. -/
theorem PolyF.int01_sub (P Q : PolyF) : (P.sub Q).int01 = P.int01 - Q.int01 := by
  dsimp only [PolyF.int01]; let M := max P.deg Q.deg
  rw [show (P.sub Q).deg + 1 = M + 1 from rfl,
    ratSum_range_extend (P.deg + 1) (M + 1) (by omega) _ (fun k hk => by
      rw [PolyF.c_eq_zero_of_gt (by omega), zero_div]),
    ratSum_range_extend (Q.deg + 1) (M + 1) (by omega) _ (fun k hk => by
      rw [PolyF.c_eq_zero_of_gt (by omega), zero_div]),
    ← ratSum_sub]
  exact ratSum_congr fun k _ => by simp [sub_div]

/-- Integral `int01` pulls out scalar multiples. -/
theorem PolyF.int01_smul (a : ℚ) (P : PolyF) : (P.smul a).int01 = a * P.int01 := by
  dsimp only [PolyF.int01]; rw [ratSum_mul_left]; exact ratSum_congr fun k _ => by simp [mul_div_assoc]

/-- `PolyF.eval` turns multiplication into product of evaluations. -/
theorem PolyF.eval_mul (P Q : PolyF) (x : ℚ) : (P.mul Q).eval x = P.eval x * Q.eval x := by
  dsimp only [PolyF.eval]
  let F := fun i => P.c i * x ^ i
  let G := fun j => Q.c j * x ^ j
  let N := P.deg + Q.deg + 1
  have hlhs :
      ratSum (List.range ((P.mul Q).deg + 1)) (fun r => (P.mul Q).c r * x ^ r) =
        ratSum (List.range N) (fun r => ratSum (List.range (r + 1)) (fun i => F i * G (r - i))) :=
    ratSum_congr fun r _ => by
      rw [PolyF.c_mul, ratSum_mul_right]
      exact ratSum_congr fun i hi => by
        have hir : i ≤ r := Nat.lt_succ_iff.mp (List.mem_range.mp hi)
        dsimp only [F, G]
        calc P.c i * Q.c (r - i) * x ^ r = P.c i * Q.c (r - i) * (x ^ i * x ^ (r - i)) := by
              rw [← pow_add, Nat.add_sub_cancel' hir]
          _ = P.c i * x ^ i * (Q.c (r - i) * x ^ (r - i)) := by ring
  have hzeroF : ∀ i, P.deg + 1 ≤ i → F i = 0 := fun i hi => by
    dsimp only [F]; rw [PolyF.c_eq_zero_of_gt (by omega), zero_mul]
  have hzeroG : ∀ j, Q.deg + 1 ≤ j → G j = 0 := fun j hj => by
    dsimp only [G]; rw [PolyF.c_eq_zero_of_gt (by omega), zero_mul]
  have hrhs_pad :
      ratSum (List.range (P.deg + 1)) F * ratSum (List.range (Q.deg + 1)) G =
        ratSum (List.range N) (fun i => ratSum (List.range N) (fun j =>
          if i + j ≤ P.deg + Q.deg then F i * G j else 0)) := by
    rw [ratSum_mul_right, ratSum_congr fun i _ => ratSum_mul_left _ (F i) G,
      ratSum_range_extend (P.deg + 1) N (by omega) _ fun i hi => by
        rw [ratSum_congr fun j _ => by rw [hzeroF i hi, zero_mul], ratSum_const, mul_zero]]
    refine ratSum_congr fun i _ => ?_
    rw [ratSum_range_extend (Q.deg + 1) N (by omega) _ fun j hj => by rw [hzeroG j hj, mul_zero]]
    refine ratSum_congr fun j _ => ?_
    by_cases hij : i + j ≤ P.deg + Q.deg
    · simp [hij]
    · simp only [hij, ↓reduceIte]
      by_cases hip : i ≤ P.deg
      · rw [hzeroG j (by omega), mul_zero]
      · rw [hzeroF i (by omega), zero_mul]
  have hrow : ∀ i ∈ List.range N,
      ratSum (List.range N) (fun j => if i + j ≤ P.deg + Q.deg then F i * G j else 0) =
        ratSum (List.range N) (fun r => if i ≤ r then F i * G (r - i) else 0) := by
    intro i hi
    have hiN : i < N := List.mem_range.mp hi
    have hsuf : ratSum (List.range N) (fun r => if i ≤ r then F i * G (r - i) else 0) =
        ratSum (List.range (N - i)) (fun j => F i * G j) := by
      have hsp : List.range N = List.range i ++ (List.range (N - i)).map (i + ·) := by
        have h := list_range_add i (N - i); rwa [show i + (N - i) = N from by omega] at h
      rw [hsp, ratSum_append, ratSum_map,
        ratSum_congr (g := fun _ => 0) (fun r hr => by
          have hrlt : r < i := List.mem_range.mp hr
          simp [show ¬(i ≤ r) from by omega]),
        ratSum_const, mul_zero, zero_add]
      exact ratSum_congr fun j _ => by simp [Nat.le_add_right]
    rw [hsuf, ← ratSum_range_extend (N - i) N (by omega) _ fun j hj => by
        dsimp [N] at hj
        have hnot : ¬ (i + j ≤ P.deg + Q.deg) := by omega
        simp [hnot]]
    exact ratSum_congr fun j hj => by
      have hiff : i + j ≤ P.deg + Q.deg ↔ j < N - i := by dsimp [N]; omega
      by_cases hc : j < N - i
      · simp [hc, hiff.mpr hc]
      · exact absurd (List.mem_range.mp hj) hc
  rw [hlhs, hrhs_pad, ratSum_congr hrow, ratSum_comm]
  refine ratSum_congr fun r hr => ?_
  have hrN : r < N := List.mem_range.mp hr
  rw [← ratSum_range_extend (r + 1) N (by omega) _ fun k hk => by
    have hnot : ¬ (k ≤ r) := by omega
    simp [hnot]]
  exact ratSum_congr fun i hi => by
    have hle : i ≤ r := Nat.lt_succ_iff.mp (List.mem_range.mp hi)
    simp [hle]

/-- Product rule for formal polynomial derivative up to `PolyEq`. -/
theorem PolyF.deriv_mul (P Q : PolyF) :
    PolyEq (P.mul Q).deriv ((P.deriv.mul Q).add (P.mul Q.deriv)) := by
  intro k
  have h1 : ratSum (List.range (k + 1)) (fun i => P.deriv.c i * Q.c (k - i)) =
      ratSum (List.range (k + 2)) (fun j => (j : ℚ) * P.c j * Q.c (k + 1 - j)) := by
    rw [list_range_succ_front (k + 1), ratSum_cons, ratSum_map]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    exact ratSum_congr fun i _ => by simp only [PolyF.c_deriv, Nat.succ_sub_succ_eq_sub]
  have h2 : ratSum (List.range (k + 1)) (fun i => P.c i * Q.deriv.c (k - i)) =
      ratSum (List.range (k + 2)) (fun i => ((k + 1 - i : Nat) : ℚ) * P.c i * Q.c (k + 1 - i)) := by
    rw [ratSum_range_succ (k + 1)]
    have hlast : ((k + 1 - (k + 1) : Nat) : ℚ) * P.c (k + 1) * Q.c (k + 1 - (k + 1)) = 0 := by simp
    rw [hlast, add_zero]
    exact ratSum_congr fun i hi => by
      have hik : i ≤ k := Nat.lt_succ_iff.mp (List.mem_range.mp hi)
      rw [show k + 1 - i = (k - i) + 1 from by omega, PolyF.c_deriv]; push_cast; ring
  rw [PolyF.c_deriv, PolyF.c_mul, PolyF.c_add, PolyF.c_mul, PolyF.c_mul, h1, h2, ← ratSum_add, ratSum_mul_left]
  refine ratSum_congr fun i hi => ?_
  have hi' : i ≤ k + 1 := Nat.lt_succ_iff.mp (List.mem_range.mp hi)
  have hnat : ((k + 1 : Nat) : ℚ) = (i : ℚ) + ((k + 1 - i : Nat) : ℚ) := by
    conv_lhs => rw [← show i + (k + 1 - i) = k + 1 from by omega, Nat.cast_add]
  rw [hnat]; ring

/-- Algebraic Taylor remainder on `[0, 1]` for every `P : PolyF`:
`P(1) - P(0) - P'(0) = ∫₀¹ (1 - θ) * P''(θ) dθ`. -/
theorem polyF_taylor_remainder (P : PolyF) :
    P.eval 1 - P.eval 0 - P.deriv.eval 0 =
      (PolyF.mul (PolyF.lin 1 (-1)) P.deriv.deriv).int01 := by
  have heval1 : P.eval 1 = ratSum (List.range (P.deg + 1)) P.c :=
    ratSum_congr fun k _ => by simp
  have heval0 : P.eval 0 = P.c 0 := by
    dsimp only [PolyF.eval]
    rw [← ratSum_range_extend 1 (P.deg + 1) (by omega) _ fun k hk => by simp [zero_pow (by omega : k ≠ 0)]]
    simp
  have hderiv0 : P.deriv.eval 0 = P.c 1 := by
    dsimp only [PolyF.eval]
    rw [← ratSum_range_extend 1 (P.deriv.deg + 1) (by omega) _ fun k hk => by simp [zero_pow (by omega : k ≠ 0)]]
    simp
  have hint : (PolyF.mul (PolyF.lin 1 (-1)) P.deriv.deriv).int01 =
      ratSum (List.range (P.deg + 1)) (fun k => if 2 ≤ k then P.c k else 0) := by
    have heq_mul : PolyEq (PolyF.mul (PolyF.lin 1 (-1)) P.deriv.deriv)
        (PolyF.sub P.deriv.deriv P.deriv.deriv.mulX) := by
      intro k; simp only [PolyF.c_mul, PolyF.c_sub, PolyF.c_mulX]
      cases k with
      | zero => simp [PolyF.lin, PolyF.c]
      | succ k =>
          rw [← ratSum_range_extend 2 (k + 2) (by omega) _ fun i hi => by
              rw [PolyF.c_eq_zero_of_gt (by dsimp [PolyF.lin]; omega), zero_mul],
            show List.range 2 = [0, 1] from rfl, ratSum_cons, ratSum_cons, ratSum_nil, add_zero,
            PolyF.c_lin, PolyF.c_lin]
          simp [show k + 1 ≠ 0 from by omega]; ring
    rw [heq_mul.int01, PolyF.int01_sub]
    dsimp only [PolyF.int01]
    have hsplit_x : ratSum (List.range (P.deg + 2)) (fun k => P.deriv.deriv.mulX.c k / ((k + 1 : Nat) : ℚ)) =
        ratSum (List.range (P.deg + 1)) (fun k => P.deriv.deriv.c k / ((k + 2 : Nat) : ℚ)) := by
      rw [list_range_succ_front (P.deg + 1), ratSum_cons, ratSum_map]
      simp only [PolyF.c_mulX, ↓reduceIte, zero_div, zero_add]
      exact ratSum_congr fun k _ => by simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]
    change _ - ratSum (List.range (P.deg + 2)) _ = _
    rw [hsplit_x, show P.deriv.deriv.deg = P.deg from rfl, ← ratSum_sub]
    have hterm : ratSum (List.range (P.deg + 1)) (fun k =>
          P.deriv.deriv.c k / ((k + 1 : Nat) : ℚ) - P.deriv.deriv.c k / ((k + 2 : Nat) : ℚ)) =
        ratSum (List.range (P.deg + 1)) (fun k => P.c (k + 2)) :=
      ratSum_congr fun k _ => by
        simp only [PolyF.c_deriv]
        have hk1 : (k : ℚ) + 1 ≠ 0 := by exact_mod_cast (by omega : k + 1 ≠ 0)
        have hk2 : (k : ℚ) + 2 ≠ 0 := by exact_mod_cast (by omega : k + 2 ≠ 0)
        push_cast; rw [show (k : ℚ) + 1 + 1 = (k : ℚ) + 2 from by ring]; field_simp; ring
    rw [hterm]
    have hshift : ∀ n, ratSum (List.range n) (fun k => P.c (k + 2)) =
        ratSum (List.range (n + 2)) (fun k => if 2 ≤ k then P.c k else 0) := by
      intro n; induction n with
      | zero => rw [show List.range 2 = [0, 1] from rfl]; simp
      | succ n ihn =>
          rw [ratSum_range_succ, ihn, show n + 1 + 2 = (n + 2) + 1 from by omega, ratSum_range_succ (n + 2)]
          simp [show 2 ≤ n + 2 from by omega]
    cases hd : P.deg with
    | zero => simp [PolyF.c_eq_zero_of_gt (by omega : P.deg < 2)]
    | succ d => cases d with
      | zero =>
          simp only [Nat.zero_add, List.range_succ, List.range_zero, List.nil_append, ratSum_cons,
            ratSum_nil, add_zero]
          simp [PolyF.c_eq_zero_of_gt (by omega : P.deg < 2), PolyF.c_eq_zero_of_gt (by omega : P.deg < 3)]
      | succ d =>
          rw [← ratSum_range_extend (d + 1) (d + 3) (by omega) (fun k => P.c (k + 2))
            fun k hk => PolyF.c_eq_zero_of_gt (by omega)]
          exact hshift (d + 1)
  rw [heval1, heval0, hderiv0, hint]
  cases hd : P.deg with
  | zero => simp [PolyF.c_eq_zero_of_gt (by omega : P.deg < 1)]
  | succ d =>
      have hr : List.range (d + 2) = 0 :: 1 :: (List.range d).map (2 + ·) := by
        rw [list_range_succ_front (d + 1), list_range_succ_front d, List.map_cons, List.map_map]
        simp only [Function.comp_def]
        congr 2; exact List.map_congr_left fun k _ => by omega
      rw [hr, ratSum_cons, ratSum_cons, ratSum_map, ratSum_cons, ratSum_cons, ratSum_map]
      simp only [show ¬(2 ≤ 0) from by omega, show ¬(2 ≤ 1) from by omega, ↓reduceIte]
      have htail : ratSum (List.range d) (fun k => P.c (2 + k)) =
          ratSum (List.range d) (fun k => if 2 ≤ 2 + k then P.c (2 + k) else 0) :=
        ratSum_congr fun k _ => by
          have hle : 2 ≤ 2 + k := by omega
          simp [hle]
      rw [htail]; ring

/-- Equivalence relation `PolyEq` is reflexive, symmetric, and transitive. -/
theorem PolyEq.refl (P : PolyF) : PolyEq P P := fun _ => rfl

/-- Symmetry of `PolyEq`. -/
theorem PolyEq.symm {P Q : PolyF} (h : PolyEq P Q) : PolyEq Q P := fun k => (h k).symm

/-- Transitivity of `PolyEq`. -/
theorem PolyEq.trans {P Q R : PolyF} (h₁ : PolyEq P Q) (h₂ : PolyEq Q R) : PolyEq P R :=
  fun k => (h₁ k).trans (h₂ k)

/-- Addition of polynomials commutes up to `PolyEq`. -/
theorem PolyF.add_comm_eq (P Q : PolyF) : PolyEq (P.add Q) (Q.add P) := fun k => by simp [add_comm]

/-- Left additive identity `0 + P = P` up to `PolyEq`. -/
theorem PolyF.const_zero_add (P : PolyF) : PolyEq ((PolyF.const 0).add P) P := fun k => by simp [PolyF.c_const]

/-- Multiplication distributes over addition on the left up to `PolyEq`. -/
theorem PolyF.mul_add_eq (P Q R : PolyF) : PolyEq (P.mul (Q.add R)) ((P.mul Q).add (P.mul R)) := fun r => by
  simp only [PolyF.c_mul, PolyF.c_add]; rw [← ratSum_add]; exact ratSum_congr fun i _ => by ring

/-- Multiplication distributes over subtraction on the left up to `PolyEq`. -/
theorem PolyF.mul_sub_eq (P Q R : PolyF) : PolyEq (P.mul (Q.sub R)) ((P.mul Q).sub (P.mul R)) := fun r => by
  simp only [PolyF.c_mul, PolyF.c_sub]; rw [← ratSum_sub]; exact ratSum_congr fun i _ => by ring

/-- Reversing index order `i ↦ r - i` preserves `ratSum` over `0 .. r`. -/
theorem ratSum_range_rev (r : Nat) (g : Nat → ℚ) :
    ratSum (List.range (r + 1)) (fun i => g (r - i)) = ratSum (List.range (r + 1)) g := by
  induction r with | zero => simp | succ r ih =>
    conv_lhs => rw [list_range_succ_front (r + 1), ratSum_cons, ratSum_map]
    rw [ratSum_range_succ (r + 1) g, ratSum_congr (g := fun i => g (r - i))
      (fun i _ => by rw [Nat.succ_sub_succ]), ih, Nat.sub_zero, add_comm]

/-- Multiplication commutes up to `PolyEq`. -/
theorem PolyF.mul_comm_eq (P Q : PolyF) : PolyEq (P.mul Q) (Q.mul P) := fun r => by
  simp only [PolyF.c_mul]; rw [← ratSum_range_rev r (fun j => Q.c j * P.c (r - j))]
  exact ratSum_congr fun i hi => by rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp (List.mem_range.mp hi)), mul_comm]

/-- Multiplication is associative up to `PolyEq`. -/
theorem PolyF.mul_assoc_eq (P Q R : PolyF) : PolyEq ((P.mul Q).mul R) (P.mul (Q.mul R)) := by
  intro r; simp only [PolyF.c_mul]
  have hlhs : ratSum (List.range (r + 1)) (fun s =>
        ratSum (List.range (s + 1)) (fun i => P.c i * Q.c (s - i)) * R.c (r - s)) =
      ratSum (List.range (r + 1)) (fun s =>
        ratSum (List.range (r + 1)) (fun i => if i ≤ s then P.c i * Q.c (s - i) * R.c (r - s) else 0)) :=
    ratSum_congr fun s hs => by
      have hsr : s ≤ r := Nat.lt_succ_iff.mp (List.mem_range.mp hs)
      rw [ratSum_mul_right, ← ratSum_range_extend (s + 1) (r + 1) (by omega) _
        fun i hi => by simp [show ¬(i ≤ s) from by omega]]
      exact ratSum_congr fun i hi => by simp [Nat.lt_succ_iff.mp (List.mem_range.mp hi)]
  rw [hlhs, ratSum_comm]; refine ratSum_congr fun i hi => ?_
  have hir : i ≤ r := Nat.lt_succ_iff.mp (List.mem_range.mp hi)
  have hsp : List.range (r + 1) = List.range i ++ (List.range (r + 1 - i)).map (i + ·) := by
    have h := list_range_add i (r + 1 - i); rwa [show i + (r + 1 - i) = r + 1 from by omega] at h
  rw [hsp, ratSum_append, ratSum_map,
    ratSum_congr (g := fun _ => 0) (fun s hs => by
      have hslt : s < i := List.mem_range.mp hs; simp [show ¬(i ≤ s) from by omega]),
    ratSum_const, mul_zero, zero_add, ratSum_mul_left, show r + 1 - i = (r - i) + 1 from by omega]
  exact ratSum_congr fun j _ => by simp [Nat.le_add_right i j, show r - (i + j) = (r - i) - j from by omega, mul_assoc]

/-- Right distributivity `(P + Q) * R = P * R + Q * R` up to `PolyEq`. -/
theorem PolyF.add_mul_eq (P Q R : PolyF) : PolyEq ((P.add Q).mul R) ((P.mul R).add (Q.mul R)) :=
  (PolyF.mul_comm_eq (P.add Q) R).trans
    ((PolyF.mul_add_eq R P Q).trans (PolyEq.add (PolyF.mul_comm_eq R P) (PolyF.mul_comm_eq R Q)))

/-- Left multiplication by constant `1` preserves `PolyEq`. -/
theorem PolyF.const_one_mul_eq (P : PolyF) : PolyEq ((PolyF.const 1).mul P) P := by
  intro r; rw [PolyF.c_mul, list_range_succ_front r, ratSum_cons, ratSum_map]
  have htail : ratSum (List.range r) (fun i => (PolyF.const 1).c i.succ * P.c (r - i.succ)) = 0 := by
    rw [ratSum_congr (g := fun _ => 0) (fun i _ => by simp [PolyF.c_const]), ratSum_const, mul_zero]
  rw [PolyF.c_const, htail, add_zero]; simp

/-- Scalar multiplication pulls out of polynomial multiplication up to `PolyEq`. -/
theorem PolyF.smul_mul_eq (a : ℚ) (P Q : PolyF) : PolyEq ((P.smul a).mul Q) ((P.mul Q).smul a) := by
  intro r; simp only [PolyF.c_mul, PolyF.c_smul]; rw [ratSum_mul_left]; exact ratSum_congr fun i _ => by ring

/-- Scalar multiplication commutes inside `PolyF.mul` on the right up to `PolyEq`. -/
theorem PolyF.mul_smul_eq (a : ℚ) (P Q : PolyF) : PolyEq (P.mul (Q.smul a)) ((P.mul Q).smul a) :=
  (PolyF.mul_comm_eq P (Q.smul a)).trans
    ((PolyF.smul_mul_eq a Q P).trans (PolyEq.smul a (PolyF.mul_comm_eq Q P)))

/-- Additive law for `PolyF.deriv` up to `PolyEq`. -/
theorem PolyF.deriv_add_eq (P Q : PolyF) : PolyEq (P.add Q).deriv (P.deriv.add Q.deriv) := fun k => by
  simp only [PolyF.c_deriv, PolyF.c_add]; ring

/-- Subtractive law for `PolyF.deriv` up to `PolyEq`. -/
theorem PolyF.deriv_sub_eq (P Q : PolyF) : PolyEq (P.sub Q).deriv (P.deriv.sub Q.deriv) := fun k => by
  simp only [PolyF.c_deriv, PolyF.c_sub]; ring

/-- Scalar law for `PolyF.deriv` up to `PolyEq`. -/
theorem PolyF.deriv_smul_eq (a : ℚ) (P : PolyF) : PolyEq (P.smul a).deriv (P.deriv.smul a) := fun k => by
  simp only [PolyF.c_deriv, PolyF.c_smul]; ring

/-- Derivative of a constant polynomial vanishes up to `PolyEq`. -/
theorem PolyF.deriv_const_eq (a : ℚ) : PolyEq (PolyF.const a).deriv (PolyF.const 0) := fun k => by
  simp [PolyF.c_const]

/-- Derivative of linear `a + b * X` is constant `b` up to `PolyEq`. -/
theorem PolyF.deriv_lin_eq (a b : ℚ) : PolyEq (PolyF.lin a b).deriv (PolyF.const b) := fun k => by
  cases k <;> simp [PolyF.c_const]

/-- Chain rule power law: `(P ^ k)' = k * P' * P ^ (k - 1)` up to `PolyEq`. -/
theorem PolyF.deriv_pow_eq (P : PolyF) (k : Nat) :
    PolyEq (P.pow k).deriv ((P.deriv.mul (P.pow (k - 1))).smul (k : ℚ)) := by
  induction k with
  | zero =>
      intro r
      simp only [PolyF.pow, PolyF.c_smul, Nat.cast_zero, zero_mul]
      rw [PolyF.deriv_const_eq 1 r]; simp [PolyF.c_const]
  | succ k ih =>
      simp only [PolyF.pow, Nat.succ_sub_one]
      have hprod := PolyF.deriv_mul P (P.pow k)
      cases k with
      | zero =>
          intro r
          have h1 := hprod r
          dsimp only [PolyF.pow] at h1
          have hcz : (P.mul (PolyF.const 1).deriv).c r = 0 := by
            rw [(PolyEq.mul (PolyEq.refl P) (PolyF.deriv_const_eq 1)) r, PolyF.c_mul,
              ratSum_congr (g := fun _ => 0) (fun i _ => by simp [PolyF.c_const]), ratSum_const, mul_zero]
          have h1' : ((PolyF.deriv P).mul (PolyF.const 1)).c r = (PolyF.deriv P).c r :=
            ((PolyF.mul_comm_eq _ _).trans (PolyF.const_one_mul_eq _)) r
          simp only [PolyF.pow]
          rw [h1, PolyF.c_add, h1', hcz, add_zero, PolyF.c_smul, h1']; push_cast; ring
      | succ k =>
          have hrec := PolyEq.mul (PolyEq.refl P) ih
          have hsuf := (PolyF.mul_smul_eq ((k + 1 : Nat) : ℚ) P (P.deriv.mul (P.pow k))).trans
            (PolyEq.smul ((k + 1 : Nat) : ℚ)
              ((PolyF.mul_assoc_eq P P.deriv (P.pow k)).symm.trans
                ((PolyEq.mul (PolyF.mul_comm_eq P P.deriv) (PolyEq.refl (P.pow k))).trans
                  (PolyF.mul_assoc_eq P.deriv P (P.pow k)))))
          have hmain := hprod.trans (PolyEq.add (PolyEq.refl _) (hrec.trans hsuf))
          intro r; rw [hmain r, PolyF.c_add, PolyF.c_smul, PolyF.c_smul]
          change (P.deriv.mul (P.pow (k + 1))).c r +
            ((k + 1 : Nat) : ℚ) * (P.deriv.mul (P.pow (k + 1))).c r =
              ((k + 1 + 1 : Nat) : ℚ) * (P.deriv.mul (P.pow (k + 1))).c r
          push_cast; ring

/-- Bernstein bivariate polynomial `∑_{(u, v, c)} c * θ^u * (1 - θ)^v` over `[0, 1]`. -/
abbrev BPoly := List (Nat × Nat × ℚ)

/-- Non-negativity predicate: every Bernstein term carries a non-negative scalar weight. -/
def BPoly.nonneg (B : BPoly) : Prop :=
  ∀ t ∈ B, 0 ≤ t.2.2

/-- Exact integral `∫₀¹ B(θ) dθ = ∑ c * u! * v! / (u + v + 1)!`. -/
def BPoly.int01 (B : BPoly) : ℚ :=
  ratSum B fun t =>
    t.2.2 * ((Nat.factorial t.1 * Nat.factorial t.2.1 : Nat) : ℚ) /
      (Nat.factorial (t.1 + t.2.1 + 1) : ℚ)

/-- Bernstein polynomial addition (list concatenation). -/
def BPoly.add (A B : BPoly) : BPoly := A ++ B

/-- Scalar multiple of a Bernstein polynomial. -/
def BPoly.smul (a : ℚ) (B : BPoly) : BPoly :=
  B.map fun t => (t.1, t.2.1, a * t.2.2)

/-- Product of two Bernstein polynomials. -/
def BPoly.mul (A B : BPoly) : BPoly :=
  A.flatMap fun t₁ => B.map fun t₂ => (t₁.1 + t₂.1, t₁.2.1 + t₂.2.1, t₁.2.2 * t₂.2.2)

/-- Convert a single Bernstein monomial `c * θ^u * (1 - θ)^v` into a `PolyF`. -/
def BPoly.termToPolyF (t : Nat × Nat × ℚ) : PolyF :=
  PolyF.smul t.2.2 (PolyF.mul (PolyF.pow (PolyF.lin 0 1) t.1) (PolyF.pow (PolyF.lin 1 (-1)) t.2.1))

/-- Convert a `BPoly` into a univariate `PolyF`. -/
def BPoly.toPolyF : BPoly → PolyF
  | [] => PolyF.const 0
  | t :: B => (BPoly.termToPolyF t).add (BPoly.toPolyF B)

/-- Squared linear form `(α * (1 - θ) + β * θ)^2` in Bernstein coordinates. -/
def BPoly.sqLin (α β : ℚ) : BPoly :=
  [(0, 2, α ^ 2), (1, 1, 2 * α * β), (2, 0, β ^ 2)]

/-- `BPoly.int01` is non-negative when all weights are non-negative. -/
theorem BPoly.int01_nonneg {B : BPoly} (h : B.nonneg) : 0 ≤ B.int01 :=
  ratSum_nonneg fun t ht => div_nonneg (mul_nonneg (h t ht) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

/-- `BPoly.nonneg` is closed under addition. -/
theorem BPoly.nonneg_add {A B : BPoly} (hA : A.nonneg) (hB : B.nonneg) : (A.add B).nonneg := by
  intro t ht; rcases List.mem_append.mp ht with h1 | h2; exact hA t h1; exact hB t h2

/-- `BPoly.nonneg` is closed under non-negative scalar multiplication. -/
theorem BPoly.nonneg_smul {a : ℚ} (ha : 0 ≤ a) {B : BPoly} (hB : B.nonneg) :
    (B.smul a).nonneg := by
  intro t ht; obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht; exact mul_nonneg ha (hB s hs)

/-- `BPoly.nonneg` is closed under multiplication. -/
theorem BPoly.nonneg_mul {A B : BPoly} (hA : A.nonneg) (hB : B.nonneg) :
    (A.mul B).nonneg := by
  intro t ht
  obtain ⟨t₁, ht₁, t₂, ht₂, rfl⟩ := by simpa only [BPoly.mul, List.mem_flatMap, List.mem_map] using ht
  exact mul_nonneg (hA t₁ ht₁) (hB t₂ ht₂)

/-- Fundamental 3-square positivity of `∫₀¹ (α(1-θ) + βθ)^2 * B(θ) dθ` for any `BPoly.nonneg B`. -/
theorem bpoly_int01_mul_sqLin_nonneg (α β : ℚ) {B : BPoly} (hB : B.nonneg) :
    0 ≤ (BPoly.mul (BPoly.sqLin α β) B).int01 := by
  dsimp only [BPoly.int01, BPoly.mul, BPoly.sqLin]
  rw [ratSum_flatMap, ratSum_cons, ratSum_cons, ratSum_cons, ratSum_nil, add_zero,
    ratSum_map, ratSum_map, ratSum_map]
  dsimp only; rw [← ratSum_add, ← ratSum_add]
  refine ratSum_nonneg fun t ht => ?_
  let u := t.1; let v := t.2.1; let c := t.2.2
  have hc : 0 ≤ c := hB t ht
  have hu2 : Nat.factorial (2 + u) = (u + 2) * (u + 1) * Nat.factorial u := by
    rw [show 2 + u = (u + 1) + 1 from by omega, Nat.factorial_succ, Nat.factorial_succ]; ring
  have hv2 : Nat.factorial (2 + v) = (v + 2) * (v + 1) * Nat.factorial v := by
    rw [show 2 + v = (v + 1) + 1 from by omega, Nat.factorial_succ, Nat.factorial_succ]; ring
  have hu1 : Nat.factorial (1 + u) = (u + 1) * Nat.factorial u := by rw [Nat.add_comm 1 u, Nat.factorial_succ]
  have hv1 : Nat.factorial (1 + v) = (v + 1) * Nat.factorial v := by rw [Nat.add_comm 1 v, Nat.factorial_succ]
  have hden : ((Nat.factorial (u + v + 3) : Nat) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.factorial_pos _))
  have hfact :
      (α ^ 2 * c * ((Nat.factorial (0 + u) * Nat.factorial (2 + v) : Nat) : ℚ) /
        (Nat.factorial ((0 + u) + (2 + v) + 1) : ℚ)) +
      ((2 * α * β * c * ((Nat.factorial (1 + u) * Nat.factorial (1 + v) : Nat) : ℚ) /
        (Nat.factorial ((1 + u) + (1 + v) + 1) : ℚ)) +
      (β ^ 2 * c * ((Nat.factorial (2 + u) * Nat.factorial (0 + v) : Nat) : ℚ) /
        (Nat.factorial ((2 + u) + (0 + v) + 1) : ℚ))) =
        c * ((Nat.factorial u * Nat.factorial v : Nat) : ℚ) / (Nat.factorial (u + v + 3) : ℚ) *
          ((α * ((v + 1 : Nat) : ℚ) + β * ((u + 1 : Nat) : ℚ)) ^ 2 +
            α ^ 2 * ((v + 1 : Nat) : ℚ) + β ^ 2 * ((u + 1 : Nat) : ℚ)) := by
    rw [show (0 + u) + (2 + v) + 1 = u + v + 3 from by omega,
      show (1 + u) + (1 + v) + 1 = u + v + 3 from by omega,
      show (2 + u) + (0 + v) + 1 = u + v + 3 from by omega,
      Nat.zero_add, Nat.zero_add, hu2, hv2, hu1, hv1]
    push_cast; field_simp; ring
  rw [hfact]
  exact mul_nonneg (div_nonneg (mul_nonneg hc (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
    (add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)))
      (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)))

private theorem PolyF.c_pow_X (u k : Nat) :
    (PolyF.pow (PolyF.lin 0 1) u).c k = if k = u then 1 else 0 := by
  induction u generalizing k with
  | zero => simp [PolyF.pow, PolyF.c_const]
  | succ u ih =>
      rw [PolyF.pow, PolyF.c_mul]
      cases k with
      | zero => simp [List.range_one, PolyF.c_lin]
      | succ k =>
          rw [← ratSum_range_extend 2 (k + 2) (by omega) _ fun i hi => by
              rw [PolyF.c_eq_zero_of_gt (by dsimp [PolyF.lin]; omega), zero_mul],
            show List.range 2 = [0, 1] from rfl, ratSum_cons, ratSum_cons, ratSum_nil, add_zero,
            PolyF.c_lin, PolyF.c_lin]
          simp only [↓reduceIte, Nat.one_ne_zero, zero_mul, zero_add, one_mul, Nat.sub_zero,
            Nat.add_sub_cancel, ih k]
          by_cases hku : k = u
          · simp [hku, show k + 1 = u + 1 from by omega]
          · simp [hku, show k + 1 ≠ u + 1 from by omega]

/-- Integral of `X^u * (1 - X)^v` over `[0, 1]` equals `u! * v! / (u + v + 1)!`. -/
theorem BPoly.term_int01_eq (u v : Nat) (c : ℚ) :
    (BPoly.termToPolyF (u, v, c)).int01 =
      c * ((Nat.factorial u * Nat.factorial v : Nat) : ℚ) / (Nat.factorial (u + v + 1) : ℚ) := by
  dsimp only [BPoly.termToPolyF]; rw [PolyF.int01_smul]
  have hbase : ∀ (v u : Nat),
      (PolyF.mul (PolyF.pow (PolyF.lin 0 1) u) (PolyF.pow (PolyF.lin 1 (-1)) v)).int01 =
        ((Nat.factorial u * Nat.factorial v : Nat) : ℚ) / (Nat.factorial (u + v + 1) : ℚ) := by
    intro v; induction v with
    | zero =>
        intro u
        change (PolyF.mul (PolyF.pow (PolyF.lin 0 1) u) (PolyF.const 1)).int01 = _
        rw [((PolyF.mul_comm_eq _ _).trans (PolyF.const_one_mul_eq _)).int01]
        dsimp only [PolyF.int01]
        have hdeg : (PolyF.pow (PolyF.lin 0 1) u).deg = u := by
          induction u with | zero => rfl | succ u ih =>
            change (PolyF.lin 0 1).deg + (PolyF.pow (PolyF.lin 0 1) u).deg = u + 1
            rw [ih]; dsimp [PolyF.lin]; omega
        rw [hdeg, ratSum_range_succ, ratSum_congr (g := fun _ => 0) (fun k hk => by
            simp [PolyF.c_pow_X, show k ≠ u from Nat.ne_of_lt (List.mem_range.mp hk)]),
          ratSum_const, mul_zero, zero_add, PolyF.c_pow_X]
        simp only [↓reduceIte, Nat.factorial_zero, Nat.mul_one, show u + 0 + 1 = u + 1 from by omega,
          Nat.factorial_succ]
        have hne : ((Nat.factorial u : Nat) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.factorial_pos _))
        have hu1 : ((u + 1 : Nat) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast; field_simp
    | succ v ih =>
        intro u
        let Xu := PolyF.pow (PolyF.lin 0 1) u
        let Yv := PolyF.pow (PolyF.lin 1 (-1)) v
        have hlin : PolyEq (PolyF.lin 1 (-1)) (PolyF.sub (PolyF.const 1) (PolyF.lin 0 1)) := fun k => by
          rcases k with _ | _ | k <;> simp [PolyF.c_lin, PolyF.c_const]
        have hpow1 : PolyEq (PolyF.pow (PolyF.lin 1 (-1)) (v + 1))
            (PolyF.sub Yv (PolyF.mul (PolyF.lin 0 1) Yv)) := by
          intro k
          have hr : PolyEq (((PolyF.const 1).sub (PolyF.lin 0 1)).mul Yv)
              (((PolyF.const 1).mul Yv).sub ((PolyF.lin 0 1).mul Yv)) := fun r => by
            simp only [PolyF.c_mul, PolyF.c_sub]; rw [← ratSum_sub]; exact ratSum_congr fun i _ => by ring
          rw [show PolyF.pow (PolyF.lin 1 (-1)) (v + 1) = (PolyF.lin 1 (-1)).mul Yv from rfl,
            (PolyEq.mul hlin (PolyEq.refl Yv)) k, hr k, PolyF.c_sub, (PolyF.const_one_mul_eq Yv) k, PolyF.c_sub]
        have hsplit : PolyEq (PolyF.mul Xu (PolyF.pow (PolyF.lin 1 (-1)) (v + 1)))
            (PolyF.sub (PolyF.mul Xu Yv) (PolyF.mul (PolyF.pow (PolyF.lin 0 1) (u + 1)) Yv)) :=
          (PolyEq.mul (PolyEq.refl Xu) hpow1).trans ((PolyF.mul_sub_eq _ _ _).trans
            (PolyEq.sub (PolyEq.refl _) ((PolyF.mul_assoc_eq Xu (PolyF.lin 0 1) Yv).symm.trans
              (PolyEq.mul (PolyF.mul_comm_eq Xu (PolyF.lin 0 1)) (PolyEq.refl Yv)))))
        rw [hsplit.int01, PolyF.int01_sub, ih u, ih (u + 1),
          show u + (v + 1) + 1 = (u + v + 1) + 1 from by omega,
          show u + 1 + v + 1 = (u + v + 1) + 1 from by omega,
          Nat.factorial_succ (u + v + 1), Nat.factorial_succ u, Nat.factorial_succ v]
        have hne1 : ((Nat.factorial (u + v + 1) : Nat) : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.factorial_pos _))
        have huv2 : ((u + v + 2 : Nat) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast; rw [show (u : ℚ) + (v : ℚ) + 1 + 1 = (u : ℚ) + (v : ℚ) + 2 from by ring]
        field_simp; ring
  rw [hbase v u]; ring

/-- `BPoly.toPolyF` integrates identically to `BPoly.int01`. -/
theorem BPoly.toPolyF_int01 (B : BPoly) : (BPoly.toPolyF B).int01 = B.int01 := by
  induction B with
  | nil => simp [BPoly.toPolyF, PolyF.int01, PolyF.c_const, BPoly.int01, ratSum_const]
  | cons t B ih =>
      dsimp only [BPoly.toPolyF, BPoly.int01]
      rw [PolyF.int01_add, BPoly.term_int01_eq, ih, BPoly.int01, ratSum_cons]

/-- Every `PolyF` whose integral equals a non-negative `BPoly` has non-negative `int01`. -/
theorem PolyF.int01_nonneg_of_eq_bpoly {P : PolyF} {B : BPoly} (hB : B.nonneg)
    (heq : PolyEq P B.toPolyF) : 0 ≤ P.int01 := by
  rw [heq.int01, BPoly.toPolyF_int01]; exact BPoly.int01_nonneg hB

/-- Helper `BPoly` congruence for addition with `PolyF.add`. -/
private theorem BPoly.toPolyF_add_eq (A B : BPoly) :
    PolyEq (BPoly.add A B).toPolyF (A.toPolyF.add B.toPolyF) := by
  induction A with
  | nil => exact (PolyF.const_zero_add _).symm
  | cons t A ih =>
      intro k
      change ((BPoly.termToPolyF t).add (BPoly.toPolyF (BPoly.add A B))).c k =
        (((BPoly.termToPolyF t).add (BPoly.toPolyF A)).add (BPoly.toPolyF B)).c k
      simp only [PolyF.c_add, ih k]; ring

/-- `BPoly.smul` lifts cleanly to `PolyF.smul`. -/
theorem BPoly.toPolyF_smul_eq (a : ℚ) (B : BPoly) :
    PolyEq (BPoly.toPolyF (BPoly.smul a B)) ((BPoly.toPolyF B).smul a) := by
  induction B with
  | nil => intro k; simp [BPoly.smul, BPoly.toPolyF, PolyF.c_const]
  | cons t B ih =>
      intro k
      change ((BPoly.termToPolyF (t.1, t.2.1, a * t.2.2)).add (BPoly.toPolyF (BPoly.smul a B))).c k =
        (((BPoly.termToPolyF t).add (BPoly.toPolyF B)).smul a).c k
      have ht : (BPoly.termToPolyF (t.1, t.2.1, a * t.2.2)).c k = a * (BPoly.termToPolyF t).c k := by
        simp only [BPoly.termToPolyF, PolyF.c_smul]; ring
      rw [PolyF.c_add, PolyF.c_smul, PolyF.c_add, ht, ih k, PolyF.c_smul]; ring

/-- Power addition law up to `PolyEq`. -/
theorem PolyF.pow_add_eq (P : PolyF) (a b : Nat) :
    PolyEq (P.pow (a + b)) ((P.pow a).mul (P.pow b)) := by
  induction a with
  | zero => rw [Nat.zero_add]; exact (PolyF.const_one_mul_eq (P.pow b)).symm
  | succ a ih => rw [Nat.succ_add]; exact (PolyEq.mul (PolyEq.refl P) ih).trans (PolyF.mul_assoc_eq P _ _).symm

/-- `BPoly.mul` lifts cleanly to `PolyF.mul` up to `PolyEq`. -/
theorem BPoly.toPolyF_mul_eq (A B : BPoly) :
    PolyEq (BPoly.toPolyF (A.mul B)) ((BPoly.toPolyF A).mul (BPoly.toPolyF B)) := by
  have hterm : ∀ t₁ t₂ : Nat × Nat × ℚ,
      PolyEq (BPoly.termToPolyF (t₁.1 + t₂.1, t₁.2.1 + t₂.2.1, t₁.2.2 * t₂.2.2))
        ((BPoly.termToPolyF t₁).mul (BPoly.termToPolyF t₂)) := fun ⟨u₁, v₁, c₁⟩ ⟨u₂, v₂, c₂⟩ => by
    let X1 := PolyF.pow (PolyF.lin 0 1) u₁; let X2 := PolyF.pow (PolyF.lin 0 1) u₂
    let Y1 := PolyF.pow (PolyF.lin 1 (-1)) v₁; let Y2 := PolyF.pow (PolyF.lin 1 (-1)) v₂
    have hpow4 : PolyEq ((X1.mul X2).mul (Y1.mul Y2)) ((X1.mul Y1).mul (X2.mul Y2)) :=
      (PolyF.mul_assoc_eq X1 X2 (Y1.mul Y2)).trans
        ((PolyEq.mul (PolyEq.refl X1) ((PolyF.mul_assoc_eq X2 Y1 Y2).symm.trans
          ((PolyEq.mul (PolyF.mul_comm_eq X2 Y1) (PolyEq.refl Y2)).trans (PolyF.mul_assoc_eq Y1 X2 Y2)))).trans
          (PolyF.mul_assoc_eq X1 Y1 (X2.mul Y2)).symm)
    have hsm : PolyEq (((X1.mul Y1).smul c₁).mul ((X2.mul Y2).smul c₂))
        (((X1.mul Y1).mul (X2.mul Y2)).smul (c₁ * c₂)) :=
      (PolyF.smul_mul_eq c₁ _ _).trans ((PolyEq.smul c₁ (PolyF.mul_smul_eq c₂ _ _)).trans
        fun k => by simp only [PolyF.c_smul]; ring)
    exact (PolyEq.smul (c₁ * c₂) ((PolyEq.mul (PolyF.pow_add_eq _ u₁ u₂)
      (PolyF.pow_add_eq _ v₁ v₂)).trans hpow4)).trans hsm.symm
  have hrow : ∀ (t₁ : Nat × Nat × ℚ) (B : BPoly),
      PolyEq (BPoly.toPolyF (B.map fun t₂ => (t₁.1 + t₂.1, t₁.2.1 + t₂.2.1, t₁.2.2 * t₂.2.2)))
        ((BPoly.termToPolyF t₁).mul (BPoly.toPolyF B)) := fun t₁ B => by
    induction B with
    | nil =>
        intro k
        simp only [List.map_nil, BPoly.toPolyF, PolyF.c_const, PolyF.c_mul]
        rw [ratSum_congr (g := fun _ => 0) (fun i _ => by simp [PolyF.c_const]), ratSum_const, mul_zero]
        split <;> rfl
    | cons t₂ B ih =>
        intro k
        simp only [List.map_cons, BPoly.toPolyF]
        rw [PolyF.c_add, hterm t₁ t₂ k, ih k, (PolyF.mul_add_eq (BPoly.termToPolyF t₁) _ _) k, PolyF.c_add]
  induction A with
  | nil =>
      intro k
      simp only [BPoly.mul, List.flatMap_nil, BPoly.toPolyF, PolyF.c_const, PolyF.c_mul]
      rw [ratSum_congr (g := fun _ => 0) (fun i _ => by simp [PolyF.c_const]), ratSum_const, mul_zero]
      split <;> rfl
  | cons t₁ A ih =>
      have hm : BPoly.mul (t₁ :: A) B =
          BPoly.add (B.map fun t₂ => (t₁.1 + t₂.1, t₁.2.1 + t₂.2.1, t₁.2.2 * t₂.2.2)) (BPoly.mul A B) := rfl
      rw [hm]
      exact (BPoly.toPolyF_add_eq _ _).trans
        ((PolyEq.add (hrow t₁ B) ih).trans (PolyF.add_mul_eq (BPoly.termToPolyF t₁) _ _).symm)

/-- Bernstein powers `B ^ k` in `BPoly`. -/
def BPoly.pow (B : BPoly) : Nat → BPoly
  | 0 => [(0, 0, 1)]
  | k + 1 => BPoly.mul B (BPoly.pow B k)

/-- Non-negativity is preserved under `BPoly.pow`. -/
theorem BPoly.nonneg_pow {B : BPoly} (hB : B.nonneg) (k : Nat) : (BPoly.pow B k).nonneg := by
  induction k with
  | zero => intro t ht; simp only [BPoly.pow, List.mem_singleton] at ht; subst ht; exact zero_le_one
  | succ k ih => exact BPoly.nonneg_mul hB ih

/-- `BPoly.pow` lifts cleanly to `PolyF.pow`. -/
theorem BPoly.toPolyF_pow_eq (B : BPoly) (k : Nat) :
    PolyEq (BPoly.toPolyF (BPoly.pow B k)) (PolyF.pow (BPoly.toPolyF B) k) := by
  induction k with
  | zero =>
      intro r
      simp only [BPoly.pow, BPoly.toPolyF, BPoly.termToPolyF, PolyF.pow, PolyF.c_add, PolyF.c_const,
        PolyF.c_smul, one_mul, (PolyF.const_one_mul_eq _) r]
      simp [PolyF.c_const]
  | succ k ih => exact (BPoly.toPolyF_mul_eq B (BPoly.pow B k)).trans (PolyEq.mul (PolyEq.refl _) ih)

/-- If `U - B ≥ 0` in `BPoly` and `0 ≤ U` and `B.nonneg`, then `U^r - B^r ≥ 0` in `BPoly`. -/
theorem bpoly_pow_le_const (U : ℚ) (hU : 0 ≤ U) (B : BPoly) (hB : B.nonneg)
    (D : BPoly) (hD : D.nonneg)
    (hdiff : PolyEq (PolyF.sub (PolyF.const U) (BPoly.toPolyF B)) (BPoly.toPolyF D))
    (r : Nat) :
    ∃ W : BPoly, W.nonneg ∧
      PolyEq (PolyF.sub (PolyF.const (U ^ r)) (BPoly.toPolyF (BPoly.pow B r))) (BPoly.toPolyF W) := by
  induction r with
  | zero =>
      refine ⟨[], ⟨fun _ h => False.elim (List.not_mem_nil h), fun k => ?_⟩⟩
      have h0 : PolyEq (BPoly.toPolyF (BPoly.pow B 0)) (PolyF.const 1) := by
        simpa [PolyF.pow] using BPoly.toPolyF_pow_eq B 0
      simp only [pow_zero, PolyF.c_sub, h0 k, sub_self, BPoly.toPolyF, PolyF.c_const]; split <;> rfl
  | succ r ih =>
      obtain ⟨W, hW, hWeq⟩ := ih
      refine ⟨BPoly.add (BPoly.smul (U ^ r) D) (BPoly.mul B W),
        ⟨BPoly.nonneg_add (BPoly.nonneg_smul (pow_nonneg hU r) hD) (BPoly.nonneg_mul hB hW), fun k => ?_⟩⟩
      have hcp : PolyEq (PolyF.const (U ^ (r + 1))) ((PolyF.const U).smul (U ^ r)) := fun m => by
        simp only [PolyF.c_smul, PolyF.c_const]; split <;> [rw [pow_succ]; rw [mul_zero]]
      have hcu : PolyEq (PolyF.const (U ^ r)) ((PolyF.const 1).smul (U ^ r)) := fun m => by
        simp [PolyF.c_const]
      have hmU : PolyEq ((BPoly.toPolyF B).mul (PolyF.const (U ^ r))) ((BPoly.toPolyF B).smul (U ^ r)) :=
        (PolyEq.mul (PolyEq.refl _) hcu).trans ((PolyF.mul_smul_eq (U ^ r) _ _).trans
          (PolyEq.smul (U ^ r) ((PolyF.mul_comm_eq _ _).trans (PolyF.const_one_mul_eq _))))
      have h1 := (BPoly.toPolyF_add_eq (BPoly.smul (U ^ r) D) (BPoly.mul B W)) k
      rw [h1, PolyF.c_add, (BPoly.toPolyF_smul_eq (U ^ r) D) k, PolyF.c_smul, ← hdiff k,
        (BPoly.toPolyF_mul_eq B W) k, (PolyEq.mul (PolyEq.refl _) hWeq.symm) k,
        (PolyF.mul_sub_eq _ _ _) k, PolyF.c_sub, PolyF.c_sub, PolyF.c_sub, hcp k, PolyF.c_smul, hmU k,
        PolyF.c_smul, ← (BPoly.toPolyF_mul_eq B (BPoly.pow B r)) k]
      change U ^ r * (PolyF.const U).c k - (BPoly.toPolyF (BPoly.mul B (BPoly.pow B r))).c k =
        U ^ r * ((PolyF.const U).c k - B.toPolyF.c k) +
          (U ^ r * B.toPolyF.c k - (BPoly.toPolyF (BPoly.mul B (BPoly.pow B r))).c k)
      ring

/-- Evaluation of polynomial power `P ^ k`. -/
theorem PolyF.eval_pow (P : PolyF) (k : Nat) (x : ℚ) : (P.pow k).eval x = (P.eval x) ^ k := by
  induction k with
  | zero =>
      simp only [PolyF.pow, PolyF.eval, PolyF.const, PolyF.c, Nat.zero_add, List.range_one,
        ratSum_cons, ratSum_nil, add_zero, le_refl, ↓reduceIte, pow_zero, mul_one]
  | succ k ih =>
      rw [PolyF.pow, PolyF.eval_mul, ih, pow_succ']

/-- Evaluation of linear polynomial `PolyF.lin a b`. -/
@[simp] theorem PolyF.eval_lin (a b x : ℚ) : (PolyF.lin a b).eval x = a + b * x := by
  simp only [PolyF.eval, PolyF.lin, PolyF.c, Nat.reduceAdd]
  rw [show List.range 2 = [0, 1] from rfl, ratSum_cons, ratSum_cons, ratSum_nil, add_zero]
  norm_num

/-- Evaluation of `PolyF.const a`. -/
@[simp] theorem PolyF.eval_const (a x : ℚ) : (PolyF.const a).eval x = a := by
  simp [PolyF.eval, PolyF.const, PolyF.c]

/-- Shifted Bernstein basis polynomial `(a + h * θ)^k * ((1 - a) - h * θ)^m`. -/
def bernShiftPoly (k m : Nat) (a h : ℚ) : PolyF :=
  (PolyF.lin a h).pow k |>.mul ((PolyF.lin (1 - a) (-h)).pow m)

/-- Endpoint values and slope at `0` for `bernShiftPoly`. -/
theorem bernShiftPoly_endpoints (k m : Nat) (a b : ℚ) (ha₀ : 0 < a) (hab : a ≤ b) (hb₁ : b < 1) :
    let h := b - a
    (bernShiftPoly k m a h).eval 1 = b ^ k * (1 - b) ^ m ∧
    (bernShiftPoly k m a h).eval 0 = a ^ k * (1 - a) ^ m ∧
    (bernShiftPoly k m a h).deriv.eval 0 =
      h * (a ^ k * (1 - a) ^ m * (((k : ℚ) * (1 - a) - (m : ℚ) * a) / (a * (1 - a)))) := by
  intro h
  have h1 : (bernShiftPoly k m a h).eval 1 = b ^ k * (1 - b) ^ m := by
    dsimp only [bernShiftPoly]
    rw [PolyF.eval_mul, PolyF.eval_pow, PolyF.eval_pow, PolyF.eval_lin, PolyF.eval_lin]
    have ha1 : a + h * 1 = b := by dsimp [h]; ring
    have ha2 : 1 - a + -h * 1 = 1 - b := by dsimp [h]; ring
    rw [ha1, ha2]
  have h0 : (bernShiftPoly k m a h).eval 0 = a ^ k * (1 - a) ^ m := by
    dsimp only [bernShiftPoly]
    rw [PolyF.eval_mul, PolyF.eval_pow, PolyF.eval_pow, PolyF.eval_lin, PolyF.eval_lin]
    ring
  have hd : (bernShiftPoly k m a h).deriv.eval 0 =
      h * (a ^ k * (1 - a) ^ m * (((k : ℚ) * (1 - a) - (m : ℚ) * a) / (a * (1 - a)))) := by
    let P := PolyF.lin a h
    let Q := PolyF.lin (1 - a) (-h)
    have hprod := PolyF.deriv_mul (P.pow k) (Q.pow m)
    have hp := PolyF.deriv_pow_eq P k
    have hq := PolyF.deriv_pow_eq Q m
    have hPe : P.eval 0 = a := by simp [P]
    have hQe : Q.eval 0 = 1 - a := by simp [Q]
    have hPd : P.deriv.eval 0 = h := by rw [(PolyF.deriv_lin_eq a h).eval 0]; simp
    have hQd : Q.deriv.eval 0 = -h := by rw [(PolyF.deriv_lin_eq (1 - a) (-h)).eval 0]; simp
    rw [show bernShiftPoly k m a h = (P.pow k).mul (Q.pow m) from rfl, hprod.eval 0,
      PolyF.eval_add, PolyF.eval_mul, PolyF.eval_mul, hp.eval 0, hq.eval 0,
      PolyF.eval_smul, PolyF.eval_smul, PolyF.eval_mul, PolyF.eval_mul,
      PolyF.eval_pow, PolyF.eval_pow, PolyF.eval_pow, PolyF.eval_pow,
      hPe, hQe, hPd, hQd]
    have ha_ne : a ≠ 0 := ne_of_gt ha₀
    have h1a_ne : 1 - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt (lt_of_le_of_lt hab hb₁))
    cases k <;> cases m
    · simp [pow_succ]
    · simp [pow_succ]; field_simp
    · simp [pow_succ]; field_simp
    · simp [pow_succ]; field_simp; ring
  exact ⟨h1, h0, hd⟩

/-- Bitwise complement of a binary vector (`x ↦ !x`). -/
def bitFlipVec {n : Nat} (x : F2Vec n) : F2Vec n := fun i => !x i

/-- `bitFlipVec` is an involution. -/
@[simp] theorem bitFlipVec_bitFlipVec {n : Nat} (x : F2Vec n) :
    bitFlipVec (bitFlipVec x) = x := by
  funext i; simp [bitFlipVec]

/-- Hamming weight under `bitFlipVec` equals `n - hammingWeight x`. -/
theorem hammingWeight_bitFlipVec {n : Nat} (x : F2Vec n) :
    hammingWeight (bitFlipVec x) = n - hammingWeight x := by
  induction n with
  | zero => simp [hammingWeight]
  | succ n ih =>
      have hfin : (Fin.cases (x 0) (fun i => x i.succ) : F2Vec (n + 1)) = x := by
        funext i; cases i using Fin.cases <;> rfl
      have hflip : bitFlipVec (Fin.cases (x 0) (fun i => x i.succ)) =
          Fin.cases (!(x 0)) (bitFlipVec (fun i => x i.succ)) := by
        funext i; cases i using Fin.cases <;> rfl
      rw [← hfin, hflip, hammingWeight_cases, hammingWeight_cases, ih (fun i => x i.succ)]
      have hle := hammingWeight_le_dim (fun i => x i.succ)
      cases x 0 <;> simp <;> omega

/-- Summing over `allF2Vecs n` is invariant under `bitFlipVec`. -/
theorem ratSum_allF2Vecs_bitFlip (n : Nat) (f : F2Vec n → ℚ) :
    ratSum (allF2Vecs n) (fun x => f (bitFlipVec x)) = ratSum (allF2Vecs n) f := by
  induction n with
  | zero =>
      have h0 : allF2Vecs 0 = [Fin.elim0] := by
        dsimp only [allF2Vecs, TreeCPDensityCore.allFinFuns]
      rw [h0, ratSum_cons, ratSum_nil, ratSum_cons, ratSum_nil, add_zero, add_zero]
      have hf : bitFlipVec (Fin.elim0 : F2Vec 0) = Fin.elim0 := funext fun i => Fin.elim0 i
      rw [hf]
  | succ n ih =>
      rw [ratSum_allF2Vecs_succ, ratSum_allF2Vecs_succ]
      have hf1 : ∀ x : F2Vec n, bitFlipVec (Fin.cases false x) = Fin.cases true (bitFlipVec x) := by
        intro x; funext i; cases i using Fin.cases <;> rfl
      have hf2 : ∀ x : F2Vec n, bitFlipVec (Fin.cases true x) = Fin.cases false (bitFlipVec x) := by
        intro x; funext i; cases i using Fin.cases <;> rfl
      have hs₁ :
          ratSum (allF2Vecs n) (fun x => f (bitFlipVec (Fin.cases false x))) =
            ratSum (allF2Vecs n) (fun x => f (Fin.cases true (bitFlipVec x))) :=
        ratSum_congr fun x _ => by rw [hf1]
      have hs₂ :
          ratSum (allF2Vecs n) (fun x => f (bitFlipVec (Fin.cases true x))) =
            ratSum (allF2Vecs n) (fun x => f (Fin.cases false (bitFlipVec x))) :=
        ratSum_congr fun x _ => by rw [hf2]
      rw [hs₁, hs₂, ih (fun x => f (Fin.cases true x)), ih (fun x => f (Fin.cases false x)), add_comm]

/-- `bernWeight p (bitFlipVec x) = bernWeight (1 - p) x`. -/
theorem bernWeight_bitFlip {n : Nat} (p : ℚ) (x : F2Vec n) :
    bernWeight p (bitFlipVec x) = bernWeight (1 - p) x := by
  dsimp only [bernWeight]
  rw [hammingWeight_bitFlipVec, Nat.sub_sub_self (hammingWeight_le_dim x), mul_comm]
  congr 2; ring

/-- Bernoulli's inequality `(1 - r)^n ≥ 1 - n * r` for `r ≤ 1`. -/
theorem bernoulli_one_sub_ge (n : Nat) {r : ℚ} (hr₁ : r ≤ 1) :
    1 - (n : ℚ) * r ≤ (1 - r) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have h1r : 0 ≤ 1 - r := sub_nonneg.mpr hr₁
      have hmul := mul_le_mul_of_nonneg_right ih h1r
      rw [← pow_succ] at hmul
      refine le_trans ?_ hmul
      have hsq : 0 ≤ (n : ℚ) * r ^ 2 := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
      push_cast
      calc 1 - ((n : ℚ) + 1) * r ≤ (1 - ((n : ℚ) + 1) * r) + (n : ℚ) * r ^ 2 :=
            le_add_of_nonneg_right hsq
        _ = (1 - (n : ℚ) * r) * (1 - r) := by ring

/-- Exact count of weight-`t` binary vectors in `allF2Vecs k` equals `Nat.choose k t`. -/
theorem ratSum_allF2Vecs_wt_eq_choose (k t : Nat) :
    ratSum (allF2Vecs k) (fun x => if hammingWeight x = t then (1 : ℚ) else 0) =
      (Nat.choose k t : ℚ) := by
  induction k generalizing t with
  | zero =>
      have h0 : allF2Vecs 0 = [Fin.elim0] := by
        dsimp only [allF2Vecs, TreeCPDensityCore.allFinFuns]
      rw [h0, ratSum_cons, ratSum_nil, add_zero]
      have hwt0 : hammingWeight (Fin.elim0 : F2Vec 0) = 0 := rfl
      cases t <;> simp [hwt0, Nat.choose]
  | succ k ih =>
      rw [ratSum_allF2Vecs_succ]
      have hf := ratSum_congr (l := allF2Vecs k)
        (f := fun x => if hammingWeight (Fin.cases false x) = t then (1 : ℚ) else 0)
        (g := fun x => if hammingWeight x = t then (1 : ℚ) else 0) fun x _ => by
          rw [hammingWeight_cases]; simp
      cases t with
      | zero =>
          have ht := ratSum_congr (l := allF2Vecs k)
            (f := fun x => if hammingWeight (Fin.cases true x) = 0 then (1 : ℚ) else 0)
            (g := fun _ => (0 : ℚ)) fun x _ => by
              rw [hammingWeight_cases]; simp [Nat.add_comm]
          rw [hf, ih 0, ht, ratSum_const, mul_zero, add_zero]
          simp [Nat.choose_zero_right]
      | succ t =>
          have ht := ratSum_congr (l := allF2Vecs k)
            (f := fun x => if hammingWeight (Fin.cases true x) = t + 1 then (1 : ℚ) else 0)
            (g := fun x => if hammingWeight x = t then (1 : ℚ) else 0) fun x _ => by
              rw [hammingWeight_cases]
              have hiff : 1 + hammingWeight x = t + 1 ↔ hammingWeight x = t := by omega
              simp [hiff]
          rw [hf, ih (t + 1), ht, ih t, Nat.choose_succ_succ, Nat.cast_add, add_comm]

/-- Binomial unit/pair upper bounds from `(p + (1 - p))^n = 1`. -/
theorem binom_single_and_pair_le_one (n : Nat) {p : ℚ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    (n : ℚ) * p * (1 - p) ^ (n - 1) ≤ 1 ∧
      (n * (n - 1) : Nat) * p ^ 2 * (1 - p) ^ (n - 2) ≤ 2 := by
  have hwt1 : ratSum (allF2Vecs n) (fun x => if hammingWeight x = 1 then (1 : ℚ) else 0) = n := by
    rw [ratSum_allF2Vecs_wt_eq_choose n 1, Nat.choose_one_right]
  have hwt2 : ratSum (allF2Vecs n) (fun x => if hammingWeight x = 2 then (2 : ℚ) else 0) =
      ((n * (n - 1) : Nat) : ℚ) := by
    have h2 : ratSum (allF2Vecs n) (fun x => if hammingWeight x = 2 then (2 : ℚ) else 0) =
        2 * ratSum (allF2Vecs n) (fun x => if hammingWeight x = 2 then (1 : ℚ) else 0) := by
      rw [ratSum_mul_left]; exact ratSum_congr fun x _ => by split <;> ring
    obtain ⟨q, hq⟩ := Nat.even_mul_pred_self n |>.two_dvd
    rw [h2, ratSum_allF2Vecs_wt_eq_choose n 2, Nat.choose_two_right, hq,
      Nat.mul_div_cancel_left _ (by omega)]; push_cast; ring
  constructor
  · cases n with
    | zero => simp
    | succ n =>
        have hle : ratSum (allF2Vecs (n + 1)) (fun x => if hammingWeight x = 1 then bernWeight p x else 0) ≤
            ratSum (allF2Vecs (n + 1)) (bernWeight p) :=
          ratSum_le_ratSum fun x _ => by split <;> [exact le_refl _; exact bernWeight_nonneg hp₀ hp₁ x]
        rw [bernWeight_sum_eq_one] at hle
        have heq : ratSum (allF2Vecs (n + 1)) (fun x => if hammingWeight x = 1 then bernWeight p x else 0) =
            ((n + 1 : Nat) : ℚ) * p * (1 - p) ^ n := by
          have hs : ratSum (allF2Vecs (n + 1)) (fun x => if hammingWeight x = 1 then bernWeight p x else 0) =
              (p * (1 - p) ^ n) *
                ratSum (allF2Vecs (n + 1)) (fun x => if hammingWeight x = 1 then (1 : ℚ) else 0) := by
            rw [ratSum_mul_left]
            exact ratSum_congr fun x _ => by by_cases hw : hammingWeight x = 1 <;> simp [hw, bernWeight]
          rw [hs, hwt1]; ring
        rw [show n + 1 - 1 = n from by omega]; exact le_trans (le_of_eq heq.symm) hle
  · cases n with
    | zero => simp
    | succ n => cases n with
      | zero => simp
      | succ n =>
          have hle : ratSum (allF2Vecs (n + 2)) (fun x =>
              if hammingWeight x = 2 then 2 * bernWeight p x else 0) ≤
              2 * ratSum (allF2Vecs (n + 2)) (bernWeight p) := by
            rw [ratSum_mul_left]
            exact ratSum_le_ratSum fun x _ => by
              split <;> [exact le_refl _; exact mul_nonneg (by norm_num) (bernWeight_nonneg hp₀ hp₁ x)]
          rw [bernWeight_sum_eq_one, mul_one] at hle
          have heq : ratSum (allF2Vecs (n + 2)) (fun x => if hammingWeight x = 2 then 2 * bernWeight p x else 0) =
              (((n + 2) * (n + 1) : Nat) : ℚ) * p ^ 2 * (1 - p) ^ n := by
            have hs : ratSum (allF2Vecs (n + 2)) (fun x => if hammingWeight x = 2 then 2 * bernWeight p x else 0) =
                (p ^ 2 * (1 - p) ^ n) *
                  ratSum (allF2Vecs (n + 2)) (fun x => if hammingWeight x = 2 then (2 : ℚ) else 0) := by
              rw [ratSum_mul_left]; exact ratSum_congr fun x _ => by
                by_cases hw : hammingWeight x = 2
                · simp [hw, bernWeight]; ring
                · simp [hw]
            rw [hs, hwt2]; simp only [Nat.add_sub_cancel]; ring
          rw [show n + 1 + 1 = n + 2 from by omega, show n + 1 + 1 - 1 = n + 1 from by omega,
            show n + 1 + 1 - 2 = n from by omega]
          exact le_trans (le_of_eq heq.symm) hle

/-- Affine Bernstein parametrization `a * (1 - θ) + b * θ` over `[0, 1]`. -/
def pB (a b : ℚ) : BPoly := [(0, 1, a), (1, 0, b)]

/-- Complement Bernstein parametrization `(1 - a) * (1 - θ) + (1 - b) * θ` over `[0, 1]`. -/
def qB (a b : ℚ) : BPoly := [(0, 1, 1 - a), (1, 0, 1 - b)]

/-- `pB a b` is non-negative when `0 ≤ a` and `0 ≤ b`. -/
theorem pB_nonneg {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) : (pB a b).nonneg := by
  intro t ht; simp only [pB, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl; exact ha; exact hb

/-- `qB a b` is non-negative when `a ≤ 1` and `b ≤ 1`. -/
theorem qB_nonneg {a b : ℚ} (ha : a ≤ 1) (hb : b ≤ 1) : (qB a b).nonneg := by
  intro t ht; simp only [qB, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl; exact sub_nonneg.mpr ha; exact sub_nonneg.mpr hb

/-- `pB a b` represents `PolyF.lin a (b - a)` up to `PolyEq`. -/
theorem pB_toPolyF (a b : ℚ) : PolyEq (BPoly.toPolyF (pB a b)) (PolyF.lin a (b - a)) := fun k => by
  simp only [pB, BPoly.toPolyF, BPoly.termToPolyF, PolyF.c_add, PolyF.c_smul, PolyF.c_const, PolyF.pow,
    ((PolyF.const_one_mul_eq _).trans ((PolyF.mul_comm_eq (PolyF.lin 1 (-1)) (PolyF.const 1)).trans
      (PolyF.const_one_mul_eq _))) k,
    ((PolyF.mul_comm_eq _ _).trans ((PolyF.const_one_mul_eq _).trans ((PolyF.mul_comm_eq (PolyF.lin 0 1)
      (PolyF.const 1)).trans (PolyF.const_one_mul_eq _)))) k]
  rcases k with _ | _ | k
  · simp [PolyF.c_lin]
  · simp [PolyF.c_lin]; ring
  · simp [PolyF.c_lin]

/-- `qB a b` represents `PolyF.lin (1 - a) (-(b - a))` up to `PolyEq`. -/
theorem qB_toPolyF (a b : ℚ) : PolyEq (BPoly.toPolyF (qB a b)) (PolyF.lin (1 - a) (-(b - a))) := fun k => by
  rw [show qB a b = pB (1 - a) (1 - b) from rfl, pB_toPolyF, show (1 - b) - (1 - a) = -(b - a) from by ring]

/-- `b - p(θ) = (b - a) * (1 - θ)` in `PolyEq`. -/
theorem const_sub_pB (a b : ℚ) :
    PolyEq (PolyF.sub (PolyF.const b) (BPoly.toPolyF (pB a b))) (BPoly.toPolyF [(0, 1, b - a)]) := fun k => by
  rw [PolyF.c_sub, pB_toPolyF a b k]
  simp only [BPoly.toPolyF, BPoly.termToPolyF, PolyF.c_add, PolyF.c_smul, PolyF.c_const, PolyF.pow,
    ((PolyF.const_one_mul_eq _).trans ((PolyF.mul_comm_eq (PolyF.lin 1 (-1)) (PolyF.const 1)).trans
      (PolyF.const_one_mul_eq _))) k]
  rcases k with _ | _ | k <;> simp [PolyF.c_const, PolyF.c_lin]

/-- `(1 - a) - q(θ) = (b - a) * θ` in `PolyEq`. -/
theorem const_sub_qB (a b : ℚ) :
    PolyEq (PolyF.sub (PolyF.const (1 - a)) (BPoly.toPolyF (qB a b))) (BPoly.toPolyF [(1, 0, b - a)]) := fun k => by
  rw [PolyF.c_sub, qB_toPolyF a b k]
  simp only [BPoly.toPolyF, BPoly.termToPolyF, PolyF.c_add, PolyF.c_smul, PolyF.c_const, PolyF.pow,
    ((PolyF.mul_comm_eq _ _).trans ((PolyF.const_one_mul_eq _).trans ((PolyF.mul_comm_eq (PolyF.lin 0 1)
      (PolyF.const 1)).trans (PolyF.const_one_mul_eq _)))) k]
  rcases k with _ | _ | k <;> simp [PolyF.c_const, PolyF.c_lin]

/-- Exact first derivative of `bernShiftPoly k m a h` for all `k, m : Nat`. -/
theorem bernShiftPoly_deriv_eq (k m : Nat) (a h : ℚ) :
    PolyEq (bernShiftPoly k m a h).deriv (PolyF.smul h (PolyF.sub
      (PolyF.smul (k : ℚ) (bernShiftPoly (k - 1) m a h))
      (PolyF.smul (m : ℚ) (bernShiftPoly k (m - 1) a h)))) := by
  let P := PolyF.lin a h; let Q := PolyF.lin (1 - a) (-h)
  have hc1 : ∀ (R : PolyF) (x : ℚ), PolyEq ((PolyF.const x).mul R) (R.smul x) := fun R x =>
    (PolyEq.mul (fun r => by simp [PolyF.c_const]) (PolyEq.refl R)).trans
      ((PolyF.smul_mul_eq x _ R).trans (PolyEq.smul x (PolyF.const_one_mul_eq R)))
  have hP' : PolyEq ((P.pow k).deriv) ((P.pow (k - 1)).smul ((k : ℚ) * h)) :=
    (PolyF.deriv_pow_eq P k).trans ((PolyEq.smul (k : ℚ)
      ((PolyEq.mul (PolyF.deriv_lin_eq a h) (PolyEq.refl _)).trans (hc1 _ h))).trans
      fun r => by simp only [PolyF.c_smul]; ring)
  have hQ' : PolyEq ((Q.pow m).deriv) ((Q.pow (m - 1)).smul (-((m : ℚ) * h))) :=
    (PolyF.deriv_pow_eq Q m).trans ((PolyEq.smul (m : ℚ)
      ((PolyEq.mul (PolyF.deriv_lin_eq (1 - a) (-h)) (PolyEq.refl _)).trans (hc1 _ (-h)))).trans
      fun r => by simp only [PolyF.c_smul]; ring)
  intro r
  rw [show bernShiftPoly k m a h = (P.pow k).mul (Q.pow m) from rfl, (PolyF.deriv_mul _ _) r,
    PolyF.c_add, (PolyEq.mul hP' (PolyEq.refl (Q.pow m))) r, (PolyEq.mul (PolyEq.refl (P.pow k)) hQ') r,
    PolyF.smul_mul_eq ((k : ℚ) * h) (P.pow (k - 1)) (Q.pow m) r,
    PolyF.mul_smul_eq (-((m : ℚ) * h)) (P.pow k) (Q.pow (m - 1)) r,
    PolyF.c_smul, PolyF.c_smul, PolyF.c_smul, PolyF.c_sub, PolyF.c_smul, PolyF.c_smul]
  change ((k : ℚ) * h) * (bernShiftPoly (k - 1) m a h).c r +
    (-((m : ℚ) * h)) * (bernShiftPoly k (m - 1) a h).c r = _; ring

/-- Exact second derivative of `bernShiftPoly k m a h` for all `k, m : Nat`. -/
theorem bernShiftPoly_deriv2_eq (k m : Nat) (a h : ℚ) :
    PolyEq (bernShiftPoly k m a h).deriv.deriv (PolyF.smul (h ^ 2) (PolyF.sub
      (PolyF.add (PolyF.smul ((k * (k - 1) : Nat) : ℚ) (bernShiftPoly (k - 2) m a h))
        (PolyF.smul ((m * (m - 1) : Nat) : ℚ) (bernShiftPoly k (m - 2) a h)))
      (PolyF.smul ((2 * k * m : Nat) : ℚ) (bernShiftPoly (k - 1) (m - 1) a h)))) := by
  have hd1 := bernShiftPoly_deriv_eq k m a h
  have hd_km := bernShiftPoly_deriv_eq (k - 1) m a h; have hd_mk := bernShiftPoly_deriv_eq k (m - 1) a h
  intro r
  rw [hd1.deriv r, (PolyF.deriv_smul_eq h _).trans (PolyEq.smul h (PolyF.deriv_sub_eq _ _)) r,
    PolyF.c_smul, PolyF.c_sub, PolyF.deriv_smul_eq (k : ℚ) _ r, PolyF.deriv_smul_eq (m : ℚ) _ r,
    PolyF.c_smul, PolyF.c_smul, hd_km r, hd_mk r, PolyF.c_smul, PolyF.c_smul,
    PolyF.c_sub, PolyF.c_sub, PolyF.c_smul, PolyF.c_smul, PolyF.c_smul, PolyF.c_smul,
    PolyF.c_smul, PolyF.c_sub, PolyF.c_add, PolyF.c_smul, PolyF.c_smul, PolyF.c_smul]
  cases k <;> cases m
  · simp
  · next m => simp only [Nat.zero_sub, Nat.cast_zero, zero_mul, sub_zero, Nat.succ_sub_one, mul_zero]; push_cast; ring
  · next k => simp only [Nat.zero_sub, Nat.cast_zero, zero_mul, sub_zero, Nat.succ_sub_one, mul_zero]; push_cast; ring
  · next k m =>
      rw [show k + 1 - 1 = k from by omega, show m + 1 - 1 = m from by omega,
        show k + 1 - 2 = k - 1 from by omega, show m + 1 - 2 = m - 1 from by omega]; push_cast; ring

private theorem ratio_pow_le_two (n : Nat) {u v : ℚ}
    (hu₀ : 0 < u) (huv : u ≤ v) (hnu : 4 * (n : ℚ) * (v - u) ≤ u) : v ^ n ≤ 2 * u ^ n := by
  have hv₀ : 0 < v := lt_of_lt_of_le hu₀ huv
  have hh0 : 0 ≤ v - u := sub_nonneg.mpr huv
  have hr1 : (v - u) / v ≤ 1 := div_le_one_of_le₀ (sub_le_self v (le_of_lt hu₀)) (le_of_lt hv₀)
  have hnr : (n : ℚ) * ((v - u) / v) ≤ 1 / 4 := by
    refine le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hh0 hu₀ huv) (Nat.cast_nonneg _)) ?_
    rw [← mul_div_assoc, div_le_iff₀ hu₀]
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left hnu (by norm_num : (0 : ℚ) ≤ 1 / 4)
  have hrat : 1 / 2 ≤ (u / v) ^ n := by
    rw [show u / v = 1 - (v - u) / v from by field_simp [ne_of_gt hv₀]; ring]
    exact le_trans (le_trans (by norm_num) (sub_le_sub_left hnr 1)) (bernoulli_one_sub_ge n hr1)
  rw [div_pow] at hrat; have hvn_pos : 0 < v ^ n := pow_pos hv₀ n
  have hmul := mul_le_mul_of_nonneg_right hrat (le_of_lt hvn_pos); rw [div_mul_cancel₀ _ (ne_of_gt hvn_pos)] at hmul
  calc v ^ n = 2 * (1 / 2 * v ^ n) := by ring
    _ ≤ 2 * u ^ n := mul_le_mul_of_nonneg_left hmul (by norm_num)

/-- Interval ratio bounds `(1 + h)^n ≤ 2`, `b^n ≤ 2 a^n`, `(1 - a)^n ≤ 2 (1 - b)^n`. -/
theorem tardos_interval_ratio_bounds {n : Nat} {a b : ℚ}
    (ha₀ : 0 < a) (hab : a ≤ b) (hb₁ : b < 1)
    (hha : 4 * (n : ℚ) * (b - a) ≤ a) (hhb : 4 * (n : ℚ) * (b - a) ≤ 1 - b) :
    let h := b - a
    (1 + h) ^ n ≤ 2 ∧ b ^ n ≤ 2 * a ^ n ∧ (1 - a) ^ n ≤ 2 * (1 - b) ^ n := by
  intro h; have hh0 : 0 ≤ h := sub_nonneg.mpr hab; have ha1 : a < 1 := lt_of_le_of_lt hab hb₁
  have hh1 : h ≤ 1 := sub_le_sub (le_of_lt hb₁) (le_of_lt ha₀) |>.trans (by ring_nf; exact le_refl 1)
  have hnh1 : (n : ℚ) * h ≤ 1 / 4 := by
    calc (n : ℚ) * h = 1 / 4 * (4 * (n : ℚ) * h) := by ring
      _ ≤ 1 / 4 * a := mul_le_mul_of_nonneg_left hha (by norm_num)
      _ ≤ 1 / 4 * 1 := mul_le_mul_of_nonneg_left (le_of_lt ha1) (by norm_num)
      _ = 1 / 4 := by ring
  have h1mh : 1 / 2 ≤ (1 - h) ^ n :=
    le_trans (le_trans (by norm_num) (sub_le_sub_left hnh1 1)) (bernoulli_one_sub_ge n hh1)
  have h1ph : (1 + h) ^ n ≤ 2 := by
    have h1mh2 : ((1 + h) * (1 - h)) ^ n ≤ 1 := by
      apply pow_le_one₀ (mul_nonneg (add_nonneg zero_le_one hh0) (sub_nonneg.mpr hh1))
      rw [show (1 + h) * (1 - h) = 1 - h ^ 2 from by ring]; exact sub_le_self 1 (sq_nonneg h)
    rw [mul_pow] at h1mh2
    have hle1 : (1 + h) ^ n * (1 / 2) ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left h1mh (pow_nonneg (add_nonneg zero_le_one hh0) n)) h1mh2
    calc (1 + h) ^ n = 2 * ((1 + h) ^ n * (1 / 2)) := by ring
      _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left hle1 (by norm_num)
      _ = 2 := by ring
  exact ⟨h1ph, ratio_pow_le_two n ha₀ hab hha, ratio_pow_le_two n (sub_pos.mpr hb₁) (sub_le_sub_left hab 1)
    (by rw [show (1 - a) - (1 - b) = h from by ring]; exact hhb)⟩

private theorem PolyF.int01_le_of_sub_bpoly {P Q : PolyF} {W : BPoly} (hW : W.nonneg)
    (heq : PolyEq (PolyF.sub P Q) W.toPolyF) : Q.int01 ≤ P.int01 :=
  sub_nonneg.mp (by rw [← PolyF.int01_sub]; exact PolyF.int01_nonneg_of_eq_bpoly hW heq)

private theorem BPoly.toPolyF_term_1mX : PolyEq (BPoly.toPolyF [(0, 1, 1)]) (PolyF.lin 1 (-1)) := fun r => by
  simp only [BPoly.toPolyF, BPoly.termToPolyF, PolyF.c_add, PolyF.c_const, PolyF.c_smul, one_mul, PolyF.pow]
  rw [((PolyF.const_one_mul_eq _).trans ((PolyF.mul_comm_eq _ (PolyF.const 1)).trans (PolyF.const_one_mul_eq _))) r]
  rcases r with _ | _ | r <;> simp [PolyF.c_lin]

private theorem BPoly.toPolyF_term_X : PolyEq (BPoly.toPolyF [(1, 0, 1)]) (PolyF.lin 0 1) := fun r => by
  simp only [BPoly.toPolyF, BPoly.termToPolyF, PolyF.c_add, PolyF.c_const, PolyF.c_smul, one_mul, PolyF.pow]
  rw [((PolyF.mul_comm_eq _ _).trans ((PolyF.const_one_mul_eq _).trans
    ((PolyF.mul_comm_eq _ (PolyF.const 1)).trans (PolyF.const_one_mul_eq _)))) r]
  rcases r with _ | _ | r <;> simp [PolyF.c_lin]

private theorem BPoly.nonneg_singleton (u v : Nat) {c : ℚ} (hc : 0 ≤ c) : BPoly.nonneg [(u, v, c)] := fun t ht => by
  simp only [List.mem_singleton] at ht; subst ht; exact hc

private theorem bpoly_const_sub_prod_poly {U₁ U₂ : ℚ} {A₁ W₁ W₂ : BPoly} {P₂ : PolyF}
    (hU₂ : 0 ≤ U₂) (hA₁ : A₁.nonneg) (hW₁ : W₁.nonneg) (hW₂ : W₂.nonneg)
    (heq₁ : PolyEq (PolyF.sub (PolyF.const U₁) A₁.toPolyF) W₁.toPolyF)
    (heq₂ : PolyEq (PolyF.sub (PolyF.const U₂) P₂) W₂.toPolyF) :
    ∃ W : BPoly, W.nonneg ∧ PolyEq (PolyF.sub (PolyF.const (U₁ * U₂)) (A₁.toPolyF.mul P₂)) W.toPolyF := by
  refine ⟨BPoly.add (BPoly.smul U₂ W₁) (BPoly.mul A₁ W₂),
    BPoly.nonneg_add (BPoly.nonneg_smul hU₂ hW₁) (BPoly.nonneg_mul hA₁ hW₂), fun t => ?_⟩
  have hcp : PolyEq (PolyF.const (U₁ * U₂)) ((PolyF.const U₁).smul U₂) := fun m => by
    simp [PolyF.c_const]; split <;> ring
  have hcu : PolyEq (PolyF.const U₂) ((PolyF.const 1).smul U₂) := fun m => by simp [PolyF.c_const]
  have hm : PolyEq (A₁.toPolyF.mul (PolyF.const U₂)) (A₁.toPolyF.smul U₂) :=
    (PolyEq.mul (PolyEq.refl _) hcu).trans ((PolyF.mul_smul_eq U₂ _ _).trans
      (PolyEq.smul U₂ ((PolyF.mul_comm_eq _ _).trans (PolyF.const_one_mul_eq _))))
  rw [(BPoly.toPolyF_add_eq (BPoly.smul U₂ W₁) (BPoly.mul A₁ W₂)) t, PolyF.c_add,
    (BPoly.toPolyF_smul_eq U₂ W₁) t, PolyF.c_smul, ← heq₁ t, (BPoly.toPolyF_mul_eq A₁ W₂) t,
    (PolyEq.mul (PolyEq.refl _) heq₂.symm) t, (PolyF.mul_sub_eq A₁.toPolyF (PolyF.const U₂) P₂) t]
  simp only [PolyF.c_sub, PolyF.c_smul]; rw [hcp t, PolyF.c_smul, hm t, PolyF.c_smul]; ring

private theorem bpoly_const_sub_prod {U₁ U₂ : ℚ} {A₁ A₂ W₁ W₂ : BPoly}
    (hU₂ : 0 ≤ U₂) (hA₁ : A₁.nonneg) (hW₁ : W₁.nonneg) (hW₂ : W₂.nonneg)
    (heq₁ : PolyEq (PolyF.sub (PolyF.const U₁) A₁.toPolyF) W₁.toPolyF)
    (heq₂ : PolyEq (PolyF.sub (PolyF.const U₂) A₂.toPolyF) W₂.toPolyF) :
    ∃ W : BPoly, W.nonneg ∧ PolyEq (PolyF.sub (PolyF.const (U₁ * U₂)) (A₁.mul A₂).toPolyF) W.toPolyF := by
  obtain ⟨W, hW, heq⟩ := bpoly_const_sub_prod_poly hU₂ hA₁ hW₁ hW₂ heq₁ heq₂
  exact ⟨W, hW, fun t => by simp only [PolyF.c_sub]; rw [← heq t, PolyF.c_sub, (BPoly.toPolyF_mul_eq A₁ A₂) t]⟩

private theorem bpoly_mul_1mX_le_of_sub {P : PolyF} {W : BPoly} (hW : W.nonneg) {U : ℚ}
    (hU : 0 ≤ U) (heq : PolyEq (PolyF.sub (PolyF.const U) P) W.toPolyF) :
    (PolyF.mul (BPoly.toPolyF [(0, 1, 1)]) P).int01 ≤ U := by
  let W_tot := BPoly.add (BPoly.smul U [(1, 0, 1)]) (BPoly.mul [(0, 1, 1)] W)
  have hW_tot : W_tot.nonneg := BPoly.nonneg_add (BPoly.nonneg_smul hU (BPoly.nonneg_singleton 1 0 zero_le_one))
    (BPoly.nonneg_mul (BPoly.nonneg_singleton 0 1 zero_le_one) hW)
  have hU_eq : PolyEq (PolyF.sub (PolyF.const U) (PolyF.mul (BPoly.toPolyF [(0, 1, 1)]) P)) W_tot.toPolyF := fun r => by
    have hsplit : (PolyF.sub (PolyF.const 1) (BPoly.toPolyF [(0, 1, 1)])).c r = (BPoly.toPolyF [(1, 0, 1)]).c r := by
      rw [PolyF.c_sub, BPoly.toPolyF_term_1mX r, BPoly.toPolyF_term_X r]
      rcases r with _ | _ | r <;> simp [PolyF.c_const, PolyF.c_lin]
    have hc1 : PolyEq (PolyF.const U) ((PolyF.const 1).smul U) := fun m => by simp [PolyF.c_const]
    have hmU : PolyEq ((BPoly.toPolyF [(0, 1, 1)]).mul (PolyF.const U)) ((BPoly.toPolyF [(0, 1, 1)]).smul U) :=
      (PolyEq.mul (PolyEq.refl _) hc1).trans ((PolyF.mul_smul_eq U _ _).trans
        (PolyEq.smul U ((PolyF.mul_comm_eq _ _).trans (PolyF.const_one_mul_eq _))))
    rw [(BPoly.toPolyF_add_eq _ _) r, PolyF.c_add, (BPoly.toPolyF_smul_eq U [(1, 0, 1)]) r, PolyF.c_smul,
      ← hsplit, (BPoly.toPolyF_mul_eq [(0, 1, 1)] W) r, (PolyEq.mul (PolyEq.refl _) heq.symm) r,
      (PolyF.mul_sub_eq _ _ _) r]
    simp only [PolyF.c_sub]; rw [hmU r, hc1 r, PolyF.c_smul, PolyF.c_smul]; ring
  exact le_trans (PolyF.int01_le_of_sub_bpoly hW_tot hU_eq) (by simp [PolyF.int01, PolyF.const, PolyF.c])

private theorem bpoly_mul_1mX_nonneg_le {A W : BPoly} (hA : A.nonneg) (hW : W.nonneg) {U : ℚ}
    (hU : 0 ≤ U) (heq : PolyEq (PolyF.sub (PolyF.const U) A.toPolyF) W.toPolyF) :
    0 ≤ (PolyF.mul (BPoly.toPolyF [(0, 1, 1)]) A.toPolyF).int01 ∧
    (PolyF.mul (BPoly.toPolyF [(0, 1, 1)]) A.toPolyF).int01 ≤ U :=
  ⟨PolyF.int01_nonneg_of_eq_bpoly (BPoly.nonneg_mul (BPoly.nonneg_singleton 0 1 zero_le_one) hA)
      (BPoly.toPolyF_mul_eq _ _).symm, bpoly_mul_1mX_le_of_sub hW hU heq⟩

private theorem BPoly.toPolyF_deg2_zero (A : BPoly) (hbd : ∀ t ∈ A, t.1 + t.2.1 ≤ 2)
    {r : Nat} (hr : 3 ≤ r) : (BPoly.toPolyF A).c r = 0 := by
  have hdeg : (BPoly.toPolyF A).deg ≤ 2 := by
    induction A with
    | nil => dsimp [BPoly.toPolyF, PolyF.const]; omega
    | cons t L ih =>
        have hterm : (BPoly.termToPolyF t).deg ≤ 2 := by
          dsimp [BPoly.termToPolyF, PolyF.smul, PolyF.mul]
          have hp : ∀ (P : PolyF) (m : Nat), P.deg = 1 → (P.pow m).deg = m := by
            intro P m hm; induction m with | zero => rfl | succ m ihm =>
              change P.deg + (P.pow m).deg = m + 1; rw [hm, ihm]; omega
          rw [hp (PolyF.lin 0 1) t.1 rfl, hp (PolyF.lin 1 (-1)) t.2.1 rfl]
          exact hbd t List.mem_cons_self
        have hL := ih fun q hq => hbd q (List.mem_cons_of_mem t hq)
        change max (BPoly.termToPolyF t).deg (BPoly.toPolyF L).deg ≤ 2; omega
  exact PolyF.c_eq_zero_of_gt (by omega)

private theorem BPoly.toPolyF_quad3 (c₀ c₁ c₂ : ℚ) (r : Nat) :
    (BPoly.toPolyF [(0, 2, c₀), (1, 1, c₁), (2, 0, c₂)]).c r =
      if r = 0 then c₀ else if r = 1 then -2 * c₀ + c₁ else if r = 2 then c₀ - c₁ + c₂ else 0 := by
  have hmem : ∀ t ∈ ([(0, 2, c₀), (1, 1, c₁), (2, 0, c₂)] : BPoly), t.1 + t.2.1 ≤ 2 := by
    intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> dsimp <;> omega
  rcases Nat.lt_or_ge r 3 with hr3 | hr3
  · have h02 : PolyEq (BPoly.termToPolyF (0, 2, c₀)) (((PolyF.lin 1 (-1)).mul (PolyF.lin 1 (-1))).smul c₀) := by
      dsimp only [BPoly.termToPolyF, PolyF.pow]
      exact PolyEq.smul c₀ ((PolyF.const_one_mul_eq _).trans
        (PolyEq.mul (PolyEq.refl _) ((PolyF.mul_comm_eq _ _).trans (PolyF.const_one_mul_eq _))))
    have h11 : PolyEq (BPoly.termToPolyF (1, 1, c₁)) (((PolyF.lin 0 1).mul (PolyF.lin 1 (-1))).smul c₁) := by
      dsimp only [BPoly.termToPolyF, PolyF.pow]
      exact PolyEq.smul c₁ (PolyEq.mul ((PolyF.mul_comm_eq _ _).trans (PolyF.const_one_mul_eq _))
        ((PolyF.mul_comm_eq _ _).trans (PolyF.const_one_mul_eq _)))
    have h20 : PolyEq (BPoly.termToPolyF (2, 0, c₂)) (((PolyF.lin 0 1).mul (PolyF.lin 0 1)).smul c₂) := by
      dsimp only [BPoly.termToPolyF, PolyF.pow]
      exact PolyEq.smul c₂ (((PolyF.mul_comm_eq _ _).trans (PolyF.const_one_mul_eq _)).trans
        (PolyEq.mul (PolyEq.refl _) ((PolyF.mul_comm_eq _ _).trans (PolyF.const_one_mul_eq _))))
    simp only [BPoly.toPolyF, PolyF.c_add, PolyF.c_const, h02 r, h11 r, h20 r, PolyF.c_smul]
    interval_cases r
    · simp only [↓reduceIte, PolyF.c_mul_0, PolyF.c_lin]; ring
    · simp only [Nat.one_ne_zero, ↓reduceIte, PolyF.c_mul_1, PolyF.c_lin]; ring
    · simp only [show (2 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 1 from by decide, ↓reduceIte,
        PolyF.c_mul_2, PolyF.c_lin, Nat.one_ne_zero]; ring
  · rw [BPoly.toPolyF_deg2_zero _ hmem hr3]
    simp only [show r ≠ 0 from by omega, show r ≠ 1 from by omega, show r ≠ 2 from by omega, ↓reduceIte]

private theorem BPoly.toPolyF_sqLin (α β : ℚ) :
    PolyEq (BPoly.toPolyF (BPoly.sqLin α β))
      (PolyF.mul (PolyF.lin α (β - α)) (PolyF.lin α (β - α))) := by
  intro r
  have hsq : BPoly.sqLin α β = [(0, 2, α ^ 2), (1, 1, 2 * α * β), (2, 0, β ^ 2)] := rfl
  rw [hsq, BPoly.toPolyF_quad3]
  rcases Nat.lt_or_ge r 3 with hr3 | hr3
  · interval_cases r
    · simp only [↓reduceIte, PolyF.c_mul_0, PolyF.c_lin]; ring
    · simp only [PolyF.c_mul_1, PolyF.c_lin, Nat.one_ne_zero, ↓reduceIte]; ring
    · simp only [PolyF.c_mul_2, PolyF.c_lin, Nat.one_ne_zero, ↓reduceIte,
        show (2 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 1 from by decide]; ring
  · have hgt : (PolyF.mul (PolyF.lin α (β - α)) (PolyF.lin α (β - α))).deg < r := by
      change (PolyF.lin α (β - α)).deg + (PolyF.lin α (β - α)).deg < r
      dsimp [PolyF.lin]; omega
    rw [PolyF.c_eq_zero_of_gt hgt]
    simp only [show r ≠ 0 from by omega, show r ≠ 1 from by omega, show r ≠ 2 from by omega, ↓reduceIte]

/-- Remainder bound on `(1 - θ) * (bernShiftPoly k m a (b - a))''` over `[a, b]` (`0 < a ≤ b < 1`). -/
theorem bernShiftPoly_rem_abs_le (k m : Nat) {a b : ℚ}
    (ha₀ : 0 < a) (hab : a ≤ b) (hb₁ : b < 1) :
    let h := b - a
    let da := (k : ℚ) * (1 - a) - (m : ℚ) * a
    let rval := (PolyF.mul (PolyF.lin 1 (-1)) (bernShiftPoly k m a h).deriv.deriv).int01
    |rval| ≤ h ^ 2 *
      (if k = 0 then (m * (m - 1) : Nat) * (1 - a) ^ (m - 2)
       else if m = 0 then (k * (k - 1) : Nat) * b ^ (k - 2)
       else if k = 1 ∧ m = 1 then 2
       else if k = 1 then (m : ℚ) * (1 - a) ^ (m - 2) * (((m - 1 : Nat) : ℚ) * b + 2 * (1 - a))
       else if m = 1 then (k : ℚ) * b ^ (k - 2) * (((k - 1 : Nat) : ℚ) * (1 - a) + 2 * b)
       else b ^ (k - 2) * (1 - a) ^ (m - 2) *
         (2 * da ^ 2 + 2 * ((k + m : Nat) : ℚ) ^ 2 * h ^ 2 +
           (k : ℚ) * (1 - a) ^ 2 + (m : ℚ) * b ^ 2)) := by
  intro h da rval
  have ha1 : a < 1 := lt_of_le_of_lt hab hb₁
  have hb₀ : 0 ≤ b := le_of_lt (lt_of_lt_of_le ha₀ hab)
  have h1a₀ : 0 ≤ 1 - a := le_of_lt (sub_pos.mpr ha1)
  have hpB : (pB a b).nonneg := pB_nonneg (le_of_lt ha₀) hb₀
  have hqB : (qB a b).nonneg := qB_nonneg (le_of_lt ha1) (le_of_lt hb₁)
  have hh0 : 0 ≤ h := sub_nonneg.mpr hab
  have hp_le := bpoly_pow_le_const b hb₀ (pB a b) hpB [(0, 1, h)]
    (fun t ht => by simp only [List.mem_singleton] at ht; subst ht; exact hh0) (const_sub_pB a b)
  have hq_le := bpoly_pow_le_const (1 - a) h1a₀ (qB a b) hqB [(1, 0, h)]
    (fun t ht => by simp only [List.mem_singleton] at ht; subst ht; exact hh0) (const_sub_qB a b)
  have hpowB : ∀ r s, PolyEq (bernShiftPoly r s a h)
      (BPoly.toPolyF (BPoly.mul (BPoly.pow (pB a b) r) (BPoly.pow (qB a b) s))) := fun r s => by
    have hpow_eq : ∀ (P₁ P₂ : PolyF) (t : Nat), PolyEq P₁ P₂ → PolyEq (P₁.pow t) (P₂.pow t) := by
      intro P₁ P₂ t ht; induction t with | zero => exact PolyEq.refl _ | succ t ih => exact PolyEq.mul ht ih
    exact (PolyEq.mul (hpow_eq _ _ r (pB_toPolyF a b).symm)
        (hpow_eq _ _ s (qB_toPolyF a b).symm)).trans
      ((PolyEq.mul (BPoly.toPolyF_pow_eq (pB a b) r).symm
        (BPoly.toPolyF_pow_eq (qB a b) s).symm).trans (BPoly.toPolyF_mul_eq _ _).symm)
  have hprod_const : ∀ r s, ∃ W : BPoly, W.nonneg ∧
      PolyEq (PolyF.sub (PolyF.const (b ^ r * (1 - a) ^ s))
        (BPoly.toPolyF (BPoly.mul (BPoly.pow (pB a b) r) (BPoly.pow (qB a b) s)))) W.toPolyF := fun r s => by
    obtain ⟨Wp, hWp, hWpeq⟩ := hp_le r
    obtain ⟨Wq, hWq, hWqeq⟩ := hq_le s
    exact bpoly_const_sub_prod (pow_nonneg h1a₀ s) (BPoly.nonneg_pow hpB r) hWp hWq hWpeq hWqeq
  have hBnn : ∀ r s, (BPoly.mul (BPoly.pow (pB a b) r) (BPoly.pow (qB a b) s)).nonneg := fun r s =>
    BPoly.nonneg_mul (BPoly.nonneg_pow hpB r) (BPoly.nonneg_pow hqB s)
  have hterm_bd : ∀ r s,
      0 ≤ (PolyF.mul (BPoly.toPolyF [(0, 1, 1)]) (bernShiftPoly r s a h)).int01 ∧
      (PolyF.mul (BPoly.toPolyF [(0, 1, 1)]) (bernShiftPoly r s a h)).int01 ≤ b ^ r * (1 - a) ^ s := by
    intro r s
    obtain ⟨W, hW, hWeq⟩ := hprod_const r s
    have hb := bpoly_mul_1mX_nonneg_le (hBnn r s) hW
      (mul_nonneg (pow_nonneg hb₀ r) (pow_nonneg h1a₀ s)) hWeq
    rwa [← (PolyEq.mul (PolyEq.refl _) (hpowB r s)).int01] at hb
  have hrval_eq :
      rval = h ^ 2 * (PolyF.mul (BPoly.toPolyF [(0, 1, 1)])
        (PolyF.sub (PolyF.add
            (PolyF.smul ((k * (k - 1) : Nat) : ℚ) (bernShiftPoly (k - 2) m a h))
            (PolyF.smul ((m * (m - 1) : Nat) : ℚ) (bernShiftPoly k (m - 2) a h)))
          (PolyF.smul ((2 * k * m : Nat) : ℚ) (bernShiftPoly (k - 1) (m - 1) a h)))).int01 := by
    dsimp only [rval]
    have hmul := (PolyEq.mul BPoly.toPolyF_term_1mX.symm (bernShiftPoly_deriv2_eq k m a h)).trans
      (PolyF.mul_smul_eq (h ^ 2) _ _)
    rw [hmul.int01, PolyF.int01_smul]
  rw [hrval_eq, abs_mul, abs_of_nonneg (sq_nonneg h)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg h)
  have hdist : ∀ (c₁ c₂ c₃ : ℚ) (P₁ P₂ P₃ : PolyF),
      (PolyF.mul (BPoly.toPolyF [(0, 1, 1)])
        (PolyF.sub (PolyF.add (PolyF.smul c₁ P₁) (PolyF.smul c₂ P₂)) (PolyF.smul c₃ P₃))).int01 =
        c₁ * (PolyF.mul (BPoly.toPolyF [(0, 1, 1)]) P₁).int01 +
        c₂ * (PolyF.mul (BPoly.toPolyF [(0, 1, 1)]) P₂).int01 -
        c₃ * (PolyF.mul (BPoly.toPolyF [(0, 1, 1)]) P₃).int01 := by
    intro c₁ c₂ c₃ P₁ P₂ P₃
    let B1 := BPoly.toPolyF [(0, 1, 1)]
    have heq : PolyEq (B1.mul ((P₁.smul c₁).add (P₂.smul c₂) |>.sub (P₃.smul c₃)))
        (((B1.mul P₁).smul c₁).add ((B1.mul P₂).smul c₂) |>.sub ((B1.mul P₃).smul c₃)) :=
      (PolyF.mul_sub_eq B1 ((P₁.smul c₁).add (P₂.smul c₂)) (P₃.smul c₃)).trans
        (PolyEq.sub ((PolyF.mul_add_eq B1 (P₁.smul c₁) (P₂.smul c₂)).trans
          (PolyEq.add (PolyF.mul_smul_eq c₁ B1 P₁) (PolyF.mul_smul_eq c₂ B1 P₂)))
          (PolyF.mul_smul_eq c₃ B1 P₃))
    rw [heq.int01, PolyF.int01_sub, PolyF.int01_add, PolyF.int01_smul, PolyF.int01_smul, PolyF.int01_smul]
  rw [hdist]
  by_cases hk0 : k = 0
  · subst hk0
    simp only [↓reduceIte, Nat.zero_mul, Nat.mul_zero, Nat.cast_zero, zero_mul, zero_add, sub_zero]
    have hm := hterm_bd 0 (m - 2)
    rw [pow_zero, one_mul] at hm
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hm.1)]
    exact mul_le_mul_of_nonneg_left hm.2 (Nat.cast_nonneg _)
  · by_cases hm0 : m = 0
    · subst hm0
      simp only [hk0, ↓reduceIte, Nat.mul_zero, Nat.zero_mul, Nat.cast_zero, zero_mul, add_zero, sub_zero]
      have hk := hterm_bd (k - 2) 0
      rw [pow_zero, mul_one] at hk
      rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hk.1)]
      exact mul_le_mul_of_nonneg_left hk.2 (Nat.cast_nonneg _)
    · by_cases hk11 : k = 1 ∧ m = 1
      · rcases hk11 with ⟨rfl, rfl⟩
        simp only [one_ne_zero, ↓reduceIte, and_self, Nat.sub_self, Nat.mul_zero, Nat.cast_zero,
          zero_mul, add_zero, zero_add, zero_sub, abs_neg]
        have hb0 := hterm_bd 0 0
        simp only [pow_zero, mul_one] at hb0
        rw [abs_of_nonneg (mul_nonneg (by norm_num) hb0.1)]
        have hle2 : (2 : ℚ) * (PolyF.mul (BPoly.toPolyF [(0, 1, 1)]) (bernShiftPoly 0 0 a h)).int01 ≤ 2 := by
          simpa using mul_le_mul_of_nonneg_left hb0.2 (by norm_num : (0 : ℚ) ≤ 2)
        exact hle2
      · by_cases hk1 : k = 1
        · subst hk1
          have hm1 : m ≠ 1 := fun h1 => hk11 ⟨rfl, h1⟩
          have hm2 : 2 ≤ m := by omega
          simp only [one_ne_zero, hm0, ↓reduceIte, hm1, and_false, Nat.sub_self, Nat.mul_zero,
            Nat.cast_zero, zero_mul, zero_add, Nat.mul_one, Nat.one_mul]
          have ha_bd := hterm_bd 1 (m - 2)
          have hb_bd := hterm_bd 0 (m - 1)
          rw [pow_one] at ha_bd; rw [pow_zero, one_mul] at hb_bd
          have hXnn : 0 ≤ ((m * (m - 1) : Nat) : ℚ) *
              (PolyF.mul (BPoly.toPolyF [(0, 1, 1)]) (bernShiftPoly 1 (m - 2) a h)).int01 :=
            mul_nonneg (Nat.cast_nonneg _) ha_bd.1
          have hYnn : 0 ≤ ((2 * m : Nat) : ℚ) *
              (PolyF.mul (BPoly.toPolyF [(0, 1, 1)]) (bernShiftPoly 0 (m - 1) a h)).int01 :=
            mul_nonneg (Nat.cast_nonneg _) hb_bd.1
          have hXle := mul_le_mul_of_nonneg_left ha_bd.2 (Nat.cast_nonneg (m * (m - 1)))
          have hYle := mul_le_mul_of_nonneg_left hb_bd.2 (Nat.cast_nonneg (2 * m))
          have hm_eq : (1 - a) ^ (m - 1) = (1 - a) ^ (m - 2) * (1 - a) := by
            rw [show m - 1 = (m - 2) + 1 from by omega, pow_succ]
          refine le_trans (abs_sub _ _) ?_
          rw [abs_of_nonneg hXnn, abs_of_nonneg hYnn]
          refine le_trans (add_le_add hXle hYle) ?_
          rw [hm_eq]; push_cast; ring_nf; exact le_refl _
        · by_cases hm1 : m = 1
          · subst hm1
            have hk2 : 2 ≤ k := by omega
            simp only [hk0, one_ne_zero, hk1, false_and, ↓reduceIte, Nat.sub_self, Nat.mul_zero,
              Nat.cast_zero, zero_mul, add_zero, Nat.mul_one]
            have ha_bd := hterm_bd (k - 2) 1
            have hb_bd := hterm_bd (k - 1) 0
            rw [pow_one] at ha_bd; rw [pow_zero, mul_one] at hb_bd
            have hXnn : 0 ≤ ((k * (k - 1) : Nat) : ℚ) *
                (PolyF.mul (BPoly.toPolyF [(0, 1, 1)]) (bernShiftPoly (k - 2) 1 a h)).int01 :=
              mul_nonneg (Nat.cast_nonneg _) ha_bd.1
            have hYnn : 0 ≤ ((2 * k : Nat) : ℚ) *
                (PolyF.mul (BPoly.toPolyF [(0, 1, 1)]) (bernShiftPoly (k - 1) 0 a h)).int01 :=
              mul_nonneg (Nat.cast_nonneg _) hb_bd.1
            have hXle := mul_le_mul_of_nonneg_left ha_bd.2 (Nat.cast_nonneg (k * (k - 1)))
            have hYle := mul_le_mul_of_nonneg_left hb_bd.2 (Nat.cast_nonneg (2 * k))
            have hk_eq : b ^ (k - 1) = b ^ (k - 2) * b := by
              rw [show k - 1 = (k - 2) + 1 from by omega, pow_succ]
            refine le_trans (abs_sub _ _) ?_
            rw [abs_of_nonneg hXnn, abs_of_nonneg hYnn]
            refine le_trans (add_le_add hXle hYle) ?_
            rw [hk_eq]; push_cast; ring_nf; exact le_refl _
          · simp only [hk0, hm0, hk1, hm1, ↓reduceIte, and_false]
            have hk2 : 2 ≤ k := by omega
            have hm2 : 2 ≤ m := by omega
            let B0 := BPoly.mul (BPoly.pow (pB a b) (k - 2)) (BPoly.pow (qB a b) (m - 2))
            have hB0 : B0.nonneg := hBnn (k - 2) (m - 2)
            let s : ℚ := ((k + m : Nat) : ℚ) * h
            let Bx := BPoly.mul B0 (BPoly.sqLin da (da - s))
            let Ry := BPoly.add (BPoly.smul (k : ℚ) (BPoly.pow (qB a b) 2))
              (BPoly.smul (m : ℚ) (BPoly.pow (pB a b) 2))
            let By := BPoly.mul B0 Ry
            have hRy_nn : Ry.nonneg := BPoly.nonneg_add
              (BPoly.nonneg_smul (Nat.cast_nonneg _) (BPoly.nonneg_pow hqB 2))
              (BPoly.nonneg_smul (Nat.cast_nonneg _) (BPoly.nonneg_pow hpB 2))
            have hBx_nn : 0 ≤ (PolyF.mul (BPoly.toPolyF [(0, 1, 1)]) Bx.toPolyF).int01 := by
              have heq : PolyEq ((BPoly.toPolyF [(0, 1, 1)]).mul Bx.toPolyF)
                  (BPoly.toPolyF (BPoly.mul (BPoly.sqLin da (da - s)) (BPoly.mul [(0, 1, 1)] B0))) :=
                (PolyEq.mul (PolyEq.refl _) (BPoly.toPolyF_mul_eq _ _)).trans
                  ((PolyF.mul_assoc_eq _ _ _).symm.trans
                    ((PolyEq.mul (BPoly.toPolyF_mul_eq _ _).symm (PolyEq.refl _)).trans
                      ((PolyF.mul_comm_eq _ _).trans (BPoly.toPolyF_mul_eq _ _).symm)))
              rw [heq.int01, BPoly.toPolyF_int01]
              exact bpoly_int01_mul_sqLin_nonneg da (da - s)
                (BPoly.nonneg_mul (BPoly.nonneg_singleton 0 1 zero_le_one) hB0)
            have hWsq_nn : BPoly.nonneg [(0, 2, da ^ 2 + 2 * s ^ 2),
                (1, 1, (da + s) ^ 2 + da ^ 2 + 3 * s ^ 2), (2, 0, (da + s) ^ 2)] := by
              intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
              rcases ht with rfl | rfl | rfl
              · exact add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _))
              · exact add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_nonneg (by norm_num) (sq_nonneg _))
              · exact sq_nonneg _
            have hWsq_eq : PolyEq (PolyF.sub (PolyF.const (2 * da ^ 2 + 2 * s ^ 2))
                (BPoly.toPolyF (BPoly.sqLin da (da - s))))
                (BPoly.toPolyF [(0, 2, da ^ 2 + 2 * s ^ 2),
                  (1, 1, (da + s) ^ 2 + da ^ 2 + 3 * s ^ 2), (2, 0, (da + s) ^ 2)]) := fun r => by
              have hsq' : BPoly.sqLin da (da - s) =
                  [(0, 2, da ^ 2), (1, 1, 2 * da * (da - s)), (2, 0, (da - s) ^ 2)] := rfl
              rw [PolyF.c_sub, PolyF.c_const, hsq', BPoly.toPolyF_quad3, BPoly.toPolyF_quad3]
              rcases Nat.lt_or_ge r 3 with hr3 | hr3
              · interval_cases r <;> (simp; try ring)
              · simp only [show r ≠ 0 from by omega, show r ≠ 1 from by omega,
                  show r ≠ 2 from by omega, ↓reduceIte, sub_zero]
            have hUX : 0 ≤ 2 * da ^ 2 + 2 * s ^ 2 :=
              add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (mul_nonneg (by norm_num) (sq_nonneg _))
            obtain ⟨W0, hW0, hW0eq⟩ := hprod_const (k - 2) (m - 2)
            obtain ⟨Wx, hWx, hWxeq⟩ := bpoly_const_sub_prod hUX hB0 hW0 hWsq_nn hW0eq hWsq_eq
            have hBx_ub : (PolyF.mul (BPoly.toPolyF [(0, 1, 1)]) Bx.toPolyF).int01 ≤
                b ^ (k - 2) * (1 - a) ^ (m - 2) * (2 * da ^ 2 + 2 * s ^ 2) :=
              bpoly_mul_1mX_le_of_sub hWx (mul_nonneg (mul_nonneg (pow_nonneg hb₀ _) (pow_nonneg h1a₀ _)) hUX) hWxeq
            obtain ⟨Wq2, hWq2, hWq2eq⟩ := hq_le 2; obtain ⟨Wp2, hWp2, hWp2eq⟩ := hp_le 2
            let UY : ℚ := (k : ℚ) * (1 - a) ^ 2 + (m : ℚ) * b ^ 2
            have hUY : 0 ≤ UY := add_nonneg
              (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h1a₀ _))
              (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hb₀ _))
            let WRy := BPoly.add (BPoly.smul (k : ℚ) Wq2) (BPoly.smul (m : ℚ) Wp2)
            have hWRy_nn : WRy.nonneg := BPoly.nonneg_add
              (BPoly.nonneg_smul (Nat.cast_nonneg _) hWq2) (BPoly.nonneg_smul (Nat.cast_nonneg _) hWp2)
            have hWRy_eq : PolyEq (PolyF.sub (PolyF.const UY) Ry.toPolyF) WRy.toPolyF := fun r => by
              have hcUY : (PolyF.const UY).c r =
                  ((PolyF.const ((1 - a) ^ 2)).smul (k : ℚ)).c r +
                    ((PolyF.const (b ^ 2)).smul (m : ℚ)).c r := by
                simp [UY, PolyF.c_const]; split <;> ring
              rw [(BPoly.toPolyF_add_eq _ _) r, PolyF.c_add, (BPoly.toPolyF_smul_eq _ _) r,
                (BPoly.toPolyF_smul_eq _ _) r, PolyF.c_smul, PolyF.c_smul, ← hWq2eq r, ← hWp2eq r,
                PolyF.c_sub, PolyF.c_sub, PolyF.c_sub, hcUY, PolyF.c_smul, PolyF.c_smul,
                (BPoly.toPolyF_add_eq _ _) r, PolyF.c_add, (BPoly.toPolyF_smul_eq _ _) r,
                (BPoly.toPolyF_smul_eq _ _) r, PolyF.c_smul, PolyF.c_smul]; ring
            obtain ⟨Wy, hWy, hWyeq⟩ := bpoly_const_sub_prod hUY hB0 hW0 hWRy_nn hW0eq hWRy_eq
            have hBy_bd := bpoly_mul_1mX_nonneg_le (BPoly.nonneg_mul hB0 hRy_nn) hWy
              (mul_nonneg (mul_nonneg (pow_nonneg hb₀ _) (pow_nonneg h1a₀ _)) hUY) hWyeq
            let P := PolyF.lin a h; let Q := PolyF.lin (1 - a) (-h)
            have hP_eq := pB_toPolyF a b; have hQ_eq := qB_toPolyF a b
            have hP2_eq : PolyEq (BPoly.toPolyF (BPoly.pow (pB a b) 2)) (P.pow 2) :=
              (BPoly.toPolyF_pow_eq _ 2).trans (PolyEq.mul hP_eq (PolyEq.mul hP_eq (PolyEq.refl _)))
            have hQ2_eq : PolyEq (BPoly.toPolyF (BPoly.pow (qB a b) 2)) (Q.pow 2) :=
              (BPoly.toPolyF_pow_eq _ 2).trans (PolyEq.mul hQ_eq (PolyEq.mul hQ_eq (PolyEq.refl _)))
            have hsq_eq : PolyEq (BPoly.toPolyF (BPoly.sqLin da (da - s)))
                (PolyF.mul (PolyF.lin da (-s)) (PolyF.lin da (-s))) := by
              have hs1 : da - s - da = -s := by ring
              simpa [hs1] using BPoly.toPolyF_sqLin da (da - s)
            have hid_base : PolyEq
                (PolyF.sub (PolyF.mul (PolyF.lin da (-s)) (PolyF.lin da (-s)))
                  (PolyF.add (PolyF.smul (k : ℚ) (Q.pow 2)) (PolyF.smul (m : ℚ) (P.pow 2))))
                (PolyF.sub (PolyF.add (PolyF.smul ((k * (k - 1) : Nat) : ℚ) (Q.pow 2))
                    (PolyF.smul ((m * (m - 1) : Nat) : ℚ) (P.pow 2)))
                  (PolyF.smul ((2 * k * m : Nat) : ℚ) (P.mul Q))) := fun r => by
              have hpow2 : ∀ A : PolyF, PolyEq (A.pow 2) (A.mul A) := fun A =>
                PolyEq.mul (PolyEq.refl A) ((PolyF.mul_comm_eq A (PolyF.const 1)).trans (PolyF.const_one_mul_eq A))
              rw [PolyF.c_sub, PolyF.c_add, PolyF.c_smul, PolyF.c_smul,
                PolyF.c_sub, PolyF.c_add, PolyF.c_smul, PolyF.c_smul, PolyF.c_smul, hpow2 Q r, hpow2 P r]
              rcases Nat.lt_or_ge r 3 with hr3 | hr3
              · have hkp : (k : ℚ) * ((k - 1 : Nat) : ℚ) = (k : ℚ) * ((k : ℚ) - 1) := by
                  congr 1; exact Nat.cast_pred (by omega)
                have hmp : (m : ℚ) * ((m - 1 : Nat) : ℚ) = (m : ℚ) * ((m : ℚ) - 1) := by
                  congr 1; exact Nat.cast_pred (by omega)
                push_cast [Nat.cast_add]; rw [hkp, hmp]
                interval_cases r
                · simp only [PolyF.c_mul_0, PolyF.c_lin, ↓reduceIte, P, Q, da, s]; ring
                · simp only [PolyF.c_mul_1, PolyF.c_lin, P, Q, da, s]; norm_num; ring
                · simp only [PolyF.c_mul_2, PolyF.c_lin, P, Q, da, s]; norm_num; ring
              · have hmg : ∀ A B : PolyF, A.deg = 1 → B.deg = 1 → (A.mul B).c r = 0 := fun A B hA hB =>
                  PolyF.c_eq_zero_of_gt (by change A.deg + B.deg < r; rw [hA, hB]; omega)
                rw [hmg (PolyF.lin da (-s)) (PolyF.lin da (-s)) rfl rfl,
                  hmg Q Q rfl rfl, hmg P P rfl rfl, hmg P Q rfl rfl]; ring
            have hshift_eq : ∀ u v, PolyEq (bernShiftPoly (k - 2 + u) (m - 2 + v) a h)
                (B0.toPolyF.mul ((P.pow u).mul (Q.pow v))) := fun u v => by
              have h4 : PolyEq (((P.pow (k - 2)).mul (P.pow u)).mul ((Q.pow (m - 2)).mul (Q.pow v)))
                  (((P.pow (k - 2)).mul (Q.pow (m - 2))).mul ((P.pow u).mul (Q.pow v))) :=
                (PolyF.mul_assoc_eq _ _ _).trans ((PolyEq.mul (PolyEq.refl _)
                  ((PolyF.mul_assoc_eq _ _ _).symm.trans ((PolyEq.mul (PolyF.mul_comm_eq _ _)
                    (PolyEq.refl _)).trans (PolyF.mul_assoc_eq _ _ _)))).trans
                  (PolyF.mul_assoc_eq _ _ _).symm)
              exact (PolyEq.mul (PolyF.pow_add_eq P (k - 2) u) (PolyF.pow_add_eq Q (m - 2) v)).trans
                (h4.trans (PolyEq.mul (hpowB (k - 2) (m - 2)) (PolyEq.refl _)))
            have hB_km : PolyEq (bernShiftPoly (k - 2) m a h) (B0.toPolyF.mul (Q.pow 2)) := by
              have h := hshift_eq 0 2; rw [Nat.add_zero, show m - 2 + 2 = m from by omega] at h
              exact h.trans (PolyEq.mul (PolyEq.refl _) (PolyF.const_one_mul_eq _))
            have hB_mk : PolyEq (bernShiftPoly k (m - 2) a h) (B0.toPolyF.mul (P.pow 2)) := by
              have h := hshift_eq 2 0; rw [Nat.add_zero, show k - 2 + 2 = k from by omega] at h
              exact h.trans (PolyEq.mul (PolyEq.refl _) ((PolyF.mul_comm_eq _ _).trans (PolyF.const_one_mul_eq _)))
            have hB_11 : PolyEq (bernShiftPoly (k - 1) (m - 1) a h) (B0.toPolyF.mul (P.mul Q)) := by
              have h := hshift_eq 1 1; rw [show k - 2 + 1 = k - 1 from by omega,
                show m - 2 + 1 = m - 1 from by omega] at h
              exact h.trans (PolyEq.mul (PolyEq.refl _) (PolyEq.mul
                ((PolyF.mul_comm_eq _ _).trans (PolyF.const_one_mul_eq _))
                ((PolyF.mul_comm_eq _ _).trans (PolyF.const_one_mul_eq _))))
            have hfull_eq : PolyEq (PolyF.sub (PolyF.add
                  (PolyF.smul ((k * (k - 1) : Nat) : ℚ) (bernShiftPoly (k - 2) m a h))
                  (PolyF.smul ((m * (m - 1) : Nat) : ℚ) (bernShiftPoly k (m - 2) a h)))
                (PolyF.smul ((2 * k * m : Nat) : ℚ) (bernShiftPoly (k - 1) (m - 1) a h)))
                (PolyF.sub Bx.toPolyF By.toPolyF) := by
              let ckm : ℚ := ((k * (k - 1) : Nat) : ℚ)
              let cmk : ℚ := ((m * (m - 1) : Nat) : ℚ)
              let c11 : ℚ := ((2 * k * m : Nat) : ℚ)
              have hL1 : PolyEq (PolyF.sub (PolyF.add (PolyF.smul ckm (bernShiftPoly (k - 2) m a h))
                    (PolyF.smul cmk (bernShiftPoly k (m - 2) a h)))
                  (PolyF.smul c11 (bernShiftPoly (k - 1) (m - 1) a h)))
                  (B0.toPolyF.mul (PolyF.sub (PolyF.add (PolyF.smul ckm (Q.pow 2)) (PolyF.smul cmk (P.pow 2)))
                    (PolyF.smul c11 (P.mul Q)))) :=
                (PolyEq.sub (PolyEq.add ((PolyEq.smul ckm hB_km).trans (PolyF.mul_smul_eq ckm _ _).symm)
                      ((PolyEq.smul cmk hB_mk).trans (PolyF.mul_smul_eq cmk _ _).symm))
                    ((PolyEq.smul c11 hB_11).trans (PolyF.mul_smul_eq c11 _ _).symm)).trans
                  ((PolyEq.sub (PolyF.mul_add_eq B0.toPolyF _ _).symm (PolyEq.refl _)).trans
                    (PolyF.mul_sub_eq B0.toPolyF _ _).symm)
              have hR1 : PolyEq (PolyF.sub Bx.toPolyF By.toPolyF)
                  (B0.toPolyF.mul (PolyF.sub (PolyF.mul (PolyF.lin da (-s)) (PolyF.lin da (-s)))
                    (PolyF.add (PolyF.smul (k : ℚ) (Q.pow 2)) (PolyF.smul (m : ℚ) (P.pow 2))))) :=
                (PolyEq.sub ((BPoly.toPolyF_mul_eq B0 _).trans (PolyEq.mul (PolyEq.refl _) hsq_eq))
                    ((BPoly.toPolyF_mul_eq B0 _).trans (PolyEq.mul (PolyEq.refl _)
                      ((BPoly.toPolyF_add_eq _ _).trans (PolyEq.add
                        ((BPoly.toPolyF_smul_eq (k : ℚ) _).trans (PolyEq.smul (k : ℚ) hQ2_eq))
                        ((BPoly.toPolyF_smul_eq (m : ℚ) _).trans (PolyEq.smul (m : ℚ) hP2_eq))))))).trans
                  (PolyF.mul_sub_eq B0.toPolyF _ _).symm
              exact hL1.trans ((PolyEq.mul (PolyEq.refl _) hid_base.symm).trans hR1.symm)
            have hmain_int : ((k * (k - 1) : Nat) : ℚ) *
                  (PolyF.mul (BPoly.toPolyF [(0, 1, 1)]) (bernShiftPoly (k - 2) m a h)).int01 +
                ((m * (m - 1) : Nat) : ℚ) *
                  (PolyF.mul (BPoly.toPolyF [(0, 1, 1)]) (bernShiftPoly k (m - 2) a h)).int01 -
                ((2 * k * m : Nat) : ℚ) *
                  (PolyF.mul (BPoly.toPolyF [(0, 1, 1)]) (bernShiftPoly (k - 1) (m - 1) a h)).int01 =
                (PolyF.mul (BPoly.toPolyF [(0, 1, 1)]) Bx.toPolyF).int01 -
                  (PolyF.mul (BPoly.toPolyF [(0, 1, 1)]) By.toPolyF).int01 := by
              rw [← hdist, ((PolyEq.mul (PolyEq.refl _) hfull_eq).trans (PolyF.mul_sub_eq _ _ _)).int01,
                PolyF.int01_sub]
            rw [hmain_int]; refine le_trans (abs_sub _ _) ?_
            rw [abs_of_nonneg hBx_nn, abs_of_nonneg hBy_bd.1]
            refine le_trans (add_le_add hBx_ub hBy_bd.2) ?_
            dsimp only [UY, s]; ring_nf; exact le_refl _

/-- Expectation of `hammingWeight x` under `Bern(p)^n` equals `n * p`. -/
theorem bernCol_weight_expect (n : Nat) (p : ℚ) :
    ratSum (allF2Vecs n) (fun x => bernWeight p x * (hammingWeight x : ℚ)) = (n : ℚ) * p := by
  induction n with
  | zero =>
      have h0 : allF2Vecs 0 = [Fin.elim0] := by
        dsimp only [allF2Vecs, TreeCPDensityCore.allFinFuns]
      rw [h0, ratSum_cons, ratSum_nil, add_zero]
      simp [hammingWeight]
  | succ n ih =>
      rw [ratSum_allF2Vecs_succ]
      have hf : ratSum (allF2Vecs n)
          (fun x => bernWeight p (Fin.cases false x) * (hammingWeight (Fin.cases false x) : ℚ)) =
          (1 - p) * ratSum (allF2Vecs n) (fun x => bernWeight p x * (hammingWeight x : ℚ)) := by
        rw [ratSum_mul_left]
        exact ratSum_congr fun x _ => by rw [bernWeight_cases, hammingWeight_cases]; simp; ring
      have ht : ratSum (allF2Vecs n)
          (fun x => bernWeight p (Fin.cases true x) * (hammingWeight (Fin.cases true x) : ℚ)) =
          p * (ratSum (allF2Vecs n) (bernWeight p) +
            ratSum (allF2Vecs n) (fun x => bernWeight p x * (hammingWeight x : ℚ))) := by
        rw [← ratSum_add, ratSum_mul_left]
        exact ratSum_congr fun x _ => by rw [bernWeight_cases, hammingWeight_cases]; simp; ring
      rw [hf, ht, bernWeight_sum_eq_one, ih]; push_cast; ring

private def quadRemTerm (a b : ℚ) (k m : Nat) : ℚ :=
  let h := b - a
  if k = 0 then (m * (m - 1) : Nat) * (1 - a) ^ (m - 2)
  else if m = 0 then (k * (k - 1) : Nat) * b ^ (k - 2)
  else if k = 1 ∧ m = 1 then 2
  else if k = 1 then (m : ℚ) * (1 - a) ^ (m - 2) * (((m - 1 : Nat) : ℚ) * b + 2 * (1 - a))
  else if m = 1 then (k : ℚ) * b ^ (k - 2) * (((k - 1 : Nat) : ℚ) * (1 - a) + 2 * b)
  else b ^ (k - 2) * (1 - a) ^ (m - 2) *
    (2 * ((k : ℚ) * (1 - a) - (m : ℚ) * a) ^ 2 + 2 * ((k + m : Nat) : ℚ) ^ 2 * h ^ 2 +
      (k : ℚ) * (1 - a) ^ 2 + (m : ℚ) * b ^ 2)

private theorem ratSum_allF2Vecs_sub_wt (n : Nat) (P : Nat → ℚ) :
    ratSum (allF2Vecs n) (fun x => P (n - hammingWeight x)) = ratSum (allF2Vecs n) (fun x => P (hammingWeight x)) := by
  rw [← ratSum_allF2Vecs_bitFlip n (fun x => P (n - hammingWeight x))]
  exact ratSum_congr fun x _ => by rw [hammingWeight_bitFlipVec, Nat.sub_sub_self (hammingWeight_le_dim x)]

private theorem quad_pt_identity {N : Nat} {a b : ℚ} (ha₀ : 0 < a) (hab : a ≤ b) (hb₁ : b < 1)
    (f : F2Vec N → ℚ) (x : F2Vec N) :
    bernWeight b x * f x - bernWeight a x * f x -
        (b - a) * (bernWeight a x * (((hammingWeight x : ℚ) - (N : ℚ) * a) / (a * (1 - a))) * f x) =
      f x * (PolyF.mul (PolyF.lin 1 (-1))
        (bernShiftPoly (hammingWeight x) (N - hammingWeight x) a (b - a)).deriv.deriv).int01 := by
  have hN_cast : (N : ℚ) = (hammingWeight x : ℚ) + ((N - hammingWeight x : Nat) : ℚ) := by
    exact_mod_cast (Nat.add_sub_of_le (hammingWeight_le_dim x)).symm
  have hda : (hammingWeight x : ℚ) * (1 - a) - ((N - hammingWeight x : Nat) : ℚ) * a =
      (hammingWeight x : ℚ) - (N : ℚ) * a := by rw [hN_cast]; ring
  have hend := bernShiftPoly_endpoints (hammingWeight x) (N - hammingWeight x) a b ha₀ hab hb₁
  have htay := polyF_taylor_remainder (bernShiftPoly (hammingWeight x) (N - hammingWeight x) a (b - a))
  dsimp only at hend; rw [← htay, hend.1, hend.2.1, hend.2.2, hda]; dsimp only [bernWeight]; ring

private theorem quad_k0_sum_le (N : Nat) {a b : ℚ} (ha₀ : 0 < a) (hab : a ≤ b) (hb₁ : b < 1) :
    ratSum (allF2Vecs N) (fun x =>
        if hammingWeight x = 0 then ((N * (N - 1) : Nat) : ℚ) * (1 - a) ^ (N - 2) else 0) ≤
      (N : ℚ) / (a * (1 - b)) := by
  have ha1 : a < 1 := lt_of_le_of_lt hab hb₁; have h1b₀ : 0 < 1 - b := sub_pos.mpr hb₁
  have h1b₁ : 1 - b ≤ 1 := sub_le_self 1 (le_of_lt (lt_of_lt_of_le ha₀ hab))
  have hab_pos : 0 < a * (1 - b) := mul_pos ha₀ h1b₀
  have hfac : ratSum (allF2Vecs N) (fun x =>
        if hammingWeight x = 0 then ((N * (N - 1) : Nat) : ℚ) * (1 - a) ^ (N - 2) else 0) =
      (((N * (N - 1) : Nat) : ℚ) * (1 - a) ^ (N - 2)) *
        ratSum (allF2Vecs N) (fun x => if hammingWeight x = 0 then (1 : ℚ) else 0) := by
    rw [ratSum_mul_left]; exact ratSum_congr fun x _ => by split <;> ring
  rw [hfac, ratSum_allF2Vecs_wt_eq_choose N 0, Nat.choose_zero_right, Nat.cast_one, mul_one]
  rcases N with _ | _ | m
  · simp
  · simp only [Nat.sub_self, Nat.mul_zero, Nat.cast_zero, zero_mul, Nat.cast_one]
    exact div_nonneg zero_le_one (le_of_lt hab_pos)
  · have hbin := (binom_single_and_pair_le_one (m + 1) (le_of_lt ha₀) (le_of_lt ha1)).1
    rw [show m + 1 - 1 = m from by omega] at hbin
    have hmul := mul_le_mul_of_nonneg_left hbin (Nat.cast_nonneg (m + 2)); rw [mul_one] at hmul
    have hmul' : ((m + 2) * (m + 1) : Nat) * (1 - a) ^ m * a ≤ ((m + 2 : Nat) : ℚ) := by rw [Nat.cast_mul]; nlinarith
    rw [le_div_iff₀ hab_pos]; simp only [show m + 1 + 1 = m + 2 from rfl, show m + 2 - 1 = m + 1 from by omega,
      show m + 2 - 2 = m from by omega]
    calc (((m + 2) * (m + 1) : Nat) : ℚ) * (1 - a) ^ m * (a * (1 - b))
        = ((((m + 2) * (m + 1) : Nat) : ℚ) * (1 - a) ^ m * a) * (1 - b) := by ring
      _ ≤ ((m + 2 : Nat) : ℚ) * 1 := mul_le_mul hmul' h1b₁ (le_of_lt h1b₀) (Nat.cast_nonneg _)
      _ = ((m + 2 : Nat) : ℚ) := mul_one _

private theorem quad_k1_sum_le (N : Nat) (hN1 : 1 ≤ N) {a b : ℚ}
    (ha₀ : 0 < a) (hab : a ≤ b) (hb₁ : b < 1) (hha : 4 * (N : ℚ) * (b - a) ≤ a) :
    ratSum (allF2Vecs N) (fun x => if hammingWeight x = 1 ∧ 3 ≤ N then
        ((N - 1 : Nat) : ℚ) * (1 - a) ^ (N - 3) * (((N - 2 : Nat) : ℚ) * b + 2 * (1 - a)) else 0) ≤
      6 * (N : ℚ) / (a * (1 - b)) := by
  have ha1 : a < 1 := lt_of_le_of_lt hab hb₁; have hb₀ : 0 < b := lt_of_lt_of_le ha₀ hab
  have h1b₀ : 0 < 1 - b := sub_pos.mpr hb₁; have h1b₁ : 1 - b ≤ 1 := sub_le_self 1 (le_of_lt hb₀)
  have hab_pos : 0 < a * (1 - b) := mul_pos ha₀ h1b₀
  by_cases hN3 : 3 ≤ N
  · have hfac : ratSum (allF2Vecs N) (fun x => if hammingWeight x = 1 ∧ 3 ≤ N then
          ((N - 1 : Nat) : ℚ) * (1 - a) ^ (N - 3) * (((N - 2 : Nat) : ℚ) * b + 2 * (1 - a)) else 0) =
        (((N - 1 : Nat) : ℚ) * (1 - a) ^ (N - 3) * (((N - 2 : Nat) : ℚ) * b + 2 * (1 - a))) *
          ratSum (allF2Vecs N) (fun x => if hammingWeight x = 1 then (1 : ℚ) else 0) := by
      rw [ratSum_mul_left]; exact ratSum_congr fun x _ => by by_cases hk : hammingWeight x = 1 <;> simp [hk, hN3]
    rw [hfac, ratSum_allF2Vecs_wt_eq_choose N 1, Nat.choose_one_right]
    have hN_q : (1 : ℚ) ≤ (N : ℚ) := by exact_mod_cast hN1
    have hb2a : b ≤ 2 * a := by
      have h4 : b - a ≤ 4 * (N : ℚ) * (b - a) := le_mul_of_one_le_left (sub_nonneg.mpr hab) (by linarith); linarith
    have hbin := binom_single_and_pair_le_one (N - 1) (le_of_lt ha₀) (le_of_lt ha1)
    rw [show N - 1 - 1 = N - 2 from by omega, show N - 1 - 2 = N - 3 from by omega] at hbin
    have hpow : (1 - a) ^ (N - 2) = (1 - a) ^ (N - 3) * (1 - a) := by
      rw [show N - 2 = (N - 3) + 1 from by omega, pow_succ]
    have h1 : ((N - 1 : Nat) : ℚ) * (1 - a) ^ (N - 3) * (((N - 2 : Nat) : ℚ) * b) * a ≤ 4 := by
      have h2 := hbin.2; rw [Nat.cast_mul] at h2
      have hnn : 0 ≤ ((N - 1 : Nat) : ℚ) * ((N - 2 : Nat) : ℚ) * (1 - a) ^ (N - 3) * a := by positivity
      calc ((N - 1 : Nat) : ℚ) * (1 - a) ^ (N - 3) * (((N - 2 : Nat) : ℚ) * b) * a
          = (((N - 1 : Nat) : ℚ) * ((N - 2 : Nat) : ℚ) * (1 - a) ^ (N - 3) * a) * b := by ring
        _ ≤ (((N - 1 : Nat) : ℚ) * ((N - 2 : Nat) : ℚ) * (1 - a) ^ (N - 3) * a) * (2 * a) :=
            mul_le_mul_of_nonneg_left hb2a hnn
        _ = 2 * (((N - 1 : Nat) : ℚ) * ((N - 2 : Nat) : ℚ) * a ^ 2 * (1 - a) ^ (N - 3)) := by ring
        _ ≤ 2 * 2 := mul_le_mul_of_nonneg_left h2 (by norm_num)
        _ = 4 := by ring
    have h2 : ((N - 1 : Nat) : ℚ) * (1 - a) ^ (N - 3) * (2 * (1 - a)) * a ≤ 2 := by
      calc ((N - 1 : Nat) : ℚ) * (1 - a) ^ (N - 3) * (2 * (1 - a)) * a
          = 2 * (((N - 1 : Nat) : ℚ) * a * ((1 - a) ^ (N - 3) * (1 - a))) := by ring
        _ = 2 * (((N - 1 : Nat) : ℚ) * a * (1 - a) ^ (N - 2)) := by rw [← hpow]
        _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left hbin.1 (by norm_num)
        _ = 2 := by ring
    rw [le_div_iff₀ hab_pos]
    calc ((N - 1 : Nat) : ℚ) * (1 - a) ^ (N - 3) * (((N - 2 : Nat) : ℚ) * b + 2 * (1 - a)) * (N : ℚ) * (a * (1 - b))
        = ((((N - 1 : Nat) : ℚ) * (1 - a) ^ (N - 3) * (((N - 2 : Nat) : ℚ) * b) * a) +
            (((N - 1 : Nat) : ℚ) * (1 - a) ^ (N - 3) * (2 * (1 - a)) * a)) * (N : ℚ) * (1 - b) := by ring
      _ ≤ (4 + 2) * (N : ℚ) * 1 := mul_le_mul (mul_le_mul_of_nonneg_right (add_le_add h1 h2) (Nat.cast_nonneg _))
          h1b₁ (le_of_lt h1b₀) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      _ = 6 * (N : ℚ) := by ring
  · rw [ratSum_congr (g := fun _ => 0) (fun x _ => by simp [hN3]), ratSum_const, mul_zero]
    exact div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (le_of_lt hab_pos)

private theorem quad_ge2_sum_le (N : Nat) (hN1 : 1 ≤ N) {a b : ℚ}
    (ha₀ : 0 < a) (hab : a ≤ b) (hb₁ : b < 1) (hha : 4 * (N : ℚ) * (b - a) ≤ a) (hhb : 4 * (N : ℚ) * (b - a) ≤ 1 - b) :
    ratSum (allF2Vecs N) (fun x => b ^ hammingWeight x * (1 - a) ^ (N - hammingWeight x) / (b ^ 2 * (1 - a) ^ 2) *
        (2 * ((hammingWeight x : ℚ) - (N : ℚ) * a) ^ 2 + 2 * (N : ℚ) ^ 2 * (b - a) ^ 2 +
          (hammingWeight x : ℚ) * (1 - a) ^ 2 + ((N - hammingWeight x : Nat) : ℚ) * b ^ 2)) ≤
      14 * (N : ℚ) / (a * (1 - b)) := by
  have ha1 : a < 1 := lt_of_le_of_lt hab hb₁; have hb₀ : 0 < b := lt_of_lt_of_le ha₀ hab
  have h1a₀ : 0 < 1 - a := sub_pos.mpr ha1; have h1b₀ : 0 < 1 - b := sub_pos.mpr hb₁
  have h1a₁ : 1 - a ≤ 1 := sub_le_self 1 (le_of_lt ha₀); have hh0 : 0 ≤ b - a := sub_nonneg.mpr hab
  have hN_q : (1 : ℚ) ≤ (N : ℚ) := by exact_mod_cast hN1
  let h := b - a; let p0 := b / (1 + h)
  have h1ph : 1 ≤ 1 + h := le_add_of_nonneg_right hh0
  have h1ph_pos : 0 < 1 + h := lt_of_lt_of_le zero_lt_one h1ph; have h1ph_ne : 1 + h ≠ 0 := ne_of_gt h1ph_pos
  have hp0_eq : p0 = b / (1 + h) := rfl
  have h1mp0 : 1 - p0 = (1 - a) / (1 + h) := by rw [hp0_eq]; dsimp only [h]; field_simp [h1ph_ne]; ring
  have hp0₀ : 0 ≤ p0 := div_nonneg (le_of_lt hb₀) (le_of_lt h1ph_pos)
  have hp0₁ : p0 ≤ 1 := div_le_one_of_le₀ (by dsimp only [h]; linarith) (le_of_lt h1ph_pos)
  have hrat := (tardos_interval_ratio_bounds ha₀ hab hb₁ hha hhb).1
  have hpow_le : ∀ x : F2Vec N,
      b ^ hammingWeight x * (1 - a) ^ (N - hammingWeight x) ≤ 2 * bernWeight p0 x := fun x => by
    have heq : bernWeight p0 x = b ^ hammingWeight x * (1 - a) ^ (N - hammingWeight x) / (1 + h) ^ N := by
      dsimp only [bernWeight]; rw [hp0_eq, h1mp0, div_pow, div_pow, div_mul_div_comm, ← pow_add,
        Nat.add_sub_of_le (hammingWeight_le_dim x)]
    rw [heq, mul_div_assoc', le_div_iff₀ (pow_pos h1ph_pos N), mul_comm _ ((1 + h) ^ N)]
    exact mul_le_mul_of_nonneg_right hrat (mul_nonneg (pow_nonneg (le_of_lt hb₀) _) (pow_nonneg (le_of_lt h1a₀) _))
  have hp0a : p0 - a = h * (1 - a) / (1 + h) := by rw [hp0_eq]; dsimp only [h]; field_simp [h1ph_ne]; ring
  have hpa_le : (p0 - a) ^ 2 ≤ h ^ 2 := by
    rw [hp0a]; have hnn : 0 ≤ h * (1 - a) / (1 + h) := div_nonneg (mul_nonneg hh0 (le_of_lt h1a₀)) (le_of_lt h1ph_pos)
    have hle1 : h * (1 - a) / (1 + h) ≤ h := by
      rw [div_le_iff₀ h1ph_pos]; exact le_trans (mul_le_mul_of_nonneg_left h1a₁ hh0)
        (by rw [mul_one]; simpa [h] using mul_le_mul_of_nonneg_left h1ph hh0)
    exact sq_le_sq' (by linarith) hle1
  have hden : 0 < b ^ 2 * (1 - a) ^ 2 := mul_pos (sq_pos_of_pos hb₀) (sq_pos_of_pos h1a₀)
  have hstep1 : ratSum (allF2Vecs N) (fun x =>
        b ^ hammingWeight x * (1 - a) ^ (N - hammingWeight x) / (b ^ 2 * (1 - a) ^ 2) *
          (2 * ((hammingWeight x : ℚ) - (N : ℚ) * a) ^ 2 + 2 * (N : ℚ) ^ 2 * h ^ 2 +
            (hammingWeight x : ℚ) * (1 - a) ^ 2 + ((N - hammingWeight x : Nat) : ℚ) * b ^ 2)) ≤
      (2 / (b ^ 2 * (1 - a) ^ 2)) * ratSum (allF2Vecs N) (fun x => bernWeight p0 x *
        (4 * ((hammingWeight x : ℚ) - (N : ℚ) * p0) ^ 2 + 6 * (N : ℚ) ^ 2 * h ^ 2 +
          (hammingWeight x : ℚ) * (1 - a) ^ 2 + ((N - hammingWeight x : Nat) : ℚ) * b ^ 2)) := by
    rw [ratSum_mul_left]; refine ratSum_le_ratSum fun x _ => ?_
    have h2sq : ((hammingWeight x : ℚ) - (N : ℚ) * a) ^ 2 ≤
        2 * ((hammingWeight x : ℚ) - (N : ℚ) * p0) ^ 2 + 2 * ((N : ℚ) ^ 2 * h ^ 2) := by
      have hid : (hammingWeight x : ℚ) - (N : ℚ) * a =
          ((hammingWeight x : ℚ) - (N : ℚ) * p0) + (N : ℚ) * (p0 - a) := by ring
      have hsq : ∀ u v : ℚ, (u + v) ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2 := fun u v => by linarith [sq_nonneg (u - v)]
      calc ((hammingWeight x : ℚ) - (N : ℚ) * a) ^ 2
          ≤ 2 * ((hammingWeight x : ℚ) - (N : ℚ) * p0) ^ 2 + 2 * ((N : ℚ) * (p0 - a)) ^ 2 := by rw [hid]; exact hsq _ _
        _ = 2 * ((hammingWeight x : ℚ) - (N : ℚ) * p0) ^ 2 + 2 * ((N : ℚ) ^ 2 * (p0 - a) ^ 2) := by ring
        _ ≤ 2 * ((hammingWeight x : ℚ) - (N : ℚ) * p0) ^ 2 + 2 * ((N : ℚ) ^ 2 * h ^ 2) := by gcongr
    have hpoly_le : 2 * ((hammingWeight x : ℚ) - (N : ℚ) * a) ^ 2 + 2 * (N : ℚ) ^ 2 * h ^ 2 +
          (hammingWeight x : ℚ) * (1 - a) ^ 2 + ((N - hammingWeight x : Nat) : ℚ) * b ^ 2 ≤
        4 * ((hammingWeight x : ℚ) - (N : ℚ) * p0) ^ 2 + 6 * (N : ℚ) ^ 2 * h ^ 2 +
          (hammingWeight x : ℚ) * (1 - a) ^ 2 + ((N - hammingWeight x : Nat) : ℚ) * b ^ 2 := by linarith
    have hpoly_nn : 0 ≤ 2 * ((hammingWeight x : ℚ) - (N : ℚ) * a) ^ 2 + 2 * (N : ℚ) ^ 2 * h ^ 2 +
        (hammingWeight x : ℚ) * (1 - a) ^ 2 + ((N - hammingWeight x : Nat) : ℚ) * b ^ 2 := by positivity
    calc (b ^ hammingWeight x * (1 - a) ^ (N - hammingWeight x) / (b ^ 2 * (1 - a) ^ 2)) *
          (2 * ((hammingWeight x : ℚ) - (N : ℚ) * a) ^ 2 + 2 * (N : ℚ) ^ 2 * h ^ 2 +
            (hammingWeight x : ℚ) * (1 - a) ^ 2 + ((N - hammingWeight x : Nat) : ℚ) * b ^ 2)
        ≤ ((2 * bernWeight p0 x) / (b ^ 2 * (1 - a) ^ 2)) *
            (4 * ((hammingWeight x : ℚ) - (N : ℚ) * p0) ^ 2 + 6 * (N : ℚ) ^ 2 * h ^ 2 +
              (hammingWeight x : ℚ) * (1 - a) ^ 2 + ((N - hammingWeight x : Nat) : ℚ) * b ^ 2) :=
          mul_le_mul (div_le_div_of_nonneg_right (hpow_le x) (le_of_lt hden))
            hpoly_le hpoly_nn (div_nonneg (mul_nonneg (by norm_num) (bernWeight_nonneg hp0₀ hp0₁ x)) (le_of_lt hden))
      _ = _ := by ring
  have hm_exp : ratSum (allF2Vecs N) (fun x => bernWeight p0 x * ((N - hammingWeight x : Nat) : ℚ)) =
      (N : ℚ) * (1 - p0) := by
    have hs : ratSum (allF2Vecs N) (fun x => bernWeight p0 x * ((N - hammingWeight x : Nat) : ℚ)) =
        ratSum (allF2Vecs N) (fun x => bernWeight p0 x * (N : ℚ) - bernWeight p0 x * (hammingWeight x : ℚ)) :=
      ratSum_congr fun x _ => by rw [Nat.cast_sub (hammingWeight_le_dim x)]; ring
    rw [hs, ratSum_sub, ← ratSum_mul_right, bernWeight_sum_eq_one, one_mul, bernCol_weight_expect]; ring
  have hexp_eval : ratSum (allF2Vecs N) (fun x => bernWeight p0 x *
      (4 * ((hammingWeight x : ℚ) - (N : ℚ) * p0) ^ 2 + 6 * (N : ℚ) ^ 2 * h ^ 2 +
        (hammingWeight x : ℚ) * (1 - a) ^ 2 + ((N - hammingWeight x : Nat) : ℚ) * b ^ 2)) =
      4 * ((N : ℚ) * p0 * (1 - p0)) + 6 * (N : ℚ) ^ 2 * h ^ 2 +
        ((N : ℚ) * p0) * (1 - a) ^ 2 + ((N : ℚ) * (1 - p0)) * b ^ 2 := by
    have hs : ratSum (allF2Vecs N) (fun x => bernWeight p0 x *
        (4 * ((hammingWeight x : ℚ) - (N : ℚ) * p0) ^ 2 + 6 * (N : ℚ) ^ 2 * h ^ 2 +
          (hammingWeight x : ℚ) * (1 - a) ^ 2 + ((N - hammingWeight x : Nat) : ℚ) * b ^ 2)) =
        ratSum (allF2Vecs N) (fun x => (4 * (bernWeight p0 x * ((hammingWeight x : ℚ) - (N : ℚ) * p0) ^ 2)) +
          ((6 * (N : ℚ) ^ 2 * h ^ 2 * bernWeight p0 x) + (((1 - a) ^ 2 * (bernWeight p0 x * (hammingWeight x : ℚ))) +
          (b ^ 2 * (bernWeight p0 x * ((N - hammingWeight x : Nat) : ℚ)))))) := ratSum_congr fun x _ => by ring
    rw [hs, ratSum_add, ratSum_add, ratSum_add, ← ratSum_mul_left, ← ratSum_mul_left, ← ratSum_mul_left,
      ← ratSum_mul_left, bernCol_centered_weight_sq_expect, bernWeight_sum_eq_one, bernCol_weight_expect, hm_exp]; ring
  have hnh2 : 16 * (N : ℚ) ^ 2 * h ^ 2 ≤ b * (1 - a) :=
    calc 16 * (N : ℚ) ^ 2 * h ^ 2 = (4 * (N : ℚ) * h) * (4 * (N : ℚ) * h) := by ring
      _ ≤ b * (1 - a) := mul_le_mul (le_trans hha hab) (le_trans hhb (by linarith))
          (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hh0) (le_of_lt hb₀)
  have hp0_ub : p0 * (1 - p0) ≤ b * (1 - a) := by
    rw [hp0_eq, h1mp0]; have hsq1 : 1 ≤ (1 + h) ^ 2 := by nlinarith
    calc b / (1 + h) * ((1 - a) / (1 + h)) = (b * (1 - a)) / (1 + h) ^ 2 := by rw [div_mul_div_comm, ← sq]
      _ ≤ (b * (1 - a)) / 1 := div_le_div_of_nonneg_left (mul_nonneg (le_of_lt hb₀) (le_of_lt h1a₀)) zero_lt_one hsq1
      _ = b * (1 - a) := div_one _
  have hpa2 : p0 * (1 - a) ^ 2 + (1 - p0) * b ^ 2 ≤ 2 * (b * (1 - a)) := by
    rw [hp0_eq, h1mp0]
    calc b / (1 + h) * (1 - a) ^ 2 + (1 - a) / (1 + h) * b ^ 2 = b * (1 - a) * (1 + h) / (1 + h) := by
          dsimp only [h]; ring
      _ = b * (1 - a) := mul_div_cancel_right₀ _ h1ph_ne
      _ ≤ 2 * (b * (1 - a)) := by linarith [mul_pos hb₀ h1a₀]
  have hnum : 4 * ((N : ℚ) * p0 * (1 - p0)) + 6 * (N : ℚ) ^ 2 * h ^ 2 +
      ((N : ℚ) * p0) * (1 - a) ^ 2 + ((N : ℚ) * (1 - p0)) * b ^ 2 ≤ 7 * (N : ℚ) * (b * (1 - a)) := by
    have h6 : 6 * (N : ℚ) ^ 2 * h ^ 2 ≤ (N : ℚ) * (b * (1 - a)) :=
      calc 6 * (N : ℚ) ^ 2 * h ^ 2 ≤ 1 * (16 * (N : ℚ) ^ 2 * h ^ 2) := by nlinarith [sq_nonneg ((N : ℚ) * h)]
        _ ≤ (N : ℚ) * (b * (1 - a)) := mul_le_mul hN_q hnh2 (by positivity) (Nat.cast_nonneg _)
    nlinarith
  have hab_le_ba : a * (1 - b) ≤ b * (1 - a) := mul_le_mul hab (by linarith) (le_of_lt h1b₀) (le_of_lt hb₀)
  refine le_trans hstep1 ?_; rw [hexp_eval]
  calc (2 / (b ^ 2 * (1 - a) ^ 2)) * (4 * ((N : ℚ) * p0 * (1 - p0)) + 6 * (N : ℚ) ^ 2 * h ^ 2 +
          ((N : ℚ) * p0) * (1 - a) ^ 2 + ((N : ℚ) * (1 - p0)) * b ^ 2)
      ≤ (2 / (b ^ 2 * (1 - a) ^ 2)) * (7 * (N : ℚ) * (b * (1 - a))) :=
        mul_le_mul_of_nonneg_left hnum (div_nonneg (by norm_num) (le_of_lt hden))
    _ = 14 * (N : ℚ) / (b * (1 - a)) := by field_simp [ne_of_gt hb₀, ne_of_gt h1a₀]; ring
    _ ≤ 14 * (N : ℚ) / (a * (1 - b)) :=
        div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (mul_pos ha₀ h1b₀) hab_le_ba

/-- Uniform second-order quadrature error bound over any subinterval `[a, b] ⊆ (0, 1)`
satisfying `4 * n * (b - a) ≤ min a (1 - b)`: for `g(p) = 𝔼_{Bern(p)^n}[f(X)]` with `|f| ≤ 1`,
`|g(b) - g(a) - (b - a) * g'(a)| ≤ (b - a)^2 * 64 * n / (a * (1 - b))`. -/
theorem tardos_interval_quad_error (n : Nat) {a b : ℚ}
    (ha₀ : 0 < a) (hab : a ≤ b) (hb₁ : b < 1)
    (hha : 4 * (n : ℚ) * (b - a) ≤ a) (hhb : 4 * (n : ℚ) * (b - a) ≤ 1 - b)
    (f : F2Vec n → ℚ) (hf : ∀ x, |f x| ≤ 1) :
    let h := b - a
    let g := fun p => ratSum (allF2Vecs n) (fun x => bernWeight p x * f x)
    let gp := fun p => ratSum (allF2Vecs n) (fun x =>
      bernWeight p x * (((hammingWeight x : ℚ) - (n : ℚ) * p) / (p * (1 - p))) * f x)
    |g b - g a - h * gp a| ≤ h ^ 2 * 64 * (n : ℚ) / (a * (1 - b)) := by
  intro h g gp
  by_cases hn0 : n = 0
  · subst hn0; have h0 : allF2Vecs 0 = [Fin.elim0] := by dsimp only [allF2Vecs, TreeCPDensityCore.allFinFuns]
    simp [g, gp, h0, bernWeight, hammingWeight]
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0; have ha1 : a < 1 := lt_of_le_of_lt hab hb₁
    have hb₀ : 0 < b := lt_of_lt_of_le ha₀ hab; have h1a₀ : 0 < 1 - a := sub_pos.mpr ha1
    have h1b₀ : 0 < 1 - b := sub_pos.mpr hb₁; have hab_pos : 0 < a * (1 - b) := mul_pos ha₀ h1b₀
    have hpt : g b - g a - h * gp a = ratSum (allF2Vecs n) (fun x => f x * (PolyF.mul (PolyF.lin 1 (-1))
        (bernShiftPoly (hammingWeight x) (n - hammingWeight x) a h).deriv.deriv).int01) := by
      dsimp only [g, gp]; rw [← ratSum_sub, ratSum_mul_left, ← ratSum_sub]
      exact ratSum_congr fun x _ => quad_pt_identity ha₀ hab hb₁ f x
    have hsum_abs : |g b - g a - h * gp a| ≤
        h ^ 2 * ratSum (allF2Vecs n) (fun x => quadRemTerm a b (hammingWeight x) (n - hammingWeight x)) := by
      rw [hpt]; refine le_trans (abs_ratSum_le _ _) ?_; rw [ratSum_mul_left]
      refine ratSum_le_ratSum fun x _ => ?_; rw [abs_mul]
      have hr := bernShiftPoly_rem_abs_le (hammingWeight x) (n - hammingWeight x) ha₀ hab hb₁
      calc |f x| * _ ≤ 1 * (h ^ 2 * quadRemTerm a b (hammingWeight x) (n - hammingWeight x)) :=
          mul_le_mul (hf x) hr (abs_nonneg _) zero_le_one
        _ = h ^ 2 * quadRemTerm a b (hammingWeight x) (n - hammingWeight x) := one_mul _
    let T0 : Nat → ℚ := fun k => if k = 0 then ((n * (n - 1) : Nat) : ℚ) * (1 - a) ^ (n - 2) else 0
    let TN : Nat → ℚ := fun m => if m = 0 then ((n * (n - 1) : Nat) : ℚ) * b ^ (n - 2) else 0
    let T11 : Nat → ℚ := fun k => if k = 1 ∧ n = 2 then 2 else 0
    let T1m : Nat → ℚ := fun k => if k = 1 ∧ 3 ≤ n then
      ((n - 1 : Nat) : ℚ) * (1 - a) ^ (n - 3) * (((n - 2 : Nat) : ℚ) * b + 2 * (1 - a)) else 0
    let Tk1 : Nat → ℚ := fun m => if m = 1 ∧ 3 ≤ n then
      ((n - 1 : Nat) : ℚ) * b ^ (n - 3) * (((n - 2 : Nat) : ℚ) * (1 - a) + 2 * b) else 0
    let T2 : F2Vec n → ℚ := fun x =>
      b ^ hammingWeight x * (1 - a) ^ (n - hammingWeight x) / (b ^ 2 * (1 - a) ^ 2) *
        (2 * ((hammingWeight x : ℚ) - (n : ℚ) * a) ^ 2 + 2 * (n : ℚ) ^ 2 * h ^ 2 +
          (hammingWeight x : ℚ) * (1 - a) ^ 2 + ((n - hammingWeight x : Nat) : ℚ) * b ^ 2)
    have hrem_le : ∀ x : F2Vec n, quadRemTerm a b (hammingWeight x) (n - hammingWeight x) ≤
          T0 (hammingWeight x) + TN (n - hammingWeight x) + T11 (hammingWeight x) +
            T1m (hammingWeight x) + Tk1 (n - hammingWeight x) + T2 x := fun x => by
      set k := hammingWeight x; set m := n - k; have hle : k ≤ n := hammingWeight_le_dim x
      have h0nn : 0 ≤ T0 k := by dsimp [T0]; split <;> positivity
      have hNnn : 0 ≤ TN m := by dsimp [TN]; split <;> positivity
      have h11nn : 0 ≤ T11 k := by dsimp [T11]; split <;> norm_num
      have h1mnn : 0 ≤ T1m k := by
        dsimp [T1m]; split <;> [exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (pow_nonneg (le_of_lt h1a₀) _)) (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hb₀))
          (mul_nonneg (by norm_num) (le_of_lt h1a₀))); exact le_refl 0]
      have hk1nn : 0 ≤ Tk1 m := by
        dsimp [Tk1]; split <;> [exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (pow_nonneg (le_of_lt hb₀) _)) (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_of_lt h1a₀))
          (mul_nonneg (by norm_num) (le_of_lt hb₀))); exact le_refl 0]
      have h2nn : 0 ≤ T2 x := by
        refine mul_nonneg (div_nonneg (mul_nonneg (pow_nonneg (le_of_lt hb₀) _)
          (pow_nonneg (le_of_lt h1a₀) _)) (mul_nonneg (sq_nonneg _) (sq_nonneg _))) ?_; positivity
      by_cases hk0 : k = 0
      · have heq : quadRemTerm a b k m = T0 k := by simp [quadRemTerm, T0, hk0, show m = n from by omega]
        rw [heq]; linarith
      · by_cases hm0 : m = 0
        · have heq : quadRemTerm a b k m = TN m := by simp [quadRemTerm, TN, hk0, hm0, show k = n from by omega, hn0]
          rw [heq]; linarith
        · by_cases hk11 : k = 1 ∧ m = 1
          · have heq : quadRemTerm a b k m = T11 k := by
              simp [quadRemTerm, T11, hk11.1, hk11.2, show n = 2 from by omega]
            rw [heq]; linarith
          · by_cases hk1 : k = 1
            · have hn3 : 3 ≤ n := by omega
              have hm_eq : m = n - 1 := by omega
              have heq : quadRemTerm a b k m = T1m k := by
                simp only [quadRemTerm, T1m, hk1, hm0, hn3, and_self, ↓reduceIte, hm_eq,
                  show ¬(n - 1 = 0) from by omega, show ¬(n - 1 = 1) from by omega,
                  Nat.one_ne_zero, and_false, and_true]
                rw [show n - 1 - 1 = n - 2 from by omega, show n - 1 - 2 = n - 3 from by omega]
              rw [heq]; linarith
            · by_cases hm1 : m = 1
              · have hn3 : 3 ≤ n := by omega
                have hk_eq : k = n - 1 := by omega
                have heq : quadRemTerm a b k m = Tk1 m := by
                  simp only [quadRemTerm, Tk1, hk0, hm1, hk1, hn3, and_self, ↓reduceIte, hk_eq,
                    show ¬(n - 1 = 0) from by omega, show ¬(n - 1 = 1) from by omega,
                    Nat.one_ne_zero, and_false, false_and]
                  rw [show n - 1 - 1 = n - 2 from by omega, show n - 1 - 2 = n - 3 from by omega]
                rw [heq]; linarith
              · have hkm : k + m = n := Nat.add_sub_of_le hle
                have hda : (k : ℚ) * (1 - a) - (m : ℚ) * a = (k : ℚ) - (n : ℚ) * a := by
                  have hNc : (n : ℚ) = (k : ℚ) + (m : ℚ) := by exact_mod_cast hkm.symm
                  rw [hNc]; ring
                have hpb : b ^ k = b ^ (k - 2) * b ^ 2 := by rw [← pow_add, show k - 2 + 2 = k from by omega]
                have hpa : (1 - a) ^ m = (1 - a) ^ (m - 2) * (1 - a) ^ 2 := by
                  rw [← pow_add, show m - 2 + 2 = m from by omega]
                have heq : quadRemTerm a b k m = T2 x := by
                  simp only [quadRemTerm, hk0, hm0, hk1, hm1, ↓reduceIte, and_false, T2]
                  rw [hpb, hpa, hda, hkm]
                  field_simp [pow_ne_zero 2 (ne_of_gt hb₀), pow_ne_zero 2 (ne_of_gt h1a₀)]
                  ring
                rw [heq]; linarith
    have hb0 := quad_k0_sum_le n ha₀ hab hb₁
    have hbN : ratSum (allF2Vecs n) (fun x => TN (n - hammingWeight x)) ≤ (n : ℚ) / (a * (1 - b)) := by
      rw [ratSum_allF2Vecs_sub_wt n TN]
      have heq : (fun x : F2Vec n => TN (hammingWeight x)) = fun x =>
          if hammingWeight x = 0 then ((n * (n - 1) : Nat) : ℚ) * (1 - (1 - b)) ^ (n - 2) else 0 := by
        funext x; simp [TN]
      rw [heq]
      simpa [mul_comm (1 - b) a] using quad_k0_sum_le n h1b₀ (sub_le_sub_left hab 1) (sub_lt_self 1 ha₀)
    have hb11 : ratSum (allF2Vecs n) (fun x => T11 (hammingWeight x)) ≤ 2 * (n : ℚ) / (a * (1 - b)) := by
      by_cases hn2 : n = 2
      · have hfac : ratSum (allF2Vecs n) (fun x => T11 (hammingWeight x)) =
            2 * ratSum (allF2Vecs n) (fun x => if hammingWeight x = 1 then (1 : ℚ) else 0) := by
          rw [ratSum_mul_left]; exact ratSum_congr fun x _ => by simp [T11, hn2]
        rw [hfac, ratSum_allF2Vecs_wt_eq_choose n 1, Nat.choose_one_right, hn2, le_div_iff₀ hab_pos]
        have h1b1 : 1 - b ≤ 1 := sub_le_self 1 (le_of_lt hb₀)
        have hab1 : a * (1 - b) ≤ 1 * 1 := mul_le_mul (le_of_lt ha1) h1b1 (le_of_lt h1b₀) zero_le_one
        norm_num at hab1 ⊢; linarith
      · rw [ratSum_congr (g := fun _ => 0) (fun x _ => by simp [T11, hn2]), ratSum_const, mul_zero]
        exact div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (le_of_lt hab_pos)
    have hb1m := quad_k1_sum_le n hn1 ha₀ hab hb₁ hha
    have hbk1 : ratSum (allF2Vecs n) (fun x => Tk1 (n - hammingWeight x)) ≤ 6 * (n : ℚ) / (a * (1 - b)) := by
      rw [ratSum_allF2Vecs_sub_wt n Tk1]
      have heq : (fun x : F2Vec n => Tk1 (hammingWeight x)) = fun x =>
          if hammingWeight x = 1 ∧ 3 ≤ n then
            ((n - 1 : Nat) : ℚ) * (1 - (1 - b)) ^ (n - 3) *
              (((n - 2 : Nat) : ℚ) * (1 - a) + 2 * (1 - (1 - b)))
          else 0 := by funext x; simp [Tk1]
      rw [heq]
      simpa [mul_comm (1 - b) a] using quad_k1_sum_le n hn1 h1b₀ (sub_le_sub_left hab 1) (sub_lt_self 1 ha₀)
        (by rw [show (1 - a) - (1 - b) = h from by ring]; exact hhb)
    have hb2 := quad_ge2_sum_le n hn1 ha₀ hab hb₁ hha hhb
    have htot : ratSum (allF2Vecs n) (fun x => quadRemTerm a b (hammingWeight x) (n - hammingWeight x)) ≤
        64 * (n : ℚ) / (a * (1 - b)) := by
      have hsum := ratSum_le_ratSum (l := allF2Vecs n) (fun x _ => hrem_le x)
      simp only [ratSum_add] at hsum
      have htot30 : ratSum (allF2Vecs n) (fun x => quadRemTerm a b (hammingWeight x) (n - hammingWeight x)) ≤
          30 * (n : ℚ) / (a * (1 - b)) := by
        refine le_trans hsum ?_
        calc _ ≤ (n : ℚ) / (a * (1 - b)) + (n : ℚ) / (a * (1 - b)) + 2 * (n : ℚ) / (a * (1 - b)) +
              6 * (n : ℚ) / (a * (1 - b)) + 6 * (n : ℚ) / (a * (1 - b)) + 14 * (n : ℚ) / (a * (1 - b)) :=
                add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hb0 hbN) hb11) hb1m) hbk1) hb2
          _ = 30 * (n : ℚ) / (a * (1 - b)) := by ring
      exact le_trans htot30 (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))
        (le_of_lt hab_pos))
    refine le_trans hsum_abs ?_
    calc h ^ 2 * ratSum (allF2Vecs n) (fun x => quadRemTerm a b (hammingWeight x) (n - hammingWeight x))
        ≤ h ^ 2 * (64 * (n : ℚ) / (a * (1 - b))) := mul_le_mul_of_nonneg_left htot (sq_nonneg h)
      _ = h ^ 2 * 64 * (n : ℚ) / (a * (1 - b)) := by ring

/-- Discrete 4-adic grid point for Tardos's fingerprinting distribution with `K = 4096 * n` steps
on the central `[1/4, 3/4]` block and `L` dyadic tail blocks `[4^{-(r+1)}, 4^{-r}]` on each side. -/
inductive TardosPt (n L : Nat) where
  -- Central subinterval index `j ∈ [0, 4096 * n)` covering `[1/4, 3/4]`.
  | center (j : Fin (4096 * n)) : TardosPt n L
  -- Dyadic tail cell (`side = false` left `[4^{-(m+2)}, 4^{-(m+1)}]`, `true` right mirror).
  | tail (side : Bool) (m : Fin L) (j : Fin (4096 * n)) : TardosPt n L
  deriving DecidableEq, Repr

/-- Complete list of all `(1 + 2 * L) * (4096 * n)` grid points of `TardosPt n L`. -/
def tardosPts (n L : Nat) : List (TardosPt n L) :=
  (List.finRange (4096 * n)).map TardosPt.center ++
    (List.finRange L).flatMap fun m =>
      (List.finRange (4096 * n)).map (TardosPt.tail false m) ++
        (List.finRange (4096 * n)).map (TardosPt.tail true m)

/-- Left-endpoint coordinate inside left dyadic block `m` at step `j`. -/
def tardosLeftTailA (n m j : Nat) : ℚ :=
  1 / (4 ^ (m + 2) : ℚ) + (j : ℚ) * (3 / ((4096 * (n : ℚ)) * 4 ^ (m + 2)))

/-- Central grid coordinate `1/4 + j / (8192 * n)`. -/
def tardosCenterA (n j : Nat) : ℚ :=
  1 / 4 + (j : ℚ) * (1 / (8192 * (n : ℚ)))

/-- Bernoulli bias `p ∈ (0, 1)` associated with grid point `pt : TardosPt n L`. -/
def tardosPtProb (n L : Nat) : TardosPt n L → ℚ
  | .center j => tardosCenterA n j.val
  | .tail false m j => tardosLeftTailA n m.val j.val
  | .tail true m j => 1 - tardosLeftTailA n m.val j.val

/-- Quadrature step width `h > 0` at grid point `pt : TardosPt n L`. -/
def tardosPtStep (n L : Nat) : TardosPt n L → ℚ
  | .center _ => 1 / (8192 * (n : ℚ))
  | .tail _ m _ => 3 / ((4096 * (n : ℚ)) * 4 ^ (m.val + 2))

/-- Unnormalized dyadic sampling weight `q > 0` at grid point `pt : TardosPt n L`. -/
def tardosPtMass (n L : Nat) : TardosPt n L → ℚ
  | .center _ => 1 / (8192 * (n : ℚ))
  | .tail _ m _ => 1 / ((4096 * (n : ℚ)) * 2 ^ (m.val + 1))

/-- Exact total unnormalized mass `W_L = 5/2 - 2 / 2^L` across `tardosPts n L`. -/
def tardosTotalMass (L : Nat) : ℚ :=
  5 / 2 - 2 / (2 ^ L : ℚ)

/-- Normalized probability weight `q / W_L` of `pt : TardosPt n L`. -/
def tardosPtWeight (n L : Nat) (pt : TardosPt n L) : ℚ :=
  tardosPtMass n L pt / tardosTotalMass L

/-- Tardos per-bit correlation score for bit `b : Bool` at grid point `pt : TardosPt n L`. -/
def tardosBitScore (n L : Nat) (pt : TardosPt n L) (b : Bool) : ℚ :=
  let p := tardosPtProb n L pt
  let h := tardosPtStep n L pt
  let q := tardosPtMass n L pt
  (tardosTotalMass L * (h / (q * p * (1 - p)))) * bitCentered p b

/-- Total column Tardos score `∑ᵢ score(pt, xᵢ)` on column `x : F2Vec n`. -/
def tardosColScore (n L : Nat) (pt : TardosPt n L) (x : F2Vec n) : ℚ :=
  ratSum (List.finRange n) (fun i => tardosBitScore n L pt (x i))

private theorem ratSum_finRange_bitCentered (n : Nat) (p : ℚ) (x : F2Vec n) :
    ratSum (List.finRange n) (fun i => bitCentered p (x i)) = (hammingWeight x : ℚ) - (n : ℚ) * p := by
  induction n with
  | zero => simp [hammingWeight]
  | succ n ih =>
      have hfin : (Fin.cases (x 0) (fun i => x i.succ) : F2Vec (n + 1)) = x := by
        funext i; cases i using Fin.cases <;> rfl
      have hcases := hammingWeight_cases (x 0) (fun i => x i.succ)
      rw [hfin] at hcases
      rw [ratSum_finRange_succ, ih (fun i => x i.succ), hcases, Nat.cast_add]
      dsimp only [bitCentered]; cases x 0 <;> simp <;> ring

/-- The normalization mass `tardosTotalMass L` satisfies `3 / 2 ≤ W_L ≤ 5 / 2` for `1 ≤ L`. -/
theorem tardosTotalMass_bounds {L : Nat} (hL : 1 ≤ L) :
    3 / 2 ≤ tardosTotalMass L ∧ tardosTotalMass L ≤ 5 / 2 := by
  have h2L : (2 : ℚ) ≤ (2 ^ L : ℚ) := by exact_mod_cast Nat.le_self_pow (by omega) 2
  have hpos : (0 : ℚ) < (2 ^ L : ℚ) := by positivity
  have h1 : 2 / (2 ^ L : ℚ) ≤ 1 := div_le_one_of_le₀ h2L (le_of_lt hpos)
  have h0 : 0 ≤ 2 / (2 ^ L : ℚ) := div_nonneg (by norm_num) (le_of_lt hpos)
  dsimp only [tardosTotalMass]; exact ⟨by linarith, by linarith⟩

private theorem ratSum_dyadic_two (L : Nat) :
    ratSum (List.finRange L) (fun m : Fin L => (2 : ℚ) / (2 ^ (m.val + 1) : ℚ)) =
      2 - 2 / (2 ^ L : ℚ) := by
  induction L with
  | zero => simp
  | succ L ih =>
      rw [ratSum_finRange_succ]
      have hs : ratSum (List.finRange L) (fun i : Fin L => (2 : ℚ) / (2 ^ (i.succ.val + 1) : ℚ)) =
          (1 / 2 : ℚ) * ratSum (List.finRange L) (fun m => (2 : ℚ) / (2 ^ (m.val + 1) : ℚ)) := by
        rw [ratSum_mul_left]; exact ratSum_congr fun m _ => by
          rw [Fin.val_succ, show m.val + 1 + 1 = (m.val + 1) + 1 from rfl, pow_succ (2 : ℚ)]; ring
      rw [Fin.val_zero, hs, ih, pow_succ (2 : ℚ)]; ring

private theorem ratSum_dyadic_four (L : Nat) :
    ratSum (List.finRange L) (fun m : Fin L => (3 : ℚ) / (4 ^ (m.val + 1) : ℚ)) =
      1 - 1 / (4 ^ L : ℚ) := by
  induction L with
  | zero => simp
  | succ L ih =>
      rw [ratSum_finRange_succ]
      have hs : ratSum (List.finRange L) (fun i : Fin L => (3 : ℚ) / (4 ^ (i.succ.val + 1) : ℚ)) =
          (1 / 4 : ℚ) * ratSum (List.finRange L) (fun m => (3 : ℚ) / (4 ^ (m.val + 1) : ℚ)) := by
        rw [ratSum_mul_left]; exact ratSum_congr fun m _ => by
          rw [Fin.val_succ, show m.val + 1 + 1 = (m.val + 1) + 1 from rfl, pow_succ (4 : ℚ)]; ring
      rw [Fin.val_zero, hs, ih, pow_succ (4 : ℚ)]; ring

private theorem tardos_center_mass_sum {n L : Nat} (hn : 1 ≤ n) :
    ratSum (List.finRange (4096 * n)) (fun j => tardosPtMass n L (.center j)) = 1 / 2 := by
  have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h0 : (fun j : Fin (4096 * n) => tardosPtMass n L (.center j)) = fun _ => 1 / (8192 * (n : ℚ)) := rfl
  rw [h0, ratSum_const, List.length_finRange]; push_cast; field_simp [hn_ne]; ring

private theorem tardos_tail_mass_sum {n L : Nat} (hn : 1 ≤ n) :
    ratSum (List.finRange L) (fun m => ratSum
        ((List.finRange (4096 * n)).map (TardosPt.tail false m) ++
          (List.finRange (4096 * n)).map (TardosPt.tail true m)) (tardosPtMass n L)) =
      2 - 2 / (2 ^ L : ℚ) := by
  have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← ratSum_dyadic_two L]; refine ratSum_congr fun m _ => ?_
  rw [ratSum_append, ratSum_map, ratSum_map]
  have h1 : ∀ side, ratSum (List.finRange (4096 * n)) (fun j => tardosPtMass n L (.tail side m j)) =
      1 / (2 ^ (m.val + 1) : ℚ) := fun side => by
    have h0 : (fun j : Fin (4096 * n) => tardosPtMass n L (.tail side m j)) =
        fun _ => 1 / ((4096 * (n : ℚ)) * 2 ^ (m.val + 1)) := rfl
    rw [h0, ratSum_const, List.length_finRange]; push_cast
    have h2ne : (2 : ℚ) ^ (m.val + 1) ≠ 0 := by positivity
    field_simp [hn_ne, h2ne]
  rw [h1 false, h1 true]; ring

/-- The normalized 4-adic grid weights form a valid `FinDist (TardosPt n L)`. -/
def tardosGridDist (n L : Nat) (hn : 1 ≤ n) (hL : 1 ≤ L) : FinDist (TardosPt n L) where
  weights := (tardosPts n L).map fun pt => (pt, tardosPtWeight n L pt)
  nonneg := by
    intro q hq; obtain ⟨pt, _, rfl⟩ := List.mem_map.mp hq
    have htm := (tardosTotalMass_bounds hL).1
    refine div_nonneg ?_ (by linarith); cases pt <;> dsimp [tardosPtMass] <;> positivity
  sum_eq_one := by
    have htm := (tardosTotalMass_bounds hL).1; have hne : tardosTotalMass L ≠ 0 := by linarith
    rw [ratSum_map]; dsimp only [tardosPtWeight, tardosPts]
    simp only [div_eq_mul_inv]; rw [← ratSum_mul_right, ratSum_append, ratSum_map, ratSum_flatMap,
      tardos_center_mass_sum hn, tardos_tail_mass_sum hn]
    change (1 / 2 + (2 - 2 / (2 ^ L : ℚ))) * (tardosTotalMass L)⁻¹ = 1
    rw [show (1 / 2 + (2 - 2 / (2 ^ L : ℚ)) : ℚ) = tardosTotalMass L by dsimp [tardosTotalMass]; ring,
      mul_inv_cancel₀ hne]

private theorem tardosCenter_bounds {n : Nat} (hn : 1 ≤ n) (j : Fin (4096 * n)) :
    let a := tardosCenterA n j.val
    let b := tardosCenterA n (j.val + 1)
    0 < a ∧ a ≤ b ∧ b < 1 ∧ 1 / 4 ≤ a ∧ b ≤ 3 / 4 ∧
      4 * (n : ℚ) * (b - a) ≤ a ∧ 4 * (n : ℚ) * (b - a) ≤ 1 - b := by
  have hj : (j.val + 1 : ℚ) ≤ 4096 * (n : ℚ) := by exact_mod_cast j.isLt
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  have hh_pos : (0 : ℚ) ≤ 1 / (8192 * (n : ℚ)) := by positivity
  have ha14 : 1 / 4 ≤ tardosCenterA n j.val :=
    le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hh_pos)
  have hb34 : tardosCenterA n (j.val + 1) ≤ 3 / 4 := by
    dsimp only [tardosCenterA]; push_cast
    calc 1 / 4 + ((j.val : ℚ) + 1) * (1 / (8192 * (n : ℚ)))
        ≤ 1 / 4 + (4096 * (n : ℚ)) * (1 / (8192 * (n : ℚ))) := by gcongr
      _ = 3 / 4 := by field_simp [ne_of_gt hn_pos]; ring
  have hsub : tardosCenterA n (j.val + 1) - tardosCenterA n j.val = 1 / (8192 * (n : ℚ)) := by
    dsimp only [tardosCenterA]; push_cast; ring
  have h4n : 4 * (n : ℚ) * (1 / (8192 * (n : ℚ))) = 1 / 2048 := by field_simp [ne_of_gt hn_pos]; norm_num
  refine ⟨by linarith, by rw [← sub_nonneg, hsub]; exact hh_pos, by linarith, ha14, hb34, ?_, ?_⟩ <;>
    rw [hsub, h4n] <;> linarith

private theorem tardosLeftTail_bounds {n : Nat} (hn : 1 ≤ n) (m : Nat) (j : Fin (4096 * n)) :
    let a := tardosLeftTailA n m j.val
    let b := tardosLeftTailA n m (j.val + 1)
    0 < a ∧ a ≤ b ∧ b < 1 ∧ 1 / (4 ^ (m + 2) : ℚ) ≤ a ∧ b ≤ 1 / (4 ^ (m + 1) : ℚ) ∧
      1 / 2 ≤ 1 - b ∧ 4 * (n : ℚ) * (b - a) ≤ a ∧ 4 * (n : ℚ) * (b - a) ≤ 1 - b := by
  have hj : (j.val + 1 : ℚ) ≤ 4096 * (n : ℚ) := by exact_mod_cast j.isLt
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  have h4pos : (0 : ℚ) < (4 ^ (m + 2) : ℚ) := by positivity
  have hh_pos : (0 : ℚ) ≤ 3 / ((4096 * (n : ℚ)) * 4 ^ (m + 2)) := by positivity
  have ha_ge : 1 / (4 ^ (m + 2) : ℚ) ≤ tardosLeftTailA n m j.val :=
    le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hh_pos)
  have hb_le : tardosLeftTailA n m (j.val + 1) ≤ 1 / (4 ^ (m + 1) : ℚ) := by
    dsimp only [tardosLeftTailA]; push_cast
    calc 1 / (4 ^ (m + 2) : ℚ) + ((j.val : ℚ) + 1) * (3 / ((4096 * (n : ℚ)) * 4 ^ (m + 2)))
        ≤ 1 / (4 ^ (m + 2) : ℚ) + (4096 * (n : ℚ)) * (3 / ((4096 * (n : ℚ)) * 4 ^ (m + 2))) := by gcongr
      _ = 1 / (4 ^ (m + 1) : ℚ) := by
          rw [pow_succ (4 : ℚ)]; field_simp [ne_of_gt hn_pos, ne_of_gt h4pos]; ring
  have h14 : 1 / (4 ^ (m + 1) : ℚ) ≤ 1 / 4 := div_le_div_of_nonneg_left zero_le_one (by norm_num)
    (by exact_mod_cast (Nat.le_self_pow (by omega : m + 1 ≠ 0) 4))
  have hsub : tardosLeftTailA n m (j.val + 1) - tardosLeftTailA n m j.val =
      3 / ((4096 * (n : ℚ)) * 4 ^ (m + 2)) := by dsimp only [tardosLeftTailA]; push_cast; ring
  have h4n : 4 * (n : ℚ) * (3 / ((4096 * (n : ℚ)) * 4 ^ (m + 2))) ≤ 1 / (4 ^ (m + 2) : ℚ) := by
    rw [show 4 * (n : ℚ) * (3 / ((4096 * (n : ℚ)) * 4 ^ (m + 2))) =
        3 / 1024 * (1 / (4 ^ (m + 2) : ℚ)) by field_simp [ne_of_gt hn_pos]; ring]
    exact mul_le_of_le_one_left (by positivity) (by norm_num)
  have h4_le_12 : 1 / (4 ^ (m + 2) : ℚ) ≤ 1 / 2 := by
    have hge2 : (2 : ℚ) ≤ (4 ^ (m + 2) : ℚ) := by
      have : 4 ≤ 4 ^ (m + 2) := Nat.le_self_pow (by omega : m + 2 ≠ 0) 4
      exact_mod_cast (by omega : 2 ≤ 4 ^ (m + 2))
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hge2
  refine ⟨lt_of_lt_of_le (by positivity) ha_ge, by rw [← sub_nonneg, hsub]; exact hh_pos,
    by linarith, ha_ge, hb_le, by linarith, by rw [hsub]; exact le_trans h4n ha_ge,
    by rw [hsub]; exact le_trans h4n (le_trans h4_le_12 (by linarith))⟩

/-- Zero-mean property: at every grid point `pt : TardosPt n L`, each coordinate `i : Fin n`
has expectation `0` under `Bern(tardosPtProb n L pt)^n`. -/
theorem tardosScore_mean_zero (n L : Nat) (pt : TardosPt n L) (i : Fin n) :
    ratSum (allF2Vecs n) (fun x =>
      bernWeight (tardosPtProb n L pt) x * tardosBitScore n L pt (x i)) = 0 := by
  dsimp only [tardosBitScore]
  have hs : ratSum (allF2Vecs n) (fun x => bernWeight (tardosPtProb n L pt) x *
      ((tardosTotalMass L * (tardosPtStep n L pt /
        (tardosPtMass n L pt * tardosPtProb n L pt * (1 - tardosPtProb n L pt)))) *
        bitCentered (tardosPtProb n L pt) (x i))) =
      (tardosTotalMass L * (tardosPtStep n L pt /
        (tardosPtMass n L pt * tardosPtProb n L pt * (1 - tardosPtProb n L pt)))) *
      ratSum (allF2Vecs n) (fun x => bernWeight (tardosPtProb n L pt) x *
        bitCentered (tardosPtProb n L pt) (x i)) := by
    rw [ratSum_mul_left]; exact ratSum_congr fun x _ => by ring
  rw [hs, bernCol_coord_mean_zero, mul_zero]

private theorem tardosPt_bitVar_bd {n L : Nat} (hn : 1 ≤ n) (hL : 1 ≤ L) (pt : TardosPt n L) :
    tardosPtWeight n L pt * ((tardosTotalMass L * (tardosPtStep n L pt /
        (tardosPtMass n L pt * tardosPtProb n L pt * (1 - tardosPtProb n L pt)))) ^ 2 *
        (tardosPtProb n L pt * (1 - tardosPtProb n L pt))) ≤
      tardosTotalMass L * (match pt with
        | .center _ => (16 / 3 : ℚ) * tardosPtMass n L pt
        | .tail _ _ _ => 3 * tardosPtMass n L pt) := by
  have htm := tardosTotalMass_bounds hL; have htm_ne : tardosTotalMass L ≠ 0 := by linarith
  have htm_nn : 0 ≤ tardosTotalMass L := by linarith
  cases pt with
  | center j =>
      have hc := tardosCenter_bounds hn j
      have h1a : 0 < 1 - tardosCenterA n j.val := sub_pos.mpr (lt_of_le_of_lt hc.2.1 hc.2.2.1)
      have hp_prod : 3 / 16 ≤ tardosCenterA n j.val * (1 - tardosCenterA n j.val) := by
        have h1 : tardosCenterA n j.val ≤ 3 / 4 := le_trans hc.2.1 hc.2.2.2.2.1; nlinarith [hc.2.2.2.1]
      have h8pos : (0 : ℚ) < 8192 * (n : ℚ) := by exact_mod_cast (by omega : 0 < 8192 * n)
      have hq_nn : 0 ≤ tardosPtMass n L (.center j) := by dsimp [tardosPtMass]; positivity
      have heq : tardosPtWeight n L (.center j) * ((tardosTotalMass L * (tardosPtStep n L (.center j) /
            (tardosPtMass n L (.center j) * tardosPtProb n L (.center j) *
              (1 - tardosPtProb n L (.center j))))) ^ 2 *
            (tardosPtProb n L (.center j) * (1 - tardosPtProb n L (.center j)))) =
          tardosTotalMass L * tardosPtMass n L (.center j) /
            (tardosCenterA n j.val * (1 - tardosCenterA n j.val)) := by
        dsimp only [tardosPtWeight, tardosPtStep, tardosPtMass, tardosPtProb]
        field_simp [htm_ne, ne_of_gt h8pos, ne_of_gt hc.1, ne_of_gt h1a]
      rw [heq]
      calc tardosTotalMass L * tardosPtMass n L (.center j) /
            (tardosCenterA n j.val * (1 - tardosCenterA n j.val))
          ≤ tardosTotalMass L * tardosPtMass n L (.center j) / (3 / 16) :=
            div_le_div_of_nonneg_left (mul_nonneg htm_nn hq_nn) (by norm_num) hp_prod
        _ = tardosTotalMass L * ((16 / 3 : ℚ) * tardosPtMass n L (.center j)) := by ring
  | tail side m j =>
      have ht := tardosLeftTail_bounds hn m.val j
      have ha_ge : 1 / (4 ^ (m.val + 2) : ℚ) ≤ tardosLeftTailA n m.val j.val := ht.2.2.2.1
      have ha_le : tardosLeftTailA n m.val j.val ≤ 1 / 4 := by
        have h14 : 1 / (4 ^ (m.val + 1) : ℚ) ≤ 1 / 4 := div_le_div_of_nonneg_left zero_le_one (by norm_num)
          (by exact_mod_cast (Nat.le_self_pow (by omega : m.val + 1 ≠ 0) 4))
        linarith [ht.2.1, ht.2.2.2.2.1]
      have hp_prod : 3 / (4 ^ (m.val + 3) : ℚ) ≤
          tardosPtProb n L (.tail side m j) * (1 - tardosPtProb n L (.tail side m j)) := by
        have heq : tardosPtProb n L (.tail side m j) * (1 - tardosPtProb n L (.tail side m j)) =
            tardosLeftTailA n m.val j.val * (1 - tardosLeftTailA n m.val j.val) := by
          cases side
          · simp [tardosPtProb]
          · simp [tardosPtProb]; ring
        rw [heq, pow_succ' (4 : ℚ)]
        calc 3 / (4 * (4 ^ (m.val + 2) : ℚ)) = (1 / (4 ^ (m.val + 2) : ℚ)) * (3 / 4) := by ring
          _ ≤ tardosLeftTailA n m.val j.val * (1 - tardosLeftTailA n m.val j.val) :=
              mul_le_mul ha_ge (by linarith) (by norm_num) (le_of_lt ht.1)
      have h4pos : (0 : ℚ) < (4 ^ (m.val + 3) : ℚ) := by positivity
      have hpos3 : (0 : ℚ) < 3 / (4 ^ (m.val + 3) : ℚ) := div_pos (by norm_num) h4pos
      have hp_ne : tardosPtProb n L (.tail side m j) * (1 - tardosPtProb n L (.tail side m j)) ≠ 0 := by linarith
      have hq_ne : tardosPtMass n L (.tail side m j) ≠ 0 := by dsimp [tardosPtMass]; positivity
      have heq : tardosPtWeight n L (.tail side m j) * ((tardosTotalMass L * (tardosPtStep n L (.tail side m j) /
            (tardosPtMass n L (.tail side m j) * tardosPtProb n L (.tail side m j) *
              (1 - tardosPtProb n L (.tail side m j))))) ^ 2 *
            (tardosPtProb n L (.tail side m j) * (1 - tardosPtProb n L (.tail side m j)))) =
          tardosTotalMass L * tardosPtMass n L (.tail side m j) * ((9 / (4 ^ (m.val + 3) : ℚ)) /
            (tardosPtProb n L (.tail side m j) * (1 - tardosPtProb n L (.tail side m j)))) := by
        dsimp only [tardosPtWeight, tardosPtStep, tardosPtMass]
        have h24 : ((2 ^ (m.val + 1) : ℚ)) ^ 2 = (4 ^ (m.val + 1) : ℚ) := by
          rw [← pow_mul, mul_comm _ 2, pow_mul]; norm_num
        have h4pow : ((4 ^ (m.val + 2) : ℚ)) ^ 2 = (4 ^ (m.val + 1) : ℚ) * (4 ^ (m.val + 3) : ℚ) := by
          rw [← pow_add, ← pow_mul, show (m.val + 2) * 2 = (m.val + 1) + (m.val + 3) from by omega]
        field_simp [htm_ne, hq_ne, hp_ne]; rw [h24, h4pow]; ring
      rw [heq]
      have hdiv3 : (9 / (4 ^ (m.val + 3) : ℚ)) /
          (tardosPtProb n L (.tail side m j) * (1 - tardosPtProb n L (.tail side m j))) ≤ 3 := by
        calc _ ≤ (9 / (4 ^ (m.val + 3) : ℚ)) / (3 / (4 ^ (m.val + 3) : ℚ)) :=
              div_le_div_of_nonneg_left (by positivity) hpos3 hp_prod
          _ = 3 := by field_simp [ne_of_gt h4pos]; norm_num
      have hq_nn : 0 ≤ tardosPtMass n L (.tail side m j) := by dsimp [tardosPtMass]; positivity
      change _ ≤ tardosTotalMass L * (3 * tardosPtMass n L (.tail side m j))
      calc tardosTotalMass L * tardosPtMass n L (.tail side m j) * ((9 / (4 ^ (m.val + 3) : ℚ)) /
            (tardosPtProb n L (.tail side m j) * (1 - tardosPtProb n L (.tail side m j))))
          ≤ tardosTotalMass L * tardosPtMass n L (.tail side m j) * 3 :=
            mul_le_mul_of_nonneg_left hdiv3 (mul_nonneg htm_nn hq_nn)
        _ = tardosTotalMass L * (3 * tardosPtMass n L (.tail side m j)) := by ring

private theorem tardosPt_gridSum_bd {n L : Nat} (hn : 1 ≤ n) (hL : 1 ≤ L) :
    ratSum (tardosPts n L) (fun pt => tardosTotalMass L * (match pt with
      | .center _ => (16 / 3 : ℚ) * tardosPtMass n L pt
      | .tail _ _ _ => 3 * tardosPtMass n L pt)) ≤ 24 := by
  have htm := tardosTotalMass_bounds hL
  have htail_q : ratSum (List.finRange L) (fun m => ratSum
      ((List.finRange (4096 * n)).map (TardosPt.tail false m) ++
        (List.finRange (4096 * n)).map (TardosPt.tail true m)) (tardosPtMass n L)) ≤ 2 := by
    rw [tardos_tail_mass_sum hn]; exact sub_le_self 2 (by positivity)
  have hrhs_eval : ratSum (tardosPts n L) (fun pt => tardosTotalMass L * (match pt with
        | .center _ => (16 / 3 : ℚ) * tardosPtMass n L pt
        | .tail _ _ _ => 3 * tardosPtMass n L pt)) ≤
      tardosTotalMass L * ((16 / 3) * (1 / 2) + 3 * 2) := by
    dsimp only [tardosPts]; rw [← ratSum_mul_left, ratSum_append, ratSum_map, ratSum_flatMap]
    have hc' : ratSum (List.finRange (4096 * n)) (fun j => (16 / 3 : ℚ) * tardosPtMass n L (.center j)) =
        (16 / 3 : ℚ) * (1 / 2) := by rw [← ratSum_mul_left, tardos_center_mass_sum hn]
    have hm_eq : ratSum (List.finRange L) (fun m => ratSum
          ((List.finRange (4096 * n)).map (TardosPt.tail false m) ++
            (List.finRange (4096 * n)).map (TardosPt.tail true m))
          (fun pt => match pt with
            | .center _ => (16 / 3 : ℚ) * tardosPtMass n L pt
            | .tail _ _ _ => 3 * tardosPtMass n L pt)) =
        3 * ratSum (List.finRange L) (fun m => ratSum
          ((List.finRange (4096 * n)).map (TardosPt.tail false m) ++
            (List.finRange (4096 * n)).map (TardosPt.tail true m)) (tardosPtMass n L)) := by
      rw [ratSum_mul_left]; refine ratSum_congr fun m _ => ?_
      rw [ratSum_append, ratSum_map, ratSum_map, ratSum_append, ratSum_map, ratSum_map]
      dsimp only; rw [← ratSum_mul_left, ← ratSum_mul_left, ← mul_add]
    have ht' : ratSum (List.finRange L) (fun m => ratSum
          ((List.finRange (4096 * n)).map (TardosPt.tail false m) ++
            (List.finRange (4096 * n)).map (TardosPt.tail true m))
          (fun pt => match pt with
            | .center _ => (16 / 3 : ℚ) * tardosPtMass n L pt
            | .tail _ _ _ => 3 * tardosPtMass n L pt)) ≤ 3 * 2 := by
      rw [hm_eq]; exact mul_le_mul_of_nonneg_left htail_q (by norm_num)
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  refine le_trans hrhs_eval ?_
  calc tardosTotalMass L * ((16 / 3 : ℚ) * (1 / 2) + 3 * 2) ≤ (5 / 2) * ((16 / 3 : ℚ) * (1 / 2) + 3 * 2) :=
        mul_le_mul_of_nonneg_right htm.2 (by norm_num)
    _ ≤ 24 := by norm_num

/-- Per-coordinate variance bound: under `tardosGridDist n L × Bern(p)^n`, every coordinate's
squared Tardos score has expectation at most `24`. -/
theorem tardos_variance_le (n L : Nat) (hn : 1 ≤ n) (hL : 1 ≤ L) (i : Fin n) :
    ratSum (tardosPts n L) (fun pt => tardosPtWeight n L pt *
      ratSum (allF2Vecs n) (fun x =>
        bernWeight (tardosPtProb n L pt) x * tardosBitScore n L pt (x i) ^ 2)) ≤ 24 := by
  refine le_trans (ratSum_le_ratSum fun pt _ => ?_) (tardosPt_gridSum_bd hn hL)
  have hsq : ratSum (allF2Vecs n) (fun x =>
        bernWeight (tardosPtProb n L pt) x * tardosBitScore n L pt (x i) ^ 2) =
      (tardosTotalMass L * (tardosPtStep n L pt /
        (tardosPtMass n L pt * tardosPtProb n L pt * (1 - tardosPtProb n L pt)))) ^ 2 *
        (tardosPtProb n L pt * (1 - tardosPtProb n L pt)) := by
    dsimp only [tardosBitScore]
    have hs : ratSum (allF2Vecs n) (fun x => bernWeight (tardosPtProb n L pt) x *
        ((tardosTotalMass L * (tardosPtStep n L pt /
          (tardosPtMass n L pt * tardosPtProb n L pt * (1 - tardosPtProb n L pt)))) *
          bitCentered (tardosPtProb n L pt) (x i)) ^ 2) =
        (tardosTotalMass L * (tardosPtStep n L pt /
          (tardosPtMass n L pt * tardosPtProb n L pt * (1 - tardosPtProb n L pt)))) ^ 2 *
        ratSum (allF2Vecs n) (fun x => bernWeight (tardosPtProb n L pt) x *
          bitCentered (tardosPtProb n L pt) (x i) ^ 2) := by
      rw [ratSum_mul_left]; exact ratSum_congr fun x _ => by ring
    rw [hs, bernCol_coord_sq_expect]
  rw [hsq]; exact tardosPt_bitVar_bd hn hL pt

/-- Total column score second-moment bound: under `tardosGridDist n L × Bern(p)^n`,
`𝔼[(tardosColScore n L pt x)^2] ≤ 24 * n`. -/
theorem tardos_colScore_variance_le (n L : Nat) (hn : 1 ≤ n) (hL : 1 ≤ L) :
    ratSum (tardosPts n L) (fun pt => tardosPtWeight n L pt *
      ratSum (allF2Vecs n) (fun x =>
        bernWeight (tardosPtProb n L pt) x * tardosColScore n L pt x ^ 2)) ≤ 24 * (n : ℚ) := by
  have hpt : ∀ pt : TardosPt n L,
      tardosPtWeight n L pt * ratSum (allF2Vecs n) (fun x =>
          bernWeight (tardosPtProb n L pt) x * tardosColScore n L pt x ^ 2) ≤
        (n : ℚ) * (tardosTotalMass L * (match pt with
          | .center _ => (16 / 3 : ℚ) * tardosPtMass n L pt
          | .tail _ _ _ => 3 * tardosPtMass n L pt)) := fun pt => by
    have hcol : ∀ x : F2Vec n, tardosColScore n L pt x =
        (tardosTotalMass L * (tardosPtStep n L pt /
          (tardosPtMass n L pt * tardosPtProb n L pt * (1 - tardosPtProb n L pt)))) *
          ((hammingWeight x : ℚ) - (n : ℚ) * tardosPtProb n L pt) := fun x => by
      dsimp only [tardosColScore, tardosBitScore]; rw [← ratSum_mul_left, ratSum_finRange_bitCentered]
    have hsq : ratSum (allF2Vecs n) (fun x =>
          bernWeight (tardosPtProb n L pt) x * tardosColScore n L pt x ^ 2) =
        (n : ℚ) * ((tardosTotalMass L * (tardosPtStep n L pt /
          (tardosPtMass n L pt * tardosPtProb n L pt * (1 - tardosPtProb n L pt)))) ^ 2 *
          (tardosPtProb n L pt * (1 - tardosPtProb n L pt))) := by
      have hs : ratSum (allF2Vecs n) (fun x => bernWeight (tardosPtProb n L pt) x *
            tardosColScore n L pt x ^ 2) =
          (tardosTotalMass L * (tardosPtStep n L pt /
            (tardosPtMass n L pt * tardosPtProb n L pt * (1 - tardosPtProb n L pt)))) ^ 2 *
          ratSum (allF2Vecs n) (fun x => bernWeight (tardosPtProb n L pt) x *
            ((hammingWeight x : ℚ) - (n : ℚ) * tardosPtProb n L pt) ^ 2) := by
        rw [ratSum_mul_left]; exact ratSum_congr fun x _ => by rw [hcol x]; ring
      rw [hs, bernCol_centered_weight_sq_expect]; ring
    rw [hsq, ← mul_assoc, mul_comm (tardosPtWeight n L pt) (n : ℚ), mul_assoc]
    exact mul_le_mul_of_nonneg_left (tardosPt_bitVar_bd hn hL pt) (Nat.cast_nonneg n)
  refine le_trans (ratSum_le_ratSum fun pt _ => hpt pt) ?_
  rw [← ratSum_mul_left, mul_comm (24 : ℚ) (n : ℚ)]
  exact mul_le_mul_of_nonneg_left (tardosPt_gridSum_bd hn hL) (Nat.cast_nonneg n)

private theorem ratSum_telescope (k : Nat) (g : Nat → ℚ) :
    ratSum (List.finRange k) (fun j => g (j.val + 1) - g j.val) = g k - g 0 := by
  induction k generalizing g with
  | zero => simp
  | succ k ih =>
      rw [ratSum_finRange_succ]
      simp only [Fin.val_zero, Nat.zero_add, Fin.val_succ]
      rw [ih (fun t => g (t + 1))]; ring

private noncomputable def tardosG {n : Nat} (f : F2Vec n → ℚ) (p : ℚ) : ℚ :=
  ratSum (allF2Vecs n) (fun x => bernWeight p x * f x)

private noncomputable def tardosGP {n : Nat} (f : F2Vec n → ℚ) (p : ℚ) : ℚ :=
  ratSum (allF2Vecs n) (fun x =>
    bernWeight p x * (((hammingWeight x : ℚ) - (n : ℚ) * p) / (p * (1 - p))) * f x)

private theorem tardosPtWeight_mul_colScore_expect {n L : Nat} (hn : 1 ≤ n) (hL : 1 ≤ L)
    (pt : TardosPt n L) (f : F2Vec n → ℚ) :
    tardosPtWeight n L pt * ratSum (allF2Vecs n) (fun x =>
        bernWeight (tardosPtProb n L pt) x * (tardosColScore n L pt x * f x)) =
      tardosPtStep n L pt * tardosGP f (tardosPtProb n L pt) := by
  have htm_ne : tardosTotalMass L ≠ 0 := by linarith [(tardosTotalMass_bounds hL).1]
  have hq_ne : tardosPtMass n L pt ≠ 0 := by cases pt <;> dsimp [tardosPtMass] <;> positivity
  have hc : tardosPtWeight n L pt * (tardosTotalMass L * (tardosPtStep n L pt /
        (tardosPtMass n L pt * tardosPtProb n L pt * (1 - tardosPtProb n L pt)))) =
      tardosPtStep n L pt / (tardosPtProb n L pt * (1 - tardosPtProb n L pt)) := by
    dsimp only [tardosPtWeight]
    have hmul : tardosPtMass n L pt * tardosPtProb n L pt * (1 - tardosPtProb n L pt) =
        tardosPtMass n L pt * (tardosPtProb n L pt * (1 - tardosPtProb n L pt)) := by ring
    rw [hmul, div_eq_mul_inv, div_eq_mul_inv (tardosPtStep n L pt), mul_inv_rev]
    have heq : tardosPtMass n L pt * (tardosTotalMass L)⁻¹ * (tardosTotalMass L *
          (tardosPtStep n L pt * ((tardosPtProb n L pt * (1 - tardosPtProb n L pt))⁻¹ *
            (tardosPtMass n L pt)⁻¹))) =
        (tardosTotalMass L * (tardosTotalMass L)⁻¹) * (tardosPtMass n L pt * (tardosPtMass n L pt)⁻¹) *
          (tardosPtStep n L pt * (tardosPtProb n L pt * (1 - tardosPtProb n L pt))⁻¹) := by ring
    rw [heq, mul_inv_cancel₀ htm_ne, mul_inv_cancel₀ hq_ne, one_mul, one_mul, ← div_eq_mul_inv]
  dsimp only [tardosColScore, tardosBitScore, tardosGP]
  rw [ratSum_mul_left, ratSum_mul_left]; refine ratSum_congr fun x _ => ?_
  have hcs : ratSum (List.finRange n) (fun i =>
        (tardosTotalMass L * (tardosPtStep n L pt /
          (tardosPtMass n L pt * tardosPtProb n L pt * (1 - tardosPtProb n L pt)))) *
          bitCentered (tardosPtProb n L pt) (x i)) =
      (tardosTotalMass L * (tardosPtStep n L pt /
        (tardosPtMass n L pt * tardosPtProb n L pt * (1 - tardosPtProb n L pt)))) *
        ((hammingWeight x : ℚ) - (n : ℚ) * tardosPtProb n L pt) := by
    rw [← ratSum_mul_left, ratSum_finRange_bitCentered]
  rw [hcs]; calc _ = (tardosPtWeight n L pt * (tardosTotalMass L * (tardosPtStep n L pt /
      (tardosPtMass n L pt * tardosPtProb n L pt * (1 - tardosPtProb n L pt))))) *
      (bernWeight (tardosPtProb n L pt) x * ((hammingWeight x : ℚ) - (n : ℚ) * tardosPtProb n L pt) * f x) := by ring
    _ = _ := by rw [hc]; ring

private theorem quad_bitFlip_symm {n : Nat} (f : F2Vec n → ℚ) (p : ℚ) :
    tardosG f (1 - p) = tardosG (fun x => f (bitFlipVec x)) p ∧
    tardosGP f (1 - p) = - tardosGP (fun x => f (bitFlipVec x)) p := by
  constructor
  · dsimp only [tardosG]; rw [← ratSum_allF2Vecs_bitFlip n (fun x => bernWeight (1 - p) x * f x)]
    exact ratSum_congr fun x _ => by
      rw [bernWeight_bitFlip, show 1 - (1 - p) = p from by ring]
  · dsimp only [tardosGP]; rw [← ratSum_allF2Vecs_bitFlip n, ← ratSum_neg]
    refine ratSum_congr fun x _ => ?_
    have hbw : bernWeight (1 - p) (bitFlipVec x) = bernWeight p x := by
      rw [bernWeight_bitFlip, show 1 - (1 - p) = p from by ring]
    have hwt : (hammingWeight (bitFlipVec x) : ℚ) - (n : ℚ) * (1 - p) =
        -((hammingWeight x : ℚ) - (n : ℚ) * p) := by
      rw [hammingWeight_bitFlipVec, Nat.cast_sub (hammingWeight_le_dim x)]; ring
    have hpr : (1 - p) * (1 - (1 - p)) = p * (1 - p) := by ring
    rw [hbw, hwt, hpr]; ring

private theorem quad_endpoint_left_le {n : Nat} {δ : ℚ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (f : F2Vec n → ℚ) (hf : ∀ x, |f x| ≤ 1) :
    |tardosG f δ - f (fun _ => false)| ≤ 2 * (n : ℚ) * δ := by
  have hwt0_eq : ∀ x : F2Vec n, hammingWeight x = 0 → x = fun _ => false := fun x hx => by
    funext i; have hnil : (List.finRange n).filter (fun j => x j) = [] :=
      List.eq_nil_of_length_eq_zero hx
    by_cases hxi : x i = true
    · have hm : i ∈ (List.finRange n).filter (fun j => x j) :=
        List.mem_filter.mpr ⟨List.mem_finRange i, hxi⟩
      rw [hnil] at hm; cases hm
    · exact Bool.eq_false_iff.mpr hxi
  have hdiff : tardosG f δ - f (fun _ => false) =
      ratSum (allF2Vecs n) (fun x => bernWeight δ x * (f x - f (fun _ => false))) := by
    dsimp only [tardosG]
    have h1 : f (fun _ => false) = ratSum (allF2Vecs n) (fun x => bernWeight δ x * f (fun _ => false)) := by
      rw [← ratSum_mul_right, bernWeight_sum_eq_one, one_mul]
    conv_lhs => rhs; rw [h1]
    rw [← ratSum_sub]; exact ratSum_congr fun x _ => by ring
  have hpt : ∀ x : F2Vec n,
      |bernWeight δ x * (f x - f (fun _ => false))| ≤
        2 * (if hammingWeight x = 0 then 0 else bernWeight δ x) := fun x => by
    by_cases hw : hammingWeight x = 0
    · simp only [hw, ↓reduceIte, mul_zero]
      rw [hwt0_eq x hw]; simp
    · simp only [hw, ↓reduceIte]; rw [abs_mul, abs_of_nonneg (bernWeight_nonneg hδ₀ hδ₁ x)]
      have hbd : |f x - f (fun _ => false)| ≤ 2 :=
        le_trans (abs_sub _ _) (by linarith [hf x, hf (fun _ => false)])
      calc bernWeight δ x * |f x - f (fun _ => false)| ≤ bernWeight δ x * 2 :=
            mul_le_mul_of_nonneg_left hbd (bernWeight_nonneg hδ₀ hδ₁ x)
        _ = 2 * bernWeight δ x := by ring
  have hzero_sum : ratSum (allF2Vecs n) (fun x => if hammingWeight x = 0 then bernWeight δ x else 0) =
      (1 - δ) ^ n := by
    have hs : ratSum (allF2Vecs n) (fun x => if hammingWeight x = 0 then bernWeight δ x else 0) =
        (1 - δ) ^ n * ratSum (allF2Vecs n) (fun x => if hammingWeight x = 0 then (1 : ℚ) else 0) := by
      rw [ratSum_mul_left]; exact ratSum_congr fun x _ => by
        by_cases hw : hammingWeight x = 0 <;> simp [hw, bernWeight]
    rw [hs, ratSum_allF2Vecs_wt_eq_choose n 0, Nat.choose_zero_right, Nat.cast_one, mul_one]
  have hnz_sum : ratSum (allF2Vecs n) (fun x => if hammingWeight x = 0 then 0 else bernWeight δ x) =
      1 - (1 - δ) ^ n := by
    have hs : ratSum (allF2Vecs n) (fun x => if hammingWeight x = 0 then 0 else bernWeight δ x) =
        ratSum (allF2Vecs n) (bernWeight δ) -
          ratSum (allF2Vecs n) (fun x => if hammingWeight x = 0 then bernWeight δ x else 0) := by
      rw [← ratSum_sub]; exact ratSum_congr fun x _ => by split <;> ring
    rw [hs, bernWeight_sum_eq_one, hzero_sum]
  rw [hdiff]
  refine le_trans (abs_ratSum_le _ _) (le_trans (ratSum_le_ratSum fun x _ => hpt x) ?_)
  rw [← ratSum_mul_left, hnz_sum]
  calc 2 * (1 - (1 - δ) ^ n) ≤ 2 * ((n : ℚ) * δ) :=
        mul_le_mul_of_nonneg_left (by linarith [bernoulli_one_sub_ge n hδ₁]) (by norm_num)
    _ = 2 * (n : ℚ) * δ := by ring

private theorem tardos_quad_block_le {n : Nat} (hn : 1 ≤ n) (coord : Nat → ℚ)
    (aLo aHi step denLo blockBd : ℚ) (h0 : coord 0 = aLo) (hK : coord (4096 * n) = aHi)
    (hden_pos : 0 < denLo)
    (hcell_bd : ∀ j : Fin (4096 * n),
      0 < coord j.val ∧ coord j.val ≤ coord (j.val + 1) ∧ coord (j.val + 1) < 1 ∧
      4 * (n : ℚ) * (coord (j.val + 1) - coord j.val) ≤ coord j.val ∧
      4 * (n : ℚ) * (coord (j.val + 1) - coord j.val) ≤ 1 - coord (j.val + 1) ∧
      coord (j.val + 1) - coord j.val = step ∧
      denLo ≤ coord j.val * (1 - coord (j.val + 1)) ∧
      step ^ 2 * 64 * (n : ℚ) / denLo ≤ blockBd / (4096 * (n : ℚ)))
    (f : F2Vec n → ℚ) (hf : ∀ x, |f x| ≤ 1) :
    |tardosG f aHi - tardosG f aLo -
        ratSum (List.finRange (4096 * n)) (fun j => step * tardosGP f (coord j.val))| ≤ blockBd := by
  have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htel : tardosG f aHi - tardosG f aLo = ratSum (List.finRange (4096 * n))
      (fun j => tardosG f (coord (j.val + 1)) - tardosG f (coord j.val)) := by
    rw [← h0, ← hK]; exact (ratSum_telescope (4096 * n) (fun k => tardosG f (coord k))).symm
  rw [htel, ← ratSum_sub]
  refine le_trans (abs_ratSum_le _ _) ?_
  have hcell : ∀ j : Fin (4096 * n),
      |tardosG f (coord (j.val + 1)) - tardosG f (coord j.val) - step * tardosGP f (coord j.val)| ≤
        blockBd / (4096 * (n : ℚ)) := fun j => by
    have hc := hcell_bd j
    have hq := tardos_interval_quad_error n hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1 f hf
    dsimp only at hq
    change |tardosG f (coord (j.val + 1)) - tardosG f (coord j.val) -
        (coord (j.val + 1) - coord j.val) * tardosGP f (coord j.val)| ≤
      (coord (j.val + 1) - coord j.val) ^ 2 * 64 * (n : ℚ) /
        (coord j.val * (1 - coord (j.val + 1))) at hq
    rw [hc.2.2.2.2.2.1] at hq
    have hnum_nn : 0 ≤ step ^ 2 * 64 * (n : ℚ) :=
      mul_nonneg (mul_nonneg (sq_nonneg step) (by norm_num)) (Nat.cast_nonneg n)
    have hden := div_le_div_of_nonneg_left hnum_nn hden_pos hc.2.2.2.2.2.2.1
    exact le_trans hq (le_trans hden hc.2.2.2.2.2.2.2)
  refine le_trans (ratSum_le_ratSum fun j _ => hcell j) ?_
  rw [ratSum_const, List.length_finRange]; push_cast
  exact le_of_eq (by field_simp [hn_ne])

private theorem tardos_leftTail_quad_sum_le {n L : Nat} (hn : 1 ≤ n) (f : F2Vec n → ℚ) (hf : ∀ x, |f x| ≤ 1) :
    |tardosG f (1 / 4) - tardosG f (1 / (4 ^ (L + 1) : ℚ)) - ratSum (List.finRange L) (fun m =>
        ratSum (List.finRange (4096 * n)) (fun j => tardosPtStep n L (.tail false m j) *
          tardosGP f (tardosPtProb n L (.tail false m j))))| ≤ 1 / 16 := by
  have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htel : tardosG f (1 / 4) - tardosG f (1 / (4 ^ (L + 1) : ℚ)) = ratSum (List.finRange L) (fun m =>
      tardosG f (1 / (4 ^ (m.val + 1) : ℚ)) - tardosG f (1 / (4 ^ (m.val + 2) : ℚ))) := by
    have h := ratSum_telescope L (fun r => - tardosG f (1 / (4 ^ (r + 1) : ℚ)))
    rw [show -tardosG f (1 / (4 ^ (L + 1) : ℚ)) - -tardosG f (1 / (4 ^ (0 + 1) : ℚ)) =
      tardosG f (1 / 4) - tardosG f (1 / (4 ^ (L + 1) : ℚ)) from by rw [Nat.zero_add, pow_one]; ring] at h
    rw [← h]; refine ratSum_congr fun m _ => ?_; ring
  rw [htel, ← ratSum_sub]
  refine le_trans (abs_ratSum_le _ _) ?_
  have hblk : ∀ m : Fin L,
      |tardosG f (1 / (4 ^ (m.val + 1) : ℚ)) - tardosG f (1 / (4 ^ (m.val + 2) : ℚ)) -
          ratSum (List.finRange (4096 * n)) (fun j => tardosPtStep n L (.tail false m j) *
            tardosGP f (tardosPtProb n L (.tail false m j)))| ≤
        (3 / 128 : ℚ) * ((3 : ℚ) / (4 ^ (m.val + 1) : ℚ)) := fun m => by
    have h4m1 : (0 : ℚ) < (4 ^ (m.val + 1) : ℚ) := by positivity
    have h4m2 : (0 : ℚ) < (4 ^ (m.val + 2) : ℚ) := by positivity
    refine tardos_quad_block_le hn (tardosLeftTailA n m.val)
      (1 / (4 ^ (m.val + 2) : ℚ)) (1 / (4 ^ (m.val + 1) : ℚ))
      (3 / ((4096 * (n : ℚ)) * 4 ^ (m.val + 2))) (1 / (2 * (4 ^ (m.val + 2) : ℚ)))
      ((3 / 128 : ℚ) * ((3 : ℚ) / (4 ^ (m.val + 1) : ℚ)))
      (by simp [tardosLeftTailA])
      (by dsimp [tardosLeftTailA]; push_cast; rw [pow_succ (4 : ℚ)]; field_simp [hn_ne, ne_of_gt h4m2]; ring)
      (by positivity) (fun j => by
        have ht := tardosLeftTail_bounds hn m.val j
        refine ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2, ?_, ?_, ?_⟩
        · dsimp only [tardosLeftTailA]; push_cast; ring
        · calc 1 / (2 * (4 ^ (m.val + 2) : ℚ)) = (1 / (4 ^ (m.val + 2) : ℚ)) * (1 / 2) := by ring
            _ ≤ tardosLeftTailA n m.val j.val * (1 - tardosLeftTailA n m.val (j.val + 1)) :=
                mul_le_mul ht.2.2.2.1 ht.2.2.2.2.2.1 (by norm_num) (le_of_lt ht.1)
        · rw [show m.val + 2 = (m.val + 1) + 1 from rfl, pow_succ' (4 : ℚ)]
          exact le_of_eq (by field_simp [hn_ne, ne_of_gt h4m1]; ring)) f hf
  refine le_trans (ratSum_le_ratSum fun m _ => hblk m) ?_
  rw [← ratSum_mul_left, ratSum_dyadic_four L]
  exact le_trans (mul_le_mul_of_nonneg_left (sub_le_self 1 (by positivity)) (by norm_num)) (by norm_num)

/-- Approximate single-column Tardos expectation lower bound: for `1 ≤ n`, `1 ≤ L`,
`8 * n ≤ 4 ^ L`, and any `f : F2Vec n → ℚ` with `|f| ≤ 1`,
`(f(1^n) - f(0^n)) - 5 / 16 ≤ 𝔼_{tardosGridDist n L × Bern(p)^n}[tardosColScore * f]`. -/
theorem tardos_single_column_expectation_approx (n L : Nat) (hn : 1 ≤ n) (hL : 1 ≤ L)
    (hL_pow : 8 * n ≤ 4 ^ L) (f : F2Vec n → ℚ) (hf : ∀ x, |f x| ≤ 1) :
    (f (fun _ => true) - f (fun _ => false)) - 5 / 16 ≤
      ratSum (tardosPts n L) (fun pt => tardosPtWeight n L pt *
        ratSum (allF2Vecs n) (fun x => bernWeight (tardosPtProb n L pt) x *
          (tardosColScore n L pt x * f x))) := by
  have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hgrid : ratSum (tardosPts n L) (fun pt => tardosPtWeight n L pt *
        ratSum (allF2Vecs n) (fun x => bernWeight (tardosPtProb n L pt) x *
          (tardosColScore n L pt x * f x))) =
      ratSum (List.finRange (4096 * n)) (fun j => tardosPtStep n L (.center j) *
        tardosGP f (tardosPtProb n L (.center j))) +
      ratSum (List.finRange L) (fun m =>
        ratSum (List.finRange (4096 * n)) (fun j => tardosPtStep n L (.tail false m j) *
          tardosGP f (tardosPtProb n L (.tail false m j)))) +
      ratSum (List.finRange L) (fun m =>
        ratSum (List.finRange (4096 * n)) (fun j => tardosPtStep n L (.tail true m j) *
          tardosGP f (tardosPtProb n L (.tail true m j)))) := by
    have h1 := ratSum_congr (l := tardosPts n L) fun pt _ => tardosPtWeight_mul_colScore_expect hn hL pt f
    rw [h1]; dsimp only [tardosPts]; rw [ratSum_append, ratSum_map, ratSum_flatMap]
    have hsplit : ratSum (List.finRange L) (fun m => ratSum
          ((List.finRange (4096 * n)).map (TardosPt.tail false m) ++
            (List.finRange (4096 * n)).map (TardosPt.tail true m))
          (fun pt => tardosPtStep n L pt * tardosGP f (tardosPtProb n L pt))) =
        ratSum (List.finRange L) (fun m => ratSum (List.finRange (4096 * n))
          (fun j => tardosPtStep n L (.tail false m j) * tardosGP f (tardosPtProb n L (.tail false m j)))) +
        ratSum (List.finRange L) (fun m => ratSum (List.finRange (4096 * n))
          (fun j => tardosPtStep n L (.tail true m j) * tardosGP f (tardosPtProb n L (.tail true m j)))) := by
      rw [← ratSum_add]; exact ratSum_congr fun m _ => by rw [ratSum_append, ratSum_map, ratSum_map]
    rw [hsplit, add_assoc]
  let f' : F2Vec n → ℚ := fun x => f (bitFlipVec x)
  have hf' : ∀ x, |f' x| ≤ 1 := fun x => hf (bitFlipVec x)
  have hc : |tardosG f (3 / 4) - tardosG f (1 / 4) -
        ratSum (List.finRange (4096 * n)) (fun j => tardosPtStep n L (.center j) *
          tardosGP f (tardosPtProb n L (.center j)))| ≤ 1 / 16 :=
    tardos_quad_block_le hn (tardosCenterA n) (1 / 4) (3 / 4) (1 / (8192 * (n : ℚ))) (1 / 16) (1 / 16)
      (by simp [tardosCenterA])
      (by dsimp [tardosCenterA]; push_cast; field_simp [hn_ne]; ring)
      (by norm_num) (fun j => by
        have hcb := tardosCenter_bounds hn j
        refine ⟨hcb.1, hcb.2.1, hcb.2.2.1, hcb.2.2.2.2.2.1, hcb.2.2.2.2.2.2, ?_, ?_, ?_⟩
        · dsimp only [tardosCenterA]; push_cast; ring
        · calc (1 / 16 : ℚ) = (1 / 4) * (1 / 4) := by norm_num
            _ ≤ tardosCenterA n j.val * (1 - tardosCenterA n (j.val + 1)) :=
                mul_le_mul hcb.2.2.2.1 (by linarith [hcb.2.2.2.2.1]) (by norm_num) (le_of_lt hcb.1)
        · exact le_of_eq (by field_simp [hn_ne]; ring)) f hf
  have hrt : |tardosG f (1 - 1 / (4 ^ (L + 1) : ℚ)) - tardosG f (3 / 4) -
        ratSum (List.finRange L) (fun m => ratSum (List.finRange (4096 * n))
          (fun j => tardosPtStep n L (.tail true m j) * tardosGP f (tardosPtProb n L (.tail true m j))))| ≤
      1 / 16 := by
    have hs1 := (quad_bitFlip_symm f (1 / (4 ^ (L + 1) : ℚ))).1
    have hs2 := (quad_bitFlip_symm f (1 / 4)).1
    rw [show (1 - 1 / 4 : ℚ) = 3 / 4 from by ring] at hs2
    have hsum_flip : ratSum (List.finRange L) (fun m => ratSum (List.finRange (4096 * n))
          (fun j => tardosPtStep n L (.tail true m j) * tardosGP f (tardosPtProb n L (.tail true m j)))) =
        - ratSum (List.finRange L) (fun m => ratSum (List.finRange (4096 * n))
          (fun j => tardosPtStep n L (.tail false m j) * tardosGP f' (tardosPtProb n L (.tail false m j)))) := by
      rw [← ratSum_neg]; refine ratSum_congr fun m _ => ?_; rw [← ratSum_neg]
      refine ratSum_congr fun j _ => ?_
      change tardosPtStep n L (.tail false m j) * tardosGP f (1 - tardosPtProb n L (.tail false m j)) = _
      rw [(quad_bitFlip_symm f _).2]; ring
    rw [hs1, hs2, hsum_flip, show tardosG f' (1 / (4 ^ (L + 1) : ℚ)) - tardosG f' (1 / 4) -
        (- ratSum (List.finRange L) _) = -(tardosG f' (1 / 4) - tardosG f' (1 / (4 ^ (L + 1) : ℚ)) -
          ratSum (List.finRange L) _) from by ring, abs_neg]
    exact tardos_leftTail_quad_sum_le hn f' hf'
  let δ : ℚ := 1 / (4 ^ (L + 1) : ℚ)
  have h4pos : (0 : ℚ) < (4 ^ L : ℚ) := by positivity
  have hδ₀ : 0 ≤ δ := by dsimp [δ]; positivity
  have hδ₁ : δ ≤ 1 := by
    dsimp [δ]; exact div_le_one_of_le₀ (by exact_mod_cast Nat.one_le_pow (L + 1) 4 (by norm_num)) (by positivity)
  have h2nd : 2 * (n : ℚ) * δ ≤ 1 / 16 := by
    have hq : 8 * (n : ℚ) ≤ (4 ^ L : ℚ) := by exact_mod_cast hL_pow
    dsimp [δ]; rw [pow_succ' (4 : ℚ)]
    calc 2 * (n : ℚ) * (1 / (4 * (4 ^ L : ℚ))) = (8 * (n : ℚ)) / (16 * (4 ^ L : ℚ)) := by ring
      _ ≤ (4 ^ L : ℚ) / (16 * (4 ^ L : ℚ)) := div_le_div_of_nonneg_right hq (by positivity)
      _ = 1 / 16 := by field_simp [ne_of_gt h4pos]
  have hel := le_trans (quad_endpoint_left_le hδ₀ hδ₁ f hf) h2nd
  have her : |tardosG f (1 - δ) - f (fun _ => true)| ≤ 1 / 16 := by
    have hftrue : f' (fun _ => false) = f (fun _ => true) := rfl
    rw [(quad_bitFlip_symm f δ).1, ← hftrue]
    exact le_trans (quad_endpoint_left_le hδ₀ hδ₁ f' hf') h2nd
  have htot : |(f (fun _ => true) - f (fun _ => false)) -
      ratSum (tardosPts n L) (fun pt => tardosPtWeight n L pt *
        ratSum (allF2Vecs n) (fun x => bernWeight (tardosPtProb n L pt) x *
          (tardosColScore n L pt x * f x)))| ≤ 5 / 16 := by
    let sC := ratSum (List.finRange (4096 * n)) fun j =>
      tardosPtStep n L (.center j) * tardosGP f (tardosPtProb n L (.center j))
    let sL := ratSum (List.finRange L) fun m => ratSum (List.finRange (4096 * n)) fun j =>
      tardosPtStep n L (.tail false m j) * tardosGP f (tardosPtProb n L (.tail false m j))
    let sR := ratSum (List.finRange L) fun m => ratSum (List.finRange (4096 * n)) fun j =>
      tardosPtStep n L (.tail true m j) * tardosGP f (tardosPtProb n L (.tail true m j))
    rw [hgrid]
    have hdecomp : (f (fun _ => true) - f (fun _ => false)) - (sC + sL + sR) =
        (f (fun _ => true) - tardosG f (1 - δ)) + (tardosG f δ - f (fun _ => false)) +
        ((tardosG f (3 / 4) - tardosG f (1 / 4) - sC) +
         ((tardosG f (1 / 4) - tardosG f δ - sL) + (tardosG f (1 - δ) - tardosG f (3 / 4) - sR))) := by ring
    change |(f (fun _ => true) - f (fun _ => false)) - (sC + sL + sR)| ≤ 5 / 16
    rw [hdecomp]
    have h1 : |f (fun _ => true) - tardosG f (1 - δ)| ≤ 1 / 16 := by rw [abs_sub_comm]; exact her
    have hl := tardos_leftTail_quad_sum_le hn (L := L) f hf
    refine le_trans (abs_add_le _ _) ?_
    refine le_trans (add_le_add (abs_add_le _ _)
      (le_trans (abs_add_le _ _) (add_le_add (le_refl _) (abs_add_le _ _)))) ?_
    linarith
  linarith [(abs_le.mp htot).2]

/-- Single-column Tardos expectation lower bound (`≥ 1 / 2`) for exact marking functions
satisfying `f(0^n) = 0`, `f(1^n) = 1`, and `|f| ≤ 1`. -/
theorem tardos_single_column_expectation (n L : Nat) (hn : 1 ≤ n) (hL : 1 ≤ L)
    (hL_pow : 8 * n ≤ 4 ^ L) (f : F2Vec n → ℚ) (hf : ∀ x, |f x| ≤ 1)
    (hf0 : f (fun _ => false) = 0) (hf1 : f (fun _ => true) = 1) :
    1 / 2 ≤ ratSum (tardosPts n L) (fun pt => tardosPtWeight n L pt *
      ratSum (allF2Vecs n) (fun x => bernWeight (tardosPtProb n L pt) x *
        (tardosColScore n L pt x * f x))) := by
  have h := tardos_single_column_expectation_approx n L hn hL hL_pow f hf
  rw [hf0, hf1] at h; linarith

/-- Choice-free `decide` witness checking exact `2`-user fingerprinting marking consistency
over all mixed-bit truth tables `(b₀₁, b₁₀) ∈ Bool²`: any rule preserving all-zeros and all-ones
admits at least one agreeing coalition member on every column. -/
theorem fingerprinting_small_agreement_decide :
    ∀ b01 b10 x0 x1 : Bool,
      let x : Fin 2 → Bool := fun i => if i.val == 0 then x0 else x1
      let y : Bool :=
        if x 0 == false && x 1 == false then false
        else if x 0 == true && x 1 == true then true
        else if x 0 == false then b01 else b10
      (x 0 == y || x 1 == y) = true := by
  decide

end PNP.TardosBUVDPFingerprintingCore
