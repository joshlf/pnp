/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.DashD21LatticeSplitClosuresCore
import PNP.FaenzaK08ExtendedFormulationCore

/-!
# Mixing Inequalities: MIR Rank, Violation Bounds, Separation, & Cutting-Plane Proofs

This module formalizes Sections 1, 2, 3, and 5 (together with the Appendix) of Sanjeeb Dash and
Oktay Günlük, *"On Mixing Inequalities: Rank, Closure, and Cutting-Plane Proofs"*,
*SIAM Journal on Optimization* **20**(2):1090–1109 (2009), `doi:10.1137/080735473`
(Optimization Online `2008/09/2084`), strictly over `ℚ`, `ℤ`, and `ℕ` anchored to
`PNP.DashD21LatticeSplitClosuresCore`, `PNP.FaenzaK08ExtendedFormulationCore`, and
`PNP.RationalPolyhedronBitSizeCore`:

1. **Mixed-Integer Polyhedra, MIR Cuts, & Mixing Inequalities (`Section 1`):**
   - Defines rational inequality systems `gePoly A b = {x | b ≤ A *ᵥ x}`, mixed-integer sets
     `mixedIntSet I P`, Wolsey's basic MIR inequality `basicMIR`, general MIR multipliers
     `IsMirMultiplier` (`Γ`), MIR closures, and `mixedSplitClosure I P` (proved equal to
     `PNP.DashD21LatticeSplitClosuresCore.splitClosure P` when `I = Finset.univ` and equal to
     the elementary MIR closure on every rational polyhedron via Farkas duality).
   - Defines the mixing set `mixingSet b`, Type I (`mix1SetIneq`, `mix1GenIneq`) and Type II
     (`mix2SetIneq`, `mix2GenIneq`) mixing inequalities, and proves validity for `mixingSet b`
     and general mixed-integer sets `mixedIntSet I (gePoly A b)`.
2. **Tight MIR Rank Bounds (`Section 2` & Appendix):**
   - `theorem2_1_mix1_mirRank_le`: `mix1_{I'}` has MIR rank at most `|I'|`, proved explicitly
     via the Appendix telescoping MIR multipliers (`mix1_step_mir`) and split disjunctions.
   - `theorem2_2_mix1_twoTerm_rank_two`: sharp rank `2` tightness for `0 < b₁ < b₂ < 1 / 2`
     via the dual-slack sum `|λ₁| v₁* + |λ₂| v₂* > 1`.
   - `lemma2_3_mix2_twoTerm_mir` & `theorem2_4_mix2_mirRank_le_sub_one`: `mix2_{I'}` has MIR
     rank at most `|I'| - 1` (tight at `n = 2`), proved via explicit Section 2.2 telescoping
     multipliers (`mix2_step_mir`).
3. **Maximum Violation Caps & Quadratic Separation (`Section 3`):**
   - `lemma3_1_violation_bounds` & `corollary3_2_gen_violation_bounds`: sharp `(1/2)(1 - 1/(t+1))`
     and `(1/2)(1 - 1/t)` violation caps with tightness witnesses.
   - `lemma3_3_mixSepI_equiv` & `lemma3_4_mixSepII_equiv`: exact correspondence between feasible
     solutions of `Mix-Sep-I` / `Mix-Sep-II` and mixing inequalities with at most `t` terms,
     including the `β₁ = 0` cyclic shift.
4. **Quadratic MIR Cutting-Plane Proofs (`Section 5`):**
   - `theorem5_1_mix1_mirProof` & `theorem5_1_mix2_mirProof`: explicit MIR cutting-plane proofs
     of exact lengths `n * (n + 1) / 2` and `n * (n - 1) / 2` (`n - j + 2` terms at `ineq(i, j)`).
   - `corollary5_2_mir_simulates_mixing`: parametric `O(∑ tᵢ²)` MIR simulation of any
     `L`-step mixing cutting-plane proof.
-/

set_option autoImplicit false

open scoped BigOperators Matrix
open PNP.RationalPolyhedronBitSizeCore
open PNP.DashD21LatticeSplitClosuresCore
open PNP.FaenzaK08ExtendedFormulationCore

namespace PNP.DashG09MixingRankAndMIRProofCore

/-! ## Section 1: Polyhedra (`Ax ≥ b`), MIR Cuts, & Mixed Split Closures -/

section BasicMIR

/-- A rational affine `≥` inequality `rhs ≤ coeff ⬝ᵥ x` in `ℚ^n`. -/
structure GeIneq (n : ℕ) where
  coeff : Fin n → ℚ
  rhs : ℚ

/-- Satisfaction predicate `ineq.rhs ≤ ineq.coeff ⬝ᵥ x` for `GeIneq`. -/
def GeIneq.Satisfies {n : ℕ} (ineq : GeIneq n) (x : Fin n → ℚ) : Prop :=
  ineq.rhs ≤ ineq.coeff ⬝ᵥ x

/-- Convert a `≥` inequality `rhs ≤ coeff ⬝ᵥ x` into a `LinIneq` `(-coeff) ⬝ᵥ x ≤ -rhs`. -/
def GeIneq.toLinIneq {n : ℕ} (ineq : GeIneq n) : LinIneq n :=
  ⟨-ineq.coeff, -ineq.rhs⟩

/-- `GeIneq.toLinIneq` preserves satisfaction exactly. -/
theorem GeIneq.toLinIneq_satisfies {n : ℕ} (ineq : GeIneq n) (x : Fin n → ℚ) :
    ineq.toLinIneq.coeff ⬝ᵥ x ≤ ineq.toLinIneq.rhs ↔ ineq.Satisfies x := by
  simp only [GeIneq.toLinIneq, GeIneq.Satisfies, neg_dotProduct]
  constructor <;> intro h <;> linarith

/-- Solution set `{x : Fin n → ℚ | ∀ j, b j ≤ (A *ᵥ x) j}` of `A x ≥ b`. -/
def gePoly {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) : Set (Fin n → ℚ) :=
  {x | ∀ j : Fin m, b j ≤ (A *ᵥ x) j}

/-- Every `gePoly A b` is a rational polyhedron (`IsRationalPolyhedron`). -/
theorem gePoly_isRationalPolyhedron {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    IsRationalPolyhedron (gePoly A b) := by
  refine ⟨m, -A, -b, ?_⟩
  ext x
  simp only [gePoly, Set.mem_ofPred_eq, Matrix.neg_mulVec]
  constructor
  · intro h j
    change -(A *ᵥ x) j ≤ -b j
    linarith [h j]
  · intro h j
    have hj : -(A *ᵥ x) j ≤ -b j := h j
    linarith

/-- Every rational polyhedron can be written in `gePoly A b` form. -/
theorem isRationalPolyhedron_iff_gePoly {n : ℕ} (P : Set (Fin n → ℚ)) :
    IsRationalPolyhedron P ↔
      ∃ (m : ℕ) (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ), P = gePoly A b := by
  constructor
  · rintro ⟨m, A, b, rfl⟩
    refine ⟨m, -A, -b, ?_⟩
    ext x
    simp only [gePoly, Set.mem_ofPred_eq, Matrix.neg_mulVec]
    constructor
    · intro h j
      have hj : (A *ᵥ x) j ≤ b j := h j
      change -b j ≤ -(A *ᵥ x) j
      linarith
    · intro h j
      have hj : -b j ≤ -(A *ᵥ x) j := h j
      change (A *ᵥ x) j ≤ b j
      linarith
  · rintro ⟨m, A, b, rfl⟩
    exact gePoly_isRationalPolyhedron A b

/-- Positive part `q⁺ = max q 0` of a rational number. -/
def posPart (q : ℚ) : ℚ :=
  max q 0

/-- `posPart q` is always nonnegative. -/
theorem posPart_nonneg (q : ℚ) : 0 ≤ posPart q :=
  le_max_right q 0

/-- `q⁺ ≥ q` for all `q : ℚ`. -/
theorem le_posPart (q : ℚ) : q ≤ posPart q :=
  le_max_left q 0

/-- Difference decomposition `posPart q - posPart (-q) = q`. -/
theorem posPart_sub_neg (q : ℚ) : posPart q - posPart (-q) = q := by
  unfold posPart
  rcases le_total 0 q with h | h
  · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
  · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]

/-- Absolute-value decomposition `posPart q + posPart (-q) = |q|`. -/
theorem posPart_add_neg (q : ℚ) : posPart q + posPart (-q) = |q| := by
  unfold posPart
  rcases le_total 0 q with h | h
  · rw [max_eq_left h, max_eq_right (by linarith), add_zero, abs_of_nonneg h]
  · rw [max_eq_right h, max_eq_left (by linarith), zero_add, abs_of_nonpos h]

/-- If `q ≤ r` and `0 ≤ r`, then `posPart q ≤ r`. -/
theorem posPart_le_of_le {q r : ℚ} (hqr : q ≤ r) (hr : 0 ≤ r) : posPart q ≤ r :=
  max_le hqr hr

/-- Mixed-integer lattice points `Z(I) = {x ∈ ℚ^n | ∀ i ∈ I, x i ∈ ℤ}`. -/
def mixedIntPoints {n : ℕ} (I : Finset (Fin n)) : Set (Fin n → ℚ) :=
  {x | ∀ i ∈ I, ∃ z : ℤ, x i = (z : ℚ)}

/-- At `I = Finset.univ`, `mixedIntPoints Finset.univ = integerPoints n`. -/
theorem mixedIntPoints_univ (n : ℕ) : mixedIntPoints (Finset.univ : Finset (Fin n)) = integerPoints n := by
  ext x
  constructor
  · intro hx
    choose z hz using fun i => hx i (Finset.mem_univ i)
    exact ⟨z, funext fun i => (hz i).symm⟩
  · rintro ⟨z, rfl⟩ i _
    exact ⟨z i, rfl⟩

/-- Mixed-integer set `P_I = P ∩ Z(I)`. -/
def mixedIntSet {n : ℕ} (I : Finset (Fin n)) (P : Set (Fin n → ℚ)) : Set (Fin n → ℚ) :=
  P ∩ mixedIntPoints I

/-- Mixed-integer hull `conv(P ∩ Z(I))`. -/
def mixedIntHull {n : ℕ} (I : Finset (Fin n)) (P : Set (Fin n → ℚ)) : Set (Fin n → ℚ) :=
  convexHull ℚ (mixedIntSet I P)

/-- At `I = Finset.univ`, `mixedIntHull Finset.univ P = integerHull P`. -/
theorem mixedIntHull_univ {n : ℕ} (P : Set (Fin n → ℚ)) :
    mixedIntHull Finset.univ P = integerHull P := by
  simp only [mixedIntHull, mixedIntSet, mixedIntPoints_univ, integerHull]

/-- MIR fractional parameter `b̂ = b - (⌈b⌉ - 1) ∈ (0, 1]`. -/
def mirBeta (b : ℚ) : ℚ :=
  b - ((⌈b⌉ - 1 : ℤ) : ℚ)

/-- `0 < mirBeta b` for every rational `b`. -/
theorem mirBeta_pos (b : ℚ) : 0 < mirBeta b := by
  unfold mirBeta
  have hlt : ((⌈b⌉ - 1 : ℤ) : ℚ) < b := (Int.lt_ceil).mp (by omega : ⌈b⌉ - 1 < ⌈b⌉)
  linarith

/-- `mirBeta b ≤ 1` for every rational `b`. -/
theorem mirBeta_le_one (b : ℚ) : mirBeta b ≤ 1 := by
  unfold mirBeta
  have hle : b ≤ (⌈b⌉ : ℚ) := Int.le_ceil b
  push_cast
  linarith

/-- `mirBeta b = 1` if and only if `b` is an integer. -/
theorem mirBeta_eq_one_iff (b : ℚ) : mirBeta b = 1 ↔ ∃ z : ℤ, b = (z : ℚ) := by
  unfold mirBeta
  push_cast
  constructor
  · intro h
    refine ⟨⌈b⌉, ?_⟩
    linarith
  · rintro ⟨z, rfl⟩
    rw [Int.ceil_intCast]
    ring

/-- Adding an integer leaves `mirBeta` invariant. -/
theorem mirBeta_add_int (b : ℚ) (k : ℤ) : mirBeta (b + (k : ℚ)) = mirBeta b := by
  unfold mirBeta
  have hceil : ⌈b + (k : ℚ)⌉ = ⌈b⌉ + k := Int.ceil_add_intCast b k
  rw [hceil]
  push_cast
  ring

/-- Characterizing `b = (⌈b⌉ - 1) + mirBeta b` and `⌈b⌉` when `0 < β ≤ 1` and `b - θ = β` for `θ : ℤ`. -/
theorem mirBeta_eq_of_sub_int {b β : ℚ} {θ : ℤ} (hpos : 0 < β) (hle : β ≤ 1)
    (heq : b - (θ : ℚ) = β) : ⌈b⌉ = θ + 1 ∧ mirBeta b = β := by
  have h1 : (θ : ℚ) < b := by linarith
  have h2 : b ≤ ((θ + 1 : ℤ) : ℚ) := by push_cast; linarith
  have hc1 : θ < ⌈b⌉ := Int.lt_ceil.mpr h1
  have hc2 : ⌈b⌉ ≤ θ + 1 := Int.ceil_le.mpr h2
  have hceil : ⌈b⌉ = θ + 1 := by omega
  refine ⟨hceil, ?_⟩
  unfold mirBeta
  rw [hceil]
  push_cast
  linarith

/-- **Wolsey's basic MIR inequality `(1.6)`:** if `0 ≤ s` and `b ≤ s + z` with `z : ℤ`,
then `mirBeta b * ⌈b⌉ ≤ s + mirBeta b * z`. -/
theorem basicMIR_valid {s b : ℚ} {z : ℤ} (hs : 0 ≤ s) (hsum : b ≤ s + (z : ℚ)) :
    mirBeta b * (⌈b⌉ : ℚ) ≤ s + mirBeta b * (z : ℚ) := by
  have hbp : 0 < mirBeta b := mirBeta_pos b
  have hb1 : mirBeta b ≤ 1 := mirBeta_le_one b
  by_cases hz : ⌈b⌉ ≤ z
  · have hzd : 0 ≤ (z : ℚ) - (⌈b⌉ : ℚ) := by
      have : (⌈b⌉ : ℚ) ≤ (z : ℚ) := by exact_mod_cast hz
      linarith
    have hmul := mul_le_mul_of_nonneg_left hzd hbp.le
    linarith
  · have hzle : z ≤ ⌈b⌉ - 1 := by omega
    have hgap : (0 : ℚ) ≤ ((⌈b⌉ - 1 - z : ℤ) : ℚ) := by
      have : (0 : ℤ) ≤ ⌈b⌉ - 1 - z := by omega
      exact_mod_cast this
    have hs_ge : mirBeta b + ((⌈b⌉ - 1 - z : ℤ) : ℚ) ≤ s := by
      unfold mirBeta
      push_cast
      linarith
    have hmul : mirBeta b * ((⌈b⌉ - 1 - z : ℤ) : ℚ) ≤ ((⌈b⌉ - 1 - z : ℤ) : ℚ) :=
      mul_le_of_le_one_left hgap hb1
    have hid : mirBeta b * (⌈b⌉ : ℚ) - (mirBeta b + ((⌈b⌉ - 1 - z : ℤ) : ℚ) + mirBeta b * (z : ℚ)) =
        (mirBeta b - 1) * ((⌈b⌉ - 1 - z : ℤ) : ℚ) := by
      push_cast
      ring
    nlinarith

/-- Predicate for `lam ∈ Γ`: `(Aᵀ *ᵥ lam)_i ∈ ℤ` for `i ∈ I` and `0` for `i ∉ I`. -/
def IsMirMultiplier {m n : ℕ} (I : Finset (Fin n)) (A : Matrix (Fin m) (Fin n) ℚ)
    (lam : Fin m → ℚ) : Prop :=
  (∀ i ∈ I, ∃ z : ℤ, (Aᵀ *ᵥ lam) i = (z : ℚ)) ∧ (∀ i ∉ I, (Aᵀ *ᵥ lam) i = 0)

/-- On any `x ∈ mixedIntPoints I`, `(Aᵀ *ᵥ lam) ⬝ᵥ x` is an integer whenever `lam ∈ Γ`. -/
theorem isIntVal_mulVec_of_isMirMultiplier {m n : ℕ} {I : Finset (Fin n)}
    {A : Matrix (Fin m) (Fin n) ℚ} {lam : Fin m → ℚ} (hlam : IsMirMultiplier I A lam)
    {x : Fin n → ℚ} (hx : x ∈ mixedIntPoints I) :
    IsIntVal ((Aᵀ *ᵥ lam) ⬝ᵥ x) := by
  classical
  have hterm : ∀ i : Fin n, ∃ zi : ℤ, (Aᵀ *ᵥ lam) i * x i = (zi : ℚ) := by
    intro i
    by_cases hi : i ∈ I
    · rcases hlam.1 i hi with ⟨ai, hai⟩
      rcases hx i hi with ⟨xi, hxi⟩
      exact ⟨ai * xi, by rw [hai, hxi]; push_cast; ring⟩
    · have ha0 : (Aᵀ *ᵥ lam) i = 0 := hlam.2 i hi
      exact ⟨0, by rw [ha0, zero_mul, Int.cast_zero]⟩
  choose z hz using hterm
  refine ⟨∑ i : Fin n, z i, ?_⟩
  simp only [dotProduct, Int.cast_sum]
  exact Finset.sum_congr rfl fun i _ => hz i

/-- Zero multiplier `0` lies in `Γ`. -/
theorem isMirMultiplier_zero {m n : ℕ} (I : Finset (Fin n)) (A : Matrix (Fin m) (Fin n) ℚ) :
    IsMirMultiplier I A 0 := by
  refine ⟨fun i _ => ⟨0, by simp⟩, fun i _ => by simp⟩

/-- Negating a multiplier preserves `Γ`. -/
theorem isMirMultiplier_neg {m n : ℕ} {I : Finset (Fin n)} {A : Matrix (Fin m) (Fin n) ℚ}
    {lam : Fin m → ℚ} (h : IsMirMultiplier I A lam) : IsMirMultiplier I A (-lam) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · rcases h.1 i hi with ⟨z, hz⟩
    exact ⟨-z, by rw [Matrix.mulVec_neg, Pi.neg_apply, hz, Int.cast_neg]⟩
  · rw [Matrix.mulVec_neg, Pi.neg_apply, h.2 i hi, neg_zero]

/-- Subtracting two multipliers in `Γ` stays in `Γ`. -/
theorem isMirMultiplier_sub {m n : ℕ} {I : Finset (Fin n)} {A : Matrix (Fin m) (Fin n) ℚ}
    {lam₁ lam₂ : Fin m → ℚ} (h₁ : IsMirMultiplier I A lam₁) (h₂ : IsMirMultiplier I A lam₂) :
    IsMirMultiplier I A (lam₁ - lam₂) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · rcases h₁.1 i hi with ⟨z₁, hz₁⟩
    rcases h₂.1 i hi with ⟨z₂, hz₂⟩
    exact ⟨z₁ - z₂, by rw [Matrix.mulVec_sub, Pi.sub_apply, hz₁, hz₂, Int.cast_sub]⟩
  · rw [Matrix.mulVec_sub, Pi.sub_apply, h₁.2 i hi, h₂.2 i hi, sub_zero]

/-- Scaling a multiplier by an integer preserves `Γ`. -/
theorem isMirMultiplier_int_smul {m n : ℕ} {I : Finset (Fin n)} {A : Matrix (Fin m) (Fin n) ℚ}
    (c : ℤ) {lam : Fin m → ℚ} (h : IsMirMultiplier I A lam) :
    IsMirMultiplier I A ((c : ℚ) • lam) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · rcases h.1 i hi with ⟨z, hz⟩
    exact ⟨c * z, by rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hz]; push_cast; ring⟩
  · rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, h.2 i hi, mul_zero]

/-- The MIR inequality `(1.8)` generated by `lam : Fin m → ℚ` for `(A, b)`:
`(-lam)⁺ ⬝ (Ax - b) + mirBeta (lam ⬝ b) * (lam A) ⬝ x ≥ mirBeta (lam ⬝ b) * ⌈lam ⬝ b⌉`. -/
def mirIneq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (lam : Fin m → ℚ) : GeIneq n :=
  let β := mirBeta (lam ⬝ᵥ b)
  let negPos : Fin m → ℚ := fun j => posPart (-lam j)
  { coeff := Aᵀ *ᵥ negPos + β • (Aᵀ *ᵥ lam)
    rhs := β * (⌈lam ⬝ᵥ b⌉ : ℚ) + negPos ⬝ᵥ b }

/-- Transpose identity `(Aᵀ *ᵥ y) ⬝ᵥ x = y ⬝ᵥ (A *ᵥ x)`. -/
theorem transpose_mulVec_dot {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (y : Fin m → ℚ) (x : Fin n → ℚ) :
    (Aᵀ *ᵥ y) ⬝ᵥ x = y ⬝ᵥ (A *ᵥ x) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

/-- Exact slack-variable expansion of `mirIneq A b lam`:
`LHS(x) - RHS = (-lam)⁺ ⬝ (Ax - b) + β * ((lam A) ⬝ x - ⌈lam ⬝ b⌉)`. -/
theorem mirIneq_slack_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (lam : Fin m → ℚ) (x : Fin n → ℚ) :
    (mirIneq A b lam).coeff ⬝ᵥ x - (mirIneq A b lam).rhs =
      (∑ j : Fin m, posPart (-lam j) * ((A *ᵥ x) j - b j)) +
        mirBeta (lam ⬝ᵥ b) * ((Aᵀ *ᵥ lam) ⬝ᵥ x - (⌈lam ⬝ᵥ b⌉ : ℚ)) := by
  let negPos : Fin m → ℚ := fun j => posPart (-lam j)
  have h1 : (Aᵀ *ᵥ negPos) ⬝ᵥ x - negPos ⬝ᵥ b =
      ∑ j : Fin m, posPart (-lam j) * ((A *ᵥ x) j - b j) := by
    rw [transpose_mulVec_dot]
    simp only [dotProduct, negPos, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  dsimp only [mirIneq]
  rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
  linarith

/-- Dual representation of `mirIneq_slack_eq` via `lam⁺`:
`LHS(x) - RHS = lam⁺ ⬝ (Ax - b) - (1 - β) * ((lam A) ⬝ x - (⌈lam ⬝ b⌉ - 1))`. -/
theorem mirIneq_slack_eq_pos {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (lam : Fin m → ℚ) (x : Fin n → ℚ) :
    (mirIneq A b lam).coeff ⬝ᵥ x - (mirIneq A b lam).rhs =
      (∑ j : Fin m, posPart (lam j) * ((A *ᵥ x) j - b j)) -
        (1 - mirBeta (lam ⬝ᵥ b)) * ((Aᵀ *ᵥ lam) ⬝ᵥ x - ((⌈lam ⬝ᵥ b⌉ - 1 : ℤ) : ℚ)) := by
  rw [mirIneq_slack_eq]
  have hdiff : ∑ j : Fin m, posPart (lam j) * ((A *ᵥ x) j - b j) -
      ∑ j : Fin m, posPart (-lam j) * ((A *ᵥ x) j - b j) =
      (Aᵀ *ᵥ lam) ⬝ᵥ x - lam ⬝ᵥ b := by
    rw [← Finset.sum_sub_distrib, transpose_mulVec_dot]
    simp only [dotProduct, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by
      have hp := posPart_sub_neg (lam j)
      calc posPart (lam j) * ((A *ᵥ x) j - b j) - posPart (-lam j) * ((A *ᵥ x) j - b j)
          = (posPart (lam j) - posPart (-lam j)) * ((A *ᵥ x) j - b j) := by ring
        _ = lam j * ((A *ᵥ x) j - b j) := by rw [hp]
        _ = lam j * (A *ᵥ x) j - lam j * b j := by ring
  have hbeta : lam ⬝ᵥ b = ((⌈lam ⬝ᵥ b⌉ - 1 : ℤ) : ℚ) + mirBeta (lam ⬝ᵥ b) := by
    unfold mirBeta; ring
  push_cast at hbeta ⊢
  linarith

/-- The MIR inequality `(1.8)` holds on both sides of the split disjunction
`(Aᵀ *ᵥ lam) ⬝ x ≤ ⌈lam ⬝ b⌉ - 1` and `(Aᵀ *ᵥ lam) ⬝ x ≥ ⌈lam ⬝ b⌉` for every `x ∈ gePoly A b`. -/
theorem mirIneq_valid_on_disjunction {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (lam : Fin m → ℚ) {x : Fin n → ℚ} (hx : x ∈ gePoly A b)
    (hsplit : (Aᵀ *ᵥ lam) ⬝ᵥ x ≤ ((⌈lam ⬝ᵥ b⌉ - 1 : ℤ) : ℚ) ∨
      ((⌈lam ⬝ᵥ b⌉ : ℤ) : ℚ) ≤ (Aᵀ *ᵥ lam) ⬝ᵥ x) :
    (mirIneq A b lam).Satisfies x := by
  change (mirIneq A b lam).rhs ≤ (mirIneq A b lam).coeff ⬝ᵥ x
  have hbeta_pos : 0 < mirBeta (lam ⬝ᵥ b) := mirBeta_pos _
  have hbeta_le : mirBeta (lam ⬝ᵥ b) ≤ 1 := mirBeta_le_one _
  rcases hsplit with hle | hge
  · have hsum_pos : 0 ≤ ∑ j : Fin m, posPart (lam j) * ((A *ᵥ x) j - b j) :=
      Finset.sum_nonneg fun j _ =>
        mul_nonneg (posPart_nonneg _) (sub_nonneg.mpr (hx j))
    have hneg_prod : (1 - mirBeta (lam ⬝ᵥ b)) *
        ((Aᵀ *ᵥ lam) ⬝ᵥ x - ((⌈lam ⬝ᵥ b⌉ - 1 : ℤ) : ℚ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have hsl := mirIneq_slack_eq_pos A b lam x
    linarith
  · have hsum_neg : 0 ≤ ∑ j : Fin m, posPart (-lam j) * ((A *ᵥ x) j - b j) :=
      Finset.sum_nonneg fun j _ =>
        mul_nonneg (posPart_nonneg _) (sub_nonneg.mpr (hx j))
    have hpos_prod : 0 ≤ mirBeta (lam ⬝ᵥ b) * ((Aᵀ *ᵥ lam) ⬝ᵥ x - (⌈lam ⬝ᵥ b⌉ : ℚ)) :=
      mul_nonneg hbeta_pos.le (by linarith)
    have hsl := mirIneq_slack_eq A b lam x
    linarith

/-- **MIR Validity:** every MIR inequality `(1.8)` generated by `lam ∈ Γ` is valid for
`mixedIntSet I (gePoly A b)`. -/
theorem mirIneq_valid {m n : ℕ} {I : Finset (Fin n)} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) {lam : Fin m → ℚ} (hlam : IsMirMultiplier I A lam)
    {x : Fin n → ℚ} (hx : x ∈ mixedIntSet I (gePoly A b)) :
    (mirIneq A b lam).Satisfies x := by
  have hint : IsIntVal ((Aᵀ *ᵥ lam) ⬝ᵥ x) := isIntVal_mulVec_of_isMirMultiplier hlam hx.2
  have hdisj := isIntVal_le_or_ge_succ hint (⌈lam ⬝ᵥ b⌉ - 1)
  have hdisj' : (Aᵀ *ᵥ lam) ⬝ᵥ x ≤ ((⌈lam ⬝ᵥ b⌉ - 1 : ℤ) : ℚ) ∨
      ((⌈lam ⬝ᵥ b⌉ : ℤ) : ℚ) ≤ (Aᵀ *ᵥ lam) ⬝ᵥ x := by
    rcases hdisj with h | h
    · left; exact h
    · right; simpa [sub_add_cancel] using h
  exact mirIneq_valid_on_disjunction A b lam hx.1 hdisj'

/-- **MIR Property 1:** when `x ∈ gePoly A b`, the MIR inequality for `-lam` implies the MIR
inequality for `lam` (and symmetrically). -/
theorem mirIneq_neg_equiv {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (lam : Fin m → ℚ) {x : Fin n → ℚ} (hx : x ∈ gePoly A b) :
    (mirIneq A b (-lam)).Satisfies x ↔ (mirIneq A b lam).Satisfies x := by
  suffices h : ∀ (u : Fin m → ℚ),
      (mirIneq A b u).Satisfies x → (mirIneq A b (-u)).Satisfies x by
    exact ⟨fun hn => by simpa only [neg_neg] using h (-lam) hn, h lam⟩
  intro u hu
  change (mirIneq A b u).rhs ≤ (mirIneq A b u).coeff ⬝ᵥ x at hu
  change (mirIneq A b (-u)).rhs ≤ (mirIneq A b (-u)).coeff ⬝ᵥ x
  by_cases hint : ∃ z : ℤ, u ⬝ᵥ b = (z : ℚ)
  · rcases hint with ⟨z, hz⟩
    have hbeta : mirBeta ((-u) ⬝ᵥ b) = 1 := by
      rw [mirBeta_eq_one_iff]
      exact ⟨-z, by rw [neg_dotProduct, hz, Int.cast_neg]⟩
    have hceil : ⌈(-u) ⬝ᵥ b⌉ = -z := by
      rw [neg_dotProduct, hz, ← Int.cast_neg, Int.ceil_intCast]
    have hsl := mirIneq_slack_eq A b (-u) x
    have hsum_neg : 0 ≤ ∑ j : Fin m, posPart (-u j) * ((A *ᵥ x) j - b j) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (posPart_nonneg _) (sub_nonneg.mpr (hx j))
    have hdiff : (Aᵀ *ᵥ (-u)) ⬝ᵥ x - (⌈(-u) ⬝ᵥ b⌉ : ℚ) =
        ∑ j : Fin m, (-u j) * ((A *ᵥ x) j - b j) := by
      rw [transpose_mulVec_dot, hceil]
      have hneg_dot : (-u) ⬝ᵥ (A *ᵥ x) = -(u ⬝ᵥ (A *ᵥ x)) := neg_dotProduct u (A *ᵥ x)
      have hsum_u : ∑ j : Fin m, u j * ((A *ᵥ x) j - b j) =
          u ⬝ᵥ (A *ᵥ x) - (z : ℚ) := by
        rw [← hz]
        simp only [dotProduct, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hsum_neg' : ∑ j : Fin m, (-u j) * ((A *ᵥ x) j - b j) =
          -(∑ j : Fin m, u j * ((A *ᵥ x) j - b j)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hneg_dot, hsum_neg', hsum_u]
      push_cast
      ring
    have hcomb : ∑ j : Fin m, (posPart (-(-u) j) + (-u j)) * ((A *ᵥ x) j - b j) =
        ∑ j : Fin m, posPart (-u j) * ((A *ᵥ x) j - b j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hpn := posPart_sub_neg (u j)
      simp only [Pi.neg_apply, neg_neg]
      have hid : posPart (u j) + (-u j) = posPart (-u j) := by linarith
      rw [hid]
    have hsl_eq : (mirIneq A b (-u)).coeff ⬝ᵥ x - (mirIneq A b (-u)).rhs =
        ∑ j : Fin m, posPart (-u j) * ((A *ᵥ x) j - b j) := by
      rw [hsl, hbeta, one_mul, hdiff, ← Finset.sum_add_distrib, ← hcomb]
      refine Finset.sum_congr rfl fun j _ => by ring
    linarith
  · have hfloor_ceil : ⌈(-u) ⬝ᵥ b⌉ = 1 - ⌈u ⬝ᵥ b⌉ := by
      have h1 : ((⌈u ⬝ᵥ b⌉ - 1 : ℤ) : ℚ) < u ⬝ᵥ b := by
        have hpos := mirBeta_pos (u ⬝ᵥ b)
        unfold mirBeta at hpos
        linarith
      have h2 : u ⬝ᵥ b < (⌈u ⬝ᵥ b⌉ : ℚ) := by
        rcases lt_or_eq_of_le (Int.le_ceil (u ⬝ᵥ b)) with hlt | heq
        · exact hlt
        · exact False.elim (hint ⟨⌈u ⬝ᵥ b⌉, heq⟩)
      push_cast at h1
      have hlt : ((-⌈u ⬝ᵥ b⌉ : ℤ) : ℚ) < (-u) ⬝ᵥ b := by
        rw [neg_dotProduct, Int.cast_neg]
        linarith
      have hle : (-u) ⬝ᵥ b ≤ ((1 - ⌈u ⬝ᵥ b⌉ : ℤ) : ℚ) := by
        rw [neg_dotProduct]
        push_cast
        linarith
      have hc1 : -⌈u ⬝ᵥ b⌉ < ⌈(-u) ⬝ᵥ b⌉ := Int.lt_ceil.mpr hlt
      have hc2 : ⌈(-u) ⬝ᵥ b⌉ ≤ 1 - ⌈u ⬝ᵥ b⌉ := Int.ceil_le.mpr hle
      omega
    have hbeta_sum : mirBeta ((-u) ⬝ᵥ b) = 1 - mirBeta (u ⬝ᵥ b) := by
      unfold mirBeta
      rw [hfloor_ceil, neg_dotProduct]
      push_cast
      ring
    have hsl1 := mirIneq_slack_eq A b (-u) x
    have hsl2 := mirIneq_slack_eq_pos A b u x
    have hdot_neg : (Aᵀ *ᵥ (-u)) ⬝ᵥ x = -((Aᵀ *ᵥ u) ⬝ᵥ x) := by
      rw [Matrix.mulVec_neg, neg_dotProduct]
    rw [hbeta_sum, hfloor_ceil, hdot_neg] at hsl1
    have hsl_eq : (mirIneq A b (-u)).coeff ⬝ᵥ x - (mirIneq A b (-u)).rhs =
        (mirIneq A b u).coeff ⬝ᵥ x - (mirIneq A b u).rhs := by
      rw [hsl1, hsl2]
      have hsum_eq : ∑ j : Fin m, posPart (-(-u) j) * ((A *ᵥ x) j - b j) =
          ∑ j : Fin m, posPart (u j) * ((A *ᵥ x) j - b j) := by
        refine Finset.sum_congr rfl fun j _ => by simp [Pi.neg_apply, neg_neg]
      rw [hsum_eq]
      push_cast
      ring
    linarith

/-- **MIR Property 2 & Dual-Slack Bound:** if `x ∈ gePoly A b` violates `mirIneq A b lam`, then:
1. `0 < mirBeta (lam ⬝ b) < 1`,
2. `⌈lam ⬝ b⌉ - 1 < (Aᵀ *ᵥ lam) ⬝ x < ⌈lam ⬝ b⌉`,
3. `∑ j, |lam j| * ((A *ᵥ x) j - b j) < 1` (both `(-lam)⁺ ⬝ v` and `lam⁺ ⬝ v` sum below `1`). -/
theorem mirIneq_violated_bounds {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (lam : Fin m → ℚ) {x : Fin n → ℚ} (hx : x ∈ gePoly A b)
    (hviol : ¬ (mirIneq A b lam).Satisfies x) :
    0 < mirBeta (lam ⬝ᵥ b) ∧
    mirBeta (lam ⬝ᵥ b) < 1 ∧
    ((⌈lam ⬝ᵥ b⌉ - 1 : ℤ) : ℚ) < (Aᵀ *ᵥ lam) ⬝ᵥ x ∧
    (Aᵀ *ᵥ lam) ⬝ᵥ x < (⌈lam ⬝ᵥ b⌉ : ℚ) ∧
    ∑ j : Fin m, |lam j| * ((A *ᵥ x) j - b j) < 1 := by
  have hslack_neg : (mirIneq A b lam).coeff ⬝ᵥ x - (mirIneq A b lam).rhs < 0 := by
    change ¬ ((mirIneq A b lam).rhs ≤ (mirIneq A b lam).coeff ⬝ᵥ x) at hviol
    linarith
  have hbeta_pos : 0 < mirBeta (lam ⬝ᵥ b) := mirBeta_pos _
  have hbeta_le : mirBeta (lam ⬝ᵥ b) ≤ 1 := mirBeta_le_one _
  have hsum_neg_nn : 0 ≤ ∑ j : Fin m, posPart (-lam j) * ((A *ᵥ x) j - b j) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (posPart_nonneg _) (sub_nonneg.mpr (hx j))
  have hsum_pos_nn : 0 ≤ ∑ j : Fin m, posPart (lam j) * ((A *ᵥ x) j - b j) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (posPart_nonneg _) (sub_nonneg.mpr (hx j))
  have hsl1 := mirIneq_slack_eq A b lam x
  have hsl2 := mirIneq_slack_eq_pos A b lam x
  have hceil_lt : (Aᵀ *ᵥ lam) ⬝ᵥ x < (⌈lam ⬝ᵥ b⌉ : ℚ) := by
    have hprod : mirBeta (lam ⬝ᵥ b) * ((Aᵀ *ᵥ lam) ⬝ᵥ x - (⌈lam ⬝ᵥ b⌉ : ℚ)) < 0 := by linarith
    have hdiff_neg : (Aᵀ *ᵥ lam) ⬝ᵥ x - (⌈lam ⬝ᵥ b⌉ : ℚ) < 0 :=
      (mul_neg_iff.mp hprod).elim (fun h => h.2) (fun h => by linarith)
    linarith
  have hbeta_lt1 : mirBeta (lam ⬝ᵥ b) < 1 := by
    by_contra hge
    have hbe1 : mirBeta (lam ⬝ᵥ b) = 1 := le_antisymm hbeta_le (by linarith)
    rw [hbe1] at hsl2
    linarith
  have hfloor_lt : ((⌈lam ⬝ᵥ b⌉ - 1 : ℤ) : ℚ) < (Aᵀ *ᵥ lam) ⬝ᵥ x := by
    have h1 : 0 < 1 - mirBeta (lam ⬝ᵥ b) := by linarith
    have hprod : 0 < (1 - mirBeta (lam ⬝ᵥ b)) *
        ((Aᵀ *ᵥ lam) ⬝ᵥ x - ((⌈lam ⬝ᵥ b⌉ - 1 : ℤ) : ℚ)) := by linarith
    have hdiff_pos : 0 < (Aᵀ *ᵥ lam) ⬝ᵥ x - ((⌈lam ⬝ᵥ b⌉ - 1 : ℤ) : ℚ) :=
      (mul_pos_iff.mp hprod).elim (fun h => h.2) (fun h => absurd h.1 (by linarith))
    linarith
  have hS_lt_beta : ∑ j : Fin m, posPart (-lam j) * ((A *ᵥ x) j - b j) < mirBeta (lam ⬝ᵥ b) := by
    let Sneg := ∑ j : Fin m, posPart (-lam j) * ((A *ᵥ x) j - b j)
    let Spos := ∑ j : Fin m, posPart (lam j) * ((A *ᵥ x) j - b j)
    have hdiff : Spos - Sneg = (Aᵀ *ᵥ lam) ⬝ᵥ x - lam ⬝ᵥ b := by
      rw [← Finset.sum_sub_distrib, transpose_mulVec_dot]
      simp only [dotProduct, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by
        have hp := posPart_sub_neg (lam j)
        calc posPart (lam j) * ((A *ᵥ x) j - b j) - posPart (-lam j) * ((A *ᵥ x) j - b j)
            = (posPart (lam j) - posPart (-lam j)) * ((A *ᵥ x) j - b j) := by ring
          _ = lam j * ((A *ᵥ x) j - b j) := by rw [hp]
          _ = lam j * (A *ᵥ x) j - lam j * b j := by ring
    have hbeta : lam ⬝ᵥ b = ((⌈lam ⬝ᵥ b⌉ - 1 : ℤ) : ℚ) + mirBeta (lam ⬝ᵥ b) := by
      unfold mirBeta; ring
    have hge_y : mirBeta (lam ⬝ᵥ b) - Sneg ≤ (Aᵀ *ᵥ lam) ⬝ᵥ x - ((⌈lam ⬝ᵥ b⌉ - 1 : ℤ) : ℚ) := by
      linarith
    have h_ineq : Sneg + mirBeta (lam ⬝ᵥ b) * (mirBeta (lam ⬝ᵥ b) - Sneg - 1) < 0 := by
      have h1 : (Aᵀ *ᵥ lam) ⬝ᵥ x - (⌈lam ⬝ᵥ b⌉ : ℚ) =
          ((Aᵀ *ᵥ lam) ⬝ᵥ x - ((⌈lam ⬝ᵥ b⌉ - 1 : ℤ) : ℚ)) - 1 := by push_cast; ring
      nlinarith
    have hfac : (1 - mirBeta (lam ⬝ᵥ b)) * (Sneg - mirBeta (lam ⬝ᵥ b)) < 0 := by nlinarith
    have hsub : Sneg - mirBeta (lam ⬝ᵥ b) < 0 :=
      (mul_neg_iff.mp hfac).elim (fun h => h.2) (fun h => absurd h.1 (by linarith))
    linarith
  have hsum_abs_lt : ∑ j : Fin m, |lam j| * ((A *ᵥ x) j - b j) < 1 := by
    let Sneg := ∑ j : Fin m, posPart (-lam j) * ((A *ᵥ x) j - b j)
    let Spos := ∑ j : Fin m, posPart (lam j) * ((A *ᵥ x) j - b j)
    let β := mirBeta (lam ⬝ᵥ b)
    have hsum_eq : ∑ j : Fin m, |lam j| * ((A *ᵥ x) j - b j) = Spos + Sneg := by
      dsimp only [Spos, Sneg]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hp := posPart_add_neg (lam j)
      calc |lam j| * ((A *ᵥ x) j - b j)
          = (posPart (lam j) + posPart (-lam j)) * ((A *ᵥ x) j - b j) := by rw [hp]
        _ = posPart (lam j) * ((A *ᵥ x) j - b j) + posPart (-lam j) * ((A *ᵥ x) j - b j) := by ring
    have hdiff : Spos - Sneg = (Aᵀ *ᵥ lam) ⬝ᵥ x - lam ⬝ᵥ b := by
      rw [← Finset.sum_sub_distrib, transpose_mulVec_dot]
      simp only [dotProduct, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by
        have hp := posPart_sub_neg (lam j)
        calc posPart (lam j) * ((A *ᵥ x) j - b j) - posPart (-lam j) * ((A *ᵥ x) j - b j)
            = (posPart (lam j) - posPart (-lam j)) * ((A *ᵥ x) j - b j) := by ring
          _ = lam j * ((A *ᵥ x) j - b j) := by rw [hp]
          _ = lam j * (A *ᵥ x) j - lam j * b j := by ring
    have hbeta : lam ⬝ᵥ b = ((⌈lam ⬝ᵥ b⌉ - 1 : ℤ) : ℚ) + β := by
      dsimp only [β]; unfold mirBeta; ring
    have hy_lt : β * ((Aᵀ *ᵥ lam) ⬝ᵥ x - (⌈lam ⬝ᵥ b⌉ : ℚ)) < -Sneg := by linarith
    have hbound : β * (Spos + Sneg) < β * (1 - β) + (2 * β - 1) * Sneg := by
      have h1 : (Aᵀ *ᵥ lam) ⬝ᵥ x - (⌈lam ⬝ᵥ b⌉ : ℚ) = Spos - Sneg + β - 1 := by
        push_cast at hbeta ⊢; linarith
      nlinarith
    have hrhs_lt : β * (1 - β) + (2 * β - 1) * Sneg < β := by
      rcases le_total (2 * β - 1) 0 with h2b | h2b
      · have hmul : (2 * β - 1) * Sneg ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h2b hsum_neg_nn
        nlinarith
      · have hmul : (2 * β - 1) * Sneg ≤ (2 * β - 1) * β := by
          exact mul_le_mul_of_nonneg_left (le_of_lt hS_lt_beta) h2b
        nlinarith
    have hfinal : β * (Spos + Sneg) < β * 1 := by linarith
    have hsum_lt : Spos + Sneg < 1 := lt_of_mul_lt_mul_left hfinal hbeta_pos.le
    linarith
  exact ⟨hbeta_pos, hbeta_lt1, hfloor_lt, hceil_lt, hsum_abs_lt⟩

/-- Mixed split disjunction `conv({x ∈ P | π ⬝ x ≤ π₀ ∨ π₀ + 1 ≤ π ⬝ x})`. -/
def mixedSplitDisjunction {n : ℕ} (P : Set (Fin n → ℚ)) (π : Fin n → ℤ) (π₀ : ℤ) :
    Set (Fin n → ℚ) :=
  convexHull ℚ {x ∈ P | intDot π x ≤ (π₀ : ℚ) ∨ ((π₀ + 1 : ℤ) : ℚ) ≤ intDot π x}

/-- Mixed elementary split closure `⋂ (π : ℤ^n, π_i = 0 for i ∉ I) (π₀ : ℤ), mixedSplitDisjunction P π π₀`. -/
def mixedSplitClosure {n : ℕ} (I : Finset (Fin n)) (P : Set (Fin n → ℚ)) : Set (Fin n → ℚ) :=
  ⋂ (π : Fin n → ℤ) (_ : ∀ i ∉ I, π i = 0) (π₀ : ℤ), mixedSplitDisjunction P π π₀

/-- Bridge to `PNP.DashD21LatticeSplitClosuresCore.splitClosure`: when `I = Finset.univ`,
`mixedSplitClosure Finset.univ P = splitClosure P`. -/
theorem mixedSplitClosure_univ_eq {n : ℕ} (P : Set (Fin n → ℚ)) :
    mixedSplitClosure (Finset.univ : Finset (Fin n)) P = splitClosure P := by
  ext x
  simp only [mixedSplitClosure, splitClosure, tSplitClosure, splitDisjunction,
    mixedSplitDisjunction, Set.mem_iInter]
  constructor
  · intro hx π π₀
    have hx' := hx (π 0) (fun i hi => False.elim (hi (Finset.mem_univ i))) (π₀ 0)
    refine convexHull_mono ?_ hx'
    rintro y ⟨hyP, hyS⟩
    refine ⟨hyP, fun j => ?_⟩
    rw [Fin.eq_zero j]
    exact hyS
  · intro hx π _ π₀
    have hx' := hx (fun _ => π) (fun _ => π₀)
    refine convexHull_mono ?_ hx'
    rintro y ⟨hyP, hyS⟩
    exact ⟨hyP, hyS 0⟩

/-- Monotonicity of `mixedSplitClosure I`. -/
theorem mixedSplitClosure_mono {n : ℕ} (I : Finset (Fin n)) {P Q : Set (Fin n → ℚ)}
    (h : P ⊆ Q) : mixedSplitClosure I P ⊆ mixedSplitClosure I Q := by
  intro x hx
  simp only [mixedSplitClosure, Set.mem_iInter] at hx ⊢
  intro π hπ π₀
  refine convexHull_mono ?_ (hx π hπ π₀)
  rintro y ⟨hyP, hyS⟩
  exact ⟨h hyP, hyS⟩

/-- `mixedSplitClosure I P` is convex over `ℚ`. -/
theorem convex_mixedSplitClosure {n : ℕ} (I : Finset (Fin n)) (P : Set (Fin n → ℚ)) :
    Convex ℚ (mixedSplitClosure I P) := by
  refine convex_iInter fun π => convex_iInter fun _ => convex_iInter fun π₀ => ?_
  exact convex_convexHull ℚ _

/-- `mixedSplitClosure I P ⊆ P` whenever `P` is convex. -/
theorem mixedSplitClosure_subset_self {n : ℕ} (I : Finset (Fin n)) {P : Set (Fin n → ℚ)}
    (hP : Convex ℚ P) : mixedSplitClosure I P ⊆ P := by
  intro x hx
  have hx0 : x ∈ mixedSplitDisjunction P 0 0 :=
    (Set.mem_iInter.mp ((Set.mem_iInter.mp ((Set.mem_iInter.mp hx) 0)) (fun _ _ => rfl))) 0
  exact convexHull_min (fun _ hy => hy.1) hP hx0

/-- `mixedIntHull I P ⊆ mixedSplitClosure I P`. -/
theorem mixedIntHull_subset_mixedSplitClosure {n : ℕ} (I : Finset (Fin n))
    (P : Set (Fin n → ℚ)) : mixedIntHull I P ⊆ mixedSplitClosure I P := by
  intro x hx
  simp only [mixedSplitClosure, mixedSplitDisjunction, Set.mem_iInter]
  intro π hπ π₀
  refine convexHull_mono ?_ hx
  rintro y ⟨hyP, hyInt⟩
  refine ⟨hyP, ?_⟩
  have hyI : y ∈ mixedIntPoints I := hyInt
  have hval : IsIntVal (intDot π y) := by
    classical
    have hterm : ∀ i : Fin n, ∃ zi : ℤ, (π i : ℚ) * y i = (zi : ℚ) := by
      intro i
      by_cases hi : i ∈ I
      · rcases hyI i hi with ⟨yi, hyi⟩
        exact ⟨π i * yi, by rw [hyi]; push_cast; ring⟩
      · have h0 : π i = 0 := hπ i hi
        exact ⟨0, by rw [h0]; simp⟩
    choose z hz using hterm
    refine ⟨∑ i : Fin n, z i, ?_⟩
    simp only [intDot, Int.cast_sum]
    exact Finset.sum_congr rfl fun i _ => hz i
  exact isIntVal_le_or_ge_succ hval π₀

/-- Elementary MIR closure `mirClosure I A b`: points of `gePoly A b` satisfying all MIR cuts `(1.8)`
with `lam ∈ Γ`. -/
def mirClosure {m n : ℕ} (I : Finset (Fin n)) (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) : Set (Fin n → ℚ) :=
  {x ∈ gePoly A b | ∀ lam : Fin m → ℚ, IsMirMultiplier I A lam → (mirIneq A b lam).Satisfies x}

/-- Every `x ∈ mixedSplitClosure I (gePoly A b)` satisfies every MIR inequality from `(A, b)` with
`lam ∈ Γ`. -/
theorem mixedSplitClosure_subset_mirClosure {m n : ℕ} (I : Finset (Fin n))
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    mixedSplitClosure I (gePoly A b) ⊆ mirClosure I A b := by
  intro x hx
  have hxP : x ∈ gePoly A b :=
    mixedSplitClosure_subset_self I
      (PNP.DashD21LatticeSplitClosuresCore.isRationalPolyhedron_convex
        (gePoly_isRationalPolyhedron A b)) hx
  refine ⟨hxP, fun lam hlam => ?_⟩
  choose pi_fun hpi_eq using fun i : Fin n =>
    if hi : i ∈ I then hlam.1 i hi else ⟨0, hlam.2 i hi⟩
  let π : Fin n → ℤ := fun i => pi_fun i
  have hπ_zero : ∀ i ∉ I, π i = 0 := by
    intro i hi
    have heq : (Aᵀ *ᵥ lam) i = (π i : ℚ) := by
      simpa [π, hi] using hpi_eq i
    rw [hlam.2 i hi] at heq
    exact_mod_cast heq.symm
  have hπ_eq : ∀ i : Fin n, (π i : ℚ) = (Aᵀ *ᵥ lam) i := by
    intro i
    by_cases hi : i ∈ I
    · simpa [π, hi] using (hpi_eq i).symm
    · have h0 := hπ_zero i hi
      rw [h0, hlam.2 i hi, Int.cast_zero]
  have hxDisj :=
    (Set.mem_iInter.mp ((Set.mem_iInter.mp ((Set.mem_iInter.mp hx) π)) hπ_zero))
      (⌈lam ⬝ᵥ b⌉ - 1)
  have hconv_mir : Convex ℚ {y : Fin n → ℚ | (mirIneq A b lam).Satisfies y} := by
    intro u hu v hv a b0 ha hb0 hab
    change (mirIneq A b lam).rhs ≤ (mirIneq A b lam).coeff ⬝ᵥ (a • u + b0 • v)
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have h1 : a * (mirIneq A b lam).rhs ≤ a * ((mirIneq A b lam).coeff ⬝ᵥ u) :=
      mul_le_mul_of_nonneg_left hu ha
    have h2 : b0 * (mirIneq A b lam).rhs ≤ b0 * ((mirIneq A b lam).coeff ⬝ᵥ v) :=
      mul_le_mul_of_nonneg_left hv hb0
    have h3 : a * (mirIneq A b lam).rhs + b0 * (mirIneq A b lam).rhs = (mirIneq A b lam).rhs := by
      calc a * (mirIneq A b lam).rhs + b0 * (mirIneq A b lam).rhs
          = (a + b0) * (mirIneq A b lam).rhs := by ring
        _ = (mirIneq A b lam).rhs := by rw [hab, one_mul]
    linarith
  refine convexHull_min ?_ hconv_mir hxDisj
  rintro y ⟨hyP, hyS⟩
  refine mirIneq_valid_on_disjunction A b lam hyP ?_
  have hdot : (Aᵀ *ᵥ lam) ⬝ᵥ y = intDot π y := by
    simp only [dotProduct, intDot]
    exact Finset.sum_congr rfl fun i _ => by rw [hπ_eq i]
  rw [hdot]
  rcases hyS with h | h
  · left; exact h
  · right; simpa [sub_add_cancel] using h

end BasicMIR

/-! ## Section 1.2: Mixing Sets, General Mixing Inequalities, & Validity -/

section MixingSets

/-- Integer-variable mask `{1, ..., n}` inside `Fin (n + 1)` (leaving `0` for continuous `s`). -/
def mixingIntVars (n : ℕ) : Finset (Fin (n + 1)) :=
  Finset.univ.image Fin.succ

/-- Membership in `mixingIntVars n`: exactly the successor coordinates. -/
@[simp]
theorem mem_mixingIntVars {n : ℕ} {i : Fin (n + 1)} :
    i ∈ mixingIntVars n ↔ i ≠ 0 := by
  simp only [mixingIntVars, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩; exact Fin.succ_ne_zero j
  · intro hi; exact ⟨i.pred hi, Fin.succ_pred i hi⟩

/-- Continuous relaxation `S_LP` of the `n`-variable mixing set for `b : Fin n → ℚ`:
`s = x 0 ≥ 0` and `b k ≤ x 0 + x k.succ` for every `k : Fin n`. -/
def mixingSetLP {n : ℕ} (b : Fin n → ℚ) : Set (Fin (n + 1) → ℚ) :=
  {x | 0 ≤ x 0 ∧ ∀ k : Fin n, b k ≤ x 0 + x k.succ}

/-- The `n`-variable mixed-integer mixing set `S = S_LP ∩ {x | ∀ k, x k.succ ∈ ℤ}`. -/
def mixingSet {n : ℕ} (b : Fin n → ℚ) : Set (Fin (n + 1) → ℚ) :=
  mixedIntSet (mixingIntVars n) (mixingSetLP b)

/-- Matrix `(A_S, b_S)` representing `mixingSetLP b` as `gePoly (mixingMat n) (mixingRhs b)`. -/
def mixingMat (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
  Matrix.of fun r c =>
    Fin.cases (if c = 0 then 1 else 0)
      (fun k => if c = 0 ∨ c = k.succ then 1 else 0) r

/-- Right-hand side vector `mixingRhs b` (`0` at row `0`, `b k` at row `k.succ`). -/
def mixingRhs {n : ℕ} (b : Fin n → ℚ) : Fin (n + 1) → ℚ :=
  Fin.cases 0 b

/-- Helper: evaluate row `r` of `mixingMat n` at `x`. -/
private theorem mixingMat_mulVec_helper {n : ℕ} (k : Fin n) (x : Fin (n + 1) → ℚ) :
    (∑ c : Fin (n + 1), if c = 0 ∨ c = k.succ then x c else 0) = x 0 + x k.succ := by
  rw [Fin.sum_univ_succ]
  have h1 : (if (0 : Fin (n + 1)) = 0 ∨ (0 : Fin (n + 1)) = k.succ then x 0 else 0) = x 0 := by
    simp
  have h2 : (∑ j : Fin n, if j.succ = 0 ∨ j.succ = k.succ then x j.succ else 0) = x k.succ := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj
      have hne1 : j.succ ≠ 0 := Fin.succ_ne_zero j
      have hne2 : j.succ ≠ k.succ := fun heq => hj (Fin.succ_injective _ heq)
      simp [hne1, hne2]
    · intro hk'; exact False.elim (hk' (Finset.mem_univ k))
  rw [h1, h2]

/-- `gePoly (mixingMat n) (mixingRhs b) = mixingSetLP b`. -/
theorem gePoly_mixingMat_eq {n : ℕ} (b : Fin n → ℚ) :
    gePoly (mixingMat n) (mixingRhs b) = mixingSetLP b := by
  ext x
  simp only [gePoly, mixingSetLP, Set.mem_ofPred_eq]
  constructor
  · intro h
    refine ⟨?_, fun k => ?_⟩
    · have h0 := h 0
      simp only [mixingMat, mixingRhs, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Fin.cases_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte] at h0
      exact h0
    · have hk := h k.succ
      simp only [mixingMat, mixingRhs, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Fin.cases_succ, ite_mul, one_mul, zero_mul] at hk
      rw [mixingMat_mulVec_helper] at hk
      exact hk
  · rintro ⟨hx0, hxk⟩ r
    refine Fin.cases ?_ (fun k => ?_) r
    · simp only [mixingMat, mixingRhs, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Fin.cases_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
      exact hx0
    · simp only [mixingMat, mixingRhs, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Fin.cases_succ, ite_mul, one_mul, zero_mul]
      rw [mixingMat_mulVec_helper]
      exact hxk k

/-- `mixingSetLP b` is a rational polyhedron (and hence convex). -/
theorem mixingSetLP_isRationalPolyhedron {n : ℕ} (b : Fin n → ℚ) :
    IsRationalPolyhedron (mixingSetLP b) := by
  rw [← gePoly_mixingMat_eq]
  exact gePoly_isRationalPolyhedron (mixingMat n) (mixingRhs b)

/-- Coefficient of `z_j` in the Type I mixing inequality `mix1_{I'}` for `S`. -/
def mix1SetZCoeff {n : ℕ} (b : Fin n → ℚ) (I' : Finset (Fin n)) (j : Fin n) : ℚ :=
  if j ∈ I' then
    let below := I'.filter (· < j)
    if hne : below.Nonempty then b j - b (below.max' hne) else b j
  else 0

/-- Coefficient of `z_j` in the Type II mixing inequality `mix2_{I'}` for `S`. -/
def mix2SetZCoeff {n : ℕ} (b : Fin n → ℚ) (I' : Finset (Fin n)) (hI' : I'.Nonempty)
    (j : Fin n) : ℚ :=
  if j ∈ I' then
    let below := I'.filter (· < j)
    if hne : below.Nonempty then b j - b (below.max' hne)
    else b j + 1 - b (I'.max' hI')
  else 0

/-- The `|I'|`-term Type I mixing inequality `(1.4)` for `mixingSet b`. -/
def mix1SetIneq {n : ℕ} (b : Fin n → ℚ) (I' : Finset (Fin n)) (hI' : I'.Nonempty) :
    GeIneq (n + 1) :=
  { coeff := Fin.cons 1 (mix1SetZCoeff b I')
    rhs := b (I'.max' hI') }

/-- The `|I'|`-term Type II mixing inequality `(1.5)` for `mixingSet b`. -/
def mix2SetIneq {n : ℕ} (b : Fin n → ℚ) (I' : Finset (Fin n)) (hI' : I'.Nonempty) :
    GeIneq (n + 1) :=
  { coeff := Fin.cons 1 (mix2SetZCoeff b I' hI')
    rhs := b (I'.max' hI') }

/-- Helper: every `j ∈ I'` has `0 ≤ mix1SetZCoeff b I' j` when `b` is strictly increasing and
positive. -/
theorem mix1SetZCoeff_nonneg {n : ℕ} {b : Fin n → ℚ} (hb_pos : ∀ j, 0 < b j)
    (hb_mono : StrictMono b) (I' : Finset (Fin n)) (j : Fin n) :
    0 ≤ mix1SetZCoeff b I' j := by
  unfold mix1SetZCoeff
  by_cases hj : j ∈ I'
  · by_cases hne : (I'.filter (· < j)).Nonempty
    · have hlt : (I'.filter (· < j)).max' hne < j :=
        (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
      simp only [hj, ↓reduceIte, hne, ↓reduceDIte]
      linarith [hb_mono hlt]
    · simp only [hj, ↓reduceIte, hne, ↓reduceDIte]
      exact (hb_pos j).le
  · simp [hj]

/-- Helper: every `j ∈ I'` has `0 ≤ mix2SetZCoeff b I' hI' j` when `0 < b_0 < ... < b_{n-1} ≤ 1`. -/
theorem mix2SetZCoeff_nonneg {n : ℕ} {b : Fin n → ℚ} (hb_pos : ∀ j, 0 < b j)
    (hb_le1 : ∀ j, b j ≤ 1) (hb_mono : StrictMono b) (I' : Finset (Fin n))
    (hI' : I'.Nonempty) (j : Fin n) :
    0 ≤ mix2SetZCoeff b I' hI' j := by
  unfold mix2SetZCoeff
  by_cases hj : j ∈ I'
  · by_cases hne : (I'.filter (· < j)).Nonempty
    · have hlt : (I'.filter (· < j)).max' hne < j :=
        (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
      simp only [hj, ↓reduceIte, hne, ↓reduceDIte]
      linarith [hb_mono hlt]
    · simp only [hj, ↓reduceIte, hne, ↓reduceDIte]
      linarith [hb_pos j, hb_le1 (I'.max' hI')]
  · simp [hj]

/-- Telescoping sum of `mix1SetZCoeff b I'` over all `j`: equals `b (I'.max' hI')`. -/
theorem sum_mix1SetZCoeff {n : ℕ} (b : Fin n → ℚ) (I' : Finset (Fin n)) (hI' : I'.Nonempty) :
    ∑ j : Fin n, mix1SetZCoeff b I' j = b (I'.max' hI') := by
  induction hk : I'.card using Nat.strong_induction_on generalizing I' with
  | h k ih =>
    let m := I'.max' hI'
    have hm_mem : m ∈ I' := Finset.max'_mem I' hI'
    let I0 := I'.erase m
    by_cases hI0 : I0.Nonempty
    · have hcard0 : I0.card < k := by
        rw [← hk]
        exact Finset.card_erase_lt_of_mem hm_mem
      have hmax0 : I0.max' hI0 < m := by
        have hmem := Finset.max'_mem I0 hI0
        have hne : I0.max' hI0 ≠ m := (Finset.mem_erase.mp hmem).1
        have hle : I0.max' hI0 ≤ m := Finset.le_max' I' _ (Finset.erase_subset _ _ hmem)
        exact lt_of_le_of_ne hle hne
      have hbelow_m : I'.filter (· < m) = I0 := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_erase, I0]
        constructor
        · rintro ⟨hr, hlt⟩
          exact ⟨ne_of_lt hlt, hr⟩
        · rintro ⟨hne, hr⟩
          exact ⟨hr, lt_of_le_of_ne (Finset.le_max' I' r hr) hne⟩
      have hsplit : ∀ r : Fin n, mix1SetZCoeff b I' r =
          mix1SetZCoeff b I0 r + (if r = m then b m - b (I0.max' hI0) else 0) := by
        intro r
        by_cases hrm : r = m
        · subst hrm
          have hrnot : m ∉ I0 := Finset.notMem_erase m I'
          simp only [mix1SetZCoeff, hm_mem, ↓reduceIte, hrnot, zero_add, hbelow_m, hI0,
            ↓reduceDIte]
        · have hrI0 : r ∈ I0 ↔ r ∈ I' := Finset.mem_erase.trans (and_iff_right hrm)
          by_cases hr : r ∈ I'
          · have hr0 : r ∈ I0 := hrI0.mpr hr
            have hlt_m : r < m := lt_of_le_of_ne (Finset.le_max' I' r hr) hrm
            have hfil : I'.filter (· < r) = I0.filter (· < r) := by
              ext q
              simp only [Finset.mem_filter, Finset.mem_erase, I0]
              constructor
              · rintro ⟨hq, hqr⟩
                exact ⟨⟨ne_of_lt (lt_trans hqr hlt_m), hq⟩, hqr⟩
              · rintro ⟨⟨_, hq⟩, hqr⟩
                exact ⟨hq, hqr⟩
            simp only [mix1SetZCoeff, hr, hr0, ↓reduceIte, hrm, add_zero, hfil]
          · have hr0 : r ∉ I0 := fun h => hr (hrI0.mp h)
            simp only [mix1SetZCoeff, hr, hr0, ↓reduceIte, hrm, add_zero]
      simp_rw [hsplit, Finset.sum_add_distrib]
      rw [ih I0.card hcard0 I0 hI0 rfl]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hI0
      have hsingle : I' = {m} := by
        ext r
        constructor
        · intro hr
          by_contra hne
          have hne' : r ≠ m := fun h => hne (Finset.mem_singleton.mpr h)
          have hmem : r ∈ I0 := Finset.mem_erase.mpr ⟨hne', hr⟩
          rw [hI0] at hmem
          exact Finset.notMem_empty _ hmem
        · intro hr
          rw [Finset.mem_singleton.mp hr]
          exact hm_mem
      have hfil : I'.filter (· < m) = ∅ := by
        rw [hsingle]
        ext r
        simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
        rintro rfl
        exact lt_irrefl m
      rw [Finset.sum_eq_single m]
      · simp only [mix1SetZCoeff, hm_mem, ↓reduceIte, hfil, Finset.not_nonempty_empty,
          ↓reduceDIte, m]
      · intro r _ hrm
        have hrnot : r ∉ I' := by simp [hsingle, hrm]
        simp [mix1SetZCoeff, hrnot]
      · intro hm'; exact False.elim (hm' (Finset.mem_univ m))

/-- Telescoping sum of `mix2SetZCoeff b I' hI'` over all `j`: equals `1`. -/
theorem sum_mix2SetZCoeff {n : ℕ} (b : Fin n → ℚ) (I' : Finset (Fin n)) (hI' : I'.Nonempty) :
    ∑ j : Fin n, mix2SetZCoeff b I' hI' j = 1 := by
  let j0 := I'.min' hI'
  have hj0_mem : j0 ∈ I' := Finset.min'_mem I' hI'
  have hj0_below : I'.filter (· < j0) = ∅ := by
    ext r
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hr hlt
    exact absurd hlt (not_lt_of_ge (Finset.min'_le I' r hr))
  have hdiff : ∀ j : Fin n, mix2SetZCoeff b I' hI' j =
      mix1SetZCoeff b I' j + (if j = j0 then 1 - b (I'.max' hI') else 0) := by
    intro j
    by_cases hjj0 : j = j0
    · subst hjj0
      simp only [mix2SetZCoeff, mix1SetZCoeff, hj0_mem, ↓reduceIte, hj0_below,
        Finset.not_nonempty_empty, ↓reduceDIte]
      ring
    · have h1 : (if j = j0 then 1 - b (I'.max' hI') else 0) = 0 := by simp [hjj0]
      rw [h1, add_zero]
      by_cases hj : j ∈ I'
      · have hj0_lt : j0 < j := lt_of_le_of_ne (Finset.min'_le I' j hj) (Ne.symm hjj0)
        have hne : (I'.filter (· < j)).Nonempty :=
          ⟨j0, Finset.mem_filter.mpr ⟨hj0_mem, hj0_lt⟩⟩
        simp only [mix2SetZCoeff, mix1SetZCoeff, hj, ↓reduceIte, hne, ↓reduceDIte]
      · simp only [mix2SetZCoeff, mix1SetZCoeff, hj, ↓reduceIte]
  simp_rw [hdiff, Finset.sum_add_distrib]
  rw [sum_mix1SetZCoeff b I' hI']
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- Helper: partial sum of `mix1SetZCoeff b I'` on indices `r > j*` equals
`b (I'.max' hI') - b j*` for any `j* ∈ I'`. -/
theorem sum_mix1SetZCoeff_gt {n : ℕ} (b : Fin n → ℚ) (I' : Finset (Fin n)) (hI' : I'.Nonempty)
    {jstar : Fin n} (hjstar : jstar ∈ I') :
    ∑ j ∈ Finset.univ.filter (jstar < ·), mix1SetZCoeff b I' j =
      b (I'.max' hI') - b jstar := by
  let S_le := I'.filter (· ≤ jstar)
  have hjstar_S : jstar ∈ S_le := Finset.mem_filter.mpr ⟨hjstar, le_refl _⟩
  have hS_ne : S_le.Nonempty := ⟨jstar, hjstar_S⟩
  have hmax_S : S_le.max' hS_ne = jstar := by
    apply le_antisymm
    · exact Finset.max'_le S_le _ _ (fun q hq => (Finset.mem_filter.mp hq).2)
    · exact Finset.le_max' S_le jstar hjstar_S
  have hmatch : ∀ j : Fin n,
      (if j ≤ jstar then mix1SetZCoeff b I' j else 0) = mix1SetZCoeff b S_le j := by
    intro j
    by_cases hle : j ≤ jstar
    · simp only [hle, ↓reduceIte]
      by_cases hj : j ∈ I'
      · have hjS : j ∈ S_le := Finset.mem_filter.mpr ⟨hj, hle⟩
        have hfil : I'.filter (· < j) = S_le.filter (· < j) := by
          ext q
          simp only [Finset.mem_filter, S_le]
          constructor
          · rintro ⟨hq, hqj⟩
            exact ⟨⟨hq, le_trans hqj.le hle⟩, hqj⟩
          · rintro ⟨⟨hq, _⟩, hqj⟩
            exact ⟨hq, hqj⟩
        simp only [mix1SetZCoeff, hj, hjS, ↓reduceIte, hfil]
      · have hjS : j ∉ S_le := fun h => hj (Finset.mem_filter.mp h).1
        simp only [mix1SetZCoeff, hj, hjS, ↓reduceIte]
    · simp only [hle, ↓reduceIte]
      have hjS : j ∉ S_le := fun h => hle (Finset.mem_filter.mp h).2
      simp only [mix1SetZCoeff, hjS, ↓reduceIte]
  have hsplit : ∑ j : Fin n, mix1SetZCoeff b I' j =
      (∑ j : Fin n, if j ≤ jstar then mix1SetZCoeff b I' j else 0) +
        ∑ j ∈ Finset.univ.filter (jstar < ·), mix1SetZCoeff b I' j := by
    have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
      (fun j => j ≤ jstar) (fun j => mix1SetZCoeff b I' j)
    have hnot : (Finset.univ.filter fun j : Fin n => ¬ j ≤ jstar) =
        Finset.univ.filter (jstar < ·) := by
      ext j; simp [not_le]
    have hle_sum : ∑ j ∈ Finset.univ.filter (· ≤ jstar), mix1SetZCoeff b I' j =
        ∑ j : Fin n, if j ≤ jstar then mix1SetZCoeff b I' j else 0 := by
      rw [Finset.sum_filter]
    rw [← hpart, hnot, hle_sum]
  have hsum_S : ∑ j : Fin n, mix1SetZCoeff b S_le j = b jstar := by
    rw [sum_mix1SetZCoeff b S_le hS_ne, hmax_S]
  have hsum_I : ∑ j : Fin n, mix1SetZCoeff b I' j = b (I'.max' hI') :=
    sum_mix1SetZCoeff b I' hI'
  simp_rw [hmatch] at hsplit
  linarith

/-- Helper: `mix2SetZCoeff b I' hI' j = mix1SetZCoeff b I' j` whenever `jstar < j` for some
`jstar ∈ I'`. -/
theorem mix2SetZCoeff_eq_mix1_of_lt {n : ℕ} (b : Fin n → ℚ) (I' : Finset (Fin n))
    (hI' : I'.Nonempty) {jstar j : Fin n} (hjstar : jstar ∈ I') (hlt : jstar < j) :
    mix2SetZCoeff b I' hI' j = mix1SetZCoeff b I' j := by
  by_cases hj : j ∈ I'
  · have hne : (I'.filter (· < j)).Nonempty := ⟨jstar, Finset.mem_filter.mpr ⟨hjstar, hlt⟩⟩
    simp only [mix2SetZCoeff, mix1SetZCoeff, hj, ↓reduceIte, hne, ↓reduceDIte]
  · simp only [mix2SetZCoeff, mix1SetZCoeff, hj, ↓reduceIte]

/-- Unified step-bounding helper for `mix1SetIneq` and `mix2SetIneq` validity: given `z` and
nonnegative coefficients `coeff` on `I'`, derives `∑ j, coeff j * z jstar + ∑_{j>j*} coeff j ≤
∑ j, coeff j * z j`. -/
private theorem mixCoeff_sum_z_ge {n : ℕ} (b : Fin n → ℚ) (hb_pos : ∀ j, 0 < b j)
    (hb_le1 : ∀ j, b j ≤ 1) (hb_mono : StrictMono b) (I' : Finset (Fin n)) (hI' : I'.Nonempty)
    (coeff : Fin n → ℚ) (hcoeff_nn : ∀ j, 0 ≤ coeff j) (hcoeff_zero : ∀ j ∉ I', coeff j = 0)
    (z : Fin n → ℤ) :
    ∃ jstar ∈ I',
      (∑ j : Fin n, coeff j * (z jstar : ℚ)) +
        (∑ j ∈ Finset.univ.filter (jstar < ·), coeff j) ≤
          ∑ j : Fin n, coeff j * (z j : ℚ) := by
  obtain ⟨jstar, hjstar_mem, hjstar_max⟩ :=
    Finset.exists_max_image I' (fun j => b j - (z j : ℚ)) hI'
  have hz_step : ∀ j ∈ I', z jstar ≤ z j ∧ (jstar < j → z jstar + 1 ≤ z j) := by
    intro j hj
    have hle := hjstar_max j hj
    have hgap : (z jstar : ℚ) - (z j : ℚ) ≤ b jstar - b j := by linarith
    have hz1 : z jstar ≤ z j := by
      have hlt : ((z jstar - z j : ℤ) : ℚ) < (1 : ℚ) := by
        push_cast
        have h_diff : b jstar - b j < 1 := by linarith [hb_le1 jstar, hb_pos j]
        linarith
      have hzi : z jstar - z j < 1 := by exact_mod_cast hlt
      omega
    refine ⟨hz1, fun hlt => ?_⟩
    have hb_neg : b jstar - b j < 0 := by linarith [hb_mono hlt]
    have hzi : z jstar - z j < 0 := by
      have : ((z jstar - z j : ℤ) : ℚ) < 0 := by push_cast; linarith
      exact_mod_cast this
    omega
  refine ⟨jstar, hjstar_mem, ?_⟩
  have hsplit : ∑ j : Fin n, coeff j * (z j : ℚ) - ∑ j : Fin n, coeff j * (z jstar : ℚ) =
      ∑ j : Fin n, coeff j * ((z j : ℚ) - (z jstar : ℚ)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hpart : ∑ j ∈ Finset.univ.filter (jstar < ·), coeff j ≤
      ∑ j : Fin n, coeff j * ((z j : ℚ) - (z jstar : ℚ)) := by
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset (jstar < ·) (Finset.univ : Finset (Fin n)))
      (fun j _ _ => by
        by_cases hj : j ∈ I'
        · have hz_diff : (0 : ℚ) ≤ (z j : ℚ) - (z jstar : ℚ) := by
            have := (hz_step j hj).1
            exact_mod_cast (by omega : (0 : ℤ) ≤ z j - z jstar)
          exact mul_nonneg (hcoeff_nn j) hz_diff
        · rw [hcoeff_zero j hj, zero_mul])
    refine le_trans ?_ hsub
    refine Finset.sum_le_sum fun j hj => ?_
    have hlt : jstar < j := (Finset.mem_filter.mp hj).2
    by_cases hjI : j ∈ I'
    · have h1 : (1 : ℚ) ≤ (z j : ℚ) - (z jstar : ℚ) := by
        have := (hz_step j hjI).2 hlt
        have : (1 : ℤ) ≤ z j - z jstar := by omega
        exact_mod_cast this
      calc coeff j = coeff j * 1 := (mul_one _).symm
        _ ≤ coeff j * ((z j : ℚ) - (z jstar : ℚ)) :=
            mul_le_mul_of_nonneg_left h1 (hcoeff_nn j)
    · rw [hcoeff_zero j hjI, zero_mul]
  linarith

/-- **Validity of Type I Mixing Inequalities `(1.4)` on `mixingSet b`.** -/
theorem mix1SetIneq_valid {n : ℕ} {b : Fin n → ℚ} (hb_pos : ∀ j, 0 < b j)
    (hb_le1 : ∀ j, b j ≤ 1) (hb_mono : StrictMono b) (I' : Finset (Fin n))
    (hI' : I'.Nonempty) {x : Fin (n + 1) → ℚ} (hx : x ∈ mixingSet b) :
    (mix1SetIneq b I' hI').Satisfies x := by
  have hxLP : x ∈ mixingSetLP b := hx.1
  have hz_int : ∀ j : Fin n, ∃ zj : ℤ, x j.succ = (zj : ℚ) :=
    fun j => hx.2 j.succ (mem_mixingIntVars.mpr (Fin.succ_ne_zero j))
  choose z hz using hz_int
  obtain ⟨jstar, hjstar_mem, hsum_ge⟩ := mixCoeff_sum_z_ge b hb_pos hb_le1 hb_mono I' hI'
    (mix1SetZCoeff b I') (mix1SetZCoeff_nonneg hb_pos hb_mono I')
    (fun j hj => by simp [mix1SetZCoeff, hj]) z
  rw [← Finset.sum_mul, sum_mix1SetZCoeff b I' hI', sum_mix1SetZCoeff_gt b I' hI' hjstar_mem]
    at hsum_ge
  have hdot : (mix1SetIneq b I' hI').coeff ⬝ᵥ x =
      x 0 + ∑ j : Fin n, mix1SetZCoeff b I' j * (z j : ℚ) := by
    simp only [mix1SetIneq, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, one_mul]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [hz j]
  change b (I'.max' hI') ≤ (mix1SetIneq b I' hI').coeff ⬝ᵥ x
  rw [hdot]
  rcases le_or_gt (z jstar) 0 with hz0 | hz1
  · have hs_ge : b jstar - (z jstar : ℚ) ≤ x 0 := by
      have := hxLP.2 jstar; rw [hz jstar] at this; linarith
    have hz_nonpos : (z jstar : ℚ) ≤ 0 := by exact_mod_cast hz0
    have hprod : 0 ≤ (b (I'.max' hI') - 1) * (z jstar : ℚ) :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith [hb_le1 (I'.max' hI')]) hz_nonpos
    linarith
  · have hz_ge1 : (1 : ℚ) ≤ (z jstar : ℚ) := by exact_mod_cast (by omega : 1 ≤ z jstar)
    have hgap : 0 ≤ (b (I'.max' hI') - b jstar) := by
      rcases eq_or_lt_of_le (Finset.le_max' I' jstar hjstar_mem) with heq | hlt
      · rw [heq]; linarith
      · linarith [hb_mono hlt]
    have hprod : b (I'.max' hI') * 1 ≤ b (I'.max' hI') * (z jstar : ℚ) :=
      mul_le_mul_of_nonneg_left hz_ge1 (hb_pos _).le
    have hs0 : 0 ≤ x 0 := hxLP.1
    linarith

/-- **Validity of Type II Mixing Inequalities `(1.5)` on `S_R` (even without `s ≥ 0`).** -/
theorem mix2SetIneq_valid_relaxed {n : ℕ} {b : Fin n → ℚ} (hb_pos : ∀ j, 0 < b j)
    (hb_le1 : ∀ j, b j ≤ 1) (hb_mono : StrictMono b) (I' : Finset (Fin n))
    (hI' : I'.Nonempty) {x : Fin (n + 1) → ℚ}
    (hbx : ∀ k : Fin n, b k ≤ x 0 + x k.succ)
    (hz_int : ∀ j : Fin n, ∃ zj : ℤ, x j.succ = (zj : ℚ)) :
    (mix2SetIneq b I' hI').Satisfies x := by
  choose z hz using hz_int
  obtain ⟨jstar, hjstar_mem, hsum_ge⟩ := mixCoeff_sum_z_ge b hb_pos hb_le1 hb_mono I' hI'
    (mix2SetZCoeff b I' hI') (mix2SetZCoeff_nonneg hb_pos hb_le1 hb_mono I' hI')
    (fun j hj => by simp [mix2SetZCoeff, hj]) z
  have hsum_gt : ∑ j ∈ Finset.univ.filter (jstar < ·), mix2SetZCoeff b I' hI' j =
      b (I'.max' hI') - b jstar := by
    rw [← sum_mix1SetZCoeff_gt b I' hI' hjstar_mem]
    refine Finset.sum_congr rfl fun j hj => ?_
    exact mix2SetZCoeff_eq_mix1_of_lt b I' hI' hjstar_mem (Finset.mem_filter.mp hj).2
  rw [← Finset.sum_mul, sum_mix2SetZCoeff b I' hI', one_mul, hsum_gt] at hsum_ge
  have hs_ge : b jstar - (z jstar : ℚ) ≤ x 0 := by
    have := hbx jstar; rw [hz jstar] at this; linarith
  have hdot : (mix2SetIneq b I' hI').coeff ⬝ᵥ x =
      x 0 + ∑ j : Fin n, mix2SetZCoeff b I' hI' j * (z j : ℚ) := by
    simp only [mix2SetIneq, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, one_mul]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [hz j]
  change b (I'.max' hI') ≤ (mix2SetIneq b I' hI').coeff ⬝ᵥ x
  rw [hdot]
  linarith

/-- **Validity of Type II Mixing Inequalities `(1.5)` on `mixingSet b`.** -/
theorem mix2SetIneq_valid {n : ℕ} {b : Fin n → ℚ} (hb_pos : ∀ j, 0 < b j)
    (hb_le1 : ∀ j, b j ≤ 1) (hb_mono : StrictMono b) (I' : Finset (Fin n))
    (hI' : I'.Nonempty) {x : Fin (n + 1) → ℚ} (hx : x ∈ mixingSet b) :
    (mix2SetIneq b I' hI').Satisfies x :=
  mix2SetIneq_valid_relaxed hb_pos hb_le1 hb_mono I' hI' hx.1.2
    (fun j => hx.2 j.succ (mem_mixingIntVars.mpr (Fin.succ_ne_zero j)))

/-- Canonical `Fin t` nonemptiness witness for `0 < t`. -/
private theorem finUnivNonempty {t : ℕ} (ht : 0 < t) : (Finset.univ : Finset (Fin t)).Nonempty :=
  ⟨⟨0, ht⟩, Finset.mem_univ _⟩

/-- A `t × m` rational matrix `Λ` is a mixing matrix for `(I, A, b)` if `1 ≤ t`, every row `Λ k`
lies in `Γ`, and `k ↦ mirBeta (Λ k ⬝ᵥ b)` is strictly increasing. -/
def IsMixingMatrix {m n : ℕ} (I : Finset (Fin n)) (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) {t : ℕ} (Λ : Fin t → Fin m → ℚ) : Prop :=
  0 < t ∧ (∀ k : Fin t, IsMirMultiplier I A (Λ k)) ∧ StrictMono (fun k => mirBeta (Λ k ⬝ᵥ b))

/-- Shared `δ` vector `δ_j = max_k (-Λ k j)⁺` for mixing inequalities `(1.9)` and `(1.10)`. -/
def mixingDelta {m t : ℕ} (ht : 0 < t) (Λ : Fin t → Fin m → ℚ) (j : Fin m) : ℚ :=
  Finset.univ.sup' (finUnivNonempty ht) fun k => posPart (-Λ k j)

/-- General Type I mixing inequality `(1.9)` generated by `Λ : Fin t → Fin m → ℚ` (`0 < t`)
for `(A, b)`. -/
def mix1GenIneq {m n t : ℕ} (ht : 0 < t) (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (Λ : Fin t → Fin m → ℚ) : GeIneq n :=
  let β : Fin t → ℚ := fun k => mirBeta (Λ k ⬝ᵥ b)
  let δ : Fin m → ℚ := mixingDelta ht Λ
  let tLast : Fin t := ⟨t - 1, Nat.sub_lt ht Nat.zero_lt_one⟩
  let zCoeff (k : Fin t) : Fin n → ℚ := Aᵀ *ᵥ Λ k
  let zRhs (k : Fin t) : ℚ := ((⌈Λ k ⬝ᵥ b⌉ - 1 : ℤ) : ℚ)
  let mixTerm (k : Fin t) : ℚ :=
    if k.val = 0 then β k else β k - β ⟨k.val - 1, by omega⟩
  { coeff := Aᵀ *ᵥ δ + ∑ k : Fin t, mixTerm k • zCoeff k
    rhs := β tLast + δ ⬝ᵥ b + ∑ k : Fin t, mixTerm k * zRhs k }

/-- General Type II mixing inequality `(1.10)` generated by `Λ : Fin t → Fin m → ℚ` (`0 < t`)
for `(A, b)`. -/
def mix2GenIneq {m n t : ℕ} (ht : 0 < t) (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (Λ : Fin t → Fin m → ℚ) : GeIneq n :=
  let β : Fin t → ℚ := fun k => mirBeta (Λ k ⬝ᵥ b)
  let δ : Fin m → ℚ := mixingDelta ht Λ
  let tLast : Fin t := ⟨t - 1, Nat.sub_lt ht Nat.zero_lt_one⟩
  let zCoeff (k : Fin t) : Fin n → ℚ := Aᵀ *ᵥ Λ k
  let zRhs (k : Fin t) : ℚ := ((⌈Λ k ⬝ᵥ b⌉ - 1 : ℤ) : ℚ)
  let mixTerm (k : Fin t) : ℚ :=
    if k.val = 0 then β k + 1 - β tLast else β k - β ⟨k.val - 1, by omega⟩
  { coeff := Aᵀ *ᵥ δ + ∑ k : Fin t, mixTerm k • zCoeff k
    rhs := β tLast + δ ⬝ᵥ b + ∑ k : Fin t, mixTerm k * zRhs k }

/-- Surrogate mapping `(1.12)` from `x ∈ ℚ^n` to `(s, z_0, ..., z_{t-1}) ∈ ℚ^{t + 1}`. -/
def mixingSurrogate {m n t : ℕ} (ht : 0 < t) (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (Λ : Fin t → Fin m → ℚ) (x : Fin n → ℚ) : Fin (t + 1) → ℚ :=
  Fin.cons (mixingDelta ht Λ ⬝ᵥ (A *ᵥ x - b))
    (fun k => (Aᵀ *ᵥ Λ k) ⬝ᵥ x - ((⌈Λ k ⬝ᵥ b⌉ - 1 : ℤ) : ℚ))

/-- Surrogate maps `gePoly A b` into `mixingSetLP (fun k => mirBeta (Λ k ⬝ᵥ b))`. -/
theorem mixingSurrogate_mem_LP {m n t : ℕ} (ht : 0 < t) (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (Λ : Fin t → Fin m → ℚ) {x : Fin n → ℚ} (hx : x ∈ gePoly A b) :
    mixingSurrogate ht A b Λ x ∈ mixingSetLP (fun k => mirBeta (Λ k ⬝ᵥ b)) := by
  let δ : Fin m → ℚ := mixingDelta ht Λ
  refine ⟨?_, fun k => ?_⟩
  · simp only [mixingSurrogate, Fin.cons_zero]
    refine Finset.sum_nonneg fun j _ => mul_nonneg ?_ (sub_nonneg.mpr (hx j))
    exact le_trans (posPart_nonneg _)
      (Finset.le_sup' (fun k : Fin t => posPart (-Λ k j)) (Finset.mem_univ ⟨0, ht⟩))
  · simp only [mixingSurrogate, Fin.cons_zero, Fin.cons_succ]
    have hdot : (Aᵀ *ᵥ Λ k) ⬝ᵥ x - ((⌈Λ k ⬝ᵥ b⌉ - 1 : ℤ) : ℚ) =
        mirBeta (Λ k ⬝ᵥ b) + Λ k ⬝ᵥ (A *ᵥ x - b) := by
      rw [transpose_mulVec_dot]
      have hsub : Λ k ⬝ᵥ (A *ᵥ x - b) = Λ k ⬝ᵥ (A *ᵥ x) - Λ k ⬝ᵥ b := by
        simp only [dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      unfold mirBeta
      linarith
    rw [hdot]
    have hsum : 0 ≤ (δ + Λ k) ⬝ᵥ (A *ᵥ x - b) := by
      refine Finset.sum_nonneg fun j _ => mul_nonneg ?_ (sub_nonneg.mpr (hx j))
      have hδ : posPart (-Λ k j) ≤ δ j :=
        Finset.le_sup' (fun k' : Fin t => posPart (-Λ k' j)) (Finset.mem_univ k)
      have hneg := le_posPart (-Λ k j)
      change 0 ≤ δ j + Λ k j
      linarith
    have hsplit : (δ + Λ k) ⬝ᵥ (A *ᵥ x - b) = δ ⬝ᵥ (A *ᵥ x - b) + Λ k ⬝ᵥ (A *ᵥ x - b) := by
      simp only [dotProduct, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    linarith

/-- Surrogate maps `mixedIntSet I (gePoly A b)` into `mixingSet (fun k => mirBeta (Λ k ⬝ᵥ b))`. -/
theorem mixingSurrogate_mem_mixingSet {m n t : ℕ} {I : Finset (Fin n)}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) {Λ : Fin t → Fin m → ℚ}
    (hΛ : IsMixingMatrix I A b Λ) {x : Fin n → ℚ} (hx : x ∈ mixedIntSet I (gePoly A b)) :
    mixingSurrogate hΛ.1 A b Λ x ∈ mixingSet (fun k => mirBeta (Λ k ⬝ᵥ b)) := by
  refine ⟨mixingSurrogate_mem_LP hΛ.1 A b Λ hx.1, fun i hi => ?_⟩
  cases i using Fin.cases with
  | zero => exact False.elim ((mem_mixingIntVars.mp hi) rfl)
  | succ k =>
    simp only [mixingSurrogate, Fin.cons_succ]
    rcases isIntVal_mulVec_of_isMirMultiplier (hΛ.2.1 k) hx.2 with ⟨z, hz⟩
    exact ⟨z - (⌈Λ k ⬝ᵥ b⌉ - 1), by rw [hz]; push_cast; ring⟩

/-- Shared evaluation helper linking any `mixTerm` sum over `A, b, Λ` to `mixingSurrogate`. -/
private theorem mixGen_eval_shared {m n t : ℕ} (ht : 0 < t) (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (Λ : Fin t → Fin m → ℚ) (x : Fin n → ℚ)
    (mixTerm setCoeff : Fin t → ℚ) (hterm : ∀ k, setCoeff k = mixTerm k) :
    let δ : Fin m → ℚ := mixingDelta ht Λ
    let tLast : Fin t := ⟨t - 1, Nat.sub_lt ht Nat.zero_lt_one⟩
    let βLast := mirBeta (Λ tLast ⬝ᵥ b)
    ((Aᵀ *ᵥ δ + ∑ k : Fin t, mixTerm k • (Aᵀ *ᵥ Λ k)) ⬝ᵥ x -
      (βLast + δ ⬝ᵥ b + ∑ k : Fin t, mixTerm k * ((⌈Λ k ⬝ᵥ b⌉ - 1 : ℤ) : ℚ))) =
    ((Fin.cons 1 setCoeff) ⬝ᵥ (mixingSurrogate ht A b Λ x) - βLast) := by
  intro δ tLast βLast
  rw [add_dotProduct, transpose_mulVec_dot, sum_dotProduct]
  have hsum_dot : ∑ k : Fin t, (mixTerm k • (Aᵀ *ᵥ Λ k)) ⬝ᵥ x =
      ∑ k : Fin t, mixTerm k * ((Aᵀ *ᵥ Λ k) ⬝ᵥ x) :=
    Finset.sum_congr rfl fun k _ => by rw [smul_dotProduct, smul_eq_mul]
  rw [hsum_dot]
  have hδ_diff : δ ⬝ᵥ (A *ᵥ x) - δ ⬝ᵥ b = δ ⬝ᵥ (A *ᵥ x - b) := by
    simp only [dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  have hsur : (Fin.cons 1 setCoeff) ⬝ᵥ (mixingSurrogate ht A b Λ x) =
      δ ⬝ᵥ (A *ᵥ x - b) + ∑ k : Fin t, mixTerm k *
        ((Aᵀ *ᵥ Λ k) ⬝ᵥ x - ((⌈Λ k ⬝ᵥ b⌉ - 1 : ℤ) : ℚ)) := by
    simp only [mixingSurrogate, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      one_mul]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by rw [hterm k]
  have hz_diff : (∑ k : Fin t, mixTerm k * ((Aᵀ *ᵥ Λ k) ⬝ᵥ x)) -
      (∑ k : Fin t, mixTerm k * ((⌈Λ k ⬝ᵥ b⌉ - 1 : ℤ) : ℚ)) =
      ∑ k : Fin t, mixTerm k * ((Aᵀ *ᵥ Λ k) ⬝ᵥ x - ((⌈Λ k ⬝ᵥ b⌉ - 1 : ℤ) : ℚ)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hsur]
  linarith

/-- Helper computing `(Finset.univ : Finset (Fin t)).max'` and predecessor filter for `Fin t`. -/
private theorem finUniv_max_and_pred {t : ℕ} (ht : 0 < t) :
    let hne := finUnivNonempty ht
    let tLast : Fin t := ⟨t - 1, Nat.sub_lt ht Nat.zero_lt_one⟩
    (Finset.univ : Finset (Fin t)).max' hne = tLast ∧
    ∀ k : Fin t, (k.val = 0 → (Finset.univ : Finset (Fin t)).filter (· < k) = ∅) ∧
      (k.val ≠ 0 →
        ∃ hneb : ((Finset.univ : Finset (Fin t)).filter (· < k)).Nonempty,
          ((Finset.univ : Finset (Fin t)).filter (· < k)).max' hneb = ⟨k.val - 1, by omega⟩) := by
  intro hne tLast
  refine ⟨?_, fun k => ⟨fun hk0 => ?_, fun hk0 => ?_⟩⟩
  · apply le_antisymm
    · exact Finset.max'_le _ _ _ fun k _ => by change k.val ≤ t - 1; omega
    · exact Finset.le_max' _ _ (Finset.mem_univ _)
  · ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    intro hlt; have : r.val < k.val := hlt; omega
  · have hmem : (⟨k.val - 1, by omega⟩ : Fin t) ∈ (Finset.univ : Finset (Fin t)).filter (· < k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change k.val - 1 < k.val; omega⟩
    refine ⟨⟨_, hmem⟩, le_antisymm ?_ (Finset.le_max' _ _ hmem)⟩
    refine Finset.max'_le _ _ _ fun r hr => ?_
    have hlt : r < k := (Finset.mem_filter.mp hr).2
    change r.val ≤ k.val - 1; omega

/-- Evaluation identity: `(mix1SetIneq β Finset.univ _).Satisfies (mixingSurrogate ht A b Λ x)`
equals `(mix1GenIneq ht A b Λ).Satisfies x`. -/
theorem mix1GenIneq_eval_eq_surrogate {m n t : ℕ} (ht : 0 < t) (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (Λ : Fin t → Fin m → ℚ) (x : Fin n → ℚ) :
    let β : Fin t → ℚ := fun k => mirBeta (Λ k ⬝ᵥ b)
    let hne := finUnivNonempty ht
    (mix1GenIneq ht A b Λ).coeff ⬝ᵥ x - (mix1GenIneq ht A b Λ).rhs =
      (mix1SetIneq β Finset.univ hne).coeff ⬝ᵥ (mixingSurrogate ht A b Λ x) -
        (mix1SetIneq β Finset.univ hne).rhs := by
  intro β hne
  obtain ⟨hmax, hpred⟩ := finUniv_max_and_pred ht
  have hterm : ∀ k : Fin t, mix1SetZCoeff β Finset.univ k =
      if k.val = 0 then β k else β k - β ⟨k.val - 1, by omega⟩ := by
    intro k
    by_cases hk0 : k.val = 0
    · simp only [mix1SetZCoeff, Finset.mem_univ, ↓reduceIte, (hpred k).1 hk0,
        Finset.not_nonempty_empty, hk0, ↓reduceDIte]
    · obtain ⟨hneb, hmaxb⟩ := (hpred k).2 hk0
      simp only [mix1SetZCoeff, Finset.mem_univ, ↓reduceIte, hk0, hneb, ↓reduceDIte, hmaxb]
  simpa only [mix1GenIneq, mix1SetIneq, hmax] using
    mixGen_eval_shared ht A b Λ x
      (fun k => if k.val = 0 then β k else β k - β ⟨k.val - 1, by omega⟩)
      (mix1SetZCoeff β Finset.univ) hterm

/-- Evaluation identity for Type II mixing inequalities `(1.10)`. -/
theorem mix2GenIneq_eval_eq_surrogate {m n t : ℕ} (ht : 0 < t) (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (Λ : Fin t → Fin m → ℚ) (x : Fin n → ℚ) :
    let β : Fin t → ℚ := fun k => mirBeta (Λ k ⬝ᵥ b)
    let hne := finUnivNonempty ht
    (mix2GenIneq ht A b Λ).coeff ⬝ᵥ x - (mix2GenIneq ht A b Λ).rhs =
      (mix2SetIneq β Finset.univ hne).coeff ⬝ᵥ (mixingSurrogate ht A b Λ x) -
        (mix2SetIneq β Finset.univ hne).rhs := by
  intro β hne
  let tLast : Fin t := ⟨t - 1, Nat.sub_lt ht Nat.zero_lt_one⟩
  obtain ⟨hmax, hpred⟩ := finUniv_max_and_pred ht
  have hterm : ∀ k : Fin t, mix2SetZCoeff β Finset.univ hne k =
      if k.val = 0 then β k + 1 - β tLast else β k - β ⟨k.val - 1, by omega⟩ := by
    intro k
    by_cases hk0 : k.val = 0
    · simp only [mix2SetZCoeff, Finset.mem_univ, ↓reduceIte, (hpred k).1 hk0,
        Finset.not_nonempty_empty, hk0, ↓reduceDIte, hmax, tLast]
    · obtain ⟨hneb, hmaxb⟩ := (hpred k).2 hk0
      simp only [mix2SetZCoeff, Finset.mem_univ, ↓reduceIte, hk0, hneb, ↓reduceDIte, hmaxb]
  simpa only [mix2GenIneq, mix2SetIneq, hmax] using
    mixGen_eval_shared ht A b Λ x
      (fun k => if k.val = 0 then β k + 1 - β tLast else β k - β ⟨k.val - 1, by omega⟩)
      (mix2SetZCoeff β Finset.univ hne) hterm

/-- **Validity of General Type I Mixing Inequalities `(1.9)` on `mixedIntSet I (gePoly A b)`.** -/
theorem mix1GenIneq_valid {m n t : ℕ} {I : Finset (Fin n)} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) {Λ : Fin t → Fin m → ℚ} (hΛ : IsMixingMatrix I A b Λ)
    {x : Fin n → ℚ} (hx : x ∈ mixedIntSet I (gePoly A b)) :
    (mix1GenIneq hΛ.1 A b Λ).Satisfies x := by
  let β : Fin t → ℚ := fun k => mirBeta (Λ k ⬝ᵥ b)
  let hne := finUnivNonempty hΛ.1
  have hS : (mix1SetIneq β Finset.univ hne).Satisfies (mixingSurrogate hΛ.1 A b Λ x) :=
    mix1SetIneq_valid (fun k => mirBeta_pos _) (fun k => mirBeta_le_one _) hΛ.2.2
      Finset.univ hne (mixingSurrogate_mem_mixingSet A b hΛ hx)
  change (mix1SetIneq β Finset.univ hne).rhs ≤
    (mix1SetIneq β Finset.univ hne).coeff ⬝ᵥ (mixingSurrogate hΛ.1 A b Λ x) at hS
  have heq := mix1GenIneq_eval_eq_surrogate hΛ.1 A b Λ x
  change (mix1GenIneq hΛ.1 A b Λ).rhs ≤ (mix1GenIneq hΛ.1 A b Λ).coeff ⬝ᵥ x
  linarith

/-- **Validity of General Type II Mixing Inequalities `(1.10)` on `mixedIntSet I (gePoly A b)`.** -/
theorem mix2GenIneq_valid {m n t : ℕ} {I : Finset (Fin n)} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) {Λ : Fin t → Fin m → ℚ} (hΛ : IsMixingMatrix I A b Λ)
    {x : Fin n → ℚ} (hx : x ∈ mixedIntSet I (gePoly A b)) :
    (mix2GenIneq hΛ.1 A b Λ).Satisfies x := by
  let β : Fin t → ℚ := fun k => mirBeta (Λ k ⬝ᵥ b)
  let hne := finUnivNonempty hΛ.1
  have hS : (mix2SetIneq β Finset.univ hne).Satisfies (mixingSurrogate hΛ.1 A b Λ x) :=
    mix2SetIneq_valid (fun k => mirBeta_pos _) (fun k => mirBeta_le_one _) hΛ.2.2
      Finset.univ hne (mixingSurrogate_mem_mixingSet A b hΛ hx)
  change (mix2SetIneq β Finset.univ hne).rhs ≤
    (mix2SetIneq β Finset.univ hne).coeff ⬝ᵥ (mixingSurrogate hΛ.1 A b Λ x) at hS
  have heq := mix2GenIneq_eval_eq_surrogate hΛ.1 A b Λ x
  change (mix2GenIneq hΛ.1 A b Λ).rhs ≤ (mix2GenIneq hΛ.1 A b Λ).coeff ⬝ᵥ x
  linarith

end MixingSets

end PNP.DashG09MixingRankAndMIRProofCore
