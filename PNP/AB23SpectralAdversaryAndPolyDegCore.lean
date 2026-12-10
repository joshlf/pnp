/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.BBCMWQuantumQueryPolyCore
import PNP.QuantumSpanProgramDualityCore

/-!
# Spectral Negative-Weight Adversary Bound and Partial/Alphabet Polynomial Degree (`AB '23` §2)

This module develops the self-contained analytic and algebraic foundations for Andris Ambainis and
Aleksandrs Belovs, *"An Exponential Separation Between Quantum Query Complexity and the Polynomial
Degree"*, *38th Computational Complexity Conference (CCC 2023)*, LIPIcs Vol. 264, Art. 24,
pp. 24:1–24:13 (`https://doi.org/10.4230/LIPIcs.CCC.2023.24`; journal version *Computational
Complexity* 34, 2025, `https://doi.org/10.1007/s00037-025-00277-4`), together with a completely
self-contained proof of the Høyer–Lee–Špalek spectral negative-weight adversary lower bound
(*STOC 2007*, `https://doi.org/10.1145/1250790.1250867`; Lee–Mittal–Reichardt–Špalek–Szegedy,
*FOCS 2011*, `https://doi.org/10.1109/FOCS.2011.75`) directly against the complex-amplitude black-box
quantum query model `PNP.BBCMWQuantumQueryPolyCore.QueryAlgorithm` (Beals–Buhrman–Cleve–Mosca–de
Wolf, *J. ACM* 48(4):778–797, 2001, `https://doi.org/10.1145/502090.502097`).

## Main Components

1. **Partial Boolean & Alphabet Indicator Representing Polynomials (`Sections 1–2`):**
   - `PartialExactDegLe`: real multilinear representing polynomials for partial Boolean functions
     `f : Assignment N → Option Bool` bounded in `[0, 1]` on the entire Boolean cube `{0, 1}^N`.
   - `IndDegLe` and `AlphabetExactDegLe`: representing polynomials in the `m · |α|` indicator
     variables `1_{x_i = a}` for partial functions `f : (Fin m → α) → Option Bool`.
   - `bitsEquivZMod` and `partialExactDegLe_decodeAssign`: explicit binary encoding of `ZMod (2^ℓ)`
     multiplying indicator degree by at most `ℓ` (`deg(f̃) ≤ d · ℓ`).
2. **Quadratic-Form Spectral Norm, Block-Pinching, & Sign-Conjugation (`Section 3`):**
   - `opNormQuad`: finite-dimensional real spectral norm defined via `sInf {B | BilinBound M B}`,
     avoiding singular value decomposition and topological compactness completely.
   - `opNormQuad_delta_le_two_mul`: the three-line block-pinching bound
     `‖Δ_j ∘ Γ‖ ≤ 2 ‖Γ_j‖` whenever `Δ_j ∘ Γ = Δ_j ∘ Γ_j`, plus the bridge `quadBound_of_opNormQuad_le`
     to `PNP.QuantumSpanProgramDualityCore.QuadBound`.
   - `opNormQuad_boolBit_le_symbol`: the two-line Boolean bit-mask sign-conjugation identity
     `Δ̃_{j,r} ∘ Γ = (1/2)(Δ_j ∘ Γ) - (1/2) D_P (Δ_j ∘ Γ) D_N`, yielding
     `‖Δ̃_{j,r} ∘ Γ‖ ≤ ‖Δ_j ∘ Γ‖` with zero `log q` loss under binary encoding.
3. **Self-Contained Høyer–Lee–Špalek Spectral Adversary Lower Bound (`Section 4`):**
   - `AlphaQueryAlgorithm`: general block-diagonal local quantum query model over any finite
     alphabet `α`, with `hls07_alpha_spectral_adversary_lb` proving
     `(1 - 2 √(ε (1 - ε))) · opNormQuad Γ ≤ 2 T · max_i opNormQuad (Δ_i ∘ Γ)` via the real-part
     progress functional `W(t) = ∑ Γ(x,y) u(x) v(y) Re⟨ψ_x(t), ψ_y(t)⟩` and an `sInf`
     `δ`-approximation argument requiring zero SVD.
   - `hls07_spectral_adversary_query_lb`: specialization directly to
     `PNP.BBCMWQuantumQueryPolyCore.QueryAlgorithm` for both `phaseOracle` and `xorOracle`.
-/

set_option autoImplicit false

namespace PNP.AB23SpectralAdversaryAndPolyDegCore

open scoped BigOperators
open Finset
open PNP.FiniteSearch (Assignment)
open PNP.BBCMWQuantumQueryPolyCore (bitVal mono DegLe degLe_const degLe_bit degLe_not_bit
  degLe_zero_fun ExactDegLe QueryAlgorithm phaseOracle phaseSign xorOracle queryBit)
open PNP.QuantumSpanProgramDualityCore (QuadBound)

/-! ## Section 1: Partial Boolean Representing Polynomials -/

section PartialPoly

variable {N : ℕ}

/-- A partial Boolean function `f : Assignment N → Option Bool` has exact representing polynomial
degree at most `d` (`PartialExactDegLe f d`) if there exists a real multilinear polynomial `p` of
degree at most `d` matching `f` on its promise domain (`f x = some b`) and staying in `[0, 1]` on
every input `x ∈ {0, 1}^N`. -/
def PartialExactDegLe (f : Assignment N → Option Bool) (d : ℕ) : Prop :=
  ∃ p : Assignment N → ℝ,
    DegLe ℝ p d ∧
    (∀ x b, f x = some b → p x = bitVal ℝ b) ∧
    (∀ x, 0 ≤ p x ∧ p x ≤ 1)

/-- `PartialExactDegLe` is monotone in the degree bound. -/
theorem PartialExactDegLe.mono_deg {f : Assignment N → Option Bool} {d e : ℕ}
    (h : PartialExactDegLe f d) (hde : d ≤ e) : PartialExactDegLe f e := by
  obtain ⟨p, hp, hdom, hbnd⟩ := h
  exact ⟨p, hp.mono_deg hde, hdom, hbnd⟩

/-- Restricting the promise domain of a partial Boolean function never increases exact representing
polynomial degree. -/
theorem PartialExactDegLe.of_subpromise {f g : Assignment N → Option Bool} {d : ℕ}
    (hf : PartialExactDegLe f d) (hsub : ∀ x b, g x = some b → f x = some b) :
    PartialExactDegLe g d := by
  obtain ⟨p, hp, hdom, hbnd⟩ := hf
  exact ⟨p, hp, fun x b hg => hdom x b (hsub x b hg), hbnd⟩

/-- On a total Boolean function `g : Assignment N → Bool`, `PartialExactDegLe` coincides with
`ExactDegLe g d`. -/
theorem partialExactDegLe_some_iff (g : Assignment N → Bool) (d : ℕ) :
    PartialExactDegLe (fun x => some (g x)) d ↔ ExactDegLe g d := by
  constructor
  · rintro ⟨p, hp, hdom, -⟩
    exact hp.congr (fun x => (hdom x (g x) rfl).symm)
  · intro h
    refine ⟨fun x => bitVal ℝ (g x), h, fun x b hb => ?_, fun x => ?_⟩
    · cases hb; rfl
    · simp only [bitVal]; split_ifs <;> norm_num

/-- Every exact `T`-query `QueryAlgorithm` computing a partial Boolean function `f` yields a
representing polynomial witnessing `PartialExactDegLe f (2 * A.T)`. -/
theorem partialExactDegLe_of_exact_queryAlg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : QueryAlgorithm N ι) (acc : Finset ι) (f : Assignment N → Option Bool)
    (h : ∀ x b, f x = some b → A.prob x acc = bitVal ℝ b) :
    PartialExactDegLe f (2 * A.T) :=
  ⟨fun x => A.prob x acc, A.prob_degLe acc, h,
    fun x => ⟨A.prob_nonneg x acc, A.prob_le_one x acc⟩⟩

end PartialPoly

/-! ## Section 2: Alphabet Indicator Polynomials and Binary Encoding -/

section AlphabetPoly

variable {m : ℕ} {α : Type*}

/-- Indicator function `1_{x_i = a}` in `ℝ` for an alphabet-`α` input `x : Fin m → α`. -/
def indBit [DecidableEq α] (i : Fin m) (a : α) (x : Fin m → α) : ℝ :=
  if x i = a then 1 else 0

/-- Product of indicator variables `∏_{(i, a) ∈ S} 1_{x_i = a}` on `(Fin m → α)`. -/
def indMono [DecidableEq α] (S : Finset (Fin m × α)) (x : Fin m → α) : ℝ :=
  ∏ p ∈ S, indBit p.1 p.2 x

/-- An indicator monomial equals `1` iff every pair `(i, a) ∈ S` satisfies `x i = a`. -/
theorem indMono_eq_ite [DecidableEq α] (S : Finset (Fin m × α)) (x : Fin m → α) :
    indMono S x = if ∀ p ∈ S, x p.1 = p.2 then 1 else 0 := by
  simp only [indMono, indBit, Finset.prod_boole]

/-- The empty indicator monomial is constant `1`. -/
@[simp] theorem indMono_empty [DecidableEq α] (x : Fin m → α) :
    indMono (∅ : Finset (Fin m × α)) x = 1 := by
  simp [indMono]

/-- Products of indicator monomials collapse to the union (`1_{x_i = a}^2 = 1_{x_i = a}`). -/
theorem indMono_mul [DecidableEq α] (S T : Finset (Fin m × α)) (x : Fin m → α) :
    indMono S x * indMono T x = indMono (S ∪ T) x := by
  rw [indMono_eq_ite, indMono_eq_ite, indMono_eq_ite]
  have hiff : (∀ p ∈ S ∪ T, x p.1 = p.2) ↔
      (∀ p ∈ S, x p.1 = p.2) ∧ (∀ p ∈ T, x p.1 = p.2) := by
    constructor
    · intro h
      exact ⟨fun p hp => h p (Finset.mem_union_left _ hp),
        fun p hp => h p (Finset.mem_union_right _ hp)⟩
    · rintro ⟨h1, h2⟩ p hp
      rcases Finset.mem_union.mp hp with hp | hp
      exacts [h1 p hp, h2 p hp]
  by_cases hS : ∀ p ∈ S, x p.1 = p.2 <;> by_cases hT : ∀ p ∈ T, x p.1 = p.2
  · rw [ite_eq_left hS, ite_eq_left hT, ite_eq_left (hiff.mpr ⟨hS, hT⟩), mul_one]
  · rw [ite_eq_left hS, ite_eq_right hT, ite_eq_right (fun h => hT (hiff.mp h).2), mul_zero]
  · rw [ite_eq_right hS, ite_eq_left hT, ite_eq_right (fun h => hS (hiff.mp h).1), zero_mul]
  · rw [ite_eq_right hS, ite_eq_right hT, ite_eq_right (fun h => hS (hiff.mp h).1), zero_mul]

/-- `IndDegLe p d`: the real function `p : (Fin m → α) → ℝ` is a real polynomial of total degree
at most `d` in the indicator variables `1_{x_i = a}`. -/
def IndDegLe [Fintype α] [DecidableEq α] (p : (Fin m → α) → ℝ) (d : ℕ) : Prop :=
  ∃ c : Finset (Fin m × α) → ℝ,
    (∀ S, d < S.card → c S = 0) ∧ ∀ x, p x = ∑ S, c S * indMono S x

section IndDegClosures

variable [Fintype α] [DecidableEq α]

/-- `IndDegLe` respects pointwise equality. -/
theorem IndDegLe.congr {p q : (Fin m → α) → ℝ} {d : ℕ} (hq : IndDegLe q d)
    (h : ∀ x, p x = q x) : IndDegLe p d := by
  obtain ⟨c, hc, hrep⟩ := hq
  exact ⟨c, hc, fun x => (h x).trans (hrep x)⟩

/-- `IndDegLe` is monotone in the degree bound. -/
theorem IndDegLe.mono_deg {p : (Fin m → α) → ℝ} {d e : ℕ} (hp : IndDegLe p d)
    (hde : d ≤ e) : IndDegLe p e := by
  obtain ⟨c, hc, hrep⟩ := hp
  exact ⟨c, fun S hS => hc S (lt_of_le_of_lt hde hS), hrep⟩

/-- A scalar multiple of an indicator monomial `a · indMono S` has indicator degree at most `|S|`. -/
theorem indDegLe_smul_mono (a : ℝ) (S : Finset (Fin m × α)) :
    IndDegLe (fun x => a * indMono S x) S.card := by
  refine ⟨fun T => if T = S then a else 0, fun T hT => ?_, fun x => ?_⟩
  · have hne : T ≠ S := fun h => by subst h; exact lt_irrefl _ hT
    simp [hne]
  · simp

/-- Constant functions have indicator degree `0`. -/
theorem indDegLe_const (a : ℝ) : IndDegLe (fun _ : Fin m → α => a) 0 :=
  (indDegLe_smul_mono a ∅).congr (fun _ => by simp)

/-- The zero function has every indicator degree bound. -/
theorem indDegLe_zero_fun (d : ℕ) : IndDegLe (fun _ : Fin m → α => (0 : ℝ)) d :=
  (indDegLe_const (m := m) (α := α) 0).mono_deg (Nat.zero_le d)

/-- A single indicator variable `1_{x_i = a}` has indicator degree at most `1`. -/
theorem indDegLe_indBit (i : Fin m) (a : α) : IndDegLe (indBit i a) 1 :=
  (indDegLe_smul_mono (1 : ℝ) {(i, a)}).congr (fun x => by simp [indMono])

/-- Sums preserve indicator degree bounds. -/
theorem IndDegLe.add {p q : (Fin m → α) → ℝ} {d : ℕ} (hp : IndDegLe p d) (hq : IndDegLe q d) :
    IndDegLe (fun x => p x + q x) d := by
  obtain ⟨a, ha, hpa⟩ := hp
  obtain ⟨b, hb, hqb⟩ := hq
  refine ⟨fun S => a S + b S, fun S hS => by simp [ha S hS, hb S hS], fun x => ?_⟩
  dsimp only
  rw [hpa x, hqb x, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun S _ => by ring

/-- Scalar multiplication preserves indicator degree bounds. -/
theorem IndDegLe.const_mul {p : (Fin m → α) → ℝ} {d : ℕ} (hp : IndDegLe p d) (a : ℝ) :
    IndDegLe (fun x => a * p x) d := by
  obtain ⟨c, hc, hrep⟩ := hp
  refine ⟨fun S => a * c S, fun S hS => by simp [hc S hS], fun x => ?_⟩
  dsimp only
  rw [hrep x, Finset.mul_sum]
  exact Finset.sum_congr rfl fun S _ => by ring

/-- Negation preserves indicator degree bounds. -/
theorem IndDegLe.neg {p : (Fin m → α) → ℝ} {d : ℕ} (hp : IndDegLe p d) :
    IndDegLe (fun x => -p x) d :=
  (hp.const_mul (-1)).congr (fun _ => by ring)

/-- Differences preserve indicator degree bounds. -/
theorem IndDegLe.sub {p q : (Fin m → α) → ℝ} {d : ℕ} (hp : IndDegLe p d) (hq : IndDegLe q d) :
    IndDegLe (fun x => p x - q x) d :=
  (hp.add hq.neg).congr (fun _ => by ring)

/-- Finite sums preserve indicator degree bounds. -/
theorem IndDegLe.sum {ι : Type*} (s : Finset ι) {p : ι → (Fin m → α) → ℝ} {d : ℕ}
    (hp : ∀ i ∈ s, IndDegLe (p i) d) : IndDegLe (fun x => ∑ i ∈ s, p i x) d := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (indDegLe_zero_fun d).congr (fun _ => by simp)
  | insert j s hj ih =>
      have hj' := hp j (Finset.mem_insert_self j s)
      have hs := ih fun i hi => hp i (Finset.mem_insert_of_mem hi)
      exact (hj'.add hs).congr (fun x => Finset.sum_insert hj)

/-- Product rule for indicator degree: `indDeg (p · q) ≤ indDeg p + indDeg q`. -/
theorem IndDegLe.mul {p q : (Fin m → α) → ℝ} {d e : ℕ} (hp : IndDegLe p d) (hq : IndDegLe q e) :
    IndDegLe (fun x => p x * q x) (d + e) := by
  obtain ⟨a, ha, hpa⟩ := hp
  obtain ⟨b, hb, hqb⟩ := hq
  have hterm : ∀ S T : Finset (Fin m × α),
      IndDegLe (fun x => (a S * b T) * indMono (S ∪ T) x) (d + e) := by
    intro S T
    by_cases hS : d < S.card
    · exact (indDegLe_zero_fun (d + e)).congr (fun _ => by simp [ha S hS])
    by_cases hT : e < T.card
    · exact (indDegLe_zero_fun (d + e)).congr (fun _ => by simp [hb T hT])
    refine (indDegLe_smul_mono (a S * b T) (S ∪ T)).mono_deg ?_
    exact (Finset.card_union_le S T).trans (by omega)
  have hsum := IndDegLe.sum (Finset.univ : Finset (Finset (Fin m × α)))
    (fun S _ => IndDegLe.sum (Finset.univ : Finset (Finset (Fin m × α)))
      (fun T _ => hterm S T))
  refine hsum.congr (fun x => ?_)
  rw [hpa x, hqb x, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => ?_
  rw [← indMono_mul]
  ring

/-- Natural-number powers scale indicator degree multiplicatively: `indDeg (p^k) ≤ k · d`. -/
theorem IndDegLe.pow {p : (Fin m → α) → ℝ} {d : ℕ} (hp : IndDegLe p d) (k : ℕ) :
    IndDegLe (fun x => p x ^ k) (k * d) := by
  induction k with
  | zero =>
      simp only [Nat.zero_mul]
      exact (indDegLe_const (1 : ℝ)).congr (fun x => (pow_zero (p x)).symm)
  | succ k ih =>
      have hmul := ih.mul hp
      refine (hmul.congr (fun x => by rw [pow_succ])).mono_deg ?_
      have : k * d + d = (k + 1) * d := by ring
      omega

/-- Composing a degree-`≤ d` indicator polynomial with any univariate cubic yields indicator degree
at most `3 * d`. -/
theorem IndDegLe.comp_cubic {p : (Fin m → α) → ℝ} {d : ℕ} (hp : IndDegLe p d) (c₃ c₂ c₁ c₀ : ℝ) :
    IndDegLe (fun x => c₃ * p x ^ 3 + c₂ * p x ^ 2 + c₁ * p x + c₀) (3 * d) := by
  have h3 : IndDegLe (fun x => c₃ * p x ^ 3) (3 * d) := (hp.pow 3).const_mul c₃
  have h2 : IndDegLe (fun x => c₂ * p x ^ 2) (3 * d) :=
    ((hp.pow 2).const_mul c₂).mono_deg (by omega)
  have h1 : IndDegLe (fun x => c₁ * p x) (3 * d) :=
    (hp.const_mul c₁).mono_deg (by omega)
  have h0 : IndDegLe (fun _ : Fin m → α => c₀) (3 * d) :=
    (indDegLe_const c₀).mono_deg (Nat.zero_le _)
  exact ((h3.add h2).add h1).add h0

/-- A partial function `f : (Fin m → α) → Option Bool` over alphabet `α` has exact indicator
polynomial degree at most `d` (`AlphabetExactDegLe f d`) when a real indicator polynomial of degree
at most `d` equals `f` on the promise domain and lies in `[0, 1]` on all inputs `x ∈ α^m`. -/
def AlphabetExactDegLe (f : (Fin m → α) → Option Bool) (d : ℕ) : Prop :=
  ∃ p : (Fin m → α) → ℝ,
    IndDegLe p d ∧
    (∀ x b, f x = some b → p x = bitVal ℝ b) ∧
    (∀ x, 0 ≤ p x ∧ p x ≤ 1)

/-- Restricting the promise domain never increases `AlphabetExactDegLe`. -/
theorem AlphabetExactDegLe.of_subpromise {f g : (Fin m → α) → Option Bool} {d : ℕ}
    (hf : AlphabetExactDegLe f d) (hsub : ∀ x b, g x = some b → f x = some b) :
    AlphabetExactDegLe g d := by
  obtain ⟨p, hp, hdom, hbnd⟩ := hf
  exact ⟨p, hp, fun x b hg => hdom x b (hsub x b hg), hbnd⟩

end IndDegClosures

/-! ### Binary Encoding of `α` into `Assignment (m * ℓ)` and Degree Multiplication -/

/-- Flattened bit coordinate `(i, r) ↦ i · ℓ + r` in `Fin (m * ℓ)`. -/
def bitPos {m ℓ : ℕ} (i : Fin m) (r : Fin ℓ) : Fin (m * ℓ) :=
  ⟨i.val * ℓ + r.val, by
    have h1 : i.val + 1 ≤ m := i.isLt
    have h2 : (i.val + 1) * ℓ ≤ m * ℓ := Nat.mul_le_mul_right ℓ h1
    have h3 : i.val * ℓ + r.val < (i.val + 1) * ℓ := by
      rw [Nat.add_mul, one_mul]
      exact Nat.add_lt_add_left r.isLt _
    exact lt_of_lt_of_le h3 h2⟩

/-- Decode a Boolean assignment `x : Assignment (m * ℓ)` into `Fin m → α` by applying the alphabet
encoding `e : (Fin ℓ → Bool) ≃ α` to each `ℓ`-bit block. -/
def decodeAssign {m ℓ : ℕ} {α : Type*} (e : (Fin ℓ → Bool) ≃ α)
    (x : Assignment (m * ℓ)) : Fin m → α :=
  fun i => e (fun r => x (bitPos i r))

/-- Encode an alphabet input `y : Fin m → α` into a Boolean assignment `Assignment (m * ℓ)` via
the inverse equivalence `e.symm`. -/
def encodeAssign {m ℓ : ℕ} {α : Type*} (e : (Fin ℓ → Bool) ≃ α)
    (y : Fin m → α) : Assignment (m * ℓ) :=
  fun k =>
    if hℓ : 0 < ℓ then
      e.symm (y ⟨k.val / ℓ, Nat.div_lt_of_lt_mul (Nat.mul_comm m ℓ ▸ k.isLt)⟩)
        ⟨k.val % ℓ, Nat.mod_lt k.val hℓ⟩
    else
      False.elim (by
        have h0 : ℓ = 0 := Nat.eq_zero_of_not_pos hℓ
        have hm0 : m * ℓ = 0 := by rw [h0, Nat.mul_zero]
        have hk := k.isLt
        omega)

/-- `decodeAssign e` and `encodeAssign e` form an explicit equivalence
`Assignment (m * ℓ) ≃ (Fin m → α)`. -/
def decodeAssignEquiv {m ℓ : ℕ} {α : Type*} (e : (Fin ℓ → Bool) ≃ α) :
    Assignment (m * ℓ) ≃ (Fin m → α) where
  toFun := decodeAssign e
  invFun := encodeAssign e
  left_inv := fun x => by
    funext k
    have hℓ : 0 < ℓ := by
      by_contra h
      have h0 : ℓ = 0 := Nat.eq_zero_of_not_pos h
      have hm0 : m * ℓ = 0 := by rw [h0, Nat.mul_zero]
      have hk := k.isLt
      omega
    simp only [encodeAssign, decodeAssign, hℓ, ↓reduceDIte, Equiv.symm_apply_apply]
    congr 1
    apply Fin.ext
    dsimp only [bitPos]
    exact Nat.div_add_mod' k.val ℓ
  right_inv := fun y => by
    funext i
    dsimp only [decodeAssign]
    have hbits : (fun r : Fin ℓ => encodeAssign e y (bitPos i r)) = e.symm (y i) := by
      funext r
      have hℓ : 0 < ℓ := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
      simp only [encodeAssign, hℓ, ↓reduceDIte]
      have hdiv : (i.val * ℓ + r.val) / ℓ = i.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hℓ, Nat.div_eq_of_lt r.isLt, Nat.add_zero]
      have hmod : (i.val * ℓ + r.val) % ℓ = r.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
      have h1 : (⟨(bitPos i r).val / ℓ,
          Nat.div_lt_of_lt_mul (Nat.mul_comm m ℓ ▸ (bitPos i r).isLt)⟩ : Fin m) = i :=
        Fin.ext hdiv
      have h2 : (⟨(bitPos i r).val % ℓ, Nat.mod_lt (bitPos i r).val hℓ⟩ : Fin ℓ) = r :=
        Fin.ext hmod
      rw [h1, h2]
    rw [hbits, Equiv.apply_symm_apply]

/-- Pulling back a single indicator `1_{x_i = a}` along an `ℓ`-bit binary encoding has Boolean
multilinear degree at most `ℓ`. -/
theorem indBit_decodeAssign_degLe {m ℓ : ℕ} {α : Type*} [DecidableEq α]
    (e : (Fin ℓ → Bool) ≃ α) (i : Fin m) (a : α) :
    DegLe ℝ (fun x : Assignment (m * ℓ) => indBit i a (decodeAssign e x)) ℓ := by
  have hprod := DegLe.prod (Finset.univ : Finset (Fin ℓ))
    (p := fun r (x : Assignment (m * ℓ)) =>
      if e.symm a r then bitVal ℝ (x (bitPos i r)) else bitVal ℝ (!(x (bitPos i r))))
    (d := fun _ => 1)
    (fun r _ => by
      by_cases h : e.symm a r
      · exact (degLe_bit (bitPos i r)).congr (fun x => by simp [h])
      · exact (degLe_not_bit (bitPos i r)).congr (fun x => by simp [h]))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hprod
  refine hprod.congr (fun x => ?_)
  unfold indBit decodeAssign
  have heq : e (fun r => x (bitPos i r)) = a ↔ ∀ r : Fin ℓ, x (bitPos i r) = e.symm a r := by
    constructor
    · intro h r
      have h' : (fun r => x (bitPos i r)) = e.symm a := by
        rw [← h, Equiv.symm_apply_apply]
      exact congrFun h' r
    · intro h
      have h' : (fun r => x (bitPos i r)) = e.symm a := funext h
      rw [h', Equiv.apply_symm_apply]
  by_cases h : e (fun r => x (bitPos i r)) = a
  · rw [ite_eq_left h]
    symm
    refine Finset.prod_eq_one fun r _ => ?_
    have hr := heq.mp h r
    rw [hr]
    cases e.symm a r <;> simp [bitVal]
  · rw [ite_eq_right h]
    have hex : ∃ r : Fin ℓ, x (bitPos i r) ≠ e.symm a r := by
      by_contra hall
      push Not at hall
      exact h (heq.mpr hall)
    obtain ⟨r, hr⟩ := hex
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
    cases h1 : e.symm a r <;> cases h2 : x (bitPos i r) <;> simp_all [bitVal]

/-- Binary encoding multiplies indicator degree by at most `ℓ`: if `IndDegLe p d`, then
`DegLe ℝ (p ∘ decodeAssign e) (d * ℓ)`. -/
theorem indDegLe_decodeAssign {m ℓ d : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (e : (Fin ℓ → Bool) ≃ α) {p : (Fin m → α) → ℝ} (hp : IndDegLe p d) :
    DegLe ℝ (fun x : Assignment (m * ℓ) => p (decodeAssign e x)) (d * ℓ) := by
  obtain ⟨c, hc, hrep⟩ := hp
  have hterm : ∀ S : Finset (Fin m × α),
      DegLe ℝ (fun x : Assignment (m * ℓ) => c S * indMono S (decodeAssign e x)) (d * ℓ) := by
    intro S
    by_cases hS : d < S.card
    · exact (degLe_zero_fun (d * ℓ)).congr (fun _ => by simp [hc S hS])
    have hm := DegLe.prod S (p := fun q (x : Assignment (m * ℓ)) =>
        indBit q.1 q.2 (decodeAssign e x)) (d := fun _ => ℓ)
      (fun q _ => indBit_decodeAssign_degLe e q.1 q.2)
    simp only [Finset.sum_const, smul_eq_mul] at hm
    have hle : S.card * ℓ ≤ d * ℓ := Nat.mul_le_mul_right ℓ (Nat.le_of_not_lt hS)
    exact ((hm.const_mul (c S)).mono_deg hle).congr (fun _ => rfl)
  exact (DegLe.sum Finset.univ fun S _ => hterm S).congr (fun x => hrep (decodeAssign e x))

/-- Binary encoding multiplies exact representing degree of a partial alphabet function by at most
`ℓ`: `AlphabetExactDegLe f d → PartialExactDegLe (f ∘ decodeAssign e) (d * ℓ)`. -/
theorem partialExactDegLe_decodeAssign {m ℓ d : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (e : (Fin ℓ → Bool) ≃ α) {f : (Fin m → α) → Option Bool} (hf : AlphabetExactDegLe f d) :
    PartialExactDegLe (fun x : Assignment (m * ℓ) => f (decodeAssign e x)) (d * ℓ) := by
  obtain ⟨p, hp, hdom, hbnd⟩ := hf
  exact ⟨fun x => p (decodeAssign e x), indDegLe_decodeAssign e hp,
    fun x b hfb => hdom (decodeAssign e x) b hfb, fun x => hbnd (decodeAssign e x)⟩

/-! ### Explicit Binary Equivalence `(Fin ℓ → Bool) ≃ ZMod (2 ^ ℓ)` -/

/-- Interpret an `ℓ`-bit Boolean vector as its little-endian natural number `∑ r, b_r · 2^r`. -/
def bitsToNat {ℓ : ℕ} (b : Fin ℓ → Bool) : ℕ :=
  ∑ r : Fin ℓ, if b r then 2 ^ r.val else 0

/-- `bitsToNat b` is strictly less than `2 ^ ℓ`. -/
theorem bitsToNat_lt : ∀ {ℓ : ℕ} (b : Fin ℓ → Bool), bitsToNat b < 2 ^ ℓ
  | 0, _ => by simp [bitsToNat]
  | ℓ + 1, b => by
      unfold bitsToNat
      rw [Fin.sum_univ_castSucc]
      have ih := bitsToNat_lt (fun r : Fin ℓ => b r.castSucc)
      unfold bitsToNat at ih
      simp only [Fin.val_castSucc] at ih ⊢
      have htail : (if b (Fin.last ℓ) then 2 ^ (Fin.last ℓ).val else 0) ≤ 2 ^ ℓ := by
        cases b (Fin.last ℓ) <;> simp
      have hpow : 2 ^ (ℓ + 1) = 2 ^ ℓ + 2 ^ ℓ := by rw [pow_succ, Nat.mul_two]
      omega

/-- Little-endian `bitsToNat` recurrence on `ℓ + 1` bits (splitting off bit `0`). -/
private theorem bitsToNat_succ {ℓ : ℕ} (b : Fin (ℓ + 1) → Bool) :
    bitsToNat b = (if b 0 then 1 else 0) + 2 * bitsToNat (fun r : Fin ℓ => b r.succ) := by
  unfold bitsToNat
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ']
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> ring

/-- Bit `r` of `bitsToNat b` equals `b r`. -/
theorem testBit_bitsToNat : ∀ {ℓ : ℕ} (b : Fin ℓ → Bool) (r : Fin ℓ),
    Nat.testBit (bitsToNat b) r.val = b r
  | 0, _, r => Fin.elim0 r
  | ℓ + 1, b, r => by
      rw [bitsToNat_succ]
      refine Fin.cases ?_ ?_ r
      · simp only [Fin.val_zero, Nat.testBit_zero]
        cases b 0 <;> simp
      · intro r'
        simp only [Fin.val_succ, Nat.testBit_succ]
        have hdiv : ((if b 0 then 1 else 0) +
            2 * bitsToNat (fun j : Fin ℓ => b j.succ)) / 2 =
            bitsToNat (fun j : Fin ℓ => b j.succ) := by
          cases b 0
          · simp
          · simp only [↓reduceIte]; omega
        rw [hdiv]
        exact testBit_bitsToNat (fun j : Fin ℓ => b j.succ) r'

/-- Reassembling the first `ℓ` bits of `k < 2 ^ ℓ` recovers `k`. -/
theorem bitsToNat_testBit : ∀ {ℓ k : ℕ}, k < 2 ^ ℓ →
    bitsToNat (fun r : Fin ℓ => Nat.testBit k r.val) = k
  | 0, k, hk => by
      simp only [pow_zero, Nat.lt_one_iff] at hk
      subst hk; simp [bitsToNat]
  | ℓ + 1, k, hk => by
      rw [bitsToNat_succ]
      have hk2 : k / 2 < 2 ^ ℓ := by
        rw [pow_succ'] at hk
        omega
      have ih := bitsToNat_testBit hk2
      have hsucc : (fun r : Fin ℓ => Nat.testBit k r.succ.val) =
          (fun r : Fin ℓ => Nat.testBit (k / 2) r.val) := by
        funext r
        simp [Nat.testBit_succ]
      rw [hsucc, ih]
      simp only [Fin.val_zero, Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
      · simp [h0]; omega
      · simp [h1]; omega

/-- Explicit bijection `(Fin ℓ → Bool) ≃ ZMod (2 ^ ℓ)` via little-endian binary representation. -/
def bitsEquivZMod (ℓ : ℕ) : (Fin ℓ → Bool) ≃ ZMod (2 ^ ℓ) where
  toFun := fun b => (bitsToNat b : ZMod (2 ^ ℓ))
  invFun := fun a r => Nat.testBit a.val r.val
  left_inv := fun b => by
    have : NeZero (2 ^ ℓ) := ⟨by positivity⟩
    funext r
    dsimp only
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (bitsToNat_lt b)]
    exact testBit_bitsToNat b r
  right_inv := fun a => by
    have : NeZero (2 ^ ℓ) := ⟨by positivity⟩
    have ha : a.val < 2 ^ ℓ := ZMod.val_lt a
    dsimp only
    rw [bitsToNat_testBit ha, ZMod.natCast_zmod_val]

end AlphabetPoly

/-! ## Section 3: Quadratic-Form Spectral Norm, Block-Pinching, & Boolean Sign-Conjugation -/

section SpectralNorm

/-- Bilinear operator-norm bound `BilinBound M B`: `0 ≤ B` and for all real vectors `a : X → ℝ`
and `b : Y → ℝ`, `|aᵀ M b| ≤ B · ‖a‖₂ · ‖b‖₂`. -/
def BilinBound {X Y : Type*} [Fintype X] [Fintype Y] (M : X → Y → ℝ) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ (a : X → ℝ) (b : Y → ℝ),
    |∑ x, ∑ y, a x * M x y * b y| ≤
      B * Real.sqrt (∑ x, a x ^ 2) * Real.sqrt (∑ y, b y ^ 2)

/-- Elementary `sqrt`-form Cauchy–Schwarz inequality on finite sums of nonnegative reals. -/
theorem sum_sqrt_mul_sqrt_le {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i) :
    ∑ i ∈ s, Real.sqrt (f i) * Real.sqrt (g i) ≤
      Real.sqrt (∑ i ∈ s, f i) * Real.sqrt (∑ i ∈ s, g i) := by
  have h1 : (∑ i ∈ s, Real.sqrt (f i) * Real.sqrt (g i)) ^ 2 ≤
      (∑ i ∈ s, Real.sqrt (f i) ^ 2) * (∑ i ∈ s, Real.sqrt (g i) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (f i)) (fun i => Real.sqrt (g i))
  have hf' : ∑ i ∈ s, Real.sqrt (f i) ^ 2 = ∑ i ∈ s, f i :=
    Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hf i hi)
  have hg' : ∑ i ∈ s, Real.sqrt (g i) ^ 2 = ∑ i ∈ s, g i :=
    Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hg i hi)
  rw [hf', hg'] at h1
  have hsum_f : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg hf
  have hsum_g : 0 ≤ ∑ i ∈ s, g i := Finset.sum_nonneg hg
  have hlhs_nn : 0 ≤ ∑ i ∈ s, Real.sqrt (f i) * Real.sqrt (g i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hrhs_nn : 0 ≤ Real.sqrt (∑ i ∈ s, f i) * Real.sqrt (∑ i ∈ s, g i) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsq : (∑ i ∈ s, Real.sqrt (f i) * Real.sqrt (g i)) ^ 2 ≤
      (Real.sqrt (∑ i ∈ s, f i) * Real.sqrt (∑ i ∈ s, g i)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hsum_f, Real.sq_sqrt hsum_g]
    exact h1
  nlinarith

/-- Every finite real matrix satisfies `BilinBound` with its Frobenius norm
`√(∑_x ∑_y M(x, y)^2)`. -/
theorem bilinBound_frobenius {X Y : Type*} [Fintype X] [Fintype Y] (M : X → Y → ℝ) :
    BilinBound M (Real.sqrt (∑ x, ∑ y, M x y ^ 2)) := by
  refine ⟨Real.sqrt_nonneg _, fun a b => ?_⟩
  have hcs1 : (∑ x, ∑ y, a x * M x y * b y) ^ 2 ≤
      (∑ x, a x ^ 2) * (∑ x, (∑ y, M x y * b y) ^ 2) := by
    have hrew : ∑ x, ∑ y, a x * M x y * b y = ∑ x, a x * (∑ y, M x y * b y) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [hrew]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a (fun x => ∑ y, M x y * b y)
  have hcs2 : ∀ x : X, (∑ y, M x y * b y) ^ 2 ≤ (∑ y, M x y ^ 2) * (∑ y, b y ^ 2) :=
    fun x => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun y => M x y) b
  have hsum2 : ∑ x, (∑ y, M x y * b y) ^ 2 ≤ (∑ x, ∑ y, M x y ^ 2) * (∑ y, b y ^ 2) := by
    calc ∑ x, (∑ y, M x y * b y) ^ 2
        ≤ ∑ x, (∑ y, M x y ^ 2) * (∑ y, b y ^ 2) := Finset.sum_le_sum fun x _ => hcs2 x
      _ = (∑ x, ∑ y, M x y ^ 2) * (∑ y, b y ^ 2) := by rw [← Finset.sum_mul]
  have htot : (∑ x, ∑ y, a x * M x y * b y) ^ 2 ≤
      (Real.sqrt (∑ x, ∑ y, M x y ^ 2) * Real.sqrt (∑ x, a x ^ 2) *
        Real.sqrt (∑ y, b y ^ 2)) ^ 2 := by
    have ha_nn : 0 ≤ ∑ x, a x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hb_nn : 0 ≤ ∑ y, b y ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hM_nn : 0 ≤ ∑ x, ∑ y, M x y ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [mul_pow, mul_pow, Real.sq_sqrt hM_nn, Real.sq_sqrt ha_nn, Real.sq_sqrt hb_nn]
    have hmul := mul_le_mul_of_nonneg_left hsum2 ha_nn
    linarith [hcs1, hmul]
  have hrhs_nn : 0 ≤ Real.sqrt (∑ x, ∑ y, M x y ^ 2) * Real.sqrt (∑ x, a x ^ 2) *
      Real.sqrt (∑ y, b y ^ 2) :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have habs_sq : |∑ x, ∑ y, a x * M x y * b y| ^ 2 ≤
      (Real.sqrt (∑ x, ∑ y, M x y ^ 2) * Real.sqrt (∑ x, a x ^ 2) *
        Real.sqrt (∑ y, b y ^ 2)) ^ 2 := by
    rw [sq_abs]; exact htot
  nlinarith [abs_nonneg (∑ x, ∑ y, a x * M x y * b y)]

/-- Quadratic-form real spectral norm `opNormQuad M := inf { B ≥ 0 | ∀ a b, |aᵀ M b| ≤ B ‖a‖ ‖b‖ }`.
Avoids SVD and compactness completely while satisfying the exact spectral-norm algebra. -/
noncomputable def opNormQuad {X Y : Type*} [Fintype X] [Fintype Y] (M : X → Y → ℝ) : ℝ :=
  sInf {B : ℝ | BilinBound M B}

/-- The set of valid bilinear bounds for `M` is nonempty. -/
theorem bilinBound_set_nonempty {X Y : Type*} [Fintype X] [Fintype Y] (M : X → Y → ℝ) :
    {B : ℝ | BilinBound M B}.Nonempty :=
  ⟨_, bilinBound_frobenius M⟩

/-- The set of valid bilinear bounds for `M` is bounded below by `0`. -/
theorem bilinBound_set_bddBelow {X Y : Type*} [Fintype X] [Fintype Y] (M : X → Y → ℝ) :
    BddBelow {B : ℝ | BilinBound M B} :=
  ⟨0, fun _ hB => hB.1⟩

/-- `opNormQuad M` is always nonnegative. -/
theorem opNormQuad_nonneg {X Y : Type*} [Fintype X] [Fintype Y] (M : X → Y → ℝ) :
    0 ≤ opNormQuad M :=
  Real.sInf_nonneg fun _ hB => hB.1

/-- `opNormQuad M` is itself a valid bilinear bound (`BilinBound M (opNormQuad M)`). -/
theorem bilinBound_opNormQuad {X Y : Type*} [Fintype X] [Fintype Y] (M : X → Y → ℝ) :
    BilinBound M (opNormQuad M) := by
  refine ⟨opNormQuad_nonneg M, fun a b => ?_⟩
  set R : ℝ := Real.sqrt (∑ x, a x ^ 2) * Real.sqrt (∑ y, b y ^ 2) with hR
  have hR_nn : 0 ≤ R := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  by_cases hR0 : R = 0
  · have hzero : ∑ x, ∑ y, a x * M x y * b y = 0 := by
      rcases mul_eq_zero.mp hR0 with ha | hb
      · have hsq : ∑ x, a x ^ 2 = 0 := by
          have ha_nn : 0 ≤ ∑ x, a x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
          have := congrArg (· ^ 2) ha
          simpa [Real.sq_sqrt ha_nn] using this
        have ha0 : ∀ x, a x = 0 := fun x => by
          have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (a i))).mp hsq x
            (Finset.mem_univ x)
          exact sq_eq_zero_iff.mp this
        exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by simp [ha0 x]
      · have hsq : ∑ y, b y ^ 2 = 0 := by
          have hb_nn : 0 ≤ ∑ y, b y ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
          have := congrArg (· ^ 2) hb
          simpa [Real.sq_sqrt hb_nn] using this
        have hb0 : ∀ y, b y = 0 := fun y => by
          have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (b i))).mp hsq y
            (Finset.mem_univ y)
          exact sq_eq_zero_iff.mp this
        exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by simp [hb0 y]
    rw [hzero, abs_zero, mul_assoc, ← hR, hR0, mul_zero]
  · have hR_pos : 0 < R := lt_of_le_of_ne hR_nn (Ne.symm hR0)
    have hdiv : |∑ x, ∑ y, a x * M x y * b y| / R ≤ opNormQuad M := by
      refine le_csInf (bilinBound_set_nonempty M) fun B hB => ?_
      rw [div_le_iff₀ hR_pos]
      have := hB.2 a b
      rwa [mul_assoc, ← hR] at this
    rw [mul_assoc, ← hR]
    exact (div_le_iff₀ hR_pos).mp hdiv

/-- `opNormQuad M ≤ B` holds if and only if `BilinBound M B`. -/
theorem opNormQuad_le_iff {X Y : Type*} [Fintype X] [Fintype Y] (M : X → Y → ℝ) {B : ℝ} :
    opNormQuad M ≤ B ↔ BilinBound M B := by
  constructor
  · intro hle
    have h0 := bilinBound_opNormQuad M
    refine ⟨h0.1.trans hle, fun a b => (h0.2 a b).trans ?_⟩
    have hnn : 0 ≤ Real.sqrt (∑ x, a x ^ 2) * Real.sqrt (∑ y, b y ^ 2) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    calc opNormQuad M * Real.sqrt (∑ x, a x ^ 2) * Real.sqrt (∑ y, b y ^ 2)
        = opNormQuad M * (Real.sqrt (∑ x, a x ^ 2) * Real.sqrt (∑ y, b y ^ 2)) := by ring
      _ ≤ B * (Real.sqrt (∑ x, a x ^ 2) * Real.sqrt (∑ y, b y ^ 2)) :=
          mul_le_mul_of_nonneg_right hle hnn
      _ = B * Real.sqrt (∑ x, a x ^ 2) * Real.sqrt (∑ y, b y ^ 2) := by ring
  · intro hB
    exact csInf_le (bilinBound_set_bddBelow M) hB

/-- Bilinear bound instantiated with `opNormQuad M`. -/
theorem abs_bilin_le_opNormQuad {X Y : Type*} [Fintype X] [Fintype Y] (M : X → Y → ℝ)
    (a : X → ℝ) (b : Y → ℝ) :
    |∑ x, ∑ y, a x * M x y * b y| ≤
      opNormQuad M * Real.sqrt (∑ x, a x ^ 2) * Real.sqrt (∑ y, b y ^ 2) :=
  (bilinBound_opNormQuad M).2 a b

/-- Every pair of unit vectors lower-bounds `opNormQuad M`: `|uᵀ M v| ≤ opNormQuad M`. -/
theorem abs_bilin_le_opNormQuad_of_unit {X Y : Type*} [Fintype X] [Fintype Y] (M : X → Y → ℝ)
    {u : X → ℝ} {v : Y → ℝ} (hu : ∑ x, u x ^ 2 = 1) (hv : ∑ y, v y ^ 2 = 1) :
    |∑ x, ∑ y, u x * M x y * v y| ≤ opNormQuad M := by
  have h := abs_bilin_le_opNormQuad M u v
  rw [hu, hv, Real.sqrt_one, mul_one, mul_one] at h
  exact h

/-- Operator-norm bound from the `ℓ₂`-action inequality `‖M b‖₂² ≤ B² ‖b‖₂²`. -/
theorem opNormQuad_le_of_mulVec_sq {X Y : Type*} [Fintype X] [Fintype Y] {M : X → Y → ℝ} {B : ℝ}
    (hB : 0 ≤ B)
    (hmul : ∀ b : Y → ℝ, ∑ x, (∑ y, M x y * b y) ^ 2 ≤ B ^ 2 * ∑ y, b y ^ 2) :
    opNormQuad M ≤ B := by
  rw [opNormQuad_le_iff]
  refine ⟨hB, fun a b => ?_⟩
  have hrew : ∑ x, ∑ y, a x * M x y * b y = ∑ x, a x * (∑ y, M x y * b y) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hcs : (∑ x, ∑ y, a x * M x y * b y) ^ 2 ≤
      (∑ x, a x ^ 2) * (∑ x, (∑ y, M x y * b y) ^ 2) := by
    rw [hrew]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a (fun x => ∑ y, M x y * b y)
  have ha_nn : 0 ≤ ∑ x, a x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb_nn : 0 ≤ ∑ y, b y ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq : |∑ x, ∑ y, a x * M x y * b y| ^ 2 ≤
      (B * Real.sqrt (∑ x, a x ^ 2) * Real.sqrt (∑ y, b y ^ 2)) ^ 2 := by
    rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt ha_nn, Real.sq_sqrt hb_nn]
    have h1 := mul_le_mul_of_nonneg_left (hmul b) ha_nn
    linarith [hcs, h1]
  have hrhs_nn : 0 ≤ B * Real.sqrt (∑ x, a x ^ 2) * Real.sqrt (∑ y, b y ^ 2) :=
    mul_nonneg (mul_nonneg hB (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  nlinarith [abs_nonneg (∑ x, ∑ y, a x * M x y * b y)]

/-- `opNormQuad` respects pointwise equality of matrices. -/
theorem opNormQuad_congr {X Y : Type*} [Fintype X] [Fintype Y] {M N : X → Y → ℝ}
    (h : ∀ x y, M x y = N x y) : opNormQuad M = opNormQuad N := by
  have heq : M = N := funext fun x => funext fun y => h x y
  rw [heq]

/-- Triangle inequality for `opNormQuad` on sums. -/
theorem opNormQuad_add_le {X Y : Type*} [Fintype X] [Fintype Y] (M N : X → Y → ℝ) :
    opNormQuad (fun x y => M x y + N x y) ≤ opNormQuad M + opNormQuad N := by
  rw [opNormQuad_le_iff]
  refine ⟨add_nonneg (opNormQuad_nonneg M) (opNormQuad_nonneg N), fun a b => ?_⟩
  have hsplit : ∑ x, ∑ y, a x * (M x y + N x y) * b y =
      (∑ x, ∑ y, a x * M x y * b y) + (∑ x, ∑ y, a x * N x y * b y) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [hsplit]
  calc |(∑ x, ∑ y, a x * M x y * b y) + (∑ x, ∑ y, a x * N x y * b y)|
      ≤ |∑ x, ∑ y, a x * M x y * b y| + |∑ x, ∑ y, a x * N x y * b y| := abs_add_le _ _
    _ ≤ opNormQuad M * Real.sqrt (∑ x, a x ^ 2) * Real.sqrt (∑ y, b y ^ 2) +
          opNormQuad N * Real.sqrt (∑ x, a x ^ 2) * Real.sqrt (∑ y, b y ^ 2) :=
        add_le_add (abs_bilin_le_opNormQuad M a b) (abs_bilin_le_opNormQuad N a b)
    _ = (opNormQuad M + opNormQuad N) * Real.sqrt (∑ x, a x ^ 2) *
          Real.sqrt (∑ y, b y ^ 2) := by ring

/-- Negation preserves `opNormQuad`. -/
theorem opNormQuad_neg {X Y : Type*} [Fintype X] [Fintype Y] (M : X → Y → ℝ) :
    opNormQuad (fun x y => -M x y) = opNormQuad M := by
  apply le_antisymm
  · rw [opNormQuad_le_iff]
    refine ⟨opNormQuad_nonneg M, fun a b => ?_⟩
    have hrew : ∑ x, ∑ y, a x * (-M x y) * b y = -(∑ x, ∑ y, a x * M x y * b y) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [hrew, abs_neg]
    exact abs_bilin_le_opNormQuad M a b
  · rw [opNormQuad_le_iff]
    refine ⟨opNormQuad_nonneg _, fun a b => ?_⟩
    have hrew : ∑ x, ∑ y, a x * M x y * b y = -(∑ x, ∑ y, a x * (-M x y) * b y) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [hrew, abs_neg]
    exact abs_bilin_le_opNormQuad (fun x y => -M x y) a b

/-- Triangle inequality for `opNormQuad` on differences. -/
theorem opNormQuad_sub_le {X Y : Type*} [Fintype X] [Fintype Y] (M N : X → Y → ℝ) :
    opNormQuad (fun x y => M x y - N x y) ≤ opNormQuad M + opNormQuad N := by
  have h := opNormQuad_add_le M (fun x y => -N x y)
  rw [opNormQuad_neg] at h
  exact (opNormQuad_congr fun x y => sub_eq_add_neg (M x y) (N x y)).le.trans h

/-- Scaling a matrix by `c : ℝ` scales `opNormQuad` by `|c|`. -/
theorem opNormQuad_const_mul {X Y : Type*} [Fintype X] [Fintype Y] (c : ℝ) (M : X → Y → ℝ) :
    opNormQuad (fun x y => c * M x y) ≤ |c| * opNormQuad M := by
  rw [opNormQuad_le_iff]
  refine ⟨mul_nonneg (abs_nonneg c) (opNormQuad_nonneg M), fun a b => ?_⟩
  have hrew : ∑ x, ∑ y, a x * (c * M x y) * b y = c * ∑ x, ∑ y, a x * M x y * b y := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [hrew, abs_mul]
  calc |c| * |∑ x, ∑ y, a x * M x y * b y|
      ≤ |c| * (opNormQuad M * Real.sqrt (∑ x, a x ^ 2) * Real.sqrt (∑ y, b y ^ 2)) :=
        mul_le_mul_of_nonneg_left (abs_bilin_le_opNormQuad M a b) (abs_nonneg c)
    _ = |c| * opNormQuad M * Real.sqrt (∑ x, a x ^ 2) * Real.sqrt (∑ y, b y ^ 2) := by ring

/-- Restricting a matrix along injective row/column maps never increases `opNormQuad`. -/
theorem opNormQuad_submatrix_le {X Y X' Y' : Type*}
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] [DecidableEq X] [DecidableEq Y]
    (M : X → Y → ℝ) {fx : X' → X} {fy : Y' → Y}
    (hfx : Function.Injective fx) (hfy : Function.Injective fy) :
    opNormQuad (fun x' y' => M (fx x') (fy y')) ≤ opNormQuad M := by
  rw [opNormQuad_le_iff]
  refine ⟨opNormQuad_nonneg M, fun a b => ?_⟩
  let a' : X → ℝ := fun x => ∑ x' : X', if fx x' = x then a x' else 0
  let b' : Y → ℝ := fun y => ∑ y' : Y', if fy y' = y then b y' else 0
  have ha'_eq : ∀ x' : X', a' (fx x') = a x' := fun x' => by
    dsimp only [a']
    rw [Finset.sum_eq_single x']
    · simp
    · intro z _ hz; simp [hfx.ne hz]
    · simp
  have hb'_eq : ∀ y' : Y', b' (fy y') = b y' := fun y' => by
    dsimp only [b']
    rw [Finset.sum_eq_single y']
    · simp
    · intro z _ hz; simp [hfy.ne hz]
    · simp
  have ha'_sq : ∑ x : X, a' x ^ 2 = ∑ x' : X', a x' ^ 2 := by
    have hterm : ∀ x : X, a' x ^ 2 = ∑ x' : X', if fx x' = x then a x' ^ 2 else 0 := fun x => by
      by_cases hex : ∃ x' : X', fx x' = x
      · obtain ⟨x', rfl⟩ := hex
        rw [ha'_eq x', Finset.sum_eq_single x']
        · simp
        · intro z _ hz; simp [hfx.ne hz]
        · simp
      · push Not at hex
        have h0 : a' x = 0 := Finset.sum_eq_zero fun z _ => by simp [hex z]
        rw [h0, zero_pow two_ne_zero]
        exact (Finset.sum_eq_zero fun z _ => by simp [hex z]).symm
    simp_rw [hterm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x' _ => by simp
  have hb'_sq : ∑ y : Y, b' y ^ 2 = ∑ y' : Y', b y' ^ 2 := by
    have hterm : ∀ y : Y, b' y ^ 2 = ∑ y' : Y', if fy y' = y then b y' ^ 2 else 0 := fun y => by
      by_cases hex : ∃ y' : Y', fy y' = y
      · obtain ⟨y', rfl⟩ := hex
        rw [hb'_eq y', Finset.sum_eq_single y']
        · simp
        · intro z _ hz; simp [hfy.ne hz]
        · simp
      · push Not at hex
        have h0 : b' y = 0 := Finset.sum_eq_zero fun z _ => by simp [hex z]
        rw [h0, zero_pow two_ne_zero]
        exact (Finset.sum_eq_zero fun z _ => by simp [hex z]).symm
    simp_rw [hterm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y' _ => by simp
  have hbilin : ∑ x : X, ∑ y : Y, a' x * M x y * b' y =
      ∑ x' : X', ∑ y' : Y', a x' * M (fx x') (fy y') * b y' := by
    have h1 : ∀ x : X, ∑ y : Y, a' x * M x y * b' y =
        ∑ x' : X', ∑ y' : Y', (if fx x' = x then a x' else 0) * M x (fy y') * b y' := fun x => by
      have hy : ∀ y : Y, a' x * M x y * b' y =
          ∑ y' : Y', if fy y' = y then a' x * M x (fy y') * b y' else 0 := fun y => by
        dsimp only [b']
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y' _ => ?_
        split_ifs with h
        · rw [h]
        · ring
      simp_rw [hy]
      rw [Finset.sum_comm]
      have hy2 : ∀ y' : Y', (∑ y : Y, if fy y' = y then a' x * M x (fy y') * b y' else 0) =
          a' x * M x (fy y') * b y' := fun y' => by simp
      simp_rw [hy2]
      dsimp only [a']
      conv_lhs =>
        arg 2; ext y'
        rw [Finset.sum_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y' _ => ?_
    rw [Finset.sum_eq_single (fx x')]
    · simp
    · intro x _ hx; simp [Ne.symm hx]
    · simp
  rw [← hbilin, ← ha'_sq, ← hb'_sq]
  exact abs_bilin_le_opNormQuad M a' b'

/-- Reindexing rows and columns by equivalences preserves `opNormQuad` exactly. -/
theorem opNormQuad_equiv {X Y X' Y' : Type*}
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y']
    [DecidableEq X] [DecidableEq Y] [DecidableEq X'] [DecidableEq Y']
    (M : X → Y → ℝ) (ex : X' ≃ X) (ey : Y' ≃ Y) :
    opNormQuad (fun x' y' => M (ex x') (ey y')) = opNormQuad M := by
  apply le_antisymm
  · exact opNormQuad_submatrix_le M ex.injective ey.injective
  · have h := opNormQuad_submatrix_le (fun x' y' => M (ex x') (ey y'))
      ex.symm.injective ey.symm.injective
    refine le_trans (le_of_eq ?_) h
    exact opNormQuad_congr fun x y => by simp

/-- Conjugating a real matrix by `±1` diagonal sign vectors preserves `opNormQuad`. -/
theorem opNormQuad_diagSign {X Y : Type*} [Fintype X] [Fintype Y] (M : X → Y → ℝ)
    (sx : X → ℝ) (sy : Y → ℝ) (hsx : ∀ x, sx x ^ 2 = 1) (hsy : ∀ y, sy y ^ 2 = 1) :
    opNormQuad (fun x y => sx x * M x y * sy y) ≤ opNormQuad M := by
  rw [opNormQuad_le_iff]
  refine ⟨opNormQuad_nonneg M, fun a b => ?_⟩
  have hrew : ∑ x, ∑ y, a x * (sx x * M x y * sy y) * b y =
      ∑ x, ∑ y, (a x * sx x) * M x y * (sy y * b y) :=
    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have ha : ∑ x, (a x * sx x) ^ 2 = ∑ x, a x ^ 2 :=
    Finset.sum_congr rfl fun x _ => by rw [mul_pow, hsx x, mul_one]
  have hb : ∑ y, (sy y * b y) ^ 2 = ∑ y, b y ^ 2 :=
    Finset.sum_congr rfl fun y _ => by rw [mul_pow, hsy y, one_mul]
  rw [hrew]
  calc |∑ x, ∑ y, (a x * sx x) * M x y * (sy y * b y)|
      ≤ opNormQuad M * Real.sqrt (∑ x, (a x * sx x) ^ 2) *
          Real.sqrt (∑ y, (sy y * b y) ^ 2) := abs_bilin_le_opNormQuad M _ _
    _ = opNormQuad M * Real.sqrt (∑ x, a x ^ 2) * Real.sqrt (∑ y, b y ^ 2) := by rw [ha, hb]

/-- Bridge to `PNP.QuantumSpanProgramDualityCore.QuadBound`: every square matrix with
`opNormQuad M ≤ B` satisfies `QuadBound M B`. -/
theorem quadBound_of_opNormQuad_le {X : Type*} [Fintype X] {M : X → X → ℝ} {B : ℝ}
    (hM : opNormQuad M ≤ B) : QuadBound M B := by
  intro z
  have hB := (opNormQuad_le_iff M).mp hM
  have hz_nn : 0 ≤ ∑ x, z x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc ∑ x, ∑ y, z x * M x y * z y
      ≤ |∑ x, ∑ y, z x * M x y * z y| := le_abs_self _
    _ ≤ B * Real.sqrt (∑ x, z x ^ 2) * Real.sqrt (∑ x, z x ^ 2) := hB.2 z z
    _ = B * (Real.sqrt (∑ x, z x ^ 2) * Real.sqrt (∑ x, z x ^ 2)) := by ring
    _ = B * ∑ x, z x ^ 2 := by rw [Real.mul_self_sqrt hz_nn]

/-! ### Block-Pinching (`‖Δ_j ∘ Γ‖ ≤ 2 ‖Γ_j‖`) and Boolean Sign-Conjugation (`[AB23-E3]`) -/

/-- Entrywise inequality mask `Δ ∘ M`: keeps entries with `px x ≠ py y`, zeros out `px x = py y`. -/
def deltaMask {X Y α : Type*} [DecidableEq α] (px : X → α) (py : Y → α)
    (M : X → Y → ℝ) : X → Y → ℝ :=
  fun x y => if px x ≠ py y then M x y else 0

/-- Entrywise equality block-pinching mask `M - (Δ ∘ M)`: keeps entries with `px x = py y`. -/
def pinchMask {X Y α : Type*} [DecidableEq α] (px : X → α) (py : Y → α)
    (M : X → Y → ℝ) : X → Y → ℝ :=
  fun x y => if px x = py y then M x y else 0

/-- Decomposition `Δ ∘ M = M - pinchMask M`. -/
theorem deltaMask_eq_sub_pinchMask {X Y α : Type*} [DecidableEq α] (px : X → α) (py : Y → α)
    (M : X → Y → ℝ) (x : X) (y : Y) :
    deltaMask px py M x y = M x y - pinchMask px py M x y := by
  unfold deltaMask pinchMask
  by_cases h : px x = py y <;> simp [h]

/-- Block-pinching along any partition `(px, py)` never increases `opNormQuad`. -/
theorem opNormQuad_pinchMask_le {X Y α : Type*} [Fintype X] [Fintype Y] [Fintype α]
    [DecidableEq α] (px : X → α) (py : Y → α) (M : X → Y → ℝ) :
    opNormQuad (pinchMask px py M) ≤ opNormQuad M := by
  rw [opNormQuad_le_iff]
  refine ⟨opNormQuad_nonneg M, fun a b => ?_⟩
  let aPart : α → X → ℝ := fun c x => if px x = c then a x else 0
  let bPart : α → Y → ℝ := fun c y => if py y = c then b y else 0
  have hsplit : ∑ x, ∑ y, a x * pinchMask px py M x y * b y =
      ∑ c : α, ∑ x, ∑ y, aPart c x * M x y * bPart c y := by
    have hent : ∀ x y, a x * pinchMask px py M x y * b y =
        ∑ c : α, aPart c x * M x y * bPart c y := fun x y => by
      dsimp only [aPart, bPart, pinchMask]
      rw [Finset.sum_eq_single (px x)]
      · by_cases h : px x = py y
        · simp [h]
        · simp [h, Ne.symm h]
      · intro c _ hc; simp [Ne.symm hc]
      · simp
    simp_rw [hent]
    rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
  have ha_tot : ∑ c : α, ∑ x, aPart c x ^ 2 = ∑ x, a x ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [aPart]
    rw [Finset.sum_eq_single (px x)]
    · simp
    · intro c _ hc; simp [Ne.symm hc]
    · simp
  have hb_tot : ∑ c : α, ∑ y, bPart c y ^ 2 = ∑ y, b y ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    dsimp only [bPart]
    rw [Finset.sum_eq_single (py y)]
    · simp
    · intro c _ hc; simp [Ne.symm hc]
    · simp
  rw [hsplit]
  calc |∑ c : α, ∑ x, ∑ y, aPart c x * M x y * bPart c y|
      ≤ ∑ c : α, |∑ x, ∑ y, aPart c x * M x y * bPart c y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ c : α, opNormQuad M * Real.sqrt (∑ x, aPart c x ^ 2) *
          Real.sqrt (∑ y, bPart c y ^ 2) :=
        Finset.sum_le_sum fun c _ => abs_bilin_le_opNormQuad M (aPart c) (bPart c)
    _ = opNormQuad M * ∑ c : α, Real.sqrt (∑ x, aPart c x ^ 2) *
          Real.sqrt (∑ y, bPart c y ^ 2) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => by ring
    _ ≤ opNormQuad M * (Real.sqrt (∑ c : α, ∑ x, aPart c x ^ 2) *
          Real.sqrt (∑ c : α, ∑ y, bPart c y ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (sum_sqrt_mul_sqrt_le Finset.univ
            (fun c _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (fun c _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
          (opNormQuad_nonneg M)
    _ = opNormQuad M * Real.sqrt (∑ x, a x ^ 2) * Real.sqrt (∑ y, b y ^ 2) := by
        rw [ha_tot, hb_tot]; ring

/-- **Three-line block-pinching bound (`AB '23` §2.2):** whenever `Δ_j ∘ Γ = Δ_j ∘ Γ_j`,
`opNormQuad (Δ_j ∘ Γ) ≤ 2 · opNormQuad Γ_j`. -/
theorem opNormQuad_delta_le_two_mul {X Y α : Type*} [Fintype X] [Fintype Y] [Fintype α]
    [DecidableEq α] (px : X → α) (py : Y → α) (Γ Γ_j : X → Y → ℝ)
    (hagree : ∀ x y, px x ≠ py y → Γ x y = Γ_j x y) :
    opNormQuad (deltaMask px py Γ) ≤ 2 * opNormQuad Γ_j := by
  have heq : deltaMask px py Γ = fun x y => Γ_j x y - pinchMask px py Γ_j x y := by
    funext x y
    rw [← deltaMask_eq_sub_pinchMask]
    unfold deltaMask
    by_cases h : px x ≠ py y
    · simp [h, hagree x y h]
    · simp [h]
  rw [heq]
  calc opNormQuad (fun x y => Γ_j x y - pinchMask px py Γ_j x y)
      ≤ opNormQuad Γ_j + opNormQuad (pinchMask px py Γ_j) := opNormQuad_sub_le _ _
    _ ≤ opNormQuad Γ_j + opNormQuad Γ_j := add_le_add le_rfl (opNormQuad_pinchMask_le px py Γ_j)
    _ = 2 * opNormQuad Γ_j := by ring

/-- **Zero-loss Boolean bit-mask sign-conjugation bound:** for any bit predicate `bit : α → Bool`,
`Δ̃_{bit} ∘ M = (1/2)(Δ ∘ M) - (1/2) D_X (Δ ∘ M) D_Y` with `±1` diagonal signs, hence
`opNormQuad (Δ̃_{bit} ∘ M) ≤ opNormQuad (Δ ∘ M)` with zero `log |α|` loss. -/
theorem opNormQuad_boolBit_le_symbol {X Y α : Type*} [Fintype X] [Fintype Y] [DecidableEq α]
    (px : X → α) (py : Y → α) (bit : α → Bool) (M : X → Y → ℝ) :
    opNormQuad (deltaMask (fun x => bit (px x)) (fun y => bit (py y)) M) ≤
      opNormQuad (deltaMask px py M) := by
  let sx : X → ℝ := fun x => if bit (px x) then -1 else 1
  let sy : Y → ℝ := fun y => if bit (py y) then -1 else 1
  have hsx : ∀ x, sx x ^ 2 = 1 := fun x => by dsimp only [sx]; cases bit (px x) <;> norm_num
  have hsy : ∀ y, sy y ^ 2 = 1 := fun y => by dsimp only [sy]; cases bit (py y) <;> norm_num
  have hdecomp : deltaMask (fun x => bit (px x)) (fun y => bit (py y)) M =
      fun x y => (1 / 2 : ℝ) * deltaMask px py M x y -
        (1 / 2 : ℝ) * (sx x * deltaMask px py M x y * sy y) := by
    funext x y
    unfold deltaMask
    dsimp only [sx, sy]
    by_cases h1 : bit (px x) = true <;> by_cases h2 : bit (py y) = true
    · simp [h1, h2]; split_ifs <;> ring
    · have hne : px x ≠ py y := fun h => h2 (by rw [← h, h1])
      simp [h1, h2, hne]; ring
    · have hne : px x ≠ py y := fun h => h1 (by rw [h, h2])
      simp [h1, h2, hne]; ring
    · simp [h1, h2]
  rw [hdecomp]
  have h1 := opNormQuad_sub_le (fun x y => (1 / 2 : ℝ) * deltaMask px py M x y)
    (fun x y => (1 / 2 : ℝ) * (sx x * deltaMask px py M x y * sy y))
  have h2 := opNormQuad_const_mul (1 / 2 : ℝ) (deltaMask px py M)
  have h3 := opNormQuad_const_mul (1 / 2 : ℝ) (fun x y => sx x * deltaMask px py M x y * sy y)
  have h4 := opNormQuad_diagSign (deltaMask px py M) sx sy hsx hsy
  have hhalf : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
  rw [hhalf] at h2 h3
  linarith

end SpectralNorm

/-! ## Section 4: Self-Contained Høyer–Lee–Špalek Spectral Negative-Weight Adversary Lower Bound -/

section SpectralAdversary

/-- Real part of the complex inner product `⟨a, b⟩_ℝ := ∑_s Re (conj (a s) · b s)`. -/
def realInner {ι : Type*} [Fintype ι] (a b : ι → ℂ) : ℝ :=
  ∑ s : ι, (star (a s) * b s).re

/-- Explicit real/imaginary bilinear expansion of `realInner`. -/
theorem realInner_eq_re_add_im {ι : Type*} [Fintype ι] (a b : ι → ℂ) :
    realInner a b = ∑ s : ι, ((a s).re * (b s).re + (a s).im * (b s).im) := by
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- `realInner v v` equals the squared Euclidean norm `∑ s, Complex.normSq (v s)`. -/
theorem realInner_self {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    realInner v v = ∑ s : ι, Complex.normSq (v s) := by
  rw [realInner_eq_re_add_im]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Complex.normSq_apply]

/-- Unitary matrices preserve `realInner`. -/
theorem realInner_unitary_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℂ} (hW : W ∈ Matrix.unitaryGroup ι ℂ) (a b : ι → ℂ) :
    realInner (W.mulVec a) (W.mulVec b) = realInner a b := by
  have h1 : star W * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hW
  have hdot : star (W.mulVec a) ⬝ᵥ (W.mulVec b) = star a ⬝ᵥ b := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      ← Matrix.star_eq_conjTranspose, h1, Matrix.one_mulVec]
  have hre := congrArg Complex.re hdot
  simpa only [dotProduct, Complex.re_sum, realInner, Pi.star_apply] using hre

/-- Elementary algebraic bound `√(a b) + √((1 - a)(1 - b)) ≤ 2 √(ε (1 - ε))` for
`0 ≤ ε ≤ 1/2`, `1 - ε ≤ a ≤ 1`, and `0 ≤ b ≤ ε`. -/
theorem sqrt_error_overlap_le {ε a b : ℝ} (hε0 : 0 ≤ ε) (hεhalf : ε ≤ 1 / 2)
    (ha1 : 1 - ε ≤ a) (ha2 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ ε) :
    Real.sqrt (a * b) + Real.sqrt ((1 - a) * (1 - b)) ≤ 2 * Real.sqrt (ε * (1 - ε)) := by
  set r : ℝ := 1 - a
  have hr0 : 0 ≤ r := by linarith
  have hr1 : r ≤ ε := by linarith
  have ha_nn : 0 ≤ a := by linarith
  have hb_c_nn : 0 ≤ 1 - b := by linarith
  have hεc_nn : 0 ≤ 1 - ε := by linarith
  have hlin : a * b + r * (1 - b) ≤ 2 * (ε * (1 - ε)) := by
    have hdiff : 2 * (ε * (1 - ε)) - (a * b + r * (1 - b)) =
        (ε - r) * (1 - 2 * b) + (ε - b) * (1 - 2 * ε) := by
      dsimp only [r]; ring
    have h1 : 0 ≤ (ε - r) * (1 - 2 * b) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ (ε - b) * (1 - 2 * ε) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hprod1 : a * r ≤ ε * (1 - ε) := by
    have hdiff : ε * (1 - ε) - a * r = (ε - r) * (1 - ε - r) := by
      dsimp only [r]; ring
    have hnn : 0 ≤ (ε - r) * (1 - ε - r) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hprod2 : b * (1 - b) ≤ ε * (1 - ε) := by
    have hdiff : ε * (1 - ε) - b * (1 - b) = (ε - b) * (1 - ε - b) := by ring
    have hnn : 0 ≤ (ε - b) * (1 - ε - b) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hcross : Real.sqrt (a * b) * Real.sqrt (r * (1 - b)) ≤ ε * (1 - ε) := by
    rw [← Real.sqrt_mul (mul_nonneg ha_nn hb0)]
    have hmul : (a * b) * (r * (1 - b)) ≤ (ε * (1 - ε)) ^ 2 := by
      calc (a * b) * (r * (1 - b)) = (a * r) * (b * (1 - b)) := by ring
        _ ≤ (ε * (1 - ε)) * (ε * (1 - ε)) :=
            mul_le_mul hprod1 hprod2 (mul_nonneg hb0 hb_c_nn) (mul_nonneg hε0 hεc_nn)
        _ = (ε * (1 - ε)) ^ 2 := by ring
    calc Real.sqrt ((a * b) * (r * (1 - b)))
        ≤ Real.sqrt ((ε * (1 - ε)) ^ 2) := Real.sqrt_le_sqrt hmul
      _ = ε * (1 - ε) := Real.sqrt_sq (mul_nonneg hε0 hεc_nn)
  have hsq : (Real.sqrt (a * b) + Real.sqrt (r * (1 - b))) ^ 2 ≤
      (2 * Real.sqrt (ε * (1 - ε))) ^ 2 := by
    have h1 : (Real.sqrt (a * b) + Real.sqrt (r * (1 - b))) ^ 2 =
        a * b + r * (1 - b) + 2 * (Real.sqrt (a * b) * Real.sqrt (r * (1 - b))) := by
      have hsq1 := Real.sq_sqrt (mul_nonneg ha_nn hb0)
      have hsq2 := Real.sq_sqrt (mul_nonneg hr0 hb_c_nn)
      nlinarith
    have h2 : (2 * Real.sqrt (ε * (1 - ε))) ^ 2 = 4 * (ε * (1 - ε)) := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hε0 hεc_nn)]; ring
    rw [h1, h2]
    linarith
  have hlhs_nn : 0 ≤ Real.sqrt (a * b) + Real.sqrt (r * (1 - b)) :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hrhs_nn : 0 ≤ 2 * Real.sqrt (ε * (1 - ε)) :=
    mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  nlinarith

/-- A general black-box quantum query algorithm over an arbitrary finite alphabet `α` with `m`
input variables and state space `ι → ℂ`, whose oracle `O_x` is block-diagonal with respect to a
query register `q : ι → Option (Fin m)`, acts as the identity on `q s = none`, and depends only on
`x i` on the `q s = some i` block. -/
structure AlphaQueryAlgorithm (m : ℕ) (α : Type*) (ι : Type*) [Fintype ι] [DecidableEq ι] where
  -- Number of oracle queries.
  T : ℕ
  -- Input-independent unitaries `U_0, …, U_T`.
  U : ℕ → Matrix ι ι ℂ
  -- Unitarity of each `U_t`.
  U_unitary : ∀ t, U t ∈ Matrix.unitaryGroup ι ℂ
  -- Query register indicating which variable (`some i`) or none (`none`) each basis state queries.
  q : ι → Option (Fin m)
  -- Input-dependent oracle unitary `O_x`.
  oracle : (Fin m → α) → Matrix ι ι ℂ
  -- Unitarity of each `O_x`.
  oracle_unitary : ∀ x, oracle x ∈ Matrix.unitaryGroup ι ℂ
  -- `O_x` preserves the query register (`q s ≠ q r → O_x s r = 0`).
  oracle_block : ∀ x s r, q s ≠ q r → oracle x s r = 0
  -- `O_x` acts as the identity on non-query basis states (`q s = none`).
  oracle_none : ∀ x s r, q s = none → oracle x s r = if s = r then 1 else 0
  -- On block `q s = some i`, `O_x` depends only on `x i`.
  oracle_local : ∀ x y i s r, q s = some i → x i = y i → oracle x s r = oracle y s r
  -- Initial computational-basis state.
  init : ι

namespace AlphaQueryAlgorithm

variable {m : ℕ} {α ι : Type*} [Fintype ι] [DecidableEq ι] (A : AlphaQueryAlgorithm m α ι)

/-- The quantum state after `t` oracle queries: `ψ_0 = U_0 |init⟩`, `ψ_{t+1} = U_{t+1} O_x ψ_t`. -/
def state (x : Fin m → α) : ℕ → ι → ℂ
  | 0 => (A.U 0).mulVec (Pi.single A.init 1)
  | t + 1 => (A.U (t + 1)).mulVec ((A.oracle x).mulVec (state x t))

/-- Final acceptance probability for outcome set `acc : Finset ι`. -/
def prob (x : Fin m → α) (acc : Finset ι) : ℝ :=
  ∑ s ∈ acc, Complex.normSq (A.state x A.T s)

/-- The state after `t` queries is a unit vector. -/
theorem state_norm (x : Fin m → α) : ∀ t, ∑ s : ι, Complex.normSq (A.state x t s) = 1
  | 0 => by
      rw [state, PNP.BBCMWQuantumQueryPolyCore.QueryAlgorithm.sum_normSq_unitary_mulVec
        (A.U_unitary 0)]
      rw [Finset.sum_eq_single A.init (fun b _ hb => by simp [hb])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp
  | t + 1 => by
      rw [state, PNP.BBCMWQuantumQueryPolyCore.QueryAlgorithm.sum_normSq_unitary_mulVec
        (A.U_unitary (t + 1)),
        PNP.BBCMWQuantumQueryPolyCore.QueryAlgorithm.sum_normSq_unitary_mulVec
        (A.oracle_unitary x), state_norm x t]

/-- Acceptance probabilities lie in `[0, 1]` and complement to `1`. -/
theorem prob_add_compl (x : Fin m → α) (acc : Finset ι) :
    A.prob x acc + A.prob x accᶜ = 1 := by
  unfold prob
  rw [Finset.sum_add_sum_compl]
  exact A.state_norm x A.T

/-- Acceptance probabilities are nonnegative. -/
theorem prob_nonneg (x : Fin m → α) (acc : Finset ι) : 0 ≤ A.prob x acc :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

/-- Acceptance probabilities are at most `1`. -/
theorem prob_le_one (x : Fin m → α) (acc : Finset ι) : A.prob x acc ≤ 1 := by
  have h := A.prob_add_compl x acc
  linarith [A.prob_nonneg x accᶜ]

/-- `A` computes partial function `f` with acceptance set `acc` and error at most `ε`. -/
def ComputesPartialBoundedError (acc : Finset ι) (ε : ℝ)
    (f : (Fin m → α) → Option Bool) : Prop :=
  ∀ x b, f x = some b → |A.prob x acc - bitVal ℝ b| ≤ ε

/-- Restriction of a state vector `v : ι → ℂ` to the `q s = some i` block. -/
private def projBlock (i : Fin m) (v : ι → ℂ) : ι → ℂ :=
  fun s => if A.q s = some i then v s else 0

/-- `O_x` commutes with `projBlock i`. -/
private theorem oracle_mulVec_projBlock (x : Fin m → α) (i : Fin m) (v : ι → ℂ) :
    (A.oracle x).mulVec (A.projBlock i v) = A.projBlock i ((A.oracle x).mulVec v) := by
  funext s
  simp only [Matrix.mulVec, dotProduct, projBlock]
  by_cases hs : A.q s = some i
  · rw [ite_eq_left hs]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : A.q r = some i
    · simp [hr]
    · have hne : A.q s ≠ A.q r := by rw [hs]; exact Ne.symm hr
      simp [A.oracle_block x s r hne]
  · rw [ite_eq_right hs]
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases hr : A.q r = some i
    · have hne : A.q s ≠ A.q r := by rw [hr]; exact hs
      simp [A.oracle_block x s r hne]
    · simp [hr]

/-- On the `q s = none` states, `O_x` acts as the identity. -/
private theorem oracle_mulVec_none (x : Fin m → α) (v : ι → ℂ) {s : ι} (hs : A.q s = none) :
    (A.oracle x).mulVec v s = v s := by
  simp only [Matrix.mulVec, dotProduct]
  have hterm : ∀ r : ι, A.oracle x s r * v r = if s = r then v s else 0 := fun r => by
    rw [A.oracle_none x s r hs]
    by_cases hsr : s = r
    · subst hsr; simp
    · simp [hsr]
  simp_rw [hterm]
  simp

/-- `O_x` preserves squared Euclidean norm within every block `q s = some i`. -/
private theorem sum_normSq_oracle_block (x : Fin m → α) (i : Fin m) (v : ι → ℂ) :
    ∑ s ∈ Finset.univ.filter (fun s : ι => A.q s = some i),
        Complex.normSq ((A.oracle x).mulVec v s) =
      ∑ s ∈ Finset.univ.filter (fun s : ι => A.q s = some i), Complex.normSq (v s) := by
  have h1 : ∑ s : ι, Complex.normSq ((A.oracle x).mulVec (A.projBlock i v) s) =
      ∑ s : ι, Complex.normSq (A.projBlock i v s) :=
    PNP.BBCMWQuantumQueryPolyCore.QueryAlgorithm.sum_normSq_unitary_mulVec (A.oracle_unitary x) _
  rw [A.oracle_mulVec_projBlock] at h1
  have hproj : ∀ w : ι → ℂ, ∑ s : ι, Complex.normSq (A.projBlock i w s) =
      ∑ s ∈ Finset.univ.filter (fun s : ι => A.q s = some i), Complex.normSq (w s) := fun w => by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp only [projBlock]
    split_ifs <;> simp
  rw [hproj, hproj] at h1
  exact h1

/-- When `x i = y i`, `O_x` and `O_y` preserve the block inner product on `{s | q s = some i}`. -/
private theorem block_realInner_oracle_eq {x y : Fin m → α} {i : Fin m} (hxy : x i = y i)
    (vx vy : ι → ℂ) :
    ∑ s ∈ Finset.univ.filter (fun s : ι => A.q s = some i),
        (star ((A.oracle x).mulVec vx s) * (A.oracle y).mulVec vy s).re =
      ∑ s ∈ Finset.univ.filter (fun s : ι => A.q s = some i),
        (star (vx s) * vy s).re := by
  have hlocal : (A.oracle y).mulVec (A.projBlock i vy) =
      (A.oracle x).mulVec (A.projBlock i vy) := by
    rw [A.oracle_mulVec_projBlock, A.oracle_mulVec_projBlock]
    funext s
    dsimp only [projBlock]
    by_cases hs : A.q s = some i
    · rw [ite_eq_left hs, ite_eq_left hs]
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [A.oracle_local x y i s r hs hxy]
    · simp [hs]
  have hunit := realInner_unitary_mulVec (A.oracle_unitary x)
    (A.projBlock i vx) (A.projBlock i vy)
  rw [← hlocal, A.oracle_mulVec_projBlock, A.oracle_mulVec_projBlock] at hunit
  have hproj : ∀ u w : ι → ℂ, realInner (A.projBlock i u) (A.projBlock i w) =
      ∑ s ∈ Finset.univ.filter (fun s : ι => A.q s = some i), (star (u s) * w s).re := by
    intro u w
    unfold realInner
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp only [projBlock]
    split_ifs <;> simp
  rw [hproj, hproj] at hunit
  exact hunit

end AlphaQueryAlgorithm

/-- Helper bounding a summed `re`/`im` matrix bilinear form over any subset `S : Finset ι` by
`opNormQuad M` times the weighted norm square roots. -/
private theorem abs_sum_realInner_bilinear_le {X Y ι : Type*} [Fintype X] [Fintype Y]
    (S : Finset ι) (M : X → Y → ℝ) (u : X → ℝ) (v : Y → ℝ) (φ : X → ι → ℂ) (ψ : Y → ι → ℂ) :
    |∑ x : X, ∑ y : Y, M x y * u x * v y * (∑ s ∈ S, (star (φ x s) * ψ y s).re)| ≤
      opNormQuad M *
        Real.sqrt (∑ x : X, u x ^ 2 * ∑ s ∈ S, Complex.normSq (φ x s)) *
        Real.sqrt (∑ y : Y, v y ^ 2 * ∑ s ∈ S, Complex.normSq (ψ y s)) := by
  have hsplit : ∑ x : X, ∑ y : Y, M x y * u x * v y * (∑ s ∈ S, (star (φ x s) * ψ y s).re) =
      ∑ s ∈ S, ((∑ x : X, ∑ y : Y, (u x * (φ x s).re) * M x y * (v y * (ψ y s).re)) +
        (∑ x : X, ∑ y : Y, (u x * (φ x s).im) * M x y * (v y * (ψ y s).im))) := by
    have hinner : ∀ x y, M x y * u x * v y * (∑ s ∈ S, (star (φ x s) * ψ y s).re) =
        ∑ s ∈ S, ((u x * (φ x s).re) * M x y * (v y * (ψ y s).re) +
          (u x * (φ x s).im) * M x y * (v y * (ψ y s).im)) := fun x y => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    simp_rw [hinner]
    rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp_rw [Finset.sum_add_distrib]
  let RpRe : ι → ℝ := fun s => ∑ x : X, (u x * (φ x s).re) ^ 2
  let RpIm : ι → ℝ := fun s => ∑ x : X, (u x * (φ x s).im) ^ 2
  let RnRe : ι → ℝ := fun s => ∑ y : Y, (v y * (ψ y s).re) ^ 2
  let RnIm : ι → ℝ := fun s => ∑ y : Y, (v y * (ψ y s).im) ^ 2
  have hstep : |∑ s ∈ S, ((∑ x : X, ∑ y : Y, (u x * (φ x s).re) * M x y * (v y * (ψ y s).re)) +
        (∑ x : X, ∑ y : Y, (u x * (φ x s).im) * M x y * (v y * (ψ y s).im)))| ≤
      opNormQuad M * ∑ s ∈ S, (Real.sqrt (RpRe s) * Real.sqrt (RnRe s) +
        Real.sqrt (RpIm s) * Real.sqrt (RnIm s)) := by
    calc |∑ s ∈ S, ((∑ x : X, ∑ y : Y, (u x * (φ x s).re) * M x y * (v y * (ψ y s).re)) +
            (∑ x : X, ∑ y : Y, (u x * (φ x s).im) * M x y * (v y * (ψ y s).im)))|
        ≤ ∑ s ∈ S, |(∑ x : X, ∑ y : Y, (u x * (φ x s).re) * M x y * (v y * (ψ y s).re)) +
            (∑ x : X, ∑ y : Y, (u x * (φ x s).im) * M x y * (v y * (ψ y s).im))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s ∈ S, (|∑ x : X, ∑ y : Y, (u x * (φ x s).re) * M x y * (v y * (ψ y s).re)| +
            |∑ x : X, ∑ y : Y, (u x * (φ x s).im) * M x y * (v y * (ψ y s).im)|) :=
          Finset.sum_le_sum fun s _ => abs_add_le _ _
      _ ≤ ∑ s ∈ S, (opNormQuad M * Real.sqrt (RpRe s) * Real.sqrt (RnRe s) +
            opNormQuad M * Real.sqrt (RpIm s) * Real.sqrt (RnIm s)) :=
          Finset.sum_le_sum fun s _ => add_le_add
            (abs_bilin_le_opNormQuad M _ _) (abs_bilin_le_opNormQuad M _ _)
      _ = opNormQuad M * ∑ s ∈ S, (Real.sqrt (RpRe s) * Real.sqrt (RnRe s) +
            Real.sqrt (RpIm s) * Real.sqrt (RnIm s)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ => by ring
  have hcs_re := sum_sqrt_mul_sqrt_le S
    (fun s _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (fun s _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (f := RpRe) (g := RnRe)
  have hcs_im := sum_sqrt_mul_sqrt_le S
    (fun s _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (fun s _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (f := RpIm) (g := RnIm)
  have h2term : ∀ a₁ a₂ b₁ b₂ : ℝ, 0 ≤ a₁ → 0 ≤ a₂ → 0 ≤ b₁ → 0 ≤ b₂ →
      Real.sqrt a₁ * Real.sqrt b₁ + Real.sqrt a₂ * Real.sqrt b₂ ≤
        Real.sqrt (a₁ + a₂) * Real.sqrt (b₁ + b₂) := by
    intro a₁ a₂ b₁ b₂ ha₁ ha₂ hb₁ hb₂
    have hsq : (Real.sqrt a₁ * Real.sqrt b₁ + Real.sqrt a₂ * Real.sqrt b₂) ^ 2 ≤
        (Real.sqrt (a₁ + a₂) * Real.sqrt (b₁ + b₂)) ^ 2 := by
      have hsq1 : (Real.sqrt a₁ * Real.sqrt b₁ + Real.sqrt a₂ * Real.sqrt b₂) ^ 2 =
          a₁ * b₁ + a₂ * b₂ +
            2 * (Real.sqrt a₁ * Real.sqrt b₂) * (Real.sqrt a₂ * Real.sqrt b₁) := by
        have h1 := Real.sq_sqrt ha₁; have h2 := Real.sq_sqrt ha₂
        have h3 := Real.sq_sqrt hb₁; have h4 := Real.sq_sqrt hb₂
        nlinarith
      have hsq2 : (Real.sqrt (a₁ + a₂) * Real.sqrt (b₁ + b₂)) ^ 2 =
          (a₁ + a₂) * (b₁ + b₂) := by
        rw [mul_pow, Real.sq_sqrt (add_nonneg ha₁ ha₂), Real.sq_sqrt (add_nonneg hb₁ hb₂)]
      have hamgm : 2 * (Real.sqrt a₁ * Real.sqrt b₂) * (Real.sqrt a₂ * Real.sqrt b₁) ≤
          a₁ * b₂ + a₂ * b₁ := by
        have h1 := Real.sq_sqrt ha₁; have h2 := Real.sq_sqrt ha₂
        have h3 := Real.sq_sqrt hb₁; have h4 := Real.sq_sqrt hb₂
        nlinarith [sq_nonneg (Real.sqrt a₁ * Real.sqrt b₂ - Real.sqrt a₂ * Real.sqrt b₁)]
      rw [hsq1, hsq2]; linarith
    have hl : 0 ≤ Real.sqrt a₁ * Real.sqrt b₁ + Real.sqrt a₂ * Real.sqrt b₂ :=
      add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hr : 0 ≤ Real.sqrt (a₁ + a₂) * Real.sqrt (b₁ + b₂) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith
  have hsum_p : (∑ s ∈ S, RpRe s) + (∑ s ∈ S, RpIm s) =
      ∑ x : X, u x ^ 2 * ∑ s ∈ S, Complex.normSq (φ x s) := by
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ s ∈ S, RpRe s + RpIm s = ∑ x : X, u x ^ 2 * Complex.normSq (φ x s) := by
      intro s _
      dsimp only [RpRe, RpIm]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Complex.normSq_apply]
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]
  have hsum_n : (∑ s ∈ S, RnRe s) + (∑ s ∈ S, RnIm s) =
      ∑ y : Y, v y ^ 2 * ∑ s ∈ S, Complex.normSq (ψ y s) := by
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ s ∈ S, RnRe s + RnIm s = ∑ y : Y, v y ^ 2 * Complex.normSq (ψ y s) := by
      intro s _
      dsimp only [RnRe, RnIm]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [Complex.normSq_apply]
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => by rw [Finset.mul_sum]
  have hcomb : ∑ s ∈ S, (Real.sqrt (RpRe s) * Real.sqrt (RnRe s) +
        Real.sqrt (RpIm s) * Real.sqrt (RnIm s)) ≤
      Real.sqrt (∑ x : X, u x ^ 2 * ∑ s ∈ S, Complex.normSq (φ x s)) *
        Real.sqrt (∑ y : Y, v y ^ 2 * ∑ s ∈ S, Complex.normSq (ψ y s)) := by
    rw [Finset.sum_add_distrib, ← hsum_p, ← hsum_n]
    exact (add_le_add hcs_re hcs_im).trans
      (h2term _ _ _ _
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
  rw [hsplit]
  calc |∑ s ∈ S, ((∑ x : X, ∑ y : Y, (u x * (φ x s).re) * M x y * (v y * (ψ y s).re)) +
          (∑ x : X, ∑ y : Y, (u x * (φ x s).im) * M x y * (v y * (ψ y s).im)))|
      ≤ opNormQuad M * ∑ s ∈ S, (Real.sqrt (RpRe s) * Real.sqrt (RnRe s) +
          Real.sqrt (RpIm s) * Real.sqrt (RnIm s)) := hstep
    _ ≤ opNormQuad M * (Real.sqrt (∑ x : X, u x ^ 2 * ∑ s ∈ S, Complex.normSq (φ x s)) *
          Real.sqrt (∑ y : Y, v y ^ 2 * ∑ s ∈ S, Complex.normSq (ψ y s))) :=
        mul_le_mul_of_nonneg_left hcomb (opNormQuad_nonneg M)
    _ = opNormQuad M * Real.sqrt (∑ x : X, u x ^ 2 * ∑ s ∈ S, Complex.normSq (φ x s)) *
          Real.sqrt (∑ y : Y, v y ^ 2 * ∑ s ∈ S, Complex.normSq (ψ y s)) := by ring

/-- Fixed-vector HLS07 progress inequality: for any unit vectors `u : P → ℝ`, `v : N₀ → ℝ`,
`uᵀ Γ v ≤ 2 √(ε (1 - ε)) · opNormQuad Γ + 2 T · B`. -/
private theorem hls07_alpha_progress_bound {m : ℕ} {α ι : Type*}
    [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (A : AlphaQueryAlgorithm m α ι) (acc : Finset ι)
    (P N₀ : Finset (Fin m → α)) (Γ : P → N₀ → ℝ) (u : P → ℝ) (v : N₀ → ℝ)
    (hu : ∑ x : P, u x ^ 2 = 1) (hv : ∑ y : N₀, v y ^ 2 = 1)
    {ε B : ℝ} (hε0 : 0 ≤ ε) (hεhalf : ε ≤ 1 / 2) (hB : 0 ≤ B)
    (hP : ∀ x : P, 1 - ε ≤ A.prob x.1 acc) (hN : ∀ y : N₀, A.prob y.1 acc ≤ ε)
    (hΔ : ∀ i : Fin m, opNormQuad (deltaMask (fun x : P => x.1 i) (fun y : N₀ => y.1 i) Γ) ≤ B) :
    ∑ x : P, ∑ y : N₀, u x * Γ x y * v y ≤
      2 * Real.sqrt (ε * (1 - ε)) * opNormQuad Γ + 2 * (A.T : ℝ) * B := by
  let W : ℕ → ℝ := fun t =>
    ∑ x : P, ∑ y : N₀, Γ x y * u x * v y * realInner (A.state x.1 t) (A.state y.1 t)
  -- Step 1: `W 0 = uᵀ Γ v`.
  have hW0 : W 0 = ∑ x : P, ∑ y : N₀, u x * Γ x y * v y := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have hsame : A.state x.1 0 = A.state y.1 0 := rfl
    rw [hsame, realInner_self, A.state_norm y.1 0]
    ring
  -- Step 2: `|W (A.T)| ≤ 2 √(ε (1 - ε)) · opNormQuad Γ`.
  have hWT : |W A.T| ≤ 2 * Real.sqrt (ε * (1 - ε)) * opNormQuad Γ := by
    have hsplit : W A.T =
        (∑ x : P, ∑ y : N₀, Γ x y * u x * v y *
          ∑ s ∈ acc, (star (A.state x.1 A.T s) * A.state y.1 A.T s).re) +
        (∑ x : P, ∑ y : N₀, Γ x y * u x * v y *
          ∑ s ∈ accᶜ, (star (A.state x.1 A.T s) * A.state y.1 A.T s).re) := by
      dsimp only [W, realInner]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← mul_add, Finset.sum_add_sum_compl]
    have h1 := abs_sum_realInner_bilinear_le acc Γ u v
      (fun x => A.state x.1 A.T) (fun y => A.state y.1 A.T)
    have h2 := abs_sum_realInner_bilinear_le accᶜ Γ u v
      (fun x => A.state x.1 A.T) (fun y => A.state y.1 A.T)
    set αP : ℝ := ∑ x : P, u x ^ 2 * A.prob x.1 acc
    set αN : ℝ := ∑ y : N₀, v y ^ 2 * A.prob y.1 acc
    have hαP_compl : ∑ x : P, u x ^ 2 * A.prob x.1 accᶜ = 1 - αP := by
      have hsum : αP + ∑ x : P, u x ^ 2 * A.prob x.1 accᶜ = 1 := by
        dsimp only [αP]
        rw [← Finset.sum_add_distrib]
        calc ∑ x : P, (u x ^ 2 * A.prob x.1 acc + u x ^ 2 * A.prob x.1 accᶜ)
            = ∑ x : P, u x ^ 2 * (A.prob x.1 acc + A.prob x.1 accᶜ) :=
              Finset.sum_congr rfl fun x _ => by ring
          _ = ∑ x : P, u x ^ 2 := Finset.sum_congr rfl fun x _ => by
              rw [A.prob_add_compl, mul_one]
          _ = 1 := hu
      linarith
    have hαN_compl : ∑ y : N₀, v y ^ 2 * A.prob y.1 accᶜ = 1 - αN := by
      have hsum : αN + ∑ y : N₀, v y ^ 2 * A.prob y.1 accᶜ = 1 := by
        dsimp only [αN]
        rw [← Finset.sum_add_distrib]
        calc ∑ y : N₀, (v y ^ 2 * A.prob y.1 acc + v y ^ 2 * A.prob y.1 accᶜ)
            = ∑ y : N₀, v y ^ 2 * (A.prob y.1 acc + A.prob y.1 accᶜ) :=
              Finset.sum_congr rfl fun y _ => by ring
          _ = ∑ y : N₀, v y ^ 2 := Finset.sum_congr rfl fun y _ => by
              rw [A.prob_add_compl, mul_one]
          _ = 1 := hv
      linarith
    have hαP_lb : 1 - ε ≤ αP := by
      calc 1 - ε = (1 - ε) * ∑ x : P, u x ^ 2 := by rw [hu, mul_one]
        _ = ∑ x : P, u x ^ 2 * (1 - ε) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ αP := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hP x) (sq_nonneg _)
    have hαP_ub : αP ≤ 1 := by
      calc αP ≤ ∑ x : P, u x ^ 2 * 1 :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (A.prob_le_one x.1 acc) (sq_nonneg _)
        _ = 1 := by simp only [mul_one]; exact hu
    have hαN_lb : 0 ≤ αN :=
      Finset.sum_nonneg fun y _ => mul_nonneg (sq_nonneg _) (A.prob_nonneg y.1 acc)
    have hαN_ub : αN ≤ ε := by
      calc αN ≤ ∑ y : N₀, v y ^ 2 * ε :=
            Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hN y) (sq_nonneg _)
        _ = ε := by rw [← Finset.sum_mul, hv, one_mul]
    have hprob_eq1 : (∑ x : P, u x ^ 2 * ∑ s ∈ acc, Complex.normSq (A.state x.1 A.T s)) = αP := rfl
    have hprob_eq2 : (∑ y : N₀, v y ^ 2 * ∑ s ∈ acc, Complex.normSq (A.state y.1 A.T s)) = αN := rfl
    have hprob_eq3 : (∑ x : P, u x ^ 2 * ∑ s ∈ accᶜ, Complex.normSq (A.state x.1 A.T s)) = 1 - αP :=
      hαP_compl
    have hprob_eq4 : (∑ y : N₀, v y ^ 2 * ∑ s ∈ accᶜ, Complex.normSq (A.state y.1 A.T s)) = 1 - αN :=
      hαN_compl
    rw [hprob_eq1, hprob_eq2] at h1
    rw [hprob_eq3, hprob_eq4] at h2
    have hov := sqrt_error_overlap_le hε0 hεhalf hαP_lb hαP_ub hαN_lb hαN_ub
    have hαP_nn : 0 ≤ αP := by linarith
    have h1mαP_nn : 0 ≤ 1 - αP := by linarith
    rw [hsplit]
    calc |(_ + _)| ≤ |_| + |_| := abs_add_le _ _
      _ ≤ opNormQuad Γ * Real.sqrt αP * Real.sqrt αN +
            opNormQuad Γ * Real.sqrt (1 - αP) * Real.sqrt (1 - αN) := add_le_add h1 h2
      _ = opNormQuad Γ * (Real.sqrt (αP * αN) + Real.sqrt ((1 - αP) * (1 - αN))) := by
          rw [Real.sqrt_mul hαP_nn, Real.sqrt_mul h1mαP_nn]; ring
      _ ≤ opNormQuad Γ * (2 * Real.sqrt (ε * (1 - ε))) :=
          mul_le_mul_of_nonneg_left hov (opNormQuad_nonneg Γ)
      _ = 2 * Real.sqrt (ε * (1 - ε)) * opNormQuad Γ := by ring
  -- Step 3: per-query step bound `|W (t + 1) - W t| ≤ 2 * B`.
  have hstep : ∀ t : ℕ, |W (t + 1) - W t| ≤ 2 * B := by
    intro t
    let ψ : (Fin m → α) → ι → ℂ := fun x => A.state x t
    let φ : (Fin m → α) → ι → ℂ := fun x => (A.oracle x).mulVec (ψ x)
    let blk : Fin m → Finset ι := fun i => Finset.univ.filter fun s : ι => A.q s = some i
    have hdiff_inner : ∀ (x : P) (y : N₀),
        realInner (A.state x.1 (t + 1)) (A.state y.1 (t + 1)) -
            realInner (A.state x.1 t) (A.state y.1 t) =
          ∑ i : Fin m, if x.1 i ≠ y.1 i then
            (∑ s ∈ blk i, (star (φ x.1 s) * φ y.1 s).re) -
            (∑ s ∈ blk i, (star (ψ x.1 s) * ψ y.1 s).re) else 0 := by
      intro x y
      have hU : realInner (A.state x.1 (t + 1)) (A.state y.1 (t + 1)) =
          realInner (φ x.1) (φ y.1) :=
        realInner_unitary_mulVec (A.U_unitary (t + 1)) (φ x.1) (φ y.1)
      rw [hU]
      have hpart : ∀ f : ι → ℝ, ∑ s : ι, f s =
          (∑ s ∈ Finset.univ.filter (fun s : ι => A.q s = none), f s) +
          ∑ i : Fin m, ∑ s ∈ blk i, f s := fun f => by
        have hdisj : ∀ i ∈ (Finset.univ : Finset (Fin m)), ∀ j ∈ (Finset.univ : Finset (Fin m)),
            i ≠ j → Disjoint (blk i) (blk j) := by
          intro i _ j _ hij
          rw [Finset.disjoint_left]
          intro s hi hj
          have h1 := (Finset.mem_filter.mp hi).2
          have h2 := (Finset.mem_filter.mp hj).2
          rw [h1] at h2
          exact hij (Option.some.inj h2)
        rw [← Finset.sum_biUnion hdisj]
        have hdisj0 : Disjoint (Finset.univ.filter fun s : ι => A.q s = none)
            (Finset.univ.biUnion blk) := by
          rw [Finset.disjoint_left]
          intro s hs1 hs2
          have h1 := (Finset.mem_filter.mp hs1).2
          obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hs2
          have h2 := (Finset.mem_filter.mp hi).2
          rw [h1] at h2; cases h2
        rw [← Finset.sum_union hdisj0]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext s
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion,
          true_and, blk, true_iff]
        cases hqs : A.q s with
        | none => exact Or.inl rfl
        | some i => exact Or.inr ⟨i, rfl⟩
      unfold realInner
      rw [hpart (fun s => (star (φ x.1 s) * φ y.1 s).re),
        hpart (fun s => (star (ψ x.1 s) * ψ y.1 s).re)]
      have hnone : ∑ s ∈ Finset.univ.filter (fun s : ι => A.q s = none),
            (star (φ x.1 s) * φ y.1 s).re =
          ∑ s ∈ Finset.univ.filter (fun s : ι => A.q s = none),
            (star (ψ x.1 s) * ψ y.1 s).re :=
        Finset.sum_congr rfl fun s hs => by
          have hqs := (Finset.mem_filter.mp hs).2
          dsimp only [φ]
          rw [A.oracle_mulVec_none x.1 (ψ x.1) hqs, A.oracle_mulVec_none y.1 (ψ y.1) hqs]
      rw [hnone, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hxy : x.1 i ≠ y.1 i
      · simp [hxy]
      · push Not at hxy
        simp only [hxy, ne_eq, not_true_eq_false, ↓reduceIte]
        have heq := A.block_realInner_oracle_eq hxy (ψ x.1) (ψ y.1)
        exact sub_eq_zero.mpr heq
    let T1 : Fin m → ℝ := fun i =>
      ∑ x : P, ∑ y : N₀,
        deltaMask (fun x : P => x.1 i) (fun y : N₀ => y.1 i) Γ x y * u x * v y *
          ∑ s ∈ blk i, (star (φ x.1 s) * φ y.1 s).re
    let T2 : Fin m → ℝ := fun i =>
      ∑ x : P, ∑ y : N₀,
        deltaMask (fun x : P => x.1 i) (fun y : N₀ => y.1 i) Γ x y * u x * v y *
          ∑ s ∈ blk i, (star (ψ x.1 s) * ψ y.1 s).re
    have hWdiff : W (t + 1) - W t = ∑ i : Fin m, (T1 i - T2 i) := by
      dsimp only [W]
      rw [← Finset.sum_sub_distrib]
      have h1 : ∀ x : P, (∑ y : N₀, Γ x y * u x * v y *
              realInner (A.state x.1 (t + 1)) (A.state y.1 (t + 1))) -
            (∑ y : N₀, Γ x y * u x * v y * realInner (A.state x.1 t) (A.state y.1 t)) =
          ∑ i : Fin m, ∑ y : N₀,
            deltaMask (fun x : P => x.1 i) (fun y : N₀ => y.1 i) Γ x y * u x * v y *
              ((∑ s ∈ blk i, (star (φ x.1 s) * φ y.1 s).re) -
               (∑ s ∈ blk i, (star (ψ x.1 s) * ψ y.1 s).re)) := fun x => by
        rw [← Finset.sum_sub_distrib]
        have h2 : ∀ y : N₀,
            Γ x y * u x * v y * realInner (A.state x.1 (t + 1)) (A.state y.1 (t + 1)) -
              Γ x y * u x * v y * realInner (A.state x.1 t) (A.state y.1 t) =
            ∑ i : Fin m, deltaMask (fun x : P => x.1 i) (fun y : N₀ => y.1 i) Γ x y * u x * v y *
              ((∑ s ∈ blk i, (star (φ x.1 s) * φ y.1 s).re) -
               (∑ s ∈ blk i, (star (ψ x.1 s) * ψ y.1 s).re)) := fun y => by
          rw [← mul_sub, hdiff_inner x y, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          unfold deltaMask
          split_ifs <;> ring
        simp_rw [h2]
        rw [Finset.sum_comm]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [T1, T2]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => by ring
    let pBlk : Fin m → ℝ := fun i =>
      ∑ x : P, u x ^ 2 * ∑ s ∈ blk i, Complex.normSq (ψ x.1 s)
    let qBlk : Fin m → ℝ := fun i =>
      ∑ y : N₀, v y ^ 2 * ∑ s ∈ blk i, Complex.normSq (ψ y.1 s)
    have hT_le : ∀ i : Fin m, |T1 i - T2 i| ≤ 2 * B * (Real.sqrt (pBlk i) * Real.sqrt (qBlk i)) := by
      intro i
      have h1 := abs_sum_realInner_bilinear_le (blk i)
        (deltaMask (fun x : P => x.1 i) (fun y : N₀ => y.1 i) Γ) u v
        (fun x => φ x.1) (fun y => φ y.1)
      have h2 := abs_sum_realInner_bilinear_le (blk i)
        (deltaMask (fun x : P => x.1 i) (fun y : N₀ => y.1 i) Γ) u v
        (fun x => ψ x.1) (fun y => ψ y.1)
      have hnorm_p : ∑ x : P, u x ^ 2 * ∑ s ∈ blk i, Complex.normSq (φ x.1 s) = pBlk i :=
        Finset.sum_congr rfl fun x _ => by rw [A.sum_normSq_oracle_block x.1 i (ψ x.1)]
      have hnorm_q : ∑ y : N₀, v y ^ 2 * ∑ s ∈ blk i, Complex.normSq (φ y.1 s) = qBlk i :=
        Finset.sum_congr rfl fun y _ => by rw [A.sum_normSq_oracle_block y.1 i (ψ y.1)]
      rw [hnorm_p, hnorm_q] at h1
      have hnn : 0 ≤ Real.sqrt (pBlk i) * Real.sqrt (qBlk i) :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have hΔi := hΔ i
      calc |T1 i - T2 i| ≤ |T1 i| + |T2 i| := abs_sub _ _
        _ ≤ opNormQuad (deltaMask (fun x : P => x.1 i) (fun y : N₀ => y.1 i) Γ) *
              Real.sqrt (pBlk i) * Real.sqrt (qBlk i) +
            opNormQuad (deltaMask (fun x : P => x.1 i) (fun y : N₀ => y.1 i) Γ) *
              Real.sqrt (pBlk i) * Real.sqrt (qBlk i) := add_le_add h1 h2
        _ = 2 * opNormQuad (deltaMask (fun x : P => x.1 i) (fun y : N₀ => y.1 i) Γ) *
              (Real.sqrt (pBlk i) * Real.sqrt (qBlk i)) := by ring
        _ ≤ 2 * B * (Real.sqrt (pBlk i) * Real.sqrt (qBlk i)) :=
            mul_le_mul_of_nonneg_right (by linarith) hnn
    have hsum_blk_le : ∀ w : ι → ℂ, (∑ s : ι, Complex.normSq (w s) = 1) →
        ∑ i : Fin m, ∑ s ∈ blk i, Complex.normSq (w s) ≤ 1 := by
      intro w hw
      have hdisj : ∀ i ∈ (Finset.univ : Finset (Fin m)), ∀ j ∈ (Finset.univ : Finset (Fin m)),
          i ≠ j → Disjoint (blk i) (blk j) := by
        intro i _ j _ hij
        rw [Finset.disjoint_left]
        intro s hi hj
        have h1 := (Finset.mem_filter.mp hi).2
        have h2 := (Finset.mem_filter.mp hj).2
        rw [h1] at h2
        exact hij (Option.some.inj h2)
      rw [← Finset.sum_biUnion hdisj, ← hw]
      exact Finset.sum_le_univ_sum_of_nonneg fun s => Complex.normSq_nonneg _
    have hp_tot : ∑ i : Fin m, pBlk i ≤ 1 := by
      dsimp only [pBlk]
      rw [Finset.sum_comm]
      calc ∑ x : P, ∑ i : Fin m, u x ^ 2 * ∑ s ∈ blk i, Complex.normSq (ψ x.1 s)
          = ∑ x : P, u x ^ 2 * ∑ i : Fin m, ∑ s ∈ blk i, Complex.normSq (ψ x.1 s) :=
            Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]
        _ ≤ ∑ x : P, u x ^ 2 * 1 :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
              (hsum_blk_le (ψ x.1) (A.state_norm x.1 t)) (sq_nonneg _)
        _ = 1 := by simp only [mul_one]; exact hu
    have hq_tot : ∑ i : Fin m, qBlk i ≤ 1 := by
      dsimp only [qBlk]
      rw [Finset.sum_comm]
      calc ∑ y : N₀, ∑ i : Fin m, v y ^ 2 * ∑ s ∈ blk i, Complex.normSq (ψ y.1 s)
          = ∑ y : N₀, v y ^ 2 * ∑ i : Fin m, ∑ s ∈ blk i, Complex.normSq (ψ y.1 s) :=
            Finset.sum_congr rfl fun y _ => by rw [Finset.mul_sum]
        _ ≤ ∑ y : N₀, v y ^ 2 * 1 :=
            Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
              (hsum_blk_le (ψ y.1) (A.state_norm y.1 t)) (sq_nonneg _)
        _ = 1 := by simp only [mul_one]; exact hv
    rw [hWdiff]
    calc |∑ i : Fin m, (T1 i - T2 i)|
        ≤ ∑ i : Fin m, |T1 i - T2 i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin m, 2 * B * (Real.sqrt (pBlk i) * Real.sqrt (qBlk i)) :=
          Finset.sum_le_sum fun i _ => hT_le i
      _ = 2 * B * ∑ i : Fin m, Real.sqrt (pBlk i) * Real.sqrt (qBlk i) := by
          rw [Finset.mul_sum]
      _ ≤ 2 * B * (Real.sqrt (∑ i : Fin m, pBlk i) * Real.sqrt (∑ i : Fin m, qBlk i)) :=
          mul_le_mul_of_nonneg_left
            (sum_sqrt_mul_sqrt_le Finset.univ
              (fun i _ => Finset.sum_nonneg fun _ _ =>
                mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _))
              (fun i _ => Finset.sum_nonneg fun _ _ =>
                mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)))
            (by linarith)
      _ ≤ 2 * B * (Real.sqrt 1 * Real.sqrt 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (Real.sqrt_le_sqrt hp_tot) (Real.sqrt_le_sqrt hq_tot)
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
            (by linarith)
      _ = 2 * B := by simp
  -- Step 4: telescope `t = 0, …, A.T`.
  have htele : ∀ k : ℕ, |W k - W 0| ≤ 2 * (k : ℝ) * B := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        have hsplit : W (k + 1) - W 0 = (W (k + 1) - W k) + (W k - W 0) := by ring
        rw [hsplit]
        calc |(W (k + 1) - W k) + (W k - W 0)|
            ≤ |W (k + 1) - W k| + |W k - W 0| := abs_add_le _ _
          _ ≤ 2 * B + 2 * (k : ℝ) * B := add_le_add (hstep k) ih
          _ = 2 * ((k + 1 : ℕ) : ℝ) * B := by push_cast; ring
  have hT_tele := htele A.T
  have hW0_le : W 0 ≤ |W A.T| + |W A.T - W 0| := by
    linarith [le_abs_self (W A.T), neg_le_abs (W A.T - W 0)]
  rw [← hW0]
  linarith

/-- **Høyer–Lee–Špalek Spectral Negative-Weight Adversary Lower Bound (Alphabet Model):**
for any `AlphaQueryAlgorithm m α ι` deciding positive set `P` vs negative set `N₀` with error
`ε ∈ [0, 1/2]` and any real adversary matrix `Γ : P → N₀ → ℝ` whose coordinate-filtered matrices
have `opNormQuad (Δ_i ∘ Γ) ≤ B`, we have
`(1 - 2 √(ε (1 - ε))) · opNormQuad Γ ≤ 2 T · B`.
Proved without SVD or compactness via an `sInf` `δ`-approximation to `opNormQuad Γ`. -/
theorem hls07_alpha_spectral_adversary_lb {m : ℕ} {α ι : Type*}
    [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (A : AlphaQueryAlgorithm m α ι) (acc : Finset ι)
    (P N₀ : Finset (Fin m → α)) (Γ : P → N₀ → ℝ)
    {ε B : ℝ} (hε0 : 0 ≤ ε) (hεhalf : ε ≤ 1 / 2) (hB : 0 ≤ B)
    (hP : ∀ x : P, 1 - ε ≤ A.prob x.1 acc) (hN : ∀ y : N₀, A.prob y.1 acc ≤ ε)
    (hΔ : ∀ i : Fin m, opNormQuad (deltaMask (fun x : P => x.1 i) (fun y : N₀ => y.1 i) Γ) ≤ B) :
    (1 - 2 * Real.sqrt (ε * (1 - ε))) * opNormQuad Γ ≤ 2 * (A.T : ℝ) * B := by
  by_cases hG0 : opNormQuad Γ = 0
  · rw [hG0, mul_zero]; positivity
  · have hGpos : 0 < opNormQuad Γ := lt_of_le_of_ne (opNormQuad_nonneg Γ) (Ne.symm hG0)
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    set δ' : ℝ := min δ (opNormQuad Γ / 2)
    have hδ'_pos : 0 < δ' := lt_min hδ (by linarith)
    have hδ'_le : δ' ≤ δ := min_le_left _ _
    have hGsub_pos : 0 < opNormQuad Γ - δ' := by
      have : δ' ≤ opNormQuad Γ / 2 := min_le_right _ _
      linarith
    have hnot : ¬ BilinBound Γ (opNormQuad Γ - δ') := by
      intro hbb
      have hle := (opNormQuad_le_iff Γ).mpr hbb
      linarith
    have hex : ∃ (a : P → ℝ) (b : N₀ → ℝ),
        (opNormQuad Γ - δ') * Real.sqrt (∑ x : P, a x ^ 2) * Real.sqrt (∑ y : N₀, b y ^ 2) <
          |∑ x : P, ∑ y : N₀, a x * Γ x y * b y| := by
      by_contra hall
      push Not at hall
      exact hnot ⟨hGsub_pos.le, hall⟩
    obtain ⟨a, b, hab⟩ := hex
    have ha_pos : 0 < ∑ x : P, a x ^ 2 := by
      by_contra h
      have hnn : 0 ≤ ∑ x : P, a x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h0 : ∑ x : P, a x ^ 2 = 0 := le_antisymm (not_lt.mp h) hnn
      have ha0 : ∀ x : P, a x = 0 := fun x =>
        sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
          (fun i _ => sq_nonneg (a i))).mp h0 x (Finset.mem_univ x))
      have hsum0 : ∑ x : P, ∑ y : N₀, a x * Γ x y * b y = 0 :=
        Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by simp [ha0 x]
      rw [h0, Real.sqrt_zero, mul_zero, zero_mul, hsum0, abs_zero] at hab
      exact lt_irrefl 0 hab
    have hb_pos : 0 < ∑ y : N₀, b y ^ 2 := by
      by_contra h
      have hnn : 0 ≤ ∑ y : N₀, b y ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h0 : ∑ y : N₀, b y ^ 2 = 0 := le_antisymm (not_lt.mp h) hnn
      have hb0 : ∀ y : N₀, b y = 0 := fun y =>
        sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
          (fun i _ => sq_nonneg (b i))).mp h0 y (Finset.mem_univ y))
      have hsum0 : ∑ x : P, ∑ y : N₀, a x * Γ x y * b y = 0 :=
        Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by simp [hb0 y]
      rw [h0, Real.sqrt_zero, mul_zero, hsum0, abs_zero] at hab
      exact lt_irrefl 0 hab
    let na : ℝ := Real.sqrt (∑ x : P, a x ^ 2)
    let nb : ℝ := Real.sqrt (∑ y : N₀, b y ^ 2)
    have hna : 0 < na := Real.sqrt_pos.mpr ha_pos
    have hnb : 0 < nb := Real.sqrt_pos.mpr hb_pos
    let sgn : ℝ := if 0 ≤ ∑ x : P, ∑ y : N₀, a x * Γ x y * b y then 1 else -1
    have hsgn_sq : sgn ^ 2 = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
    let u : P → ℝ := fun x => sgn * a x / na
    let v : N₀ → ℝ := fun y => b y / nb
    have hu : ∑ x : P, u x ^ 2 = 1 := by
      have h1 : ∀ x : P, u x ^ 2 = a x ^ 2 * (∑ z : P, a z ^ 2)⁻¹ := fun x => by
        dsimp only [u, na]
        rw [div_pow, mul_pow, hsgn_sq, one_mul, Real.sq_sqrt ha_pos.le, div_eq_mul_inv]
      simp_rw [h1]
      rw [← Finset.sum_mul, mul_inv_cancel₀ ha_pos.ne']
    have hv : ∑ y : N₀, v y ^ 2 = 1 := by
      have h1 : ∀ y : N₀, v y ^ 2 = b y ^ 2 * (∑ z : N₀, b z ^ 2)⁻¹ := fun y => by
        dsimp only [v, nb]
        rw [div_pow, Real.sq_sqrt hb_pos.le, div_eq_mul_inv]
      simp_rw [h1]
      rw [← Finset.sum_mul, mul_inv_cancel₀ hb_pos.ne']
    have huv_gt : opNormQuad Γ - δ' < ∑ x : P, ∑ y : N₀, u x * Γ x y * v y := by
      have hbilin : ∑ x : P, ∑ y : N₀, u x * Γ x y * v y =
          |∑ x : P, ∑ y : N₀, a x * Γ x y * b y| / (na * nb) := by
        have hrew : ∑ x : P, ∑ y : N₀, u x * Γ x y * v y =
            sgn * (∑ x : P, ∑ y : N₀, a x * Γ x y * b y) / (na * nb) := by
          rw [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ => ?_
          dsimp only [u, v]
          ring
        rw [hrew]
        congr 1
        dsimp only [sgn]
        split_ifs with h
        · rw [one_mul, abs_of_nonneg h]
        · rw [neg_one_mul, abs_of_neg (not_le.mp h)]
      rw [hbilin, lt_div_iff₀ (mul_pos hna hnb)]
      linarith [hab]
    have hprog := hls07_alpha_progress_bound A acc P N₀ Γ u v hu hv hε0 hεhalf hB hP hN hΔ
    linarith

/-! ### Direct Bridge to `PNP.BBCMWQuantumQueryPolyCore.QueryAlgorithm` -/

/-- A standard Boolean quantum query oracle for `PNP.BBCMWQuantumQueryPolyCore.QueryAlgorithm`:
either `phaseOracle q` (`|s⟩ ↦ (-1)^{x_{q(s)}} |s⟩`) or `xorOracle q flip`
(`|i, b, w⟩ ↦ |i, b ⊕ x_i, w⟩` with `flip` an involution preserving the query register `q`). -/
def IsStandardOracle {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (O : Assignment N → Matrix ι ι ℂ) : Prop :=
  (∃ q : ι → Option (Fin N), O = phaseOracle q) ∨
  (∃ (q : ι → Option (Fin N)) (flip : ι → ι),
    Function.Involutive flip ∧ (∀ s, q (flip s) = q s) ∧ O = xorOracle q flip)

/-- Convert a `phaseOracle` `QueryAlgorithm` into an `AlphaQueryAlgorithm` with identical states. -/
private def ofPhaseQueryAlg {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : QueryAlgorithm N ι) (q : ι → Option (Fin N)) (hO : A.oracle = phaseOracle q) :
    AlphaQueryAlgorithm N Bool ι where
  T := A.T
  U := A.U
  U_unitary := A.U_unitary
  q := q
  oracle := A.oracle
  oracle_unitary := A.oracle_unitary
  oracle_block := fun x s r hne => by
    rw [hO]
    have hsr : s ≠ r := fun h => hne (congrArg q h)
    simp [phaseOracle, hsr]
  oracle_none := fun x s r hs => by
    rw [hO]
    simp [phaseOracle, phaseSign, hs, Matrix.diagonal_apply]
  oracle_local := fun x y i s r hs hxy => by
    rw [hO]
    simp [phaseOracle, phaseSign, hs, hxy, Matrix.diagonal_apply]
  init := A.init

/-- Convert an `xorOracle` `QueryAlgorithm` into an `AlphaQueryAlgorithm` with identical states. -/
private def ofXorQueryAlg {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : QueryAlgorithm N ι) (q : ι → Option (Fin N)) (flip : ι → ι)
    (hq : ∀ s, q (flip s) = q s) (hO : A.oracle = xorOracle q flip) :
    AlphaQueryAlgorithm N Bool ι where
  T := A.T
  U := A.U
  U_unitary := A.U_unitary
  q := q
  oracle := A.oracle
  oracle_unitary := A.oracle_unitary
  oracle_block := fun x s r hne => by
    rw [hO]
    unfold xorOracle
    have h1 : s ≠ flip r := fun h => hne (by rw [h, hq])
    have h2 : s ≠ r := fun h => hne (congrArg q h)
    by_cases hq' : queryBit q x r = true
    · simp [hq', h1]
    · simp [hq', h2]
  oracle_none := fun x s r hs => by
    rw [hO]
    unfold xorOracle
    by_cases hr : q r = none
    · simp [queryBit, hr]
    · have h1 : s ≠ flip r := fun h => hr (by rw [← hq r, ← h, hs])
      have h2 : s ≠ r := fun h => hr (by rw [← h, hs])
      by_cases hq' : queryBit q x r = true
      · simp [hq', h1, h2]
      · simp [hq', h2]
  oracle_local := fun x y i s r hs hxy => by
    rw [hO]
    unfold xorOracle
    by_cases hr : q r = some i
    · simp [queryBit, hr, hxy]
    · have h1 : s ≠ flip r := fun h => hr (by rw [← hq r, ← h, hs])
      have h2 : s ≠ r := fun h => hr (by rw [← h, hs])
      have hl : (if queryBit q x r = true then if s = flip r then (1 : ℂ) else 0
          else if s = r then 1 else 0) = 0 := by
        by_cases hq' : queryBit q x r = true
        · simp [hq', h1]
        · simp [hq', h2]
      have hr' : (if queryBit q y r = true then if s = flip r then (1 : ℂ) else 0
          else if s = r then 1 else 0) = 0 := by
        by_cases hq' : queryBit q y r = true
        · simp [hq', h1]
        · simp [hq', h2]
      exact hl.trans hr'.symm
  init := A.init

/-- State equality for `ofPhaseQueryAlg`. -/
private theorem ofPhaseQueryAlg_state {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : QueryAlgorithm N ι) (q : ι → Option (Fin N)) (hO : A.oracle = phaseOracle q)
    (x : Assignment N) : ∀ t, (ofPhaseQueryAlg A q hO).state x t = A.state x t
  | 0 => rfl
  | t + 1 => by
      dsimp only [AlphaQueryAlgorithm.state, QueryAlgorithm.state]
      rw [ofPhaseQueryAlg_state A q hO x t]
      rfl

/-- State equality for `ofXorQueryAlg`. -/
private theorem ofXorQueryAlg_state {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : QueryAlgorithm N ι) (q : ι → Option (Fin N)) (flip : ι → ι)
    (hq : ∀ s, q (flip s) = q s) (hO : A.oracle = xorOracle q flip)
    (x : Assignment N) : ∀ t, (ofXorQueryAlg A q flip hq hO).state x t = A.state x t
  | 0 => rfl
  | t + 1 => by
      dsimp only [AlphaQueryAlgorithm.state, QueryAlgorithm.state]
      rw [ofXorQueryAlg_state A q flip hq hO x t]
      rfl

/-- **Høyer–Lee–Špalek Spectral Negative-Weight Adversary Lower Bound on
`PNP.BBCMWQuantumQueryPolyCore.QueryAlgorithm`:**
for any Boolean `QueryAlgorithm N ι` using either `phaseOracle` or `xorOracle`, deciding positive
set `P` vs negative set `N₀` with error `ε ∈ [0, 1/2]`, and any real adversary matrix
`Γ : P → N₀ → ℝ` with `opNormQuad (Δ_i ∘ Γ) ≤ B` for every bit `i : Fin N`,
`(1 - 2 √(ε (1 - ε))) · opNormQuad Γ ≤ 2 T · B`. -/
theorem hls07_spectral_adversary_query_lb {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : QueryAlgorithm N ι) (hstd : IsStandardOracle A.oracle) (acc : Finset ι)
    (P N₀ : Finset (Assignment N)) (Γ : P → N₀ → ℝ)
    {ε B : ℝ} (hε0 : 0 ≤ ε) (hεhalf : ε ≤ 1 / 2) (hB : 0 ≤ B)
    (hP : ∀ x : P, 1 - ε ≤ A.prob x.1 acc) (hN : ∀ y : N₀, A.prob y.1 acc ≤ ε)
    (hΔ : ∀ i : Fin N, opNormQuad (deltaMask (fun x : P => x.1 i) (fun y : N₀ => y.1 i) Γ) ≤ B) :
    (1 - 2 * Real.sqrt (ε * (1 - ε))) * opNormQuad Γ ≤ 2 * (A.T : ℝ) * B := by
  rcases hstd with ⟨q, hO⟩ | ⟨q, flip, _, hq, hO⟩
  · have hprob : ∀ x, (ofPhaseQueryAlg A q hO).prob x acc = A.prob x acc := fun x => by
      unfold AlphaQueryAlgorithm.prob QueryAlgorithm.prob
      refine Finset.sum_congr rfl fun s _ => ?_
      change Complex.normSq ((ofPhaseQueryAlg A q hO).state x A.T s) = _
      rw [ofPhaseQueryAlg_state]
    exact hls07_alpha_spectral_adversary_lb (ofPhaseQueryAlg A q hO) acc P N₀ Γ
      hε0 hεhalf hB (fun x => by rw [hprob]; exact hP x) (fun y => by rw [hprob]; exact hN y) hΔ
  · have hprob : ∀ x, (ofXorQueryAlg A q flip hq hO).prob x acc = A.prob x acc := fun x => by
      unfold AlphaQueryAlgorithm.prob QueryAlgorithm.prob
      refine Finset.sum_congr rfl fun s _ => ?_
      change Complex.normSq ((ofXorQueryAlg A q flip hq hO).state x A.T s) = _
      rw [ofXorQueryAlg_state]
    exact hls07_alpha_spectral_adversary_lb (ofXorQueryAlg A q flip hq hO) acc P N₀ Γ
      hε0 hεhalf hB (fun x => by rw [hprob]; exact hP x) (fun y => by rw [hprob]; exact hN y) hΔ

/-- Unit-vector corollary of `hls07_spectral_adversary_query_lb`: for any unit vectors
`u : P → ℝ`, `v : N₀ → ℝ`,
`(1 - 2 √(ε (1 - ε))) · |uᵀ Γ v| ≤ 2 T · B`. -/
theorem hls07_spectral_adversary_unit_lb {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : QueryAlgorithm N ι) (hstd : IsStandardOracle A.oracle) (acc : Finset ι)
    (P N₀ : Finset (Assignment N)) (Γ : P → N₀ → ℝ)
    (u : P → ℝ) (v : N₀ → ℝ) (hu : ∑ x : P, u x ^ 2 = 1) (hv : ∑ y : N₀, v y ^ 2 = 1)
    {ε B : ℝ} (hε0 : 0 ≤ ε) (hεhalf : ε ≤ 1 / 2) (hB : 0 ≤ B)
    (hP : ∀ x : P, 1 - ε ≤ A.prob x.1 acc) (hN : ∀ y : N₀, A.prob y.1 acc ≤ ε)
    (hΔ : ∀ i : Fin N, opNormQuad (deltaMask (fun x : P => x.1 i) (fun y : N₀ => y.1 i) Γ) ≤ B) :
    (1 - 2 * Real.sqrt (ε * (1 - ε))) * |∑ x : P, ∑ y : N₀, u x * Γ x y * v y| ≤
      2 * (A.T : ℝ) * B := by
  have h1 : 0 ≤ 1 - 2 * Real.sqrt (ε * (1 - ε)) := by
    have hsq : ε * (1 - ε) ≤ 1 / 4 := by nlinarith
    have hrt : Real.sqrt (ε * (1 - ε)) ≤ 1 / 2 := by
      calc Real.sqrt (ε * (1 - ε)) ≤ Real.sqrt (1 / 4) := Real.sqrt_le_sqrt hsq
        _ = 1 / 2 := by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  calc (1 - 2 * Real.sqrt (ε * (1 - ε))) * |∑ x : P, ∑ y : N₀, u x * Γ x y * v y|
      ≤ (1 - 2 * Real.sqrt (ε * (1 - ε))) * opNormQuad Γ :=
        mul_le_mul_of_nonneg_left (abs_bilin_le_opNormQuad_of_unit Γ hu hv) h1
    _ ≤ 2 * (A.T : ℝ) * B :=
        hls07_spectral_adversary_query_lb A hstd acc P N₀ Γ hε0 hεhalf hB hP hN hΔ

/-- Bounded-error partial-function predicate on `PNP.BBCMWQuantumQueryPolyCore.QueryAlgorithm`:
`A` solves `f : Assignment N → Option Bool` with error `≤ ε` using acceptance set `acc`. -/
def ComputesPartialBoundedError {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : QueryAlgorithm N ι) (acc : Finset ι) (ε : ℝ)
    (f : Assignment N → Option Bool) : Prop :=
  ∀ x b, f x = some b → |A.prob x acc - bitVal ℝ b| ≤ ε

/-- `PartialStdQ2Le f T`: some `T`-query `QueryAlgorithm` with a standard (`phaseOracle` or
`xorOracle`) oracle computes partial Boolean function `f` with bounded error `1 / 3`. -/
def PartialStdQ2Le {N : ℕ} (f : Assignment N → Option Bool) (T : ℕ) : Prop :=
  ∃ (m : ℕ) (A : QueryAlgorithm N (Fin m)) (acc : Finset (Fin m)),
    A.T ≤ T ∧ IsStandardOracle A.oracle ∧ ComputesPartialBoundedError A acc (1 / 3) f

end SpectralAdversary

end PNP.AB23SpectralAdversaryAndPolyDegCore
