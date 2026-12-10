/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.AKS87ExpanderWalkHittingCore
import PNP.HPV24SpectralINWLowerBoundCore
import PNP.TZ24FlowMatrixCalculusCore
import PNP.TZ24UnbalancedExpanderConfinementCore

/-!
# Bias-Independent Fooling of `Sum_d` & `Parity` and Heaviest-Label Bias Bound (`TZ '24`, Sections 6–7)

This module formalizes the character bias amplification lemma, the bias-independent `O(√d · λ)`
total variation fooling theorems for `Sum_d` and `Parity`, and the heaviest-label character bias
bound from Amnon Ta-Shma and Ron Zadicario, *The Expander Hitting Property When the Sets Are
Arbitrarily Unbalanced* (*APPROX/RANDOM 2024*, LIPIcs Vol. 317, Art. 31, pp. 31:1–31:22,
`doi:10.4230/LIPIcs.APPROX/RANDOM.2024.31`; full version ECCC `TR24-118`,
https://eccc.weizmann.ac.il/report/2024/118/).

## Main Results

1. **Modular Sum Distributions & Unitary Character Matrices (Section 1):**
   - Defines `sumModD`, `sumWalkDist`, `sumIndDist`, `charBias`, and the unitary diagonal matrix
     `charDiagMat d b val = diag(χ_b(val(v)))`.
   - Proves exact linear-algebraic Fourier expectation identities
     `∑ r, χ_b(r) · sumWalkDist(r) = ⟨1_V, (G P)^{n+1} 1_V⟩` and
     `∑ r, χ_b(r) · sumIndDist(r) = (𝔼 χ_b(val))^{n+1} = ⟨1_V, (Π₀ G P)^{n+1} 1_V⟩`.
2. **Character Bias Amplification (`Lemma 6.1`, Section 2):**
   - `tz24_lemma_6_1`: `‖𝔼_{RW}[χ_b(∑ val(v_i))]‖ ≤ ((1 - λ)² μ + 2 λ (1 - λ) + λ²)^⌊(n+1)/2⌋`,
     proved via the division-free residual decomposition `G = (1 - λ) Π₀ + R` (`‖R‖ ≤ λ`).
3. **Bias-Independent `Sum_d` & `Parity` Fooling (`Theorem 1.5`, `Corollary 6.1`, Section 3):**
   - Computes the exact unitary complex flow matrix `flowMat P` with `[0,0] = μ`,
     `[1,0] = [0,1] = √(1 - μ²)`, `[1,1] ≤ 1`.
   - `tz24_theorem_1_5`: for `λ ≤ 1 / 6`, `d ≥ 2`, and any labeling `val : V → ZMod d'`,
     `tvDist (sumWalkDist G n d val) (sumIndDist n d val) ≤ 5 √d · λ` (strict `<` when `0 < λ`),
     using finite geometric telescoping at `μ = 1`.
   - `tz24_corollary_6_1`: specialization to `Parity` (`d = d' = 2`), yielding
     `tvDist (parityWalkDist G n val) (parityIndDist n val) ≤ 5 √2 · λ` (strict `<` when `0 < λ`).
4. **Heaviest-Label Character Bias Bound (`Lemma 7.1`, `Proposition 1.6`, Section 4):**
   - `tz24_lemma_7_1`: for any `d ≥ 2` and probability vector `α` on `Fin d`,
     `‖∑ α_j ω_d^j‖ ≤ √(1 - (1 - cos(2π / d)) (1 - α_max))`.
   - `tz24_prop_1_6`: for prime `p`, any labeling `val : V → ZMod p`, and any nontrivial character
     `b ≠ 0`, `charBias p b val ≤ √(1 - (1 - cos(2π / p)) (1 - ρ_max))`, together with
     `ρ_min ≤ 1 - ρ_max` and the master `§4.4` synthesis theorem `tz24_section44_master_theorem`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false

namespace PNP.TZ24SumModDFoolingAndBiasTheorem

open scoped BigOperators Matrix
open Finset PNP.TZ24FlowMatrixCalculusCore PNP.TZ24UnbalancedExpanderConfinementCore

/-! ## Section 1: `Sum_d` Distributions, Character Bias & Unitary Character Matrices -/

section SumModDBridge

variable {V L : Type} [Fintype V] [DecidableEq V] [Fintype L]

/-- Complex uniform average `𝔼_{x ∈ α} f x` on a finite type. -/
noncomputable def cAvg {α : Type*} [Fintype α] (f : α → ℂ) : ℂ :=
  (∑ x : α, f x) / (Fintype.card α : ℂ)

/-- Complex average of a real-valued function equals the cast of `AKS87.avg`. -/
theorem cAvg_ofReal {α : Type} [Fintype α] (f : α → ℝ) :
    cAvg (fun x => (f x : ℂ)) = (PNP.AKS87ExpanderWalkHittingCore.avg f : ℂ) := by
  unfold cAvg PNP.AKS87ExpanderWalkHittingCore.avg
  push_cast
  rfl

/-- Complex averages are invariant under equivalence relabelling. -/
theorem cAvg_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → ℂ) :
    cAvg (fun x => f (e x)) = cAvg f := by
  unfold cAvg
  rw [Fintype.card_congr e]
  congr 1
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

/-- Complex average over a product type equals the iterated complex average. -/
theorem cAvg_prod {α β : Type*} [Fintype α] [Fintype β] (f : α × β → ℂ) :
    cAvg f = cAvg (fun a => cAvg (fun b => f (a, b))) := by
  unfold cAvg
  rw [Fintype.card_prod, Fintype.sum_prod_type, Nat.cast_mul, ← Finset.sum_div, div_div, mul_comm]

/-- Complex average commutes with left scalar multiplication. -/
theorem cAvg_const_mul {α : Type*} [Fintype α] (c : ℂ) (f : α → ℂ) :
    cAvg (fun x => c * f x) = c * cAvg f := by
  unfold cAvg
  rw [← Finset.mul_sum, mul_div_assoc]

/-- Complex average of a constant over a nonempty type is that constant. -/
theorem cAvg_const {α : Type*} [Fintype α] [Nonempty α] (c : ℂ) :
    cAvg (fun _ : α => c) = c := by
  have hne : (Fintype.card α : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold cAvg
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hne]

/-- Complex averages commute with finite sums. -/
theorem cAvg_sum {α ι : Type*} [Fintype α] (s : Finset ι) (f : ι → α → ℂ) :
    cAvg (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, cAvg (f i) := by
  unfold cAvg
  rw [Finset.sum_comm, Finset.sum_div]

/-- The modular sum test function `Sum_d(a_0, …, a_n) = ∑ i, (a_i.val : ZMod d)`
(`TZ '24`, Section 6, p. 24). -/
def sumModD (d : ℕ) {d' n : ℕ} (xs : Fin (n + 1) → ZMod d') : ZMod d :=
  ∑ i : Fin (n + 1), ((xs i).val : ZMod d)

/-- Distribution of `Sum_d(val(RW_G^{n+1}))` on `ZMod d`. -/
noncomputable def sumWalkDist (G : AKSGraph V L) (n d : ℕ) {d' : ℕ} (val : V → ZMod d')
    (r : ZMod d) : ℝ :=
  PNP.AKS87ExpanderWalkHittingCore.avg (fun p : V × (Fin n → L) =>
    if sumModD d (fun i => val (PNP.AKS87ExpanderWalkHittingCore.walkPath G n p.1 p.2 i)) = r
    then (1 : ℝ) else 0)

/-- Distribution of `Sum_d(val(Ind_V^{n+1}))` on `ZMod d`. -/
noncomputable def sumIndDist (n d : ℕ) {d' : ℕ} (val : V → ZMod d') (r : ZMod d) : ℝ :=
  PNP.AKS87ExpanderWalkHittingCore.avg (fun vs : Fin (n + 1) → V =>
    if sumModD d (fun i => val (vs i)) = r then (1 : ℝ) else 0)

/-- Total mass of `sumWalkDist` equals `1`. -/
theorem sum_sumWalkDist [Nonempty V] [Nonempty L] (G : AKSGraph V L) (n d : ℕ) [NeZero d]
    {d' : ℕ} (val : V → ZMod d') :
    ∑ r : ZMod d, sumWalkDist G n d val r = 1 := by
  unfold sumWalkDist
  rw [← PNP.AKS87ExpanderWalkHittingCore.avg_sum]
  have h1 : (fun p : V × (Fin n → L) =>
      ∑ r : ZMod d,
        if sumModD d (fun i => val (PNP.AKS87ExpanderWalkHittingCore.walkPath G n p.1 p.2 i)) = r
        then (1 : ℝ) else 0) = fun _ => (1 : ℝ) := by
    funext p
    simp
  rw [h1, PNP.AKS87ExpanderWalkHittingCore.avg_const]

/-- Total mass of `sumIndDist` equals `1`. -/
theorem sum_sumIndDist [Nonempty V] (n d : ℕ) [NeZero d] {d' : ℕ} (val : V → ZMod d') :
    ∑ r : ZMod d, sumIndDist n d val r = 1 := by
  unfold sumIndDist
  rw [← PNP.AKS87ExpanderWalkHittingCore.avg_sum]
  have h1 : (fun vs : Fin (n + 1) → V =>
      ∑ r : ZMod d, if sumModD d (fun i => val (vs i)) = r then (1 : ℝ) else 0) =
      fun _ => (1 : ℝ) := by
    funext vs
    simp
  rw [h1, PNP.AKS87ExpanderWalkHittingCore.avg_const]

/-- At length `n = 0` (`t = 1`), walk and independent distributions of `Sum_d` are identical. -/
theorem sumWalkDist_zero_eq_sumIndDist [Nonempty L] (G : AKSGraph V L) (d : ℕ) {d' : ℕ}
    (val : V → ZMod d') (r : ZMod d) :
    sumWalkDist G 0 d val r = sumIndDist 0 d val r := by
  unfold sumWalkDist sumIndDist
  rw [PNP.AKS87ExpanderWalkHittingCore.avg_prod]
  have hL : (fun u : V => PNP.AKS87ExpanderWalkHittingCore.avg (fun es : Fin 0 → L =>
      if sumModD d (fun i => val (PNP.AKS87ExpanderWalkHittingCore.walkPath G 0 u es i)) = r
      then (1 : ℝ) else 0)) =
      fun u : V => if ((val u).val : ZMod d) = r then (1 : ℝ) else 0 := by
    funext u
    have hconst : (fun es : Fin 0 → L =>
        if sumModD d (fun i => val (PNP.AKS87ExpanderWalkHittingCore.walkPath G 0 u es i)) = r
        then (1 : ℝ) else 0) = fun _ => if ((val u).val : ZMod d) = r then (1 : ℝ) else 0 := by
      funext es
      simp [sumModD, PNP.AKS87ExpanderWalkHittingCore.walkPath]
    rw [hconst, PNP.AKS87ExpanderWalkHittingCore.avg_const]
  rw [hL]
  let e : V ≃ (Fin 1 → V) := (Equiv.funUnique (Fin 1) V).symm
  rw [← PNP.AKS87ExpanderWalkHittingCore.avg_equiv e]
  congr 1
  funext u
  simp [e, sumModD]

/-- **Character bias over `ZMod d` (`TZ '24`, Definition 6.3):**
`charBias d b val = ‖𝔼_{v ∈ V} χ_b(val(v))‖`. -/
noncomputable def charBias (d : ℕ) {d' : ℕ} (b : ZMod d) (val : V → ZMod d') : ℝ :=
  ‖cAvg (fun v : V => zmodChar d b ((val v).val : ZMod d))‖

/-- Character bias is nonnegative. -/
theorem charBias_nonneg (d : ℕ) {d' : ℕ} (b : ZMod d) (val : V → ZMod d') :
    0 ≤ charBias d b val :=
  norm_nonneg _

/-- Character bias is at most `1`. -/
theorem charBias_le_one [Nonempty V] (d : ℕ) {d' : ℕ} (b : ZMod d) (val : V → ZMod d') :
    charBias d b val ≤ 1 := by
  have hpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  unfold charBias cAvg
  rw [norm_div, Complex.norm_natCast]
  rw [div_le_one hpos]
  calc ‖∑ v : V, zmodChar d b ((val v).val : ZMod d)‖
      ≤ ∑ v : V, ‖zmodChar d b ((val v).val : ZMod d)‖ := norm_sum_le _ _
    _ = ∑ _v : V, (1 : ℝ) := Finset.sum_congr rfl fun v _ => norm_zmodChar d b _
    _ = (Fintype.card V : ℝ) := by simp

/-- Unitary diagonal character matrix `P = diag(χ_b(val(v)))` (`TZ '24`, Section 6). -/
noncomputable def charDiagMat (d : ℕ) {d' : ℕ} (b : ZMod d) (val : V → ZMod d') :
    Matrix V V ℂ :=
  Matrix.diagonal (fun v => zmodChar d b ((val v).val : ZMod d))

/-- Every diagonal character matrix is unitary: `Pᴴ * P = 1` and `P * Pᴴ = 1`. -/
theorem charDiagMat_unitary (d : ℕ) {d' : ℕ} (b : ZMod d) (val : V → ZMod d') :
    (charDiagMat d b val)ᴴ * charDiagMat d b val = 1 ∧
    charDiagMat d b val * (charDiagMat d b val)ᴴ = 1 := by
  have hconj : (charDiagMat d b val)ᴴ =
      Matrix.diagonal (fun v => star (zmodChar d b ((val v).val : ZMod d))) := by
    ext u v
    unfold charDiagMat
    by_cases h : u = v
    · subst h; simp
    · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ h,
        Matrix.diagonal_apply_ne _ (Ne.symm h)]
  have hunit : ∀ v : V,
      star (zmodChar d b ((val v).val : ZMod d)) * zmodChar d b ((val v).val : ZMod d) = 1 := by
    intro v
    rw [Complex.star_def, Complex.conj_mul', norm_zmodChar]
    simp
  constructor
  · rw [hconj]
    unfold charDiagMat
    rw [Matrix.diagonal_mul_diagonal]
    ext u v
    by_cases h : u = v
    · subst h
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      exact hunit u
    · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  · rw [hconj]
    unfold charDiagMat
    rw [Matrix.diagonal_mul_diagonal]
    ext u v
    by_cases h : u = v
    · subst h
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      rw [mul_comm]
      exact hunit u
    · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

/-- `charDiagMat` preserves `cNormSq`: `‖P x‖₂² = ‖x‖₂²`. -/
theorem cNormSq_charDiagMat_mulVec (d : ℕ) {d' : ℕ} (b : ZMod d) (val : V → ZMod d')
    (x : V → ℂ) :
    cNormSq (charDiagMat d b val *ᵥ x) = cNormSq x := by
  unfold cNormSq charDiagMat
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Matrix.mulVec_diagonal, norm_mul, norm_zmodChar, one_mul]

/-- `(charDiagMat)ᴴ` preserves `cNormSq`: `‖Pᴴ x‖₂² = ‖x‖₂²`. -/
theorem cNormSq_charDiagMat_conjTranspose_mulVec (d : ℕ) {d' : ℕ} (b : ZMod d)
    (val : V → ZMod d') (x : V → ℂ) :
    cNormSq ((charDiagMat d b val)ᴴ *ᵥ x) = cNormSq x := by
  have h : (cNormSq ((charDiagMat d b val)ᴴ *ᵥ x) : ℂ) = (cNormSq x : ℂ) := by
    rw [← cInner_self, cInner_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.mulVec_mulVec,
      (charDiagMat_unitary d b val).2, Matrix.one_mulVec, cInner_self]
  exact Complex.ofReal_injective h

/-- Operator norm of `charDiagMat` is at most `1`. -/
theorem opNorm_charDiagMat_le_one (d : ℕ) {d' : ℕ} (b : ZMod d) (val : V → ZMod d') :
    opNorm (charDiagMat d b val) ≤ 1 := by
  apply opNorm_diagonal_le _ zero_le_one
  intro v
  rw [norm_zmodChar]

/-- `⟨1_V, P 1_V⟩ = 𝔼_v χ_b(val(v))`. -/
theorem cInner_oneVec_charDiagMat [Nonempty V] (d : ℕ) {d' : ℕ} (b : ZMod d)
    (val : V → ZMod d') :
    cInner (oneVec V) (charDiagMat d b val *ᵥ oneVec V) =
      cAvg (fun v : V => zmodChar d b ((val v).val : ZMod d)) := by
  have hpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hsq : Real.sqrt (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V : ℝ) =
      (Fintype.card V : ℝ) := Real.mul_self_sqrt hpos.le
  unfold cInner charDiagMat oneVec cAvg
  simp only [Matrix.mulVec_diagonal, Complex.star_def, Complex.conj_ofReal]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hmul : ((1 / Real.sqrt (Fintype.card V : ℝ) : ℝ) : ℂ) *
      ((1 / Real.sqrt (Fintype.card V : ℝ) : ℝ) : ℂ) = (1 : ℂ) / (Fintype.card V : ℂ) := by
    have hreal : (1 / Real.sqrt (Fintype.card V : ℝ)) * (1 / Real.sqrt (Fintype.card V : ℝ)) =
        1 / (Fintype.card V : ℝ) := by rw [one_div_mul_one_div, hsq]
    rw [← Complex.ofReal_mul, hreal, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
  calc ((1 / Real.sqrt (Fintype.card V : ℝ) : ℝ) : ℂ) *
        (zmodChar d b ((val v).val : ZMod d) *
          ((1 / Real.sqrt (Fintype.card V : ℝ) : ℝ) : ℂ))
      = zmodChar d b ((val v).val : ZMod d) *
        (((1 / Real.sqrt (Fintype.card V : ℝ) : ℝ) : ℂ) *
          ((1 / Real.sqrt (Fintype.card V : ℝ) : ℝ) : ℂ)) := by ring
    _ = zmodChar d b ((val v).val : ZMod d) / (Fintype.card V : ℂ) := by rw [hmul]; ring

/-- Complex walk recursion `charWalkVec G f n u = 𝔼_{es ∈ L^n} ∏_{i ≤ n} f (walkPath G n u es i)`. -/
noncomputable def charWalkVec (G : AKSGraph V L) (f : V → ℂ) : ℕ → V → ℂ
  | 0, u => f u
  | n + 1, u => f u * cAvg (fun e : L => charWalkVec G f n (G.nbr u e))

/-- `charWalkVec G f n u` equals the uniform expectation of the product of `f` along the walk. -/
theorem charWalkVec_eq (G : AKSGraph V L) (f : V → ℂ) :
    ∀ (n : ℕ) (u : V),
      charWalkVec G f n u =
        cAvg (fun es : Fin n → L =>
          ∏ i : Fin (n + 1), f (PNP.AKS87ExpanderWalkHittingCore.walkPath G n u es i))
  | 0, u => by
      show f u = cAvg (fun _ : Fin 0 → L => ∏ i : Fin 1, f u)
      rw [Fin.prod_univ_one, cAvg_const]
  | n + 1, u => by
      have hkey : ∀ e : L,
          cAvg (fun es : Fin n → L =>
            ∏ i : Fin (n + 2),
              f (PNP.AKS87ExpanderWalkHittingCore.walkPath G (n + 1) u (Fin.cons e es) i)) =
          f u * charWalkVec G f n (G.nbr u e) := by
        intro e
        rw [charWalkVec_eq G f n (G.nbr u e), ← cAvg_const_mul]
        congr 1
        funext es
        rw [Fin.prod_univ_succ]
        simp only [PNP.AKS87ExpanderWalkHittingCore.walkPath, Fin.cons_zero, Fin.cons_succ,
          Fin.tail_cons]
      calc charWalkVec G f (n + 1) u
          = f u * cAvg (fun e : L => charWalkVec G f n (G.nbr u e)) := rfl
        _ = cAvg (fun e : L => cAvg (fun es : Fin n → L =>
              ∏ i : Fin (n + 2),
                f (PNP.AKS87ExpanderWalkHittingCore.walkPath G (n + 1) u (Fin.cons e es) i))) := by
            rw [← cAvg_const_mul]
            congr 1
            funext e
            rw [hkey e]
        _ = _ := by
            rw [← cAvg_prod (fun p : L × (Fin n → L) =>
              ∏ i : Fin (n + 2),
                f (PNP.AKS87ExpanderWalkHittingCore.walkPath G (n + 1) u (Fin.cons p.1 p.2) i))]
            exact cAvg_equiv (Fin.consEquiv fun _ => L)
              (fun es => ∏ i, f (PNP.AKS87ExpanderWalkHittingCore.walkPath G (n + 1) u es i))

/-- Complex walk operator agrees with `walkMatC G` matrix-vector multiplication. -/
theorem walkMatC_mulVec_eq_cAvg (G : AKSGraph V L) (g : V → ℂ) (u : V) :
    (walkMatC G *ᵥ g) u = cAvg (fun e : L => g (G.nbr u e)) := by
  have h1 : (walkMatC G *ᵥ g) u =
      ∑ v : V, ((PNP.HPV24SpectralINWLowerBoundCore.walkMat (toINWGraph G) u v : ℝ) : ℂ) * g v :=
    rfl
  rw [h1]
  have h2 : (fun e : L => g (G.nbr u e)) =
      fun e : L => ∑ v : V, (if G.nbr u e = v then (1 : ℂ) else 0) * g v := by
    funext e; simp
  rw [h2, cAvg_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold PNP.HPV24SpectralINWLowerBoundCore.walkMat PNP.INW94SpectralExpanderCore.avg cAvg
  push_cast
  rw [div_mul_eq_mul_div, ← Finset.sum_mul]
  congr 2
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold toINWGraph
  split_ifs <;> simp

/-- Matrix representation of `charWalkVec`:
`charWalkVec G f n u / √|V| = (((diagonal f * walkMatC G)^n * diagonal f) *ᵥ oneVec V) u`. -/
theorem charWalkVec_eq_mat_mulVec [Nonempty V] (G : AKSGraph V L) (f : V → ℂ) :
    ∀ (n : ℕ) (u : V),
      charWalkVec G f n u * ((1 / Real.sqrt (Fintype.card V : ℝ) : ℝ) : ℂ) =
        (((Matrix.diagonal f * walkMatC G) ^ n * Matrix.diagonal f) *ᵥ oneVec V) u
  | 0, u => by
      simp [charWalkVec, oneVec, Matrix.mulVec_diagonal]
  | n + 1, u => by
      rw [pow_succ', Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec_diagonal, walkMatC_mulVec_eq_cAvg]
      have harg : (fun e : L =>
          (((Matrix.diagonal f * walkMatC G) ^ n * Matrix.diagonal f) *ᵥ oneVec V) (G.nbr u e)) =
          fun e : L => charWalkVec G f n (G.nbr u e) *
            ((1 / Real.sqrt (Fintype.card V : ℝ) : ℝ) : ℂ) := by
        funext e
        exact (charWalkVec_eq_mat_mulVec G f n (G.nbr u e)).symm
      rw [harg]
      have hc : cAvg (fun e : L => charWalkVec G f n (G.nbr u e) *
          ((1 / Real.sqrt (Fintype.card V : ℝ) : ℝ) : ℂ)) =
          cAvg (fun e : L => charWalkVec G f n (G.nbr u e)) *
            ((1 / Real.sqrt (Fintype.card V : ℝ) : ℝ) : ℂ) := by
        have hswap : (fun e : L => charWalkVec G f n (G.nbr u e) *
            ((1 / Real.sqrt (Fintype.card V : ℝ) : ℝ) : ℂ)) =
            fun e : L => ((1 / Real.sqrt (Fintype.card V : ℝ) : ℝ) : ℂ) *
              charWalkVec G f n (G.nbr u e) := by funext e; ring
        rw [hswap, cAvg_const_mul, mul_comm]
      rw [hc]
      simp only [charWalkVec]
      ring

/-- Algebraic matrix power identity: `(A * B) ^ (n + 1) = A * ((B * A) ^ n * B)`. -/
theorem mul_pow_shift {α R : Type*} [Fintype α] [DecidableEq α] [Semiring R]
    (A B : Matrix α α R) :
    ∀ n : ℕ, (A * B) ^ (n + 1) = A * ((B * A) ^ n * B)
  | 0 => by simp
  | n + 1 => by
      rw [pow_succ', mul_pow_shift A B n, pow_succ']
      simp only [Matrix.mul_assoc]

/-- **Linear-algebraic Fourier expectation identity for `Sum_d` on expander walks:**
`∑ r, χ_b(r) · sumWalkDist(r) = ⟨1_V, (G P)^{n+1} 1_V⟩`. -/
theorem sumWalkDist_fourier_eq [Nonempty V] [Nonempty L] {G : AKSGraph V L} {lam : ℝ}
    (hG : IsUndirectedExpander G lam) (n d : ℕ) [NeZero d] {d' : ℕ}
    (b : ZMod d) (val : V → ZMod d') :
    ∑ r : ZMod d, zmodChar d b r * (sumWalkDist G n d val r : ℂ) =
      cInner (oneVec V) ((walkMatC G * charDiagMat d b val) ^ (n + 1) *ᵥ oneVec V) := by
  have hpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hsq : Real.sqrt (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V : ℝ) =
      (Fintype.card V : ℝ) := Real.mul_self_sqrt hpos.le
  set f : V → ℂ := fun v => zmodChar d b ((val v).val : ZMod d)
  have h1 : ∑ r : ZMod d, zmodChar d b r * (sumWalkDist G n d val r : ℂ) =
      cAvg (fun p : V × (Fin n → L) =>
        ∏ i : Fin (n + 1), f (PNP.AKS87ExpanderWalkHittingCore.walkPath G n p.1 p.2 i)) := by
    unfold sumWalkDist
    simp_rw [← cAvg_ofReal, ← cAvg_const_mul]
    rw [← cAvg_sum]
    congr 1
    funext p
    have hsum_ite : ∑ r : ZMod d, zmodChar d b r *
        ((if sumModD d (fun i => val (PNP.AKS87ExpanderWalkHittingCore.walkPath G n p.1 p.2 i)) = r
          then (1 : ℝ) else 0 : ℝ) : ℂ) =
        zmodChar d b
          (sumModD d (fun i => val (PNP.AKS87ExpanderWalkHittingCore.walkPath G n p.1 p.2 i))) := by
      have hterm : ∀ r : ZMod d,
          zmodChar d b r *
            ((if sumModD d (fun i => val (PNP.AKS87ExpanderWalkHittingCore.walkPath G n p.1 p.2 i)) = r
              then (1 : ℝ) else 0 : ℝ) : ℂ) =
          if sumModD d (fun i => val (PNP.AKS87ExpanderWalkHittingCore.walkPath G n p.1 p.2 i)) = r
          then zmodChar d b r else 0 := fun r => by split_ifs <;> simp
      simp_rw [hterm]
      simp
    rw [hsum_ite, sumModD, zmodChar_sum]
  rw [h1, cAvg_prod]
  have h2 : cAvg (fun u : V => cAvg (fun es : Fin n → L =>
      ∏ i : Fin (n + 1), f (PNP.AKS87ExpanderWalkHittingCore.walkPath G n u es i))) =
      cInner (oneVec V) (((Matrix.diagonal f * walkMatC G) ^ n * Matrix.diagonal f) *ᵥ oneVec V) := by
    simp_rw [← charWalkVec_eq G f n]
    unfold cAvg cInner
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← charWalkVec_eq_mat_mulVec G f n u]
    simp only [oneVec, Complex.star_def, Complex.conj_ofReal]
    have hmul : ((1 / Real.sqrt (Fintype.card V : ℝ) : ℝ) : ℂ) *
        ((1 / Real.sqrt (Fintype.card V : ℝ) : ℝ) : ℂ) = (1 : ℂ) / (Fintype.card V : ℂ) := by
      have hreal : (1 / Real.sqrt (Fintype.card V : ℝ)) * (1 / Real.sqrt (Fintype.card V : ℝ)) =
          1 / (Fintype.card V : ℝ) := by rw [one_div_mul_one_div, hsq]
      rw [← Complex.ofReal_mul, hreal, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
    calc charWalkVec G f n u / (Fintype.card V : ℂ)
        = charWalkVec G f n u * ((1 : ℂ) / (Fintype.card V : ℂ)) := by ring
      _ = charWalkVec G f n u * (((1 / Real.sqrt (Fintype.card V : ℝ) : ℝ) : ℂ) *
          ((1 / Real.sqrt (Fintype.card V : ℝ) : ℝ) : ℂ)) := by rw [hmul]
      _ = ((1 / Real.sqrt (Fintype.card V : ℝ) : ℝ) : ℂ) *
          (charWalkVec G f n u * ((1 / Real.sqrt (Fintype.card V : ℝ) : ℝ) : ℂ)) := by ring
  rw [h2]
  have hspec := walkMatC_isSpectralMatC hG
  symm
  rw [mul_pow_shift (walkMatC G) (charDiagMat d b val) n, ← Matrix.mulVec_mulVec,
    cInner_mulVec, hspec.herm, hspec.fix_one]
  rfl

/-- **Linear-algebraic Fourier expectation identity for `Sum_d` on independent uniform samples:**
`∑ r, χ_b(r) · sumIndDist(r) = (𝔼 χ_b(val))^{n+1} = ⟨1_V, (Π₀ G P)^{n+1} 1_V⟩`. -/
theorem sumIndDist_fourier_eq [Nonempty V] [Nonempty L] {G : AKSGraph V L} {lam : ℝ}
    (hG : IsUndirectedExpander G lam) (n d : ℕ) [NeZero d] {d' : ℕ}
    (b : ZMod d) (val : V → ZMod d') :
    ∑ r : ZMod d, zmodChar d b r * (sumIndDist n d val r : ℂ) =
      cAvg (fun v : V => zmodChar d b ((val v).val : ZMod d)) ^ (n + 1) ∧
    cAvg (fun v : V => zmodChar d b ((val v).val : ZMod d)) ^ (n + 1) =
      cInner (oneVec V)
        ((projZero V * (walkMatC G * charDiagMat d b val)) ^ (n + 1) *ᵥ oneVec V) := by
  set f : V → ℂ := fun v => zmodChar d b ((val v).val : ZMod d)
  have h1 : ∑ r : ZMod d, zmodChar d b r * (sumIndDist n d val r : ℂ) =
      cAvg f ^ (n + 1) := by
    unfold sumIndDist
    simp_rw [← cAvg_ofReal, ← cAvg_const_mul]
    rw [← cAvg_sum]
    have hfun : (fun vs : Fin (n + 1) → V =>
        ∑ r : ZMod d, zmodChar d b r *
          ((if sumModD d (fun i => val (vs i)) = r then (1 : ℝ) else 0 : ℝ) : ℂ)) =
        fun vs : Fin (n + 1) → V => ∏ i : Fin (n + 1), f (vs i) := by
      funext vs
      have hterm : ∀ r : ZMod d,
          zmodChar d b r *
            ((if sumModD d (fun i => val (vs i)) = r then (1 : ℝ) else 0 : ℝ) : ℂ) =
          if sumModD d (fun i => val (vs i)) = r then zmodChar d b r else 0 := fun r => by
        split_ifs <;> simp
      simp_rw [hterm]
      simp [sumModD, zmodChar_sum, f]
    rw [hfun]
    unfold cAvg
    rw [← Fintype.prod_sum, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_pow]
  have hspec := walkMatC_isSpectralMatC hG
  have hpow : ∀ k : ℕ, (projZero V * (walkMatC G * charDiagMat d b val)) ^ k *ᵥ oneVec V =
      cAvg f ^ k • oneVec V := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, ← Matrix.mul_assoc,
          hspec.mul_projZero.2, ← Matrix.mulVec_mulVec, projZero, rankOne_mulVec,
          cInner_oneVec_charDiagMat, smul_smul, pow_succ', mul_comm]
  have h2 : cAvg f ^ (n + 1) =
      cInner (oneVec V)
        ((projZero V * (walkMatC G * charDiagMat d b val)) ^ (n + 1) *ᵥ oneVec V) := by
    rw [hpow (n + 1), cInner_smul_right, cInner_self, cNormSq_oneVec]
    simp
  exact ⟨h1, h2⟩

end SumModDBridge

/-! ## Section 2: Character Bias Amplification (`Lemma 6.1`) -/

section BiasAmplification

variable {V L : Type} [Fintype V] [DecidableEq V] [Fintype L]

/-- Operator-norm bound for the sandwich `G P G`:
`‖G P G‖ ≤ (1 - lam)² · μ + 2 lam (1 - lam) + lam²` (proved division-free for all `0 ≤ lam ≤ 1`). -/
theorem opNorm_walk_char_walk_le [Nonempty V] [Nonempty L] {G : AKSGraph V L} {lam : ℝ}
    (hG : IsUndirectedExpander G lam) (hlam1 : lam ≤ 1)
    (d : ℕ) {d' : ℕ} (b : ZMod d) (val : V → ZMod d') :
    opNorm (walkMatC G * charDiagMat d b val * walkMatC G) ≤
      (1 - lam) ^ 2 * charBias d b val + 2 * lam * (1 - lam) + lam ^ 2 := by
  have hspec := walkMatC_isSpectralMatC hG
  have hlam0 : 0 ≤ lam := hG.2.1
  have h1lam : 0 ≤ 1 - lam := by linarith
  set W := walkMatC G
  set P := charDiagMat d b val
  set J := projZero V
  set R := W - ((1 - lam : ℝ) : ℂ) • J
  have hW : W = ((1 - lam : ℝ) : ℂ) • J + R := by simp [R]
  have hR : opNorm R ≤ lam := hspec.opNorm_residual_le
  have hJ : opNorm J = 1 := opNorm_projZero
  have hP : opNorm P ≤ 1 := opNorm_charDiagMat_le_one d b val
  have hJPJ : opNorm (J * P * J) = charBias d b val := by
    rw [opNorm_projZero_mul_projZero, cInner_oneVec_charDiagMat]; rfl
  have hexpand : W * P * W =
      ((((1 - lam : ℝ) ^ 2 : ℝ) : ℂ) • (J * P * J) +
        ((1 - lam : ℝ) : ℂ) • (J * P * R)) +
      (((1 - lam : ℝ) : ℂ) • (R * P * J) + R * P * R) := by
    conv_lhs => rw [hW]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul]
    have hsq : ((1 - lam : ℝ) : ℂ) * ((1 - lam : ℝ) : ℂ) = (((1 - lam : ℝ) ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hsq]
    abel
  have ht1 : opNorm ((((1 - lam : ℝ) ^ 2 : ℝ) : ℂ) • (J * P * J)) =
      (1 - lam) ^ 2 * charBias d b val := by
    rw [opNorm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), hJPJ]
  have ht2 : opNorm (((1 - lam : ℝ) : ℂ) • (J * P * R)) ≤ (1 - lam) * lam := by
    rw [opNorm_smul, Complex.norm_real, Real.norm_of_nonneg h1lam]
    have hmul : opNorm (J * P * R) ≤ 1 * lam := by
      calc opNorm (J * P * R) ≤ opNorm (J * P) * opNorm R := opNorm_mul_le _ _
        _ ≤ (opNorm J * opNorm P) * opNorm R :=
            mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _)
        _ ≤ (1 * 1) * lam :=
            mul_le_mul (mul_le_mul hJ.le hP (opNorm_nonneg _) zero_le_one) hR (opNorm_nonneg _)
              (by norm_num)
        _ = 1 * lam := by ring
    linarith [mul_le_mul_of_nonneg_left hmul h1lam]
  have ht3 : opNorm (((1 - lam : ℝ) : ℂ) • (R * P * J)) ≤ lam * (1 - lam) := by
    rw [opNorm_smul, Complex.norm_real, Real.norm_of_nonneg h1lam]
    have hmul : opNorm (R * P * J) ≤ lam := by
      calc opNorm (R * P * J) ≤ opNorm (R * P) * opNorm J := opNorm_mul_le _ _
        _ ≤ (opNorm R * opNorm P) * opNorm J :=
            mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _)
        _ ≤ (lam * 1) * 1 :=
            mul_le_mul (mul_le_mul hR hP (opNorm_nonneg _) hlam0) hJ.le (opNorm_nonneg _)
              (by linarith)
        _ = lam := by ring
    have := mul_le_mul_of_nonneg_left hmul h1lam
    linarith
  have ht4 : opNorm (R * P * R) ≤ lam ^ 2 := by
    calc opNorm (R * P * R) ≤ opNorm (R * P) * opNorm R := opNorm_mul_le _ _
      _ ≤ (opNorm R * opNorm P) * opNorm R :=
          mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _)
      _ ≤ (lam * 1) * lam :=
          mul_le_mul (mul_le_mul hR hP (opNorm_nonneg _) hlam0) hR (opNorm_nonneg _) (by linarith)
      _ = lam ^ 2 := by ring
  rw [hexpand]
  calc opNorm (((((1 - lam : ℝ) ^ 2 : ℝ) : ℂ) • (J * P * J) +
          ((1 - lam : ℝ) : ℂ) • (J * P * R)) +
        (((1 - lam : ℝ) : ℂ) • (R * P * J) + R * P * R))
      ≤ opNorm ((((1 - lam : ℝ) ^ 2 : ℝ) : ℂ) • (J * P * J) +
          ((1 - lam : ℝ) : ℂ) • (J * P * R)) +
        opNorm (((1 - lam : ℝ) : ℂ) • (R * P * J) + R * P * R) := opNorm_add_le _ _
    _ ≤ (opNorm ((((1 - lam : ℝ) ^ 2 : ℝ) : ℂ) • (J * P * J)) +
          opNorm (((1 - lam : ℝ) : ℂ) • (J * P * R))) +
        (opNorm (((1 - lam : ℝ) : ℂ) • (R * P * J)) + opNorm (R * P * R)) :=
        add_le_add (opNorm_add_le _ _) (opNorm_add_le _ _)
    _ ≤ (1 - lam) ^ 2 * charBias d b val + 2 * lam * (1 - lam) + lam ^ 2 := by linarith

/-- **Lemma 6.1 (`TZ '24`, p. 26 — Character Bias Amplification):**
for any undirected `lam`-spectral expander (`lam ≤ 1`), any labeling `val : V → ZMod d'`, and any
character `χ_b` of `ZMod d`,
`‖𝔼_{RW}[χ_b(∑_{i ≤ n} val(v_i))]‖ ≤ ((1 - lam)² · bias_{χ_b}(val) + 2 lam (1 - lam) + lam²) ^ ((n + 1) / 2)`. -/
theorem tz24_lemma_6_1 [Nonempty V] [Nonempty L] {G : AKSGraph V L} {lam : ℝ}
    (hG : IsUndirectedExpander G lam) (hlam1 : lam ≤ 1)
    (n d : ℕ) [NeZero d] {d' : ℕ} (b : ZMod d) (val : V → ZMod d') :
    ‖∑ r : ZMod d, zmodChar d b r * (sumWalkDist G n d val r : ℂ)‖ ≤
      ((1 - lam) ^ 2 * charBias d b val + 2 * lam * (1 - lam) + lam ^ 2) ^ ((n + 1) / 2) := by
  rw [sumWalkDist_fourier_eq hG n d b val]
  have hspec := walkMatC_isSpectralMatC hG
  set W := walkMatC G
  set P := charDiagMat d b val
  set B := (1 - lam) ^ 2 * charBias d b val + 2 * lam * (1 - lam) + lam ^ 2
  have hWP1 : opNorm (W * P) ≤ 1 := by
    calc opNorm (W * P) ≤ opNorm W * opNorm P := opNorm_mul_le W P
      _ ≤ 1 * 1 := mul_le_mul (hspec.opNorm_le_one hlam1) (opNorm_charDiagMat_le_one d b val)
          (opNorm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hB0 : 0 ≤ B :=
    add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) (charBias_nonneg d b val))
      (mul_nonneg (mul_nonneg (by norm_num) hG.2.1) (by linarith))) (sq_nonneg lam)
  have hWP2 : opNorm ((W * P) ^ 2) ≤ B := by
    have hsq : (W * P) ^ 2 = (W * P * W) * P := by simp [sq, Matrix.mul_assoc]
    rw [hsq]
    calc opNorm ((W * P * W) * P) ≤ opNorm (W * P * W) * opNorm P := opNorm_mul_le _ _
      _ ≤ B * 1 := mul_le_mul (opNorm_walk_char_walk_le hG hlam1 d b val)
          (opNorm_charDiagMat_le_one d b val) (opNorm_nonneg _) hB0
      _ = B := mul_one _
  have hop_pow : opNorm ((W * P) ^ (n + 1)) ≤ B ^ ((n + 1) / 2) := by
    set q := (n + 1) / 2
    set rem := (n + 1) % 2
    have hdiv : n + 1 = 2 * q + rem := (Nat.div_add_mod (n + 1) 2).symm
    have hrem : rem = 0 ∨ rem = 1 := by
      have : rem < 2 := Nat.mod_lt _ (by norm_num)
      omega
    have hq_bound : ∀ k : ℕ, opNorm (((W * P) ^ 2) ^ k) ≤ B ^ k := by
      intro k
      cases k with
      | zero => simpa using opNorm_one_le (V := V)
      | succ k =>
          exact (opNorm_pow_le_succ ((W * P) ^ 2) k).trans
            (pow_le_pow_left₀ (opNorm_nonneg _) hWP2 (k + 1))
    rw [hdiv, pow_add, pow_mul]
    rcases hrem with hr | hr
    · rw [hr, pow_zero, Matrix.mul_one]
      exact hq_bound q
    · rw [hr, pow_one]
      calc opNorm (((W * P) ^ 2) ^ q * (W * P))
          ≤ opNorm (((W * P) ^ 2) ^ q) * opNorm (W * P) := opNorm_mul_le _ _
        _ ≤ B ^ q * 1 :=
            mul_le_mul (hq_bound q) hWP1 (opNorm_nonneg _) (pow_nonneg hB0 q)
        _ = B ^ q := mul_one _
  calc ‖cInner (oneVec V) ((W * P) ^ (n + 1) *ᵥ oneVec V)‖
      ≤ opNorm ((W * P) ^ (n + 1)) * cNorm (oneVec V) * cNorm (oneVec V) :=
        norm_cInner_mulVec_le _ _ _
    _ = opNorm ((W * P) ^ (n + 1)) := by rw [cNorm_oneVec, mul_one, mul_one]
    _ ≤ B ^ ((n + 1) / 2) := hop_pow

end BiasAmplification

/-! ## Section 3: Unitary Flow Matrix, `Theorem 1.5` (`Sum_d`), and `Corollary 6.1` (`Parity`) -/

section SumDFooling

variable {V L : Type} [Fintype V] [DecidableEq V] [Fintype L]

/-- **Unitary diagonal flow matrix (`TZ '24`, Section 6.2, p. 28):**
for `P = charDiagMat d b val` with bias `μ = charBias d b val`,
`flowMat P 0 0 = μ`, `flowMat P 1 0 = √(1 - μ²)`, `flowMat P 0 1 = √(1 - μ²)`, and
`flowMat P 1 1 ≤ 1`. -/
theorem flowMat_charDiagMat [Nonempty V] (d : ℕ) {d' : ℕ} (b : ZMod d) (val : V → ZMod d') :
    flowMat (charDiagMat d b val) 0 0 = charBias d b val ∧
    flowMat (charDiagMat d b val) 1 0 = Real.sqrt (1 - charBias d b val ^ 2) ∧
    flowMat (charDiagMat d b val) 0 1 = Real.sqrt (1 - charBias d b val ^ 2) ∧
    flowMat (charDiagMat d b val) 1 1 ≤ 1 := by
  set P := charDiagMat d b val
  set μ := charBias d b val
  have h00 : flowMat P 0 0 = μ := by
    rw [flowMat_zero_zero, cInner_oneVec_charDiagMat]; rfl
  have h10 : flowMat P 1 0 = Real.sqrt (1 - μ ^ 2) := by
    rw [flowMat_one_zero]
    have hpyth := pythagoras_proj (P *ᵥ oneVec V)
    rw [cNormSq_charDiagMat_mulVec, cNormSq_oneVec] at hpyth
    have h0sq : cNormSq (projZero V *ᵥ (P *ᵥ oneVec V)) = μ ^ 2 := by
      rw [projZero, rankOne_mulVec, cInner_oneVec_charDiagMat, cNormSq_smul, cNormSq_oneVec,
        mul_one]
      rfl
    have h1sq : cNormSq (projOne V *ᵥ (P *ᵥ oneVec V)) = 1 - μ ^ 2 := by linarith
    unfold cNorm
    rw [h1sq]
  have h01 : flowMat P 0 1 = Real.sqrt (1 - μ ^ 2) := by
    rw [flowMat_zero_one]
    have hpyth := pythagoras_proj (Pᴴ *ᵥ oneVec V)
    rw [cNormSq_charDiagMat_conjTranspose_mulVec, cNormSq_oneVec] at hpyth
    have hinner : ‖cInner (oneVec V) (Pᴴ *ᵥ oneVec V)‖ = μ := by
      rw [cInner_mulVec, Matrix.conjTranspose_conjTranspose, ← norm_star, cInner_conj_symm,
        cInner_oneVec_charDiagMat]
      rfl
    have h0sq : cNormSq (projZero V *ᵥ (Pᴴ *ᵥ oneVec V)) = μ ^ 2 := by
      rw [projZero, rankOne_mulVec, cNormSq_smul, cNormSq_oneVec, mul_one, hinner]
    have h1sq : cNormSq (projOne V *ᵥ (Pᴴ *ᵥ oneVec V)) = 1 - μ ^ 2 := by linarith
    unfold cNorm
    rw [h1sq]
  have h11 : flowMat P 1 1 ≤ 1 := by
    simp only [flowMat, projSub, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte]
    calc opNorm (projOne V * P * projOne V)
        ≤ opNorm (projOne V * P) * opNorm (projOne V) := opNorm_mul_le _ _
      _ ≤ (opNorm (projOne V) * opNorm P) * opNorm (projOne V) :=
          mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _)
      _ ≤ (1 * 1) * 1 :=
          mul_le_mul
            (mul_le_mul (opNorm_projOne_le (V := V)) (opNorm_charDiagMat_le_one d b val)
              (opNorm_nonneg _) zero_le_one)
            (opNorm_projOne_le (V := V)) (opNorm_nonneg _) (by norm_num)
      _ = 1 := by ring
  exact ⟨h00, h10, h01, h11⟩

/-- Entry-wise flow-matrix bound for `G P`:
`flowMat (walkMatC G * charDiagMat d b val) ≤_{e.w.} !![μ, √(1 - μ²); lam * √(1 - μ²), lam]`. -/
theorem flowMat_walk_mul_charDiagMat_le [Nonempty V] [Nonempty L] {G : AKSGraph V L} {lam : ℝ}
    (hG : IsUndirectedExpander G lam) (d : ℕ) {d' : ℕ} (b : ZMod d) (val : V → ZMod d') :
    EntryLe (flowMat (walkMatC G * charDiagMat d b val))
      !![charBias d b val, Real.sqrt (1 - charBias d b val ^ 2);
         lam * Real.sqrt (1 - charBias d b val ^ 2), lam] := by
  have hspec := walkMatC_isSpectralMatC hG
  have ⟨h00P, h10P, h01P, h11P⟩ := flowMat_charDiagMat d b val
  have hG_ent := flowMat_expander_entries hspec
  have hmul := flowMat_mul_le (walkMatC G) (charDiagMat d b val)
  intro i j
  fin_cases i <;> fin_cases j
  · have h := hmul 0 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, hG_ent.1, one_mul, hG_ent.2.1, zero_mul, add_zero,
      h00P] at h
    simpa using h
  · have h := hmul 0 1
    rw [Matrix.mul_apply, Fin.sum_univ_two, hG_ent.1, one_mul, hG_ent.2.1, zero_mul, add_zero,
      h01P] at h
    simpa using h
  · have h := hmul 1 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, hG_ent.2.2.1, zero_mul, zero_add, h10P] at h
    simpa using h.trans (mul_le_mul_of_nonneg_right hG_ent.2.2.2 (Real.sqrt_nonneg _))
  · have h := hmul 1 1
    rw [Matrix.mul_apply, Fin.sum_univ_two, hG_ent.2.2.1, zero_mul, zero_add] at h
    have hle := h.trans (mul_le_mul hG_ent.2.2.2 h11P (flowMat_nonneg _ 1 1) hG.2.1)
    simpa [mul_one] using hle

/-- Exact polynomial identity for Case 1 (`μ ≤ 3 λ`) of `Theorem 1.5`:
`5 λ - (3 (1 - λ)² λ + 2 λ (1 - λ) + λ²) = λ² (7 - 3 λ)`. -/
theorem tz24_thm15_case1_slack (lam : ℝ) :
    5 * lam - (3 * (1 - lam) ^ 2 * lam + 2 * lam * (1 - lam) + lam ^ 2) =
      lam ^ 2 * (7 - 3 * lam) := by
  ring

/-- Exact polynomial identity for Case 2 (`μ ≥ 3 λ`) of `Theorem 1.5`:
`1 - (μ + (1 / 2) * (1 - μ²)) = (1 / 2) * (1 - μ)²`. -/
theorem tz24_thm15_case2_slack (μ : ℝ) :
    1 - (μ + (1 / 2 : ℝ) * (1 - μ ^ 2)) = (1 / 2 : ℝ) * (1 - μ) ^ 2 := by
  ring

/-- **Per-character Fourier difference bound for `Theorem 1.5`:**
for `lam ≤ 1 / 6` and any character `χ_b` of `ZMod d`,
`‖∑ r, χ_b(r) * (sumWalkDist(r) - sumIndDist(r))‖ ≤ 10 * lam` (and strictly `< 10 * lam` when
`0 < lam`). Proved via `Lemma 6.1` (`μ ≤ 3 λ`) and Lemmas 3.4, 3.5, 3.3 + finite telescoping
(`μ ≥ 3 λ`, avoiding `0 / 0` at `μ = 1`). -/
theorem tz24_sum_mod_d_char_diff_bound [Nonempty V] [Nonempty L] {G : AKSGraph V L} {lam : ℝ}
    (hG : IsUndirectedExpander G lam) (hlam : lam ≤ 1 / 6)
    (n d : ℕ) [NeZero d] {d' : ℕ} (b : ZMod d) (val : V → ZMod d') :
    ‖∑ r : ZMod d, zmodChar d b r * ((sumWalkDist G n d val r - sumIndDist n d val r : ℝ) : ℂ)‖ ≤
      10 * lam ∧
    (0 < lam →
      ‖∑ r : ZMod d, zmodChar d b r * ((sumWalkDist G n d val r - sumIndDist n d val r : ℝ) : ℂ)‖ <
        10 * lam) := by
  have hlam0 : 0 ≤ lam := hG.2.1
  have hlam1 : lam ≤ 1 := by linarith
  have hsplit : ∑ r : ZMod d,
      zmodChar d b r * ((sumWalkDist G n d val r - sumIndDist n d val r : ℝ) : ℂ) =
      (∑ r : ZMod d, zmodChar d b r * (sumWalkDist G n d val r : ℂ)) -
      (∑ r : ZMod d, zmodChar d b r * (sumIndDist n d val r : ℂ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => by push_cast; ring
  rw [hsplit]
  cases n with
  | zero =>
      have heq : (∑ r : ZMod d, zmodChar d b r * (sumWalkDist G 0 d val r : ℂ)) =
          ∑ r : ZMod d, zmodChar d b r * (sumIndDist 0 d val r : ℂ) :=
        Finset.sum_congr rfl fun r _ => by rw [sumWalkDist_zero_eq_sumIndDist]
      rw [heq, sub_self, norm_zero]
      exact ⟨by linarith, fun hlp => by linarith⟩
  | succ m =>
      by_cases hlam_zero : lam = 0
      · subst hlam_zero
        have hspec := walkMatC_isSpectralMatC hG
        have h0 : opNorm (walkMatC G - projZero V) = 0 :=
          le_antisymm hspec.opNorm_sub_projZero_le (opNorm_nonneg _)
        have hGJ : walkMatC G = projZero V := sub_eq_zero.mp (matrix_eq_zero_of_opNorm_eq_zero h0)
        rw [sumWalkDist_fourier_eq hG (m + 1) d b val, (sumIndDist_fourier_eq hG (m + 1) d b val).1,
          (sumIndDist_fourier_eq hG (m + 1) d b val).2]
        have hmat : walkMatC G * charDiagMat d b val =
            projZero V * (walkMatC G * charDiagMat d b val) := by
          rw [hGJ, ← Matrix.mul_assoc, projZero_mul_projZero]
        rw [← hmat, sub_self, norm_zero]
        exact ⟨by norm_num, fun hlp => (lt_irrefl 0 hlp).elim⟩
      · have hlam_pos : 0 < lam := lt_of_le_of_ne hlam0 (Ne.symm hlam_zero)
        suffices hstrict :
            ‖(∑ r : ZMod d, zmodChar d b r * (sumWalkDist G (m + 1) d val r : ℂ)) -
              (∑ r : ZMod d, zmodChar d b r * (sumIndDist (m + 1) d val r : ℂ))‖ < 10 * lam by
          exact ⟨hstrict.le, fun _ => hstrict⟩
        set μ := charBias d b val
        have hμ0 : 0 ≤ μ := charBias_nonneg d b val
        have hμ1 : μ ≤ 1 := charBias_le_one d b val
        by_cases hcase : μ ≤ 3 * lam
        · -- Case 1: `μ ≤ 3 * lam`, bounded by `Lemma 6.1` + triangle inequality.
          have hamp := tz24_lemma_6_1 hG hlam1 (m + 1) d b val
          have hbase_lt : (1 - lam) ^ 2 * μ + 2 * lam * (1 - lam) + lam ^ 2 < 5 * lam := by
            have h1 : (1 - lam) ^ 2 * μ ≤ (1 - lam) ^ 2 * (3 * lam) :=
              mul_le_mul_of_nonneg_left hcase (sq_nonneg _)
            have hsl := tz24_thm15_case1_slack lam
            have hpos_sl : 0 < lam ^ 2 * (7 - 3 * lam) :=
              mul_pos (sq_pos_of_pos hlam_pos) (by linarith)
            linarith
          have hbase_nn : 0 ≤ (1 - lam) ^ 2 * μ + 2 * lam * (1 - lam) + lam ^ 2 := by
            nlinarith [sq_nonneg (1 - lam), sq_nonneg lam]
          have hq_pos : 1 ≤ (m + 2) / 2 := by omega
          have hpow_lt : ((1 - lam) ^ 2 * μ + 2 * lam * (1 - lam) + lam ^ 2) ^ ((m + 2) / 2) <
              5 * lam := by
            obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hq_pos
            rw [hk, pow_succ']
            have hle1 : ((1 - lam) ^ 2 * μ + 2 * lam * (1 - lam) + lam ^ 2) ^ k ≤ 1 :=
              pow_le_one₀ hbase_nn (by linarith)
            calc _ ≤ ((1 - lam) ^ 2 * μ + 2 * lam * (1 - lam) + lam ^ 2) * 1 :=
                  mul_le_mul_of_nonneg_left hle1 hbase_nn
              _ = (1 - lam) ^ 2 * μ + 2 * lam * (1 - lam) + lam ^ 2 := mul_one _
              _ < 5 * lam := hbase_lt
          have hRW_lt : ‖∑ r : ZMod d, zmodChar d b r * (sumWalkDist G (m + 1) d val r : ℂ)‖ <
              5 * lam := hamp.trans_lt hpow_lt
          have hInd_le : ‖∑ r : ZMod d, zmodChar d b r * (sumIndDist (m + 1) d val r : ℂ)‖ ≤
              5 * lam := by
            rw [(sumIndDist_fourier_eq hG (m + 1) d b val).1, norm_pow]
            change μ ^ (m + 2) ≤ 5 * lam
            calc μ ^ (m + 2) ≤ (3 * lam) ^ (m + 2) := pow_le_pow_left₀ hμ0 hcase _
              _ = (3 * lam) * (3 * lam) ^ (m + 1) := pow_succ' _ _
              _ ≤ (3 * lam) * 1 :=
                  mul_le_mul_of_nonneg_left (pow_le_one₀ (by linarith) (by linarith)) (by linarith)
              _ ≤ 5 * lam := by linarith
          calc ‖(∑ r : ZMod d, zmodChar d b r * (sumWalkDist G (m + 1) d val r : ℂ)) -
                  (∑ r : ZMod d, zmodChar d b r * (sumIndDist (m + 1) d val r : ℂ))‖
              ≤ ‖∑ r : ZMod d, zmodChar d b r * (sumWalkDist G (m + 1) d val r : ℂ)‖ +
                ‖∑ r : ZMod d, zmodChar d b r * (sumIndDist (m + 1) d val r : ℂ)‖ :=
                norm_sub_le _ _
            _ < 5 * lam + 5 * lam := add_lt_add_of_lt_of_le hRW_lt hInd_le
            _ = 10 * lam := by ring
        · -- Case 2: `3 * lam < μ`, bounded by Lemmas 3.4, 3.5, 3.3 + finite telescoping (`≤ 3 λ`).
          have h3lam : 3 * lam ≤ μ := le_of_not_ge hcase
          set σ := Real.sqrt (1 - μ ^ 2)
          have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
          have hσsq : σ ^ 2 = 1 - μ ^ 2 := Real.sq_sqrt (by nlinarith)
          set A : Matrix (Fin 2) (Fin 2) ℝ := !![μ, σ; lam * σ, lam]
          have hA_nn : NonnegMat A := fun i j => by
            fin_cases i <;> fin_cases j <;> simp [A] <;> positivity
          have hda : A 1 1 < A 0 0 := by simp [A]; linarith
          set M : Matrix V V ℂ := walkMatC G * charDiagMat d b val
          have hlem34 := tz24_lemma_3_4 (m + 2) (fun _ : Fin (m + 2) => M)
          rw [revMatProd_const M (m + 2), revMatProd_const (projZero V * M) (m + 2),
            ← sumWalkDist_fourier_eq hG (m + 1) d b val,
            ← (sumIndDist_fourier_eq hG (m + 1) d b val).2,
            ← (sumIndDist_fourier_eq hG (m + 1) d b val).1] at hlem34
          have hlem35 := tz24_lemma_3_5 (m + 2) (fun _ : Fin (m + 2) => flowMat M) A
            (fun _ => flowMat_nonneg M) (fun _ => flowMat_walk_mul_charDiagMat_le hG d b val)
          have hlem33 := tz24_lemma_3_3 hA_nn hda (m + 1)
          have hdiff_pos : 0 < μ - lam := by linarith
          have hrat1 : μ / (μ - lam) ≤ 3 / 2 := by rw [div_le_iff₀ hdiff_pos]; linarith
          have hrat2 : lam / (μ - lam) ≤ 1 / 2 := by rw [div_le_iff₀ hdiff_pos]; linarith
          have hbase_le1 : μ + σ * (lam * σ) / (μ - lam) ≤ 1 := by
            have hEq : σ * (lam * σ) / (μ - lam) = (lam / (μ - lam)) * (1 - μ ^ 2) := by
              have h1 : σ * σ = 1 - μ ^ 2 := by rw [← sq, hσsq]
              calc σ * (lam * σ) / (μ - lam) = lam * (σ * σ) / (μ - lam) := by ring
                _ = lam * (1 - μ ^ 2) / (μ - lam) := by rw [h1]
                _ = (lam / (μ - lam)) * (1 - μ ^ 2) := by ring
            rw [hEq]
            have h1 : (lam / (μ - lam)) * (1 - μ ^ 2) ≤ (1 / 2 : ℝ) * (1 - μ ^ 2) :=
              mul_le_mul_of_nonneg_right hrat2 (by nlinarith)
            have hsl := tz24_thm15_case2_slack μ
            nlinarith [sq_nonneg (1 - μ)]
          have hbase_nn : 0 ≤ μ + σ * (lam * σ) / (μ - lam) := by positivity
          have hsum_le : ∑ k ∈ Finset.range (m + 1),
                μ ^ k * (μ + σ * (lam * σ) / (μ - lam)) ^ (m - k) ≤
              ∑ k ∈ Finset.range (m + 1), μ ^ k := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hpow : (μ + σ * (lam * σ) / (μ - lam)) ^ (m - k) ≤ 1 :=
              pow_le_one₀ hbase_nn hbase_le1
            nlinarith [pow_nonneg hμ0 k]
          have hpref_le : μ * σ * (lam * σ) / (μ - lam) ≤
              (3 / 2 : ℝ) * lam * (1 + μ) * (1 - μ) := by
            have hEq : μ * σ * (lam * σ) / (μ - lam) =
                (μ / (μ - lam)) * (lam * (1 + μ) * (1 - μ)) := by
              have h1 : σ * σ = (1 + μ) * (1 - μ) := by rw [← sq, hσsq]; ring
              calc μ * σ * (lam * σ) / (μ - lam)
                  = μ * (lam * (σ * σ)) / (μ - lam) := by ring
                _ = μ * (lam * ((1 + μ) * (1 - μ))) / (μ - lam) := by rw [h1]
                _ = (μ / (μ - lam)) * (lam * (1 + μ) * (1 - μ)) := by ring
            rw [hEq]
            have hnn : 0 ≤ lam * (1 + μ) * (1 - μ) := by nlinarith
            have h1 := mul_le_mul_of_nonneg_right hrat1 hnn
            linarith
          have hle3 : (A ^ (m + 2)) 0 0 - (A 0 0) ^ (m + 2) ≤ 3 * lam := by
            simp only [A, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val_fin_one, Nat.add_sub_cancel] at hlem33
            have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (m + 1),
                μ ^ k * (μ + σ * (lam * σ) / (μ - lam)) ^ (m - k) :=
              Finset.sum_nonneg fun k _ => mul_nonneg (pow_nonneg hμ0 k) (pow_nonneg hbase_nn _)
            have htel := finite_geom_telescope_le_one hμ0 (m + 1)
            calc (A ^ (m + 2)) 0 0 - (A 0 0) ^ (m + 2)
                ≤ (μ * σ * (lam * σ) / (μ - lam)) *
                    ∑ k ∈ Finset.range (m + 1),
                      μ ^ k * (μ + σ * (lam * σ) / (μ - lam)) ^ (m - k) := hlem33
              _ ≤ ((3 / 2 : ℝ) * lam * (1 + μ) * (1 - μ)) *
                    ∑ k ∈ Finset.range (m + 1), μ ^ k :=
                  mul_le_mul hpref_le hsum_le hsum_nn (by nlinarith)
              _ = (3 / 2 : ℝ) * lam * (1 + μ) * ((1 - μ) * ∑ k ∈ Finset.range (m + 1), μ ^ k) := by
                  ring
              _ ≤ (3 / 2 : ℝ) * lam * (1 + μ) * 1 :=
                  mul_le_mul_of_nonneg_left htel (by nlinarith)
              _ ≤ 3 * lam := by nlinarith
          have hle_all :
              ‖(∑ r : ZMod d, zmodChar d b r * (sumWalkDist G (m + 1) d val r : ℂ)) -
                (∑ r : ZMod d, zmodChar d b r * (sumIndDist (m + 1) d val r : ℂ))‖ ≤ 3 * lam :=
            (hlem34.trans hlem35).trans hle3
          linarith

/-- **Flagship Theorem 1.5 (`TZ '24`, p. 5 & p. 27 — Bias-Independent Fooling of `Sum_d`):**
for any undirected `lam`-spectral expander `G` with `lam ≤ 1 / 6`, any `d ≥ 2` (`[NeZero d]`),
any labeling `val : V → ZMod d'`, and any walk length `n`:
1. `tvDist (sumWalkDist G n d val) (sumIndDist n d val) ≤ 5 * √d * lam` unconditionally;
2. `tvDist (sumWalkDist G n d val) (sumIndDist n d val) < 5 * √d * lam` strictly whenever
   `0 < lam`. -/
theorem tz24_theorem_1_5 [Nonempty V] [Nonempty L] {G : AKSGraph V L} {lam : ℝ}
    (hG : IsUndirectedExpander G lam) (hlam : lam ≤ 1 / 6)
    (n d : ℕ) [NeZero d] {d' : ℕ} (val : V → ZMod d') :
    tvDist (sumWalkDist G n d val) (sumIndDist n d val) ≤ 5 * Real.sqrt (d : ℝ) * lam ∧
    (0 < lam →
      tvDist (sumWalkDist G n d val) (sumIndDist n d val) < 5 * Real.sqrt (d : ℝ) * lam) := by
  have hle : tvDist (sumWalkDist G n d val) (sumIndDist n d val) ≤
      5 * Real.sqrt (d : ℝ) * lam := by
    have hxor := tz24_lemma_2_1_xor (d := d) (sumWalkDist G n d val) (sumIndDist n d val)
      (by linarith [hG.2.1] : 0 ≤ 10 * lam)
      (fun b => (tz24_sum_mod_d_char_diff_bound hG hlam n d b val).1)
    linarith
  refine ⟨hle, fun hlam_pos => ?_⟩
  set M := Finset.univ.sup' Finset.univ_nonempty (fun b : ZMod d =>
    ‖∑ r : ZMod d, zmodChar d b r * ((sumWalkDist G n d val r - sumIndDist n d val r : ℝ) : ℂ)‖)
  have hM_nn : 0 ≤ M :=
    (norm_nonneg _).trans (Finset.le_sup' (fun b : ZMod d =>
      ‖∑ r : ZMod d, zmodChar d b r * ((sumWalkDist G n d val r - sumIndDist n d val r : ℝ) : ℂ)‖)
      (Finset.mem_univ (0 : ZMod d)))
  have hM_lt : M < 10 * lam :=
    (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun b _ =>
      (tz24_sum_mod_d_char_diff_bound hG hlam n d b val).2 hlam_pos
  have hxor := tz24_lemma_2_1_xor (d := d) (sumWalkDist G n d val) (sumIndDist n d val) hM_nn
    (fun b => Finset.le_sup' (fun b' : ZMod d =>
      ‖∑ r : ZMod d, zmodChar d b' r * ((sumWalkDist G n d val r - sumIndDist n d val r : ℝ) : ℂ)‖)
      (Finset.mem_univ b))
  have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))
  calc tvDist (sumWalkDist G n d val) (sumIndDist n d val)
      ≤ (Real.sqrt (d : ℝ) / 2) * M := hxor
    _ < (Real.sqrt (d : ℝ) / 2) * (10 * lam) :=
        mul_lt_mul_of_pos_left hM_lt (by positivity)
    _ = 5 * Real.sqrt (d : ℝ) * lam := by ring

/-- Convert a Boolean vertex labeling `val : V → Bool` to a `ZMod 2` labeling. -/
def boolToZMod2 (val : V → Bool) (v : V) : ZMod 2 :=
  if val v then 1 else 0

/-- Boolean parity test function `Parity(x_0, …, x_n) = xor_i x_i`. -/
def boolParity {n : ℕ} (xs : Fin (n + 1) → Bool) : Bool :=
  decide (sumModD 2 (fun i => if xs i then (1 : ZMod 2) else 0) = 1)

/-- Distribution of `Parity(val(RW_G^{n+1}))` on `Bool`. -/
noncomputable def parityWalkDist (G : AKSGraph V L) (n : ℕ) (val : V → Bool) (b : Bool) : ℝ :=
  PNP.AKS87ExpanderWalkHittingCore.avg (fun p : V × (Fin n → L) =>
    if boolParity (fun i => val (PNP.AKS87ExpanderWalkHittingCore.walkPath G n p.1 p.2 i)) = b
    then (1 : ℝ) else 0)

/-- Distribution of `Parity(val(Ind_V^{n+1}))` on `Bool`. -/
noncomputable def parityIndDist (n : ℕ) (val : V → Bool) (b : Bool) : ℝ :=
  PNP.AKS87ExpanderWalkHittingCore.avg (fun vs : Fin (n + 1) → V =>
    if boolParity (fun i => val (vs i)) = b then (1 : ℝ) else 0)

/-- Boolean bias (`TZ '24`, Definition 6.2): `|𝔼_v (-1)^{val(v)}|`. -/
noncomputable def boolBias (val : V → Bool) : ℝ :=
  |PNP.AKS87ExpanderWalkHittingCore.avg (fun v : V => if val v then (-1 : ℝ) else 1)|

/-- Boolean bias `Definition 6.2` agrees identically with `charBias 2 1 (boolToZMod2 val)`. -/
theorem boolBias_eq_charBias [Nonempty V] (val : V → Bool) :
    boolBias val = charBias 2 1 (boolToZMod2 val) := by
  unfold boolBias charBias
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← cAvg_ofReal]
  congr 2
  funext v
  unfold boolToZMod2 zmodChar omegaD
  cases h : val v
  · simp
  · have h1 : ((1 : ZMod 2).val : ℕ) = 1 := rfl
    simp only [Bool.false_eq_true, ↓reduceIte, h1, mul_one, pow_one, Complex.ofReal_neg,
      Complex.ofReal_one]
    have harg : ((2 * Real.pi / ((2 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I := by
      push_cast; ring
    have hval1 : (((1 : ℕ) : ZMod 2)).val = 1 := rfl
    rw [harg, Complex.exp_pi_mul_I, hval1, mul_one, pow_one]

/-- `tvDist` of Boolean `Parity` equals `tvDist` of `Sum_2` over `ZMod 2`. -/
theorem tvDist_parity_eq_sum2 (G : AKSGraph V L) (n : ℕ) (val : V → Bool) :
    tvDist (parityWalkDist G n val) (parityIndDist n val) =
      tvDist (sumWalkDist G n 2 (boolToZMod2 val)) (sumIndDist n 2 (boolToZMod2 val)) := by
  have hwalk1 : parityWalkDist G n val true = sumWalkDist G n 2 (boolToZMod2 val) 1 := by
    unfold parityWalkDist sumWalkDist boolParity boolToZMod2
    congr 1; funext p; simp
  have hwalk0 : parityWalkDist G n val false = sumWalkDist G n 2 (boolToZMod2 val) 0 := by
    unfold parityWalkDist sumWalkDist boolParity boolToZMod2
    congr 1; funext p
    have hne : ∀ z : ZMod 2, z ≠ 1 ↔ z = 0 := by decide
    simp [hne]
  have hind1 : parityIndDist n val true = sumIndDist n 2 (boolToZMod2 val) 1 := by
    unfold parityIndDist sumIndDist boolParity boolToZMod2
    congr 1; funext vs; simp
  have hind0 : parityIndDist n val false = sumIndDist n 2 (boolToZMod2 val) 0 := by
    unfold parityIndDist sumIndDist boolParity boolToZMod2
    congr 1; funext vs
    have hne : ∀ z : ZMod 2, z ≠ 1 ↔ z = 0 := by decide
    simp [hne]
  unfold tvDist
  rw [Fintype.sum_bool, hwalk1, hwalk0, hind1, hind0]
  have hz2 : ∑ s : ZMod 2,
      |sumWalkDist G n 2 (boolToZMod2 val) s - sumIndDist n 2 (boolToZMod2 val) s| =
      |sumWalkDist G n 2 (boolToZMod2 val) 0 - sumIndDist n 2 (boolToZMod2 val) 0| +
      |sumWalkDist G n 2 (boolToZMod2 val) 1 - sumIndDist n 2 (boolToZMod2 val) 1| := by
    have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
  rw [hz2]
  ring

/-- **Corollary 6.1 (`TZ '24`, p. 29 — Bias-Independent Fooling of `Parity`):**
for any undirected `lam`-spectral expander `G` with `lam ≤ 1 / 6` and any Boolean labeling
`val : V → Bool`,
`tvDist (parityWalkDist G n val) (parityIndDist n val) ≤ 5 * √2 * lam` (and strictly `<` when
`0 < lam`). -/
theorem tz24_corollary_6_1 [Nonempty V] [Nonempty L] {G : AKSGraph V L} {lam : ℝ}
    (hG : IsUndirectedExpander G lam) (hlam : lam ≤ 1 / 6)
    (n : ℕ) (val : V → Bool) :
    tvDist (parityWalkDist G n val) (parityIndDist n val) ≤ 5 * Real.sqrt 2 * lam ∧
    (0 < lam →
      tvDist (parityWalkDist G n val) (parityIndDist n val) < 5 * Real.sqrt 2 * lam) := by
  rw [tvDist_parity_eq_sum2]
  simpa using tz24_theorem_1_5 hG hlam n 2 (boolToZMod2 val)

end SumDFooling

/-! ## Section 4: Heaviest-Label Character Bias Bound (`Lemma 7.1`, `Proposition 1.6`) -/

section HeaviestLabelBias

/-- Key cosine inequality for `Lemma 7.1`: for `d ≥ 2` and distinct indices `j ≠ ℓ` in `Fin d`,
`cos(2π (j - ℓ) / d) ≤ cos(2π / d)`. -/
theorem cos_two_pi_sub_le {d : ℕ} (hd : 2 ≤ d) {j ℓ : Fin d} (hne : j ≠ ℓ) :
    Real.cos (2 * Real.pi * ((j.1 : ℝ) - (ℓ.1 : ℝ)) / (d : ℝ)) ≤
      Real.cos (2 * Real.pi / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hpi : 0 < Real.pi := Real.pi_pos
  set k : ℕ := if j.1 ≤ ℓ.1 then ℓ.1 - j.1 else j.1 - ℓ.1
  have hk_pos : 1 ≤ k := by
    have hval_ne : j.1 ≠ ℓ.1 := fun h => hne (Fin.ext h)
    simp only [k]
    split_ifs <;> omega
  have hk_lt : k < d := by
    have hj := j.2; have hℓ := ℓ.2
    simp only [k]
    split_ifs <;> omega
  have hcos_k : Real.cos (2 * Real.pi * ((j.1 : ℝ) - (ℓ.1 : ℝ)) / (d : ℝ)) =
      Real.cos (2 * Real.pi * (k : ℝ) / (d : ℝ)) := by
    simp only [k]
    split_ifs with hle
    · rw [Nat.cast_sub hle]
      have harg : 2 * Real.pi * ((j.1 : ℝ) - (ℓ.1 : ℝ)) / (d : ℝ) =
          -(2 * Real.pi * ((ℓ.1 : ℝ) - (j.1 : ℝ)) / (d : ℝ)) := by ring
      rw [harg, Real.cos_neg]
    · have hlt : ℓ.1 ≤ j.1 := by omega
      rw [Nat.cast_sub hlt]
  rw [hcos_k]
  set m : ℕ := min k (d - k)
  have hm_ge1 : 1 ≤ m := by simp only [m]; omega
  have hm_half : 2 * m ≤ d := by simp only [m]; omega
  have hcos_m : Real.cos (2 * Real.pi * (k : ℝ) / (d : ℝ)) =
      Real.cos (2 * Real.pi * (m : ℝ) / (d : ℝ)) := by
    by_cases hkm : k ≤ d - k
    · have : m = k := min_eq_left hkm
      rw [this]
    · have hgt : d - k ≤ k := by omega
      have hm_eq : m = d - k := min_eq_right hgt
      rw [hm_eq, Nat.cast_sub hk_lt.le]
      have harg : 2 * Real.pi * (k : ℝ) / (d : ℝ) =
          2 * Real.pi - 2 * Real.pi * ((d : ℝ) - (k : ℝ)) / (d : ℝ) := by
        field_simp [hd_pos.ne']
        ring
      rw [harg, Real.cos_two_pi_sub]
  rw [hcos_m]
  have hbase_nn : 0 ≤ 2 * Real.pi / (d : ℝ) := by positivity
  have hbase_le_m : 2 * Real.pi / (d : ℝ) ≤ 2 * Real.pi * (m : ℝ) / (d : ℝ) := by
    have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge1
    rw [div_le_div_iff_of_pos_right hd_pos]
    nlinarith
  have hm_le_pi : 2 * Real.pi * (m : ℝ) / (d : ℝ) ≤ Real.pi := by
    rw [div_le_iff₀ hd_pos]
    have hm_r : 2 * (m : ℝ) ≤ (d : ℝ) := by exact_mod_cast hm_half
    nlinarith
  exact Real.strictAntiOn_cos.antitoneOn ⟨hbase_nn, hbase_le_m.trans hm_le_pi⟩
    ⟨hbase_nn.trans hbase_le_m, hm_le_pi⟩ hbase_le_m

/-- **Lemma 7.1 (`TZ '24`, p. 29):** for any integer `d ≥ 2`, any probability vector `α : Fin d → ℝ`
(`∀ j, 0 ≤ α j`, `∑ j, α j = 1`), and `αmax = max_j α j`,
`‖∑ j, α j · ω_d^j‖ ≤ √(1 - (1 - cos(2π / d)) * (1 - αmax))`. -/
theorem tz24_lemma_7_1 {d : ℕ} (hd : 2 ≤ d) (α : Fin d → ℝ)
    (hα_nn : ∀ j : Fin d, 0 ≤ α j) (hα_sum : ∑ j : Fin d, α j = 1) :
    let αmax := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) α
    ‖∑ j : Fin d, (α j : ℂ) * omegaD d ^ j.1‖ ≤
      Real.sqrt (1 - (1 - Real.cos (2 * Real.pi / (d : ℝ))) * (1 - αmax)) := by
  dsimp only
  set hne : (Finset.univ : Finset (Fin d)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  set αmax := Finset.univ.sup' hne α
  have hle_max : ∀ j : Fin d, α j ≤ αmax := fun j => Finset.le_sup' α (Finset.mem_univ j)
  set θ : Fin d → ℝ := fun j => 2 * Real.pi * (j.1 : ℝ) / (d : ℝ)
  have hω : ∀ j : Fin d, omegaD d ^ j.1 =
      (Real.cos (θ j) : ℂ) + (Real.sin (θ j) : ℂ) * Complex.I := by
    intro j
    unfold omegaD
    rw [← Complex.exp_nat_mul]
    have harg : (j.1 : ℂ) * (((2 * Real.pi / (d : ℝ) : ℝ) : ℂ) * Complex.I) =
        ((θ j : ℝ) : ℂ) * Complex.I := by
      simp only [θ]; push_cast; ring
    rw [harg, Complex.exp_mul_I]
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  set z : ℂ := ∑ j : Fin d, (α j : ℂ) * omegaD d ^ j.1
  have hz_re : z.re = ∑ j : Fin d, α j * Real.cos (θ j) := by
    simp only [z, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hω j]
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero, mul_one]
  have hz_im : z.im = ∑ j : Fin d, α j * Real.sin (θ j) := by
    simp only [z, Complex.im_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hω j]
    simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, zero_mul, add_zero, zero_add, mul_one]
  have hz_sq : ‖z‖ ^ 2 = ∑ j : Fin d, ∑ ℓ : Fin d, α j * α ℓ * Real.cos (θ j - θ ℓ) := by
    rw [Complex.sq_norm, Complex.normSq_apply, hz_re, hz_im, Finset.sum_mul_sum,
      Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [Real.cos_sub]
    ring
  have hsum_prod1 : ∑ j : Fin d, ∑ ℓ : Fin d, α j * α ℓ = 1 := by
    rw [← Finset.sum_mul_sum, hα_sum, one_mul]
  have hz_quad : ‖z‖ ^ 2 =
      1 - ∑ j : Fin d, ∑ ℓ : Fin d, α j * α ℓ * (1 - Real.cos (θ j - θ ℓ)) := by
    have hdiff : (∑ j : Fin d, ∑ ℓ : Fin d, α j * α ℓ) -
        ∑ j : Fin d, ∑ ℓ : Fin d, α j * α ℓ * (1 - Real.cos (θ j - θ ℓ)) =
        ∑ j : Fin d, ∑ ℓ : Fin d, α j * α ℓ * Real.cos (θ j - θ ℓ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ℓ _ => by ring
    linarith [hsum_prod1, hz_sq]
  have hquad_lb : (1 - Real.cos (2 * Real.pi / (d : ℝ))) * (1 - αmax) ≤
      ∑ j : Fin d, ∑ ℓ : Fin d, α j * α ℓ * (1 - Real.cos (θ j - θ ℓ)) := by
    have hcos_nonneg : 0 ≤ 1 - Real.cos (2 * Real.pi / (d : ℝ)) := by
      linarith [Real.cos_le_one (2 * Real.pi / (d : ℝ))]
    have hstep1 : ∑ j : Fin d, ∑ ℓ ∈ Finset.univ.erase j,
          α j * α ℓ * (1 - Real.cos (2 * Real.pi / (d : ℝ))) ≤
        ∑ j : Fin d, ∑ ℓ : Fin d, α j * α ℓ * (1 - Real.cos (θ j - θ ℓ)) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      have hdiag : α j * α j * (1 - Real.cos (θ j - θ j)) = 0 := by simp
      rw [hdiag, zero_add]
      refine Finset.sum_le_sum fun ℓ hℓ => ?_
      have hne_jℓ : j ≠ ℓ := (Finset.ne_of_mem_erase hℓ).symm
      have hθ : θ j - θ ℓ = 2 * Real.pi * ((j.1 : ℝ) - (ℓ.1 : ℝ)) / (d : ℝ) := by
        simp only [θ]; ring
      rw [hθ]
      have hcle := cos_two_pi_sub_le hd hne_jℓ
      have hprod_nn : 0 ≤ α j * α ℓ := mul_nonneg (hα_nn j) (hα_nn ℓ)
      nlinarith
    have hstep2 : ∑ j : Fin d, ∑ ℓ ∈ Finset.univ.erase j,
          α j * α ℓ * (1 - Real.cos (2 * Real.pi / (d : ℝ))) =
        (1 - Real.cos (2 * Real.pi / (d : ℝ))) * ∑ j : Fin d, α j * (1 - α j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      have herase : ∑ ℓ ∈ Finset.univ.erase j, α ℓ = 1 - α j := by
        have h := Finset.add_sum_erase Finset.univ α (Finset.mem_univ j)
        linarith
      rw [herase]
      ring
    have hstep3 : (1 - Real.cos (2 * Real.pi / (d : ℝ))) * (1 - αmax) ≤
        (1 - Real.cos (2 * Real.pi / (d : ℝ))) * ∑ j : Fin d, α j * (1 - α j) := by
      apply mul_le_mul_of_nonneg_left _ hcos_nonneg
      calc 1 - αmax = (∑ j : Fin d, α j) * (1 - αmax) := by rw [hα_sum, one_mul]
        _ = ∑ j : Fin d, α j * (1 - αmax) := Finset.sum_mul _ _ _
        _ ≤ ∑ j : Fin d, α j * (1 - α j) :=
            Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (by linarith [hle_max j]) (hα_nn j)
    linarith
  exact Real.le_sqrt_of_sq_le (by linarith)

/-- Density `ρ_a = |{v ∈ V : val v = a}| / |V|` of a label `a ∈ ZMod p`. -/
noncomputable def labelDensity {V : Type} [Fintype V] [DecidableEq V] {p : ℕ}
    (val : V → ZMod p) (a : ZMod p) : ℝ :=
  PNP.AKS87ExpanderWalkHittingCore.density (Finset.univ.filter fun v : V => val v = a)

/-- Maximum label density `ρ_max = max_{a ∈ ZMod p} ρ_a`. -/
noncomputable def maxLabelDensity {V : Type} [Fintype V] [DecidableEq V] {p : ℕ} [NeZero p]
    (val : V → ZMod p) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (labelDensity val)

/-- Minimum label density `ρ_min = min_{a ∈ ZMod p} ρ_a`. -/
noncomputable def minLabelDensity {V : Type} [Fintype V] [DecidableEq V] {p : ℕ} [NeZero p]
    (val : V → ZMod p) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (labelDensity val)

/-- Label densities sum to `1`. -/
theorem sum_labelDensity {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {p : ℕ} [NeZero p]
    (val : V → ZMod p) :
    ∑ a : ZMod p, labelDensity val a = 1 := by
  unfold labelDensity PNP.AKS87ExpanderWalkHittingCore.density
  rw [← PNP.AKS87ExpanderWalkHittingCore.avg_sum]
  have h1 : (fun v : V => ∑ a : ZMod p,
      PNP.AKS87ExpanderWalkHittingCore.ind (Finset.univ.filter fun u : V => val u = a) v) =
      fun _ => (1 : ℝ) := by
    funext v
    simp [PNP.AKS87ExpanderWalkHittingCore.ind]
  rw [h1, PNP.AKS87ExpanderWalkHittingCore.avg_const]

/-- **Bias-resilience remark (`TZ '24`, p. 5):** for `p ≥ 2`, `ρ_min ≤ 1 - ρ_max`, so dependence on
`1 - ρ_max` is always at least as strong as dependence on `ρ_min`. -/
theorem minLabelDensity_le_one_sub_maxLabelDensity {V : Type} [Fintype V] [DecidableEq V]
    [Nonempty V] {p : ℕ} [NeZero p] (hp : 2 ≤ p) (val : V → ZMod p) :
    minLabelDensity val ≤ 1 - maxLabelDensity val := by
  obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (labelDensity val)
  have hcard : 2 ≤ Fintype.card (ZMod p) := by rw [ZMod.card]; exact hp
  have hex : ∃ a₁ : ZMod p, a₁ ≠ a₀ := by
    by_contra hall
    have hsub : ∀ a : ZMod p, a = a₀ := fun a => by by_contra h; exact hall ⟨a, h⟩
    have hle1 : Fintype.card (ZMod p) ≤ 1 :=
      Fintype.card_le_one_iff.mpr fun x y => by rw [hsub x, hsub y]
    omega
  obtain ⟨a₁, ha₁⟩ := hex
  have hmin_le : minLabelDensity val ≤ labelDensity val a₁ :=
    Finset.inf'_le (labelDensity val) (Finset.mem_univ a₁)
  have hsum := sum_labelDensity val
  have hpair : labelDensity val a₀ + labelDensity val a₁ ≤ ∑ a : ZMod p, labelDensity val a := by
    have hsub : ({a₀, a₁} : Finset (ZMod p)) ⊆ Finset.univ := Finset.subset_univ _
    have h1 : ∑ a ∈ ({a₀, a₁} : Finset (ZMod p)), labelDensity val a ≤
        ∑ a ∈ (Finset.univ : Finset (ZMod p)), labelDensity val a :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ =>
        PNP.AKS87ExpanderWalkHittingCore.density_nonneg (Finset.univ.filter fun v : V => val v = a)
    rw [Finset.sum_pair ha₁.symm] at h1
    exact h1
  unfold maxLabelDensity
  linarith

/-- **Proposition 1.6 (`TZ '24`, p. 6 & p. 30 — Heaviest-Label Character Bias Bound):**
for a prime `p`, any labeling `val : V → ZMod p`, and any nontrivial character `b ≠ 0` of `ZMod p`,
`charBias p b val ≤ √(1 - (1 - cos(2π / p)) * (1 - maxLabelDensity val))`. -/
theorem tz24_prop_1_6 {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    {p : ℕ} (hp : Nat.Prime p) [NeZero p] (val : V → ZMod p) {b : ZMod p} (hb : b ≠ 0) :
    charBias p b val ≤
      Real.sqrt (1 - (1 - Real.cos (2 * Real.pi / (p : ℝ))) * (1 - maxLabelDensity val)) := by
  have hp2 : 2 ≤ p := hp.two_le
  -- `a ↦ b * a` is a bijection on `ZMod p` since `p` is prime and `b ≠ 0`.
  have hbij : Function.Bijective (fun a : ZMod p => b * a) := by
    rw [Finite.injective_iff_bijective.symm]
    intro a₁ a₂ heq
    dsimp only at heq
    have hdiff : b * (a₁ - a₂) = 0 := by rw [mul_sub, heq, sub_self]
    have hdvd : p ∣ b.val * (a₁ - a₂).val := by
      have h0 : (b * (a₁ - a₂)).val = 0 := by rw [hdiff, ZMod.val_zero]
      rw [ZMod.val_mul] at h0
      exact Nat.dvd_of_mod_eq_zero h0
    have hb_ndvd : ¬ p ∣ b.val := by
      have hb_pos : 0 < b.val := Nat.pos_of_ne_zero (fun h0 => hb ((ZMod.val_eq_zero b).mp h0))
      exact Nat.not_dvd_of_pos_of_lt hb_pos b.val_lt
    have hc_dvd : p ∣ (a₁ - a₂).val := (hp.dvd_mul.mp hdvd).resolve_left hb_ndvd
    have hc_zero : (a₁ - a₂).val = 0 := by
      by_contra hne
      exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hne) (a₁ - a₂).val_lt hc_dvd
    exact sub_eq_zero.mp ((ZMod.val_eq_zero _).mp hc_zero)
  let eMul : ZMod p ≃ ZMod p := Equiv.ofBijective (fun a : ZMod p => b * a) hbij
  let eFin : Fin p ≃ ZMod p :=
    { toFun := fun j => (j.1 : ZMod p)
      invFun := fun a => ⟨a.val, a.val_lt⟩
      left_inv := fun j => Fin.ext (ZMod.val_natCast_of_lt j.2)
      right_inv := fun a => ZMod.natCast_zmod_val a }
  let e : Fin p ≃ ZMod p := eFin.trans eMul.symm
  set α : Fin p → ℝ := fun j => labelDensity val (e j)
  have hα_nn : ∀ j : Fin p, 0 ≤ α j := fun j =>
    PNP.AKS87ExpanderWalkHittingCore.density_nonneg _
  have hα_sum : ∑ j : Fin p, α j = 1 := by
    calc ∑ j : Fin p, labelDensity val (e j)
        = ∑ a : ZMod p, labelDensity val a := Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = 1 := sum_labelDensity val
  have hsup_eq : Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) α =
      maxLabelDensity val := by
    apply le_antisymm
    · exact (Finset.sup'_le_iff _ _).mpr fun j _ =>
        Finset.le_sup' (labelDensity val) (Finset.mem_univ (e j))
    · exact (Finset.sup'_le_iff _ _).mpr fun a _ => by
        have h1 : labelDensity val a = α (e.symm a) := by simp [α]
        rw [h1]
        exact Finset.le_sup' α (Finset.mem_univ (e.symm a))
  have hbias_eq : cAvg (fun v : V => zmodChar p b ((val v).val : ZMod p)) =
      ∑ j : Fin p, (α j : ℂ) * omegaD p ^ j.1 := by
    have hgroup : cAvg (fun v : V => zmodChar p b ((val v).val : ZMod p)) =
        ∑ a : ZMod p, (labelDensity val a : ℂ) * zmodChar p b a := by
      have hval_id : ∀ v : V, ((val v).val : ZMod p) = val v := fun v => ZMod.natCast_zmod_val (val v)
      simp_rw [hval_id]
      unfold cAvg labelDensity
      have hpart2 : ∑ v : V, zmodChar p b (val v) =
          ∑ a : ZMod p, ((Finset.univ.filter fun v : V => val v = a).card : ℂ) *
            zmodChar p b a := by
        calc ∑ v : V, zmodChar p b (val v)
            = ∑ v : V, ∑ a : ZMod p, if val v = a then zmodChar p b a else 0 :=
              Finset.sum_congr rfl fun v _ => by simp
          _ = ∑ a : ZMod p, ∑ v : V, if val v = a then zmodChar p b a else 0 := Finset.sum_comm
          _ = ∑ a : ZMod p, ((Finset.univ.filter fun v : V => val v = a).card : ℂ) *
                zmodChar p b a := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hpart2, Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [PNP.AKS87ExpanderWalkHittingCore.density_eq_card]
      push_cast
      ring
    rw [hgroup]
    symm
    refine Fintype.sum_equiv e (fun j => (α j : ℂ) * omegaD p ^ j.1)
      (fun a => (labelDensity val a : ℂ) * zmodChar p b a) fun j => ?_
    have hmul_eq : b * e j = (j.1 : ZMod p) := by
      have : eMul (e j) = eFin j := eMul.apply_symm_apply (eFin j)
      simpa [eMul, eFin] using this
    rw [zmodChar_eq_mul_val, hmul_eq, ZMod.val_natCast_of_lt j.2]
  have hlem := tz24_lemma_7_1 hp2 α hα_nn hα_sum
  unfold charBias
  rw [hbias_eq, ← hsup_eq]
  exact hlem

/-- **Master `§4.4` Unbalanced Expander Walk Synthesis Theorem (`TZ '24` Full Paper):**
unifies all flagship results across Sections 2–7 of Ta-Shma–Zadicario (`RANDOM '24` / `TR24-118`):
1. `Proposition 4.1`: tightened general-density hitting upper bound;
2. `Theorem 1.3`: sharp unbalanced confinement lower bound + uniform `2 ρ λ` error bound;
3. `Theorem 1.4`: bias-independent `3 ρ_max λ` TV fooling for non-symmetric confinement;
4. Repaired `Corollary 1.1` (`3 max(ρ, 1 - ρ) λ`) + explicit lazy-`K_{100}` `> 12×` counterexample
   refuting the printed `3 ρ λ` statement;
5. `Theorem 1.5` & `Corollary 6.1`: bias-independent `5 √d · λ` (`Sum_d`) & `5 √2 · λ` (`Parity`);
6. `Proposition 1.6`: heaviest-label `1 - ρ_max` character bias bound over `ZMod p`. -/
theorem tz24_section44_master_theorem :
    (∀ {V L : Type} [Fintype V] [DecidableEq V] [Fintype L] [Nonempty V] [Nonempty L]
      {G : AKSGraph V L} {lam : ℝ},
      PNP.AKS87ExpanderWalkHittingCore.IsSpectral G lam → lam ≤ 1 →
      ∀ (n : ℕ) (S : Fin (n + 1) → Finset V),
        PNP.AKS87ExpanderWalkHittingCore.walkProb G n S ≤
          Real.sqrt (PNP.AKS87ExpanderWalkHittingCore.density (S 0) *
            PNP.AKS87ExpanderWalkHittingCore.density (S (Fin.last n))) *
          ∏ i : Fin n, ((1 - lam) *
            Real.sqrt (PNP.AKS87ExpanderWalkHittingCore.density (S i.castSucc) *
              PNP.AKS87ExpanderWalkHittingCore.density (S i.succ)) + lam)) ∧
    (∀ {V L : Type} [Fintype V] [DecidableEq V] [Fintype L] [Nonempty V] [Nonempty L]
      {G : AKSGraph V L} {lam ρ : ℝ},
      IsUndirectedExpander G lam → ∀ {n : ℕ} (S : Fin (n + 1) → Finset V),
      (∀ i, PNP.AKS87ExpanderWalkHittingCore.density (S i) = ρ) → lam ≤ ρ ^ 2 / 3 →
        ρ * (ρ - lam * (1 - ρ ^ 2)) ^ n ≤ PNP.AKS87ExpanderWalkHittingCore.walkProb G n S ∧
        |PNP.AKS87ExpanderWalkHittingCore.walkProb G n S - ρ ^ (n + 1)| ≤ 2 * ρ * lam) ∧
    (∀ {V L : Type} [Fintype V] [DecidableEq V] [Fintype L] [Nonempty V] [Nonempty L]
      {G : AKSGraph V L} {lam : ℝ},
      IsUndirectedExpander G lam → lam ≤ 1 / 3 →
      ∀ (n : ℕ) (S : Fin (n + 1) → Finset V),
      (∀ i, setVar (S i) ≤ Real.sqrt (maxDensity S * (1 - maxDensity S))) →
        tvDist (confWalkDist G n S) (confIndDist n S) ≤ 3 * maxDensity S * lam) ∧
    (∀ {V L : Type} [Fintype V] [DecidableEq V] [Fintype L] [Nonempty V] [Nonempty L]
      {G : AKSGraph V L} {lam : ℝ},
      IsUndirectedExpander G lam → lam ≤ 1 / 3 →
      ∀ (n : ℕ) (S : Finset V) (T : Fin (n + 1) → Finset V),
      (∀ i, T i = S ∨ T i = Sᶜ) →
        tvDist (confWalkDist G n T) (confIndDist n T) ≤
          3 * max (PNP.AKS87ExpanderWalkHittingCore.density S)
            (1 - PNP.AKS87ExpanderWalkHittingCore.density S) * lam) ∧
    (let G := ofINWGraph (PNP.HPV24SpectralINWLowerBoundCore.lazyCompleteGraph (Fin 100) 1 10)
     let S : Finset (Fin 100) := {0}
     let T : Fin 100 → Finset (Fin 100) := fun _ => Sᶜ
     IsUndirectedExpander G (1 / 10) ∧
       12 * (3 * PNP.AKS87ExpanderWalkHittingCore.density S * (1 / 10)) <
         tvDist (confWalkDist G 99 T) (confIndDist 99 T)) ∧
    (∀ {V L : Type} [Fintype V] [DecidableEq V] [Fintype L] [Nonempty V] [Nonempty L]
      {G : AKSGraph V L} {lam : ℝ},
      IsUndirectedExpander G lam → lam ≤ 1 / 6 →
      ∀ (n d : ℕ) [NeZero d] {d' : ℕ} (val : V → ZMod d'),
        tvDist (sumWalkDist G n d val) (sumIndDist n d val) ≤ 5 * Real.sqrt (d : ℝ) * lam) ∧
    (∀ {V L : Type} [Fintype V] [DecidableEq V] [Fintype L] [Nonempty V] [Nonempty L]
      {G : AKSGraph V L} {lam : ℝ},
      IsUndirectedExpander G lam → lam ≤ 1 / 6 →
      ∀ (n : ℕ) (val : V → Bool),
        tvDist (parityWalkDist G n val) (parityIndDist n val) ≤ 5 * Real.sqrt 2 * lam) ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
      {p : ℕ}, Nat.Prime p → ∀ [NeZero p] (val : V → ZMod p) {b : ZMod p}, b ≠ 0 →
        charBias p b val ≤
          Real.sqrt (1 - (1 - Real.cos (2 * Real.pi / (p : ℝ))) * (1 - maxLabelDensity val))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ _ _ _ _ _ hG hlam1 n S
    exact tz24_prop_4_1 hG hlam1 n S
  · intro _ _ _ _ _ _ _ _ _ _ hG _ S hρ hlam
    exact ⟨tz24_theorem_1_3 hG S hρ hlam, tz24_theorem_1_3_error_bound hG S hρ hlam⟩
  · intro _ _ _ _ _ _ _ _ _ hG hlam n S hv
    exact (tz24_theorem_1_4 hG hlam n S hv).1
  · intro _ _ _ _ _ _ _ _ _ hG hlam n S T hT
    exact (tz24_corollary_1_1_repaired hG hlam n S T hT).1
  · exact ⟨tz24_cor1_1_printed_counterexample.1, tz24_cor1_1_printed_counterexample.2.2.2.2.1⟩
  · intro _ _ _ _ _ _ _ _ _ hG hlam n d _ _ val
    exact (tz24_theorem_1_5 hG hlam n d val).1
  · intro _ _ _ _ _ _ _ _ _ hG hlam n val
    exact (tz24_corollary_6_1 hG hlam n val).1
  · intro _ _ _ _ _ hp _ val _ hb
    exact tz24_prop_1_6 hp val hb

end HeaviestLabelBias

end PNP.TZ24SumModDFoolingAndBiasTheorem
