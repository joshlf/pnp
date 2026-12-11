/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.AnalyticRankAndBiasCore
import PNP.EGOWSubadditiveRankMeasureCore
import PNP.LovettAnalyticSubadditivityAndPRBound

/-!
# Subspace Capture, Random Rank-1 Tensors, and Correlation of Random `d`-Linear Forms

This module formalizes Section 3 (`§§3.1–3.3`) and Appendices A–B of Abhishek Bhrushundi,
Prahladh Harsha, Pooya Hatami, Swastik Kopparty, and Mrinal Kumar, *On Multilinear Forms: Bias,
Correlation, and Tensor Rank* (`arXiv:1804.09124v2`; conference version *APPROX/RANDOM 2020*,
`doi:10.4230/LIPIcs.APPROX/RANDOM.2020.29`), with zero black boxes:

1. **Multilinear Forms, Bias, Correlation, & Degree-`ℓ` Polynomials (`Section 1`):**
   - Defines `z2Sign`, rational/real bias `fnBiasQ` / `fnBiasR`, correlation `fnCorrQ` / `fnCorrR`,
     and proves `fnBiasQ_evalMTensor_eq_biasQ` bridging to `AnalyticRankAndBiasCore.biasQ` as well as
     the baseline bias lower bound `biasQ_uniform_ge_inv_pow` (`2^{-k} ≤ biasQ T`, Remark 3.3).
   - Defines `MultilinearPoly n ℓ` and proves `mvPoly_to_multilinearPoly` (every
     `MvPolynomial (Fin n) (ZMod 2)` of `totalDegree ≤ ℓ` reduces extensionally to `MultilinearPoly n ℓ`)
     together with the combinatorial subset bound `sum_choose_le_exp_pow`.
2. **Numerical Inequalities & Elementary Block-Shift Maximization (`Section 2`, `Apps A–B`):**
   - Proves `bhhkk18_lemma_B1` (`(x^r - 1) / (x - 1)` increasing for `r ≥ 1, x ≥ 1`) and
     `bhhkk18_lemma_B2` (`(z^λ - 1)(z^β - 1) ≤ (z^{βλ} - 1)(z - 1)`, fixing `y ≠ 1` to `z ≠ 1`).
   - Proves `bhhkk18_lemma_A2` and `bhhkk18_thm_A1_blockShift` (`Theorem 3.10` / `Theorem A.1`) via
     a self-contained finite induction on the number of distinct interior values in `(0, k)` using
     elementary two-block shifts and convexity of `2^x`, avoiding convex-polytope extreme points.
3. **Row-Echelon Slice Projection & Subspace Capture (`Section 3`, `Claims 3.8–3.9`, `Lem 3.6`,
   `Cor 3.11`):**
   - Constructs the coordinate-prefix kernel filtration `kernelPrefix U m` and echelon slice subspaces
     `echelonSubspace U j`, proving `sum_finrank_echelonSubspace_eq`, `bhhkk18_claim_3_8`, and
     `bhhkk18_claim_3_9`.
   - Proves `bhhkk18_lemma_3_6` (`Pr[⊗ x_j ∈ U] ≤ d / 2^k + 2^{u / k^{d-1}} / 2^k`) and
     `bhhkk18_corollary_3_11`.
4. **Random Rank-1 Sums & Correlation of Random `d`-Linear Forms (`Section 4`, Repaired
   `Thms 3.4, 3.2, 3.1`):**
   - Proves repaired `bhhkk18_theorem_3_4` (including the missing threshold `10 < 3 * ε * k`),
     repaired `bhhkk18_theorem_3_2` (`t = ⌊ε k^{d-1} / 10⌋`), and both quantitative and asymptotic
     (`d = o(n / log n)`) forms of repaired `bhhkk18_theorem_3_1`.
-/

set_option autoImplicit false

namespace PNP.BHHKK18SubspaceTensorProbCore

open scoped BigOperators
open PNP.AnalyticRankAndBiasCore
open PNP.EGOWSubadditiveRankMeasureCore
open PNP.LovettAnalyticSubadditivityAndPRBound

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ## Section 1: Multilinear `d`-Linear Forms, Bias, Correlation, & Degree-`ℓ` Polynomials -/

section AlgebraPrelims

/-- Sign character `(-1)^b : ℤ` on `b : ZMod 2` (`0 ↦ 1`, `1 ↦ -1`). -/
def z2Sign (b : ZMod 2) : ℤ :=
  if b = 0 then 1 else -1

/-- Every element of `ZMod 2` is `0` or `1`. -/
theorem zmod2_eq_zero_or_one (b : ZMod 2) : b = 0 ∨ b = 1 :=
  (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) b

/-- `z2Sign 0 = 1`. -/
@[simp] theorem z2Sign_zero : z2Sign 0 = 1 := rfl

/-- `z2Sign 1 = -1`. -/
@[simp] theorem z2Sign_one : z2Sign 1 = -1 := by decide

/-- `z2Sign` maps addition in `ZMod 2` to multiplication in `ℤ`. -/
theorem z2Sign_add (a b : ZMod 2) : z2Sign (a + b) = z2Sign a * z2Sign b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide

/-- `z2Sign` maps a `Finset` sum in `ZMod 2` to a `Finset` product in `ℤ`. -/
theorem z2Sign_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    z2Sign (∑ i ∈ s, f i) = ∏ i ∈ s, z2Sign (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, z2Sign_add, ih]

/-- Exact equality `(1 + z2Sign b : ℚ) / 2 = if b = 0 then 1 else 0` over `ZMod 2`. -/
theorem z2Sign_indicator_zero (b : ZMod 2) :
    ((1 + z2Sign b : ℤ) : ℚ) / 2 = if b = 0 then 1 else 0 := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl <;> norm_num

/-- `z2Sign` agrees with `AnalyticRankAndBiasCore.finiteFieldStdChar (ZMod 2)` in `ℂ`. -/
theorem z2Sign_eq_finiteFieldStdChar (b : ZMod 2) :
    (z2Sign b : ℂ) = finiteFieldStdChar (ZMod 2) b := by
  have hsum : (∑ x : ZMod 2, finiteFieldStdChar (ZMod 2) x) = 0 :=
    AddChar.sum_eq_zero_of_ne_one (finiteFieldStdChar_ne_one (ZMod 2))
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide)] at hsum
  have h0 : finiteFieldStdChar (ZMod 2) 0 = 1 := AddChar.map_zero_eq_one _
  have h1 : finiteFieldStdChar (ZMod 2) 1 = -1 := by
    rw [h0] at hsum
    exact eq_neg_of_add_eq_zero_right hsum
  rcases zmod2_eq_zero_or_one b with rfl | rfl
  · simp [h0]
  · simp [h1]

/-- Exact rational bias `𝔼_x [(-1)^{f(x)}]` of any `ZMod 2`-valued function `f : α → ZMod 2`. -/
def fnBiasQ {α : Type*} [Fintype α] (f : α → ZMod 2) : ℚ :=
  (∑ x : α, (z2Sign (f x) : ℚ)) / (Fintype.card α : ℚ)

/-- Real-valued bias `𝔼_x [(-1)^{f(x)}]` of `f : α → ZMod 2`. -/
noncomputable def fnBiasR {α : Type*} [Fintype α] (f : α → ZMod 2) : ℝ :=
  (fnBiasQ f : ℝ)

/-- Exact rational correlation `Corr(f, g) = bias(f - g)` of two functions `f, g : α → ZMod 2`. -/
def fnCorrQ {α : Type*} [Fintype α] (f g : α → ZMod 2) : ℚ :=
  fnBiasQ (fun x => f x - g x)

/-- Real-valued correlation `Corr(f, g) = bias(f - g)`. -/
noncomputable def fnCorrR {α : Type*} [Fintype α] (f g : α → ZMod 2) : ℝ :=
  (fnCorrQ f g : ℝ)

/-- `|fnBiasQ f| ≤ 1` whenever `α` is nonempty. -/
theorem abs_fnBiasQ_le_one {α : Type*} [Fintype α] [Nonempty α] (f : α → ZMod 2) :
    |fnBiasQ f| ≤ 1 := by
  have hpos : (0 : ℚ) < (Fintype.card α : ℚ) := by exact_mod_cast Fintype.card_pos
  rw [fnBiasQ, abs_div, abs_of_pos hpos, div_le_one hpos]
  calc |∑ x : α, (z2Sign (f x) : ℚ)|
      ≤ ∑ x : α, |(z2Sign (f x) : ℚ)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ _x : α, (1 : ℚ) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rcases zmod2_eq_zero_or_one (f x) with h | h <;> simp [h]
    _ = (Fintype.card α : ℚ) := by simp

/-- For every finite `F₂`-linear functional `L : V →ₗ[ZMod 2] ZMod 2`,
`∑ x, z2Sign (L x) = |V|` when `L = 0` and `0` when `L ≠ 0`. -/
theorem sum_z2Sign_linearMap_eq_zero_or_ne {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] (L : V →ₗ[ZMod 2] ZMod 2) :
    (L = 0 → (∑ x : V, (z2Sign (L x) : ℚ)) = (Fintype.card V : ℚ)) ∧
    (L ≠ 0 → (∑ x : V, (z2Sign (L x) : ℚ)) = 0) := by
  constructor
  · intro hL; subst hL; simp
  · intro hL
    have hex : ∃ v₀ : V, L v₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hL (LinearMap.ext hall)
    obtain ⟨v₀, hv₀⟩ := hex
    have hv1 : L v₀ = 1 := by
      rcases zmod2_eq_zero_or_one (L v₀) with h | h
      · exact absurd h hv₀
      · exact h
    let e : V ≃ V := Equiv.addRight v₀
    have hsum : (∑ x : V, (z2Sign (L x) : ℚ)) = ∑ x : V, (z2Sign (L (e x)) : ℚ) :=
      (Equiv.sum_comp e (fun x => (z2Sign (L x) : ℚ))).symm
    have hneg : ∀ x : V, (z2Sign (L (e x)) : ℚ) = -(z2Sign (L x) : ℚ) := by
      intro x
      change (z2Sign (L (x + v₀)) : ℚ) = -(z2Sign (L x) : ℚ)
      rw [map_add, hv1, z2Sign_add, z2Sign_one]
      push_cast
      ring
    simp_rw [hneg, Finset.sum_neg_distrib] at hsum
    linarith

/-- Evaluating a multilinear tensor `T` has `fnBiasQ (evalMTensor T) = biasQ T`. -/
theorem fnBiasQ_evalMTensor_eq_biasQ {d : Nat} {dims : Fin (d + 1) → Nat}
    (T : MTensor (ZMod 2) dims) :
    fnBiasQ (evalMTensor T) = biasQ T := by
  have hchar := charAvg_eq_biasQ (finiteFieldStdChar_ne_one (ZMod 2)) T
  have hcard : Fintype.card (MArg (ZMod 2) dims) = Fintype.card (ZMod 2) ^ (∑ m, dims m) := by
    simp [Fintype.card_pi, Finset.prod_pow_eq_pow_sum]
  have hsumC : (∑ x : MArg (ZMod 2) dims, (z2Sign (evalMTensor T x) : ℂ)) =
      ∑ x : MArg (ZMod 2) dims, finiteFieldStdChar (ZMod 2) (evalMTensor T x) :=
    Finset.sum_congr rfl fun x _ => z2Sign_eq_finiteFieldStdChar _
  have hC : (fnBiasQ (evalMTensor T) : ℂ) = (biasQ T : ℂ) := by
    rw [fnBiasQ, hcard]
    push_cast
    rw [hsumC]
    simpa [Nat.cast_pow] using hchar
  exact_mod_cast hC

/-- **Baseline Bias Bound (`BHHKK18 Remark 3.3`):**
Every `(d + 2)`-tensor `T : MTensor (ZMod 2) (fun _ : Fin (d + 2) => k)` has
`(2 ^ k : ℚ)⁻¹ ≤ biasQ T`. -/
theorem biasQ_uniform_ge_inv_pow {d k : Nat} (T : MTensor (ZMod 2) (fun _ : Fin (d + 2) => k)) :
    ((2 : ℚ) ^ k)⁻¹ ≤ biasQ T := by
  let dims : Fin (d + 2) → Nat := fun _ => k
  have hcard_tail : Fintype.card ((j : Fin d) → Fin (dims j.succ.castSucc) → ZMod 2) =
      2 ^ (d * k) := by
    simp [dims, Fintype.card_pi, ZMod.card, Finset.prod_const, ← pow_mul, mul_comm]
  have hpc : prefixCard (ZMod 2) dims = 2 ^ ((d + 1) * k) := by
    simp [prefixCard, dims, ZMod.card, Finset.sum_const, smul_eq_mul]
  let injTail : ((j : Fin d) → Fin k → ZMod 2) → ((j : Fin (d + 1)) → Fin k → ZMod 2) :=
    Fin.cons (α := fun _ : Fin (d + 1) => Fin k → ZMod 2) (0 : Fin k → ZMod 2)
  have hinj : Function.Injective injTail := by
    intro y₁ y₂ h
    ext j r
    exact congrFun (congrFun h j.succ) r
  have hmem : ∀ y, injTail y ∈ Finset.univ.filter
      (fun x' : (j : Fin (d + 1)) → Fin (dims j.castSucc) → ZMod 2 => sliceLast T x' = 0) := by
    intro y
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [sliceLast_restrictHead]
    have h0 : restrictHead T (injTail y 0) = 0 := by
      funext idx'
      simp [injTail, restrictHead]
    rw [h0]
    funext i
    simp [sliceLast]
  have hzf : 2 ^ (d * k) ≤ zeroFiberCount T := by
    rw [← hcard_tail, zeroFiberCount]
    calc Fintype.card ((j : Fin d) → Fin (dims j.succ.castSucc) → ZMod 2)
        = (Finset.univ.image injTail).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ _ := Finset.card_le_card fun x hx => by
          rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩
          exact hmem y
  rw [biasQ, hpc]
  have hpos1 : (0 : ℚ) < (2 : ℚ) ^ k := by positivity
  have hpos2 : (0 : ℚ) < ((2 ^ ((d + 1) * k) : Nat) : ℚ) := by positivity
  rw [inv_eq_one_div, div_le_div_iff₀ hpos1 hpos2]
  have hmul : (2 ^ ((d + 1) * k) : ℕ) ≤ 2 ^ k * zeroFiberCount T := by
    calc 2 ^ ((d + 1) * k) = 2 ^ k * 2 ^ (d * k) := by
          rw [← pow_add, show k + d * k = (d + 1) * k by ring]
      _ ≤ 2 ^ k * zeroFiberCount T := Nat.mul_le_mul_left _ hzf
  simpa [one_mul, mul_comm] using
    (show (2 ^ ((d + 1) * k) : ℚ) ≤ (2 ^ k : ℚ) * (zeroFiberCount T : ℚ) from by exact_mod_cast hmul)

/-- Degree-`≤ ℓ` multilinear polynomial in `n` variables over `𝔽₂`. -/
abbrev MultilinearPoly (n ℓ : Nat) : Type :=
  {S : Finset (Fin n) // S.card ≤ ℓ} → ZMod 2

/-- Evaluate a `MultilinearPoly n ℓ` at `x : Fin n → ZMod 2`. -/
def evalMultilinearPoly {n ℓ : Nat} (P : MultilinearPoly n ℓ) (x : Fin n → ZMod 2) : ZMod 2 :=
  ∑ S : {S : Finset (Fin n) // S.card ≤ ℓ}, P S * ∏ i ∈ S.1, x i

/-- Cardinality of `MultilinearPoly n ℓ` equals `2 ^ #{S ⊆ Fin n | S.card ≤ ℓ}`. -/
theorem card_multilinearPoly (n ℓ : Nat) :
    Fintype.card (MultilinearPoly n ℓ) =
      2 ^ (Finset.univ.filter fun S : Finset (Fin n) => S.card ≤ ℓ).card := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_subtype]

/-- Counting subsets of `Fin n` of cardinality `≤ ℓ` equals `∑ j ∈ Finset.range (ℓ + 1), C(n, j)`. -/
theorem card_subsets_card_le (n ℓ : Nat) :
    (Finset.univ.filter fun S : Finset (Fin n) => S.card ≤ ℓ).card =
      ∑ j ∈ Finset.range (ℓ + 1), Nat.choose n j := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Finset.card) (t := Finset.range (ℓ + 1))
    (fun S hS => by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hS)))]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hlt : j ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hfilt : (Finset.univ.filter fun S : Finset (Fin n) => S.card ≤ ℓ).filter
      (fun S => S.card = j) = Finset.powersetCard j Finset.univ := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hlt, h⟩⟩
  rw [hfilt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Over `ZMod 2`, `a ^ e = a` for every `e ≥ 1`. -/
private theorem zmod2_pow_eq_self (a : ZMod 2) {e : Nat} (he : 1 ≤ e) : a ^ e = a := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl
  · simp [Nat.ne_of_gt he]
  · simp

/-- Every `MvPolynomial (Fin n) (ZMod 2)` of `totalDegree ≤ ℓ` is extensionally equal on
`Fin n → ZMod 2` to an explicit `MultilinearPoly n ℓ`. -/
theorem mvPoly_to_multilinearPoly {n ℓ : Nat} (p : MvPolynomial (Fin n) (ZMod 2))
    (hp : p.totalDegree ≤ ℓ) :
    ∃ P : MultilinearPoly n ℓ, ∀ x : Fin n → ZMod 2,
      MvPolynomial.eval x p = evalMultilinearPoly P x := by
  classical
  let P : MultilinearPoly n ℓ := fun S =>
    ∑ m ∈ p.support.filter (fun m : Fin n →₀ Nat => m.support = S.1), p.coeff m
  refine ⟨P, fun x => ?_⟩
  rw [MvPolynomial.eval_eq']
  have hmon : ∀ m ∈ p.support,
      p.coeff m * (∏ i : Fin n, x i ^ m i) = p.coeff m * (∏ i ∈ m.support, x i) := by
    intro m _
    congr 1
    rw [← Finset.prod_subset (Finset.subset_univ m.support) (fun i _ hi => by
      have h0 : m i = 0 := Finsupp.notMem_support_iff.mp hi
      simp [h0])]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hpos : 1 ≤ m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    exact zmod2_pow_eq_self (x i) hpos
  rw [Finset.sum_congr rfl hmon]
  have hmap : ∀ m ∈ p.support, m.support.card ≤ ℓ := by
    intro m hm
    have hm_deg : m.degree ≤ p.totalDegree := MvPolynomial.le_totalDegree hm
    have hcard : m.support.card ≤ m.degree := by
      calc m.support.card = ∑ _i ∈ m.support, 1 := by simp
        _ ≤ ∑ i ∈ m.support, m i := Finset.sum_le_sum fun i hi =>
            Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
        _ = m.sum (fun _ k => k) := rfl
        _ = m.degree := rfl
    exact hcard.trans (hm_deg.trans hp)
  let g : (Fin n →₀ Nat) → {S : Finset (Fin n) // S.card ≤ ℓ} := fun m =>
    if h : m.support.card ≤ ℓ then ⟨m.support, h⟩ else ⟨∅, Nat.zero_le _⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hfilt : p.support.filter (fun m => g m = S) =
      p.support.filter (fun m => m.support = S.1) := by
    ext m
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hm, hgm⟩
      refine ⟨hm, ?_⟩
      have hcard := hmap m hm
      simp only [g, hcard, ↓reduceDIte] at hgm
      exact congrArg Subtype.val hgm
    · rintro ⟨hm, hsup⟩
      refine ⟨hm, ?_⟩
      have hcard := hmap m hm
      simp only [g, hcard, ↓reduceDIte]
      exact Subtype.ext hsup
  rw [hfilt]
  dsimp only [P]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [(Finset.mem_filter.mp hm).2]

/-- **Subset Binomial Sum Bound (`BHHKK18` Eq. for `|C|`):**
For `1 ≤ k`, `2 ≤ d`, and `2 * ℓ ≤ d` (so `ℓ ≤ ⌊d/2⌋`),
`∑ j ∈ Finset.range (ℓ + 1), C(d * k, j) ≤ (2 * Real.exp 1 * k) ^ ((d : ℝ) / 2)`. -/
theorem sum_choose_le_exp_pow {d k ℓ : Nat} (hd : 2 ≤ d) (hk : 1 ≤ k) (hℓ : 2 * ℓ ≤ d) :
    ((∑ j ∈ Finset.range (ℓ + 1), Nat.choose (d * k) j : Nat) : ℝ) ≤
      (2 * Real.exp 1 * (k : ℝ)) ^ ((d : ℝ) / 2) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  let x : ℝ := 1 / (2 * (k : ℝ))
  have hx_pos : 0 < x := by positivity
  have hx_le1 : x ≤ 1 := by
    dsimp only [x]
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hpow_le : ∀ j ∈ Finset.range (ℓ + 1),
      x ^ ((d : ℝ) / 2) ≤ x ^ (j : ℝ) := by
    intro j hj
    have hj_le : (j : ℝ) ≤ (d : ℝ) / 2 := by
      have hjn : j ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have h2j : 2 * j ≤ d := (Nat.mul_le_mul_left 2 hjn).trans hℓ
      exact_mod_cast (by linarith [show (2 : ℝ) * j ≤ d by exact_mod_cast h2j] : (j : ℝ) ≤ d / 2)
    exact Real.rpow_le_rpow_of_exponent_ge hx_pos hx_le1 hj_le
  have hsum1 : x ^ ((d : ℝ) / 2) *
      ((∑ j ∈ Finset.range (ℓ + 1), Nat.choose (d * k) j : Nat) : ℝ) ≤
      ∑ j ∈ Finset.range (d * k + 1), (Nat.choose (d * k) j : ℝ) * x ^ j := by
    push_cast
    rw [Finset.mul_sum]
    calc ∑ j ∈ Finset.range (ℓ + 1), x ^ ((d : ℝ) / 2) * (Nat.choose (d * k) j : ℝ)
        ≤ ∑ j ∈ Finset.range (ℓ + 1), (Nat.choose (d * k) j : ℝ) * x ^ j := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [mul_comm, ← Real.rpow_natCast x j]
          exact mul_le_mul_of_nonneg_left (hpow_le j hj) (Nat.cast_nonneg _)
      _ ≤ ∑ j ∈ Finset.range (d * k + 1), (Nat.choose (d * k) j : ℝ) * x ^ j := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => by positivity)
          intro j hj
          have hj_le : j ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have h1 : ℓ ≤ d := by omega
          have h2 : d ≤ d * k := Nat.le_mul_of_pos_right d hk
          exact Finset.mem_range.mpr (by omega)
  have hbin : (∑ j ∈ Finset.range (d * k + 1), (Nat.choose (d * k) j : ℝ) * x ^ j) =
      (1 + x) ^ (d * k) := by
    have h := add_pow x 1 (d * k)
    rw [add_comm] at h
    simpa [mul_one, one_pow, mul_comm] using h.symm
  have hexp : (1 + x) ^ (d * k) ≤ Real.exp ((d : ℝ) / 2) := by
    have h1x : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    calc (1 + x) ^ (d * k) ≤ (Real.exp x) ^ (d * k) :=
          pow_le_pow_left₀ (by positivity) h1x _
      _ = Real.exp ((d * k : ℕ) * x) := by rw [← Real.exp_nat_mul]
      _ = Real.exp ((d : ℝ) / 2) := by
          congr 1
          dsimp only [x]
          push_cast
          field_simp [hk_pos.ne']
  have hcomb : x ^ ((d : ℝ) / 2) *
      ((∑ j ∈ Finset.range (ℓ + 1), Nat.choose (d * k) j : Nat) : ℝ) ≤
      Real.exp ((d : ℝ) / 2) :=
    hsum1.trans (hbin ▸ hexp)
  have hx_pow_pos : 0 < x ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hx_pos _
  have hinv_eq : (x ^ ((d : ℝ) / 2))⁻¹ * Real.exp ((d : ℝ) / 2) =
      (2 * Real.exp 1 * (k : ℝ)) ^ ((d : ℝ) / 2) := by
    have h1 : (x ^ ((d : ℝ) / 2))⁻¹ = (2 * (k : ℝ)) ^ ((d : ℝ) / 2) := by
      dsimp only [x]
      rw [one_div, Real.inv_rpow (by positivity), inv_inv]
    have h2 : Real.exp ((d : ℝ) / 2) = (Real.exp 1) ^ ((d : ℝ) / 2) := by
      rw [← Real.exp_one_rpow]
    rw [h1, h2, ← Real.mul_rpow (by positivity) (Real.exp_pos 1).le]
    congr 1
    ring
  calc ((∑ j ∈ Finset.range (ℓ + 1), Nat.choose (d * k) j : Nat) : ℝ)
      ≤ Real.exp ((d : ℝ) / 2) / x ^ ((d : ℝ) / 2) := (le_div_iff₀ hx_pow_pos).mpr (by
          rw [mul_comm]; exact hcomb)
    _ = (x ^ ((d : ℝ) / 2))⁻¹ * Real.exp ((d : ℝ) / 2) := by rw [div_eq_mul_inv, mul_comm]
    _ = (2 * Real.exp 1 * (k : ℝ)) ^ ((d : ℝ) / 2) := hinv_eq

end AlgebraPrelims

/-! ## Section 2: Numerical Inequalities & Elementary Block-Shift Maximization (`Apps A–B`) -/

section NumericalAndBlockShift

/-- **BHHKK18 Appendix B Lemma B.1:**
For all `r ≥ 1` and `1 ≤ y ≤ x`, `(y ^ r - 1) * (x - 1) ≤ (x ^ r - 1) * (y - 1)`,
and in particular for `1 < y ≤ x`, `(y ^ r - 1) / (y - 1) ≤ (x ^ r - 1) / (x - 1)`. -/
theorem bhhkk18_lemma_B1 {r x y : ℝ} (hr : 1 ≤ r) (hy : 1 ≤ y) (hyx : y ≤ x) :
    (y ^ r - 1) * (x - 1) ≤ (x ^ r - 1) * (y - 1) := by
  let g : ℝ → ℝ := fun t => (r - 1) * t ^ r - r * t ^ (r - 1) + 1
  have hg_nonneg : ∀ t : ℝ, 1 ≤ t → 0 ≤ g t := by
    intro t ht
    have hmono : MonotoneOn g (Set.Ici 1) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1)
        (f' := fun u => (r - 1) * (r * u ^ (r - 1)) - r * ((r - 1) * u ^ (r - 1 - 1)) + 0)
        ?_ ?_ ?_
      · exact (ContinuousOn.sub
          (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
            (fun u hu => Or.inl (by
              change u ≠ 0
              have hu1 : (1 : ℝ) ≤ u := hu
              linarith))))
          (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
            (fun u hu => Or.inl (by
              change u ≠ 0
              have hu1 : (1 : ℝ) ≤ u := hu
              linarith))))).add
          continuousOn_const
      · intro u hu
        have hu1 : 1 < u := by simpa [interior_Ici] using hu
        have hu_pos : u ≠ 0 := by linarith
        have h1 := (Real.hasDerivAt_rpow_const (p := r) (Or.inl hu_pos)).const_mul (r - 1)
        have h2 := (Real.hasDerivAt_rpow_const (p := r - 1) (Or.inl hu_pos)).const_mul r
        exact ((h1.sub h2).add (hasDerivAt_const u 1)).hasDerivWithinAt
      · intro u hu
        have hu1 : 1 < u := by simpa [interior_Ici] using hu
        have hu_pos : 0 < u := by linarith
        have hu_ne : u ≠ 0 := hu_pos.ne'
        have hr_eq : u ^ (r - 1) = u ^ (r - 2) * u := by
          rw [← Real.rpow_add_one hu_ne]
          congr 1
          ring
        have hderiv_val :
            (r - 1) * (r * u ^ (r - 1)) - r * ((r - 1) * u ^ (r - 1 - 1)) + 0 =
              r * (r - 1) * u ^ (r - 2) * (u - 1) := by
          have : r - 1 - 1 = r - 2 := by ring
          rw [this, hr_eq]
          ring
        rw [hderiv_val]
        have hpow : 0 ≤ u ^ (r - 2) := Real.rpow_nonneg hu_pos.le _
        have hr0 : 0 ≤ r := by linarith
        have hr1 : 0 ≤ r - 1 := by linarith
        have hu1' : 0 ≤ u - 1 := by linarith
        positivity
    have hg1 : g 1 = 0 := by simp [g]
    rw [← hg1]
    exact hmono (by simp : (1 : ℝ) ∈ Set.Ici 1) ht ht
  by_cases hy1 : y = 1
  · subst hy1
    simp
  · have hy_gt : 1 < y := lt_of_le_of_ne hy (Ne.symm hy1)
    let f : ℝ → ℝ := fun t => (t ^ r - 1) / (t - 1)
    have hf_mono : MonotoneOn f (Set.Ioi 1) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 1)
        (f' := fun u => ((r * u ^ (r - 1) - 0) * (u - 1) - (u ^ r - 1) * (1 - 0)) / (u - 1) ^ 2)
        ?_ ?_ ?_
      · refine ContinuousOn.div ?_ (continuousOn_id.sub continuousOn_const) ?_
        · exact (ContinuousOn.rpow_const continuousOn_id
            (fun u hu => Or.inl (by
              change u ≠ 0
              have hu1 : (1 : ℝ) < u := hu
              linarith))).sub
            continuousOn_const
        · intro u hu; have hu1 : (1 : ℝ) < u := hu; linarith
      · intro u hu
        have hu1 : 1 < u := by simpa [interior_Ioi] using hu
        have hu_ne : u ≠ 0 := by linarith
        have hsub_ne : u - 1 ≠ 0 := by linarith
        have hnum := (Real.hasDerivAt_rpow_const (p := r) (Or.inl hu_ne)).sub (hasDerivAt_const u 1)
        have hden := (hasDerivAt_id u).sub (hasDerivAt_const u 1)
        exact (hnum.div hden hsub_ne).hasDerivWithinAt
      · intro u hu
        have hu1 : 1 < u := by simpa [interior_Ioi] using hu
        have hu_pos : 0 < u := by linarith
        have hu_ne : u ≠ 0 := hu_pos.ne'
        have hsub_ne : u - 1 ≠ 0 := by linarith
        have hupow : u ^ r = u ^ (r - 1) * u := by
          rw [← Real.rpow_add_one hu_ne, sub_add_cancel]
        have hnum_eq :
            ((r * u ^ (r - 1) - 0) * (u - 1) - (u ^ r - 1) * (1 - 0)) / (u - 1) ^ 2 =
              g u / (u - 1) ^ 2 := by
          dsimp only [g]
          rw [hupow]
          ring_nf
        rw [hnum_eq]
        exact div_nonneg (hg_nonneg u hu1.le) (sq_nonneg _)
    have hx_gt : 1 < x := lt_of_lt_of_le hy_gt hyx
    have hf_le : f y ≤ f x := hf_mono hy_gt hx_gt hyx
    dsimp only [f] at hf_le
    rwa [div_le_div_iff₀ (by linarith) (by linarith)] at hf_le

/-- **BHHKK18 Appendix B Lemma B.2 (fixing typo `y ≠ 1` → `z ≠ 1`):**
For all real `z ≥ 1` and `β, λ ∈ [0, 1]`, `(z ^ l - 1) * (z ^ β - 1) ≤ (z ^ (β * l) - 1) * (z - 1)`. -/
theorem bhhkk18_lemma_B2 {z β l : ℝ} (hz : 1 ≤ z) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    (z ^ l - 1) * (z ^ β - 1) ≤ (z ^ (β * l) - 1) * (z - 1) := by
  by_cases hl : l = 0
  · subst hl; simp
  by_cases hz1 : z = 1
  · subst hz1; simp
  have hl_pos : 0 < l := lt_of_le_of_ne hl0 (Ne.symm hl)
  have hz_gt : 1 < z := lt_of_le_of_ne hz (Ne.symm hz1)
  have hz_pos : 0 < z := by linarith
  let r : ℝ := 1 / l
  let x : ℝ := z ^ l
  let y : ℝ := z ^ (β * l)
  have hr : 1 ≤ r := (one_le_div hl_pos).mpr hl1
  have hy1 : 1 ≤ y := Real.one_le_rpow hz (mul_nonneg hβ0 hl0)
  have hyx : y ≤ x := Real.rpow_le_rpow_of_exponent_le hz (by nlinarith)
  have hb1 := bhhkk18_lemma_B1 hr hy1 hyx
  have hxr : x ^ r = z := by
    dsimp only [x, r]
    rw [← Real.rpow_mul hz_pos.le, mul_one_div_cancel hl_pos.ne', Real.rpow_one]
  have hyr : y ^ r = z ^ β := by
    dsimp only [y, r]
    rw [← Real.rpow_mul hz_pos.le, mul_assoc, mul_one_div_cancel hl_pos.ne', mul_one]
  rw [hxr, hyr] at hb1
  linarith

/-- **BHHKK18 Appendix A Lemma A.2:**
For `k ≥ 1`, `a, b, c, l ∈ [0, k]` with `a + b + c = k` and `a * k + b * l = u`,
`2^a * (2^k - 2^l) + 2^(k - c) * (2^l - 1) ≤ (2^k - 1) * 2^(u / k)`. -/
theorem bhhkk18_lemma_A2 {k : Nat} (hk : 1 ≤ k) {a b c l u : ℝ}
    (_ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hb_le : b ≤ k) (_hc0 : 0 ≤ c)
    (hl0 : 0 ≤ l) (hl_le : l ≤ k)
    (hsum : a + b + c = k) (hu : a * k + b * l = u) :
    (2 : ℝ) ^ a * ((2 : ℝ) ^ k - (2 : ℝ) ^ l) +
        (2 : ℝ) ^ ((k : ℝ) - c) * ((2 : ℝ) ^ l - 1) ≤
      ((2 : ℝ) ^ k - 1) * (2 : ℝ) ^ (u / k) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  let α : ℝ := a / k
  let β : ℝ := b / k
  let γ : ℝ := c / k
  let lam : ℝ := l / k
  let eta : ℝ := u / (k : ℝ) ^ 2
  have hβ0 : 0 ≤ β := div_nonneg hb0 hk_pos.le
  have hβ1 : β ≤ 1 := (div_le_one hk_pos).mpr hb_le
  have hlam0 : 0 ≤ lam := div_nonneg hl0 hk_pos.le
  have hlam1 : lam ≤ 1 := (div_le_one hk_pos).mpr hl_le
  let Z : ℝ := (2 : ℝ) ^ k
  have hZ1 : 1 ≤ Z := by
    dsimp only [Z]
    exact_mod_cast Nat.one_le_pow k 2 (by decide)
  have hZpos : 0 < Z := by linarith
  have hb2 := bhhkk18_lemma_B2 hZ1 hβ0 hβ1 hlam0 hlam1
  have halg : Z ^ (1 : ℝ) - Z ^ lam + Z ^ (β + lam) - Z ^ β ≤ (Z - 1) * Z ^ (β * lam) := by
    rw [Real.rpow_one]
    have hmulZ : Z ^ (β + lam) = Z ^ β * Z ^ lam := Real.rpow_add hZpos β lam
    rw [hmulZ]
    linarith
  have hZbl_pos : 0 < Z ^ (β * lam) := Real.rpow_pos_of_pos hZpos _
  have hZeta_pos : 0 < Z ^ eta := Real.rpow_pos_of_pos hZpos _
  have hdiv : Z ^ (-(β * lam)) * (Z - Z ^ lam) + Z ^ (β * (1 - lam)) * (Z ^ lam - 1) ≤ Z - 1 := by
    have h1 : Z ^ (-(β * lam)) * ((Z - Z ^ lam) + Z ^ β * (Z ^ lam - 1)) =
        Z ^ (-(β * lam)) * (Z - Z ^ lam) + Z ^ (β * (1 - lam)) * (Z ^ lam - 1) := by
      have hpow : Z ^ (-(β * lam)) * Z ^ β = Z ^ (β * (1 - lam)) := by
        rw [← Real.rpow_add hZpos]
        congr 1
        ring
      calc Z ^ (-(β * lam)) * ((Z - Z ^ lam) + Z ^ β * (Z ^ lam - 1))
          = Z ^ (-(β * lam)) * (Z - Z ^ lam) + (Z ^ (-(β * lam)) * Z ^ β) * (Z ^ lam - 1) := by
            ring
        _ = Z ^ (-(β * lam)) * (Z - Z ^ lam) + Z ^ (β * (1 - lam)) * (Z ^ lam - 1) := by
            rw [hpow]
    rw [← h1]
    have h2 : (Z - Z ^ lam) + Z ^ β * (Z ^ lam - 1) ≤ (Z - 1) * Z ^ (β * lam) := by
      have : Z ^ (1 : ℝ) = Z := Real.rpow_one Z
      have hmulZ : Z ^ (β + lam) = Z ^ β * Z ^ lam := Real.rpow_add hZpos β lam
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hZpos.le (-(β * lam)))
    have h4 : Z ^ (-(β * lam)) * ((Z - 1) * Z ^ (β * lam)) = Z - 1 := by
      have hinv : Z ^ (-(β * lam)) * Z ^ (β * lam) = 1 := by
        rw [← Real.rpow_add hZpos, neg_add_cancel, Real.rpow_zero]
      calc Z ^ (-(β * lam)) * ((Z - 1) * Z ^ (β * lam))
          = (Z - 1) * (Z ^ (-(β * lam)) * Z ^ (β * lam)) := by ring
        _ = Z - 1 := by rw [hinv, mul_one]
    exact h3.trans_eq h4
  have hmul_eta := mul_le_mul_of_nonneg_left hdiv hZeta_pos.le
  have hZa : Z ^ eta * Z ^ (-(β * lam)) = (2 : ℝ) ^ a := by
    rw [← Real.rpow_add hZpos]
    dsimp only [Z, eta, β, lam]
    rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by positivity)]
    congr 1
    rw [← hu]
    field_simp [hk_pos.ne']
    ring
  have hZkc : Z ^ eta * Z ^ (β * (1 - lam)) = (2 : ℝ) ^ ((k : ℝ) - c) := by
    rw [← Real.rpow_add hZpos]
    dsimp only [Z, eta, β, lam]
    rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by positivity)]
    congr 1
    have hkc : (k : ℝ) - c = a + b := by linarith
    rw [hkc, ← hu]
    field_simp [hk_pos.ne']
    ring
  have hZl : Z ^ lam = (2 : ℝ) ^ l := by
    dsimp only [Z, lam]
    rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by positivity)]
    congr 1
    field_simp [hk_pos.ne']
  have hZeta_uk : Z ^ eta = (2 : ℝ) ^ (u / (k : ℝ)) := by
    dsimp only [Z, eta]
    rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by positivity)]
    congr 1
    field_simp [hk_pos.ne']
  have hZ_pow : (2 : ℝ) ^ k = Z := rfl
  have h_all :
      Z ^ eta * (Z ^ (-(β * lam)) * (Z - Z ^ lam) + Z ^ (β * (1 - lam)) * (Z ^ lam - 1)) =
        (Z ^ eta * Z ^ (-(β * lam))) * (Z - Z ^ lam) +
          (Z ^ eta * Z ^ (β * (1 - lam))) * (Z ^ lam - 1) := by ring
  rw [h_all, hZa, hZkc, hZl] at hmul_eta
  rw [mul_comm (Z ^ eta) (Z - 1), hZeta_uk] at hmul_eta
  simpa [Z] using hmul_eta

private theorem two_rpow_convex_comb {t x y : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (2 : ℝ) ^ ((1 - t) * x + t * y) ≤ (1 - t) * (2 : ℝ) ^ x + t * (2 : ℝ) ^ y := by
  have hconv := convexOn_exp.2 (Set.mem_univ (Real.log 2 * x)) (Set.mem_univ (Real.log 2 * y))
    (by linarith : (0 : ℝ) ≤ 1 - t) ht0 (by ring)
  have h2pos : (0 : ℝ) < 2 := by positivity
  simp only [smul_eq_mul] at hconv
  have hlhs : (2 : ℝ) ^ ((1 - t) * x + t * y) =
      Real.exp ((1 - t) * (Real.log 2 * x) + t * (Real.log 2 * y)) := by
    rw [Real.rpow_def_of_pos h2pos]
    congr 1
    ring
  have hx : (2 : ℝ) ^ x = Real.exp (Real.log 2 * x) := by
    rw [Real.rpow_def_of_pos h2pos, mul_comm]
  have hy : (2 : ℝ) ^ y = Real.exp (Real.log 2 * y) := by
    rw [Real.rpow_def_of_pos h2pos, mul_comm]
  rw [hlhs, hx, hy]
  exact hconv

private theorem sum_two_pow_Ico (a b : Nat) (h : a ≤ b) :
    ∑ i ∈ Finset.Ico a b, (2 : ℝ) ^ i = (2 : ℝ) ^ b - (2 : ℝ) ^ a := by
  induction b with
  | zero =>
      have ha : a = 0 := by omega
      subst ha
      simp
  | succ b ih =>
      by_cases hab : a ≤ b
      · rw [Finset.sum_Ico_succ_top hab, ih hab, pow_succ]
        ring
      · have heq : a = b + 1 := by omega
        subst heq
        simp

private theorem antitone_initial_segment {k : Nat} (P : Fin k → Prop) [DecidablePred P]
    (hdown : ∀ i j : Fin k, i ≤ j → P j → P i) :
    Finset.univ.filter P = Finset.univ.filter fun i : Fin k => i.val < (Finset.univ.filter P).card := by
  set S := Finset.univ.filter P
  set T := Finset.univ.filter fun i : Fin k => i.val < S.card
  have hsub : S ⊆ T := by
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨Finset.mem_univ i, ?_⟩
    by_contra hge
    push Not at hge
    have hIic : Finset.Iic i ⊆ S := by
      intro j hj
      rw [Finset.mem_Iic] at hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hdown j i hj hi.2⟩
    have hcard_le : (Finset.Iic i).card ≤ S.card := Finset.card_le_card hIic
    have hcard_eq : (Finset.Iic i).card = i.val + 1 := Fin.card_Iic i
    omega
  have hcard_T : T.card = S.card := by
    have hle : S.card ≤ k := by
      calc S.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_filter_le _ _
        _ = k := Fintype.card_fin k
    have hbij : T.card = S.card := by
      refine Finset.card_bij
        (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun m _ => ⟨⟨m.val, lt_of_lt_of_le m.isLt hle⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.isLt⟩, rfl⟩)
      |>.trans (Fintype.card_fin S.card)
    exact hbij
  exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard_T])

/-- Distinct interior values in `(0, k)` taken by `b : Fin k → ℝ`. -/
noncomputable def interiorVals {k : Nat} (b : Fin k → ℝ) : Finset ℝ := by
  classical
  exact (Finset.univ.image b).filter fun v => 0 < v ∧ v < k

/-- Number of coordinates of `b : Fin k → ℝ` taking values strictly in `(0, k)`. -/
noncomputable def interiorCount {k : Nat} (b : Fin k → ℝ) : Nat := by
  classical
  exact (Finset.univ.filter fun i : Fin k => 0 < b i ∧ b i < k).card

/-- Termination potential `interiorCount b + (interiorVals b).card` for block-shift induction. -/
noncomputable def blockShiftPotential {k : Nat} (b : Fin k → ℝ) : Nat :=
  interiorCount b + (interiorVals b).card

private theorem interiorVals_shift_subset {k : Nat} (b b' : Fin k → ℝ) (v₁ v₂ : ℝ)
    (U : Finset ℝ)
    (hS : ∀ i : Fin k, b i ≠ v₁ → b i ≠ v₂ → 0 < b i → b i < k → b i ∈ U)
    (hKeep : ∀ i : Fin k, b i ≠ v₁ → b i ≠ v₂ → b' i = b i)
    (h1 : ∀ i : Fin k, b i = v₁ → 0 < b' i → b' i < k → b' i ∈ U)
    (h2 : ∀ i : Fin k, b i = v₂ → 0 < b' i → b' i < k → b' i ∈ U) :
    interiorVals b' ⊆ U := by
  intro v hv
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hv).1
  have hvb := (Finset.mem_filter.mp hv).2
  by_cases hbi1 : b i = v₁
  · exact h1 i hbi1 hvb.1 hvb.2
  · by_cases hbi2 : b i = v₂
    · exact h2 i hbi2 hvb.1 hvb.2
    · rw [hKeep i hbi1 hbi2] at hvb ⊢; exact hS i hbi1 hbi2 hvb.1 hvb.2

private theorem interiorCount_drop_of_hit {k : Nat} (b b' : Fin k → ℝ) (v₁ v₂ : ℝ)
    (hKeep : ∀ i : Fin k, b i ≠ v₁ → b i ≠ v₂ → b' i = b i)
    (hv1 : 0 < v₁ ∧ v₁ < k) (hv2 : 0 < v₂ ∧ v₂ < k)
    {i₀ : Fin k} (h0_old : b i₀ = v₁ ∨ b i₀ = v₂) (h0_out : b' i₀ ≤ 0 ∨ (k : ℝ) ≤ b' i₀) :
    interiorCount b' < interiorCount b := by
  classical
  have hsub : (Finset.univ.filter fun i : Fin k => 0 < b' i ∧ b' i < k) ⊆
      (Finset.univ.filter fun i : Fin k => 0 < b i ∧ b i < k).erase i₀ := by
    intro i hi
    have hbi := (Finset.mem_filter.mp hi).2
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩⟩
    · rintro rfl; rcases h0_out with h | h <;> linarith [hbi.1, hbi.2]
    · by_cases h1 : b i = v₁
      · rw [h1]; exact hv1
      · by_cases h2 : b i = v₂
        · rw [h2]; exact hv2
        · rwa [← hKeep i h1 h2]
  have hi0_mem : i₀ ∈ Finset.univ.filter fun i : Fin k => 0 < b i ∧ b i < k := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, ?_⟩
    rcases h0_old with h | h <;> rw [h] <;> assumption
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hi0_mem] at hle
  have hpos : 0 < interiorCount b := Finset.card_pos.mpr ⟨i₀, hi0_mem⟩
  dsimp only [interiorCount] at hle hpos ⊢; omega

/-- **BHHKK18 Theorem 3.10 / Appendix A Theorem A.1 (Elementary Block-Shift Proof):**
For `k ≥ 1`, any antitone `b : Fin k → ℝ` with `0 ≤ b i ≤ k` and `∑ i, b i = u`,
`∑ i : Fin k, 2^{i} * 2^{b i} ≤ (2^k - 1) * 2^{u / k}`. -/
theorem bhhkk18_thm_A1_blockShift {k : Nat} (hk : 1 ≤ k) (u : ℝ) :
    ∀ (N : Nat) (b : Fin k → ℝ),
      blockShiftPotential b ≤ N →
      (∀ i j : Fin k, i ≤ j → b j ≤ b i) →
      (∀ i : Fin k, 0 ≤ b i ∧ b i ≤ k) →
      (∑ i : Fin k, b i = u) →
      (∑ i : Fin k, (2 : ℝ) ^ (i.val : ℝ) * (2 : ℝ) ^ (b i)) ≤
        ((2 : ℝ) ^ k - 1) * (2 : ℝ) ^ (u / (k : ℝ)) := by
  classical
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro b hN hb_anti hb_bounds hb_sum
    by_cases hbase : (interiorVals b).card ≤ 1
    · have hsplit : ∃ l : ℝ, 0 ≤ l ∧ l ≤ k ∧ ∀ i : Fin k, b i = k ∨ b i = l ∨ b i = 0 := by
        by_cases h0 : (interiorVals b).card = 0
        · refine ⟨0, le_rfl, Nat.cast_nonneg k, fun i => ?_⟩
          have hmem : b i ∉ interiorVals b := Finset.card_eq_zero.mp h0 ▸ Finset.notMem_empty _
          simp only [interiorVals, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
            true_and, not_and] at hmem
          have hbi := hb_bounds i
          by_cases hpos : 0 < b i
          · by_cases hlt : b i < k
            · exact absurd hlt (hmem ⟨i, rfl⟩ hpos)
            · exact Or.inl (le_antisymm hbi.2 (not_lt.mp hlt))
          · exact Or.inr (Or.inr (le_antisymm (not_lt.mp hpos) hbi.1))
        · have h1 : (interiorVals b).card = 1 := by omega
          obtain ⟨l, hl_eq⟩ := Finset.card_eq_one.mp h1
          have hl_mem : l ∈ interiorVals b := hl_eq ▸ Finset.mem_singleton_self l
          simp only [interiorVals, Finset.mem_filter] at hl_mem
          refine ⟨l, hl_mem.2.1.le, hl_mem.2.2.le, fun i => ?_⟩
          have hbi := hb_bounds i
          by_cases hpos : 0 < b i
          · by_cases hlt : b i < k
            · have hm : b i ∈ interiorVals b :=
                Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem b (Finset.mem_univ i), hpos, hlt⟩
              exact Or.inr (Or.inl (Finset.mem_singleton.mp (hl_eq ▸ hm)))
            · exact Or.inl (le_antisymm hbi.2 (not_lt.mp hlt))
          · exact Or.inr (Or.inr (le_antisymm (not_lt.mp hpos) hbi.1))
      rcases hsplit with ⟨l, hl0, hlk, hall⟩
      let Ak := Finset.univ.filter fun i : Fin k => b i = k
      let Al := Finset.univ.filter fun i : Fin k => b i ≠ k ∧ b i = l
      let A0 := Finset.univ.filter fun i : Fin k => b i ≠ k ∧ b i ≠ l
      let na := Ak.card; let nb := Al.card; let nc := A0.card
      have hAk_seg : Ak = Finset.univ.filter fun i : Fin k => i.val < na :=
        antitone_initial_segment (fun i : Fin k => b i = k) fun i j hij hj => by
          have := hb_anti i j hij; have := (hb_bounds i).2; linarith
      have hdisj_kl : Disjoint Ak Al := Finset.disjoint_left.mpr fun i hi1 hi2 =>
        (Finset.mem_filter.mp hi2).2.1 (Finset.mem_filter.mp hi1).2
      have hdisj_kl0 : Disjoint (Ak ∪ Al) A0 := Finset.disjoint_left.mpr fun i hi1 hi2 => by
        have h2 := (Finset.mem_filter.mp hi2).2
        rcases Finset.mem_union.mp hi1 with h1 | h1
        · exact h2.1 (Finset.mem_filter.mp h1).2
        · exact h2.2 (Finset.mem_filter.mp h1).2.2
      have hunion : (Ak ∪ Al) ∪ A0 = Finset.univ := by
        ext i; simp only [Ak, Al, A0, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        tauto
      have hsum_card : na + nb + nc = k := by
        have h1 : (Ak ∪ Al).card + A0.card = (Finset.univ : Finset (Fin k)).card := by
          rw [← Finset.card_union_of_disjoint hdisj_kl0, hunion]
        simpa [na, nb, nc, Finset.card_union_of_disjoint hdisj_kl] using h1
      have hA0_val : ∀ i ∈ A0, b i = 0 := fun i hi => by
        have h1 := (Finset.mem_filter.mp hi).2
        rcases hall i with h | h | h
        · exact absurd h h1.1
        · exact absurd h h1.2
        · exact h
      have hAkl_eq : Ak ∪ Al = Finset.univ.filter fun i : Fin k => i.val < na + nb := by
        have hfilt : Ak ∪ Al = Finset.univ.filter fun i : Fin k => b i = k ∨ b i = l := by
          ext i; simp only [Ak, Al, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
        have hcard_eq : (Finset.univ.filter fun i : Fin k => b i = k ∨ b i = l).card = na + nb := by
          rw [← hfilt, Finset.card_union_of_disjoint hdisj_kl]
        rw [hfilt, ← hcard_eq]
        refine antitone_initial_segment (fun i : Fin k => b i = k ∨ b i = l) fun i j hij hj => ?_
        have hle := hb_anti i j hij
        by_cases hk_case : b j = k
        · have := (hb_bounds i).2; exact Or.inl (by linarith)
        · have hjl : b j = l := hj.resolve_left hk_case
          rcases hall i with hi | hi | hi
          · exact Or.inl hi
          · exact Or.inr hi
          · by_cases hl0' : l = 0
            · exact Or.inr (by linarith)
            · have := lt_of_le_of_ne hl0 (Ne.symm hl0'); exfalso; linarith
      have hAl_seg : Al = Finset.univ.filter fun i : Fin k => na ≤ i.val ∧ i.val < na + nb := by
        ext i
        have hm1 : i ∈ Ak ∪ Al ↔ i.val < na + nb := by rw [hAkl_eq]; simp
        have hm2 : i ∈ Ak ↔ i.val < na := by rw [hAk_seg]; simp
        have hnd : ¬ (i ∈ Ak ∧ i ∈ Al) := fun ⟨h1, h2⟩ => Finset.disjoint_left.mp hdisj_kl h1 h2
        simp only [Finset.mem_union] at hm1
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hi1 : i ∈ Ak <;> by_cases hi2 : i ∈ Al
        · exact absurd ⟨hi1, hi2⟩ hnd
        · simp [hi1, hi2] at hm1 hm2 ⊢; omega
        · simp [hi1, hi2] at hm1 hm2 ⊢; omega
        · simp [hi1, hi2] at hm1 hm2 ⊢; omega
      have hA0_seg : A0 = Finset.univ.filter fun i : Fin k => na + nb ≤ i.val := by
        ext i
        have hnd : ¬ (i ∈ Ak ∪ Al ∧ i ∈ A0) := fun ⟨ha, hb⟩ => Finset.disjoint_left.mp hdisj_kl0 ha hb
        have hm1 : i ∈ Ak ∪ Al ↔ i.val < na + nb := by rw [hAkl_eq]; simp
        have hu : i ∈ (Ak ∪ Al) ∪ A0 := hunion ▸ Finset.mem_univ i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases Finset.mem_union.mp hu with hmem | hi0
        · constructor
          · intro hi; exact absurd ⟨hmem, hi⟩ hnd
          · intro hge; have := hm1.mp hmem; dsimp only [na, nb] at hge this; omega
        · refine ⟨fun _ => by_contra fun hlt => hnd ⟨hm1.mpr (by dsimp only [na, nb]; omega), hi0⟩,
            fun _ => hi0⟩
      have hsum_b : (na : ℝ) * k + (nb : ℝ) * l = u := by
        rw [← hb_sum, ← hunion, Finset.sum_union hdisj_kl0, Finset.sum_union hdisj_kl]
        rw [Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2, Finset.sum_const, nsmul_eq_mul]
        rw [Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2.2, Finset.sum_const, nsmul_eq_mul]
        rw [Finset.sum_eq_zero fun i hi => hA0_val i hi, add_zero]
      have hsum_Ico : ∀ (p q : Nat), p ≤ q → q ≤ k →
          (∑ i ∈ Finset.univ.filter (fun i : Fin k => p ≤ i.val ∧ i.val < q),
            (2 : ℝ) ^ (i.val : ℝ)) = (2 : ℝ) ^ q - (2 : ℝ) ^ p := by
        intro p q hpq hqk
        have heq : (∑ i ∈ Finset.univ.filter (fun i : Fin k => p ≤ i.val ∧ i.val < q),
            (2 : ℝ) ^ (i.val : ℝ)) = ∑ m ∈ Finset.Ico p q, (2 : ℝ) ^ m :=
          Finset.sum_bij (fun i _ => i.val) (fun i hi => Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2)
            (fun _ _ _ _ h => Fin.ext h) (fun m hm => ⟨⟨m, lt_of_lt_of_le (Finset.mem_Ico.mp hm).2 hqk⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hm⟩, rfl⟩)
            (fun i _ => by simp [Real.rpow_natCast])
        rw [heq, sum_two_pow_Ico p q hpq]
      have hAk_2sum : (∑ i ∈ Ak, (2 : ℝ) ^ (i.val : ℝ) * (2 : ℝ) ^ (b i)) = ((2 : ℝ) ^ na - 1) * (2 : ℝ) ^ k := by
        rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2], ← Finset.sum_mul, hAk_seg]
        have hlt : Finset.univ.filter (fun i : Fin k => i.val < na) =
            Finset.univ.filter (fun i : Fin k => 0 ≤ i.val ∧ i.val < na) := by ext i; simp
        rw [hlt, hsum_Ico 0 na (Nat.zero_le _) (by omega), pow_zero, Real.rpow_natCast]
      have hAl_2sum : (∑ i ∈ Al, (2 : ℝ) ^ (i.val : ℝ) * (2 : ℝ) ^ (b i)) =
          ((2 : ℝ) ^ (na + nb) - (2 : ℝ) ^ na) * (2 : ℝ) ^ l := by
        rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2.2], ← Finset.sum_mul, hAl_seg]
        rw [hsum_Ico na (na + nb) (by omega) (by omega)]
      have hA0_2sum : (∑ i ∈ A0, (2 : ℝ) ^ (i.val : ℝ) * (2 : ℝ) ^ (b i)) = (2 : ℝ) ^ k - (2 : ℝ) ^ (na + nb) := by
        rw [Finset.sum_congr rfl fun i hi => by rw [hA0_val i hi, Real.rpow_zero, mul_one], hA0_seg]
        have hlt : Finset.univ.filter (fun i : Fin k => na + nb ≤ i.val) =
            Finset.univ.filter (fun i : Fin k => na + nb ≤ i.val ∧ i.val < k) := by ext i; simp
        rw [hlt, hsum_Ico (na + nb) k (by omega) le_rfl]
      have htotal_eq :
          (∑ i : Fin k, (2 : ℝ) ^ (i.val : ℝ) * (2 : ℝ) ^ (b i)) =
            (2 : ℝ) ^ (na : ℝ) * ((2 : ℝ) ^ k - (2 : ℝ) ^ l) +
              (2 : ℝ) ^ ((k : ℝ) - (nc : ℝ)) * ((2 : ℝ) ^ l - 1) := by
        rw [← hunion, Finset.sum_union hdisj_kl0, Finset.sum_union hdisj_kl, hAk_2sum, hAl_2sum, hA0_2sum]
        have hkc : (k : ℝ) - (nc : ℝ) = ((na + nb : Nat) : ℝ) := by
          have : k - nc = na + nb := by omega
          rw [← this, Nat.cast_sub (by omega)]
        rw [hkc, Real.rpow_natCast, Real.rpow_natCast, pow_add]; ring
      rw [htotal_eq]
      exact bhhkk18_lemma_A2 hk (Nat.cast_nonneg na) (Nat.cast_nonneg nb)
        (by exact_mod_cast (by omega : nb ≤ k)) (Nat.cast_nonneg nc) hl0 hlk
        (by exact_mod_cast hsum_card) hsum_b
    · have hS2 : 2 ≤ (interiorVals b).card := not_le.mp hbase
      have hSne : (interiorVals b).Nonempty := Finset.card_pos.mp (by omega)
      let v₁ := (interiorVals b).max' hSne
      have hv1_mem : v₁ ∈ interiorVals b := Finset.max'_mem _ hSne
      have hv1_bnd : 0 < v₁ ∧ v₁ < k := (Finset.mem_filter.mp hv1_mem).2
      let S_no1 := (interiorVals b).erase v₁
      have hS_no1_ne : S_no1.Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hv1_mem]; omega)
      let v₂ := S_no1.max' hS_no1_ne
      have hv2_mem_no1 : v₂ ∈ S_no1 := Finset.max'_mem _ hS_no1_ne
      have hv2_mem : v₂ ∈ interiorVals b := (Finset.mem_erase.mp hv2_mem_no1).2
      have hv2_bnd : 0 < v₂ ∧ v₂ < k := (Finset.mem_filter.mp hv2_mem).2
      have hv2_lt_v1 : v₂ < v₁ :=
        lt_of_le_of_ne (Finset.le_max' _ _ hv2_mem) (Finset.mem_erase.mp hv2_mem_no1).1
      let S_rest := S_no1.erase v₂
      let v₃ : ℝ := if h3 : S_rest.Nonempty then S_rest.max' h3 else 0
      have hv3_bnd : 0 ≤ v₃ ∧ v₃ < v₂ := by
        by_cases h3 : S_rest.Nonempty
        · have hm := Finset.max'_mem _ h3
          have hm1 := (Finset.mem_erase.mp hm).2
          have hm2 := (Finset.mem_erase.mp hm1).2
          simp only [v₃, h3, ↓reduceDIte]
          exact ⟨(Finset.mem_filter.mp hm2).2.1.le,
            lt_of_le_of_ne (Finset.le_max' _ _ hm1) (Finset.mem_erase.mp hm).1⟩
        · simp only [v₃, h3, ↓reduceDIte]; exact ⟨le_rfl, hv2_bnd.1⟩
      have hgap_12 : ∀ i : Fin k, b i ≤ v₁ ∨ b i = k := fun i => by
        have hbi := hb_bounds i
        by_cases hpos : 0 < b i
        · by_cases hlt : b i < k
          · exact Or.inl (Finset.le_max' _ _ (Finset.mem_filter.mpr
              ⟨Finset.mem_image_of_mem b (Finset.mem_univ i), hpos, hlt⟩))
          · exact Or.inr (le_antisymm hbi.2 (not_lt.mp hlt))
        · exact Or.inl (by linarith [hv1_bnd.1])
      have hgap_3 : ∀ i : Fin k, b i ≠ v₁ → b i ≠ v₂ → b i ≠ k → b i ≤ v₃ := fun i hnv1 hnv2 hnk => by
        have hbi := hb_bounds i
        by_cases hpos : 0 < b i
        · have hm : b i ∈ S_rest := Finset.mem_erase.mpr ⟨hnv2, Finset.mem_erase.mpr ⟨hnv1,
            Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem b (Finset.mem_univ i),
              hpos, lt_of_le_of_ne hbi.2 hnk⟩⟩⟩
          have h3 : S_rest.Nonempty := ⟨b i, hm⟩
          simpa only [v₃, h3, ↓reduceDIte] using Finset.le_max' _ _ hm
        · linarith [hv3_bnd.1]
      have hS_rest_in : ∀ i : Fin k, b i ≠ v₁ → b i ≠ v₂ → 0 < b i → b i < k → b i ∈ S_rest :=
        fun i hnv1 hnv2 hp hk' => Finset.mem_erase.mpr ⟨hnv2, Finset.mem_erase.mpr ⟨hnv1,
          Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem b (Finset.mem_univ i), hp, hk'⟩⟩⟩
      let A := Finset.univ.filter fun i : Fin k => b i = v₁
      let B := Finset.univ.filter fun i : Fin k => b i = v₂
      have hAne : A.Nonempty := by
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hv1_mem).1
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      have hBne : B.Nonempty := by
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hv2_mem).1
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      let wA : ℝ := (A.card : ℝ); let wB : ℝ := (B.card : ℝ)
      have hwA : 0 < wA := Nat.cast_pos.mpr hAne.card_pos
      have hwB : 0 < wB := Nat.cast_pos.mpr hBne.card_pos
      let bShift : ℝ → Fin k → ℝ := fun δ i =>
        if b i = v₁ then v₁ + δ / wA else if b i = v₂ then v₂ - δ / wB else b i
      have hbShift_keep : ∀ δ (i : Fin k), b i ≠ v₁ → b i ≠ v₂ → bShift δ i = b i :=
        fun δ i h1 h2 => by simp only [bShift, h1, h2, ↓reduceIte]
      have hbShift_sum : ∀ δ : ℝ, ∑ i : Fin k, bShift δ i = u := fun δ => by
        rw [← hb_sum]
        have hdiff : ∑ i : Fin k, (bShift δ i - b i) = 0 := by
          have hcon : ∀ i : Fin k, bShift δ i - b i =
              (if b i = v₁ then δ / wA else 0) - (if b i = v₂ then δ / wB else 0) := fun i => by
            dsimp only [bShift]
            by_cases h1 : b i = v₁ <;> by_cases h2 : b i = v₂
            · exfalso; linarith
            · rw [h1]; simp only [↓reduceIte, ne_of_gt hv2_lt_v1]; ring
            · rw [h2]; simp only [ne_of_lt hv2_lt_v1, ↓reduceIte]; ring
            · simp only [h1, h2, ↓reduceIte]; ring
          simp_rw [hcon, Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero,
            add_zero, Finset.sum_const, nsmul_eq_mul]
          change (A.card : ℝ) * (δ / wA) - (B.card : ℝ) * (δ / wB) = 0
          dsimp only [wA, wB]; field_simp [hwA.ne', hwB.ne']; ring
        linarith [Finset.sum_sub_distrib (s := Finset.univ) (bShift δ) b]
      have hbShift_anti_bounds : ∀ δ : ℝ,
          v₂ - δ / wB ≤ v₁ + δ / wA → v₁ + δ / wA ≤ k → v₃ ≤ v₂ - δ / wB →
          (∀ i j : Fin k, i ≤ j → bShift δ j ≤ bShift δ i) ∧
          (∀ i : Fin k, 0 ≤ bShift δ i ∧ bShift δ i ≤ k) := fun δ h12 h1k h32 => by
        refine ⟨fun i j hij => ?_, fun i => ?_⟩
        · have hle := hb_anti i j hij
          dsimp only [bShift]
          by_cases hi1 : b i = v₁ <;> by_cases hj1 : b j = v₁
          · simp [hi1, hj1]
          · simp only [hi1, ↓reduceIte, hj1]
            by_cases hj2 : b j = v₂
            · simp [hj2, h12]
            · simp only [hj2, ↓reduceIte]
              have hjk : b j ≠ k := fun h => by have := hb_bounds j; linarith [hv1_bnd.2]
              linarith [hgap_3 j hj1 hj2 hjk]
          · rcases hgap_12 i with hi_le | hi_k
            · exact absurd (le_antisymm hi_le (hj1 ▸ hle)) hi1
            · rw [hi_k, hj1]; simp only [ne_of_gt hv1_bnd.2, ne_of_gt hv2_bnd.2, ↓reduceIte]; exact h1k
          · simp only [hi1, ↓reduceIte, hj1]
            by_cases hi2 : b i = v₂ <;> by_cases hj2 : b j = v₂
            · simp [hi2, hj2]
            · simp only [hi2, ↓reduceIte, hj2]
              have hjk : b j ≠ k := fun h => by have := hb_bounds j; linarith [hv2_bnd.2]
              linarith [hgap_3 j hj1 hj2 hjk]
            · by_cases h : b i = k
              · rw [h, hj2]; simp only [ne_of_gt hv2_bnd.2, ↓reduceIte]; linarith
              · exfalso; linarith [hgap_3 i hi1 hi2 h, hv3_bnd.2]
            · simp [hi2, hj2, hle]
        · have hbi := hb_bounds i; dsimp only [bShift]; split_ifs
          · constructor <;> linarith [hv3_bnd.1]
          · constructor <;> linarith [hv3_bnd.1, hv1_bnd.2]
          · exact hbi
      have hinteriorCount_le : ∀ δ : ℝ, interiorCount (bShift δ) ≤ interiorCount b := fun δ => by
        refine Finset.card_le_card fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
        have hbi := (Finset.mem_filter.mp hi).2
        dsimp only [bShift] at hbi
        by_cases h1 : b i = v₁
        · rw [h1]; exact hv1_bnd
        · by_cases h2 : b i = v₂
          · rw [h2]; exact hv2_bnd
          · simp only [h1, ↓reduceIte, h2] at hbi; exact hbi
      let δ_neg : ℝ := (v₁ - v₂) / (1 / wA + 1 / wB)
      have hden_neg : 0 < 1 / wA + 1 / wB := by positivity
      have hδ_neg_pos : 0 < δ_neg := div_pos (sub_pos.mpr hv2_lt_v1) hden_neg
      have hmeet : v₁ + (-δ_neg) / wA = v₂ - (-δ_neg) / wB := by
        dsimp only [δ_neg]; field_simp [hwA.ne', hwB.ne']; ring
      have hmeet_bnd : v₂ < v₁ + (-δ_neg) / wA ∧ v₁ + (-δ_neg) / wA < v₁ := by
        have hna : (-δ_neg) / wA = -(δ_neg / wA) := neg_div _ _
        have hnb : (-δ_neg) / wB = -(δ_neg / wB) := neg_div _ _
        exact ⟨by rw [hmeet, hnb]; linarith [div_pos hδ_neg_pos hwB],
          by rw [hna]; linarith [div_pos hδ_neg_pos hwA]⟩
      have hbM_ab := hbShift_anti_bounds (-δ_neg) (le_of_eq hmeet.symm)
        (by linarith [hv1_bnd.2, hmeet_bnd.2]) (by linarith [hv3_bnd.2, hmeet_bnd.1, hmeet])
      have hS_card : S_rest.card = (interiorVals b).card - 2 := by
        have h1 : S_no1.card = (interiorVals b).card - 1 := Finset.card_erase_of_mem hv1_mem
        have h2 : S_rest.card = S_no1.card - 1 := Finset.card_erase_of_mem hv2_mem_no1
        omega
      have hbM_pot : blockShiftPotential (bShift (-δ_neg)) < blockShiftPotential b := by
        have hcnt := hinteriorCount_le (-δ_neg)
        have hsub := interiorVals_shift_subset b (bShift (-δ_neg)) v₁ v₂
          (insert (v₁ + (-δ_neg) / wA) S_rest)
          (fun i h1 h2 hp hk' => Finset.mem_insert_of_mem (hS_rest_in i h1 h2 hp hk'))
          (hbShift_keep (-δ_neg))
          (fun i hi _ _ => by simp only [bShift, hi, ↓reduceIte]; exact Finset.mem_insert_self _ _)
          (fun i hi _ _ => by
            have hne : v₂ ≠ v₁ := ne_of_lt hv2_lt_v1
            simp only [bShift, hi, hne, ↓reduceIte, ← hmeet]; exact Finset.mem_insert_self _ _)
        have hvals := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
        dsimp only [blockShiftPotential]; omega
      let δ_pos : ℝ := min (wA * ((k : ℝ) - v₁)) (wB * (v₂ - v₃))
      have hδ_pos_pos : 0 < δ_pos := lt_min (mul_pos hwA (sub_pos.mpr hv1_bnd.2))
        (mul_pos hwB (sub_pos.mpr hv3_bnd.2))
      have h1k_pos : v₁ + δ_pos / wA ≤ k := by
        have hle : δ_pos / wA ≤ (k : ℝ) - v₁ :=
          (div_le_iff₀ hwA).mpr (by rw [mul_comm]; exact min_le_left _ _)
        linarith
      have h32_pos : v₃ ≤ v₂ - δ_pos / wB := by
        have hle : δ_pos / wB ≤ v₂ - v₃ :=
          (div_le_iff₀ hwB).mpr (by rw [mul_comm]; exact min_le_right _ _)
        linarith
      have h12_pos : v₂ - δ_pos / wB ≤ v₁ + δ_pos / wA := by
        linarith [div_pos hδ_pos_pos hwA, div_pos hδ_pos_pos hwB]
      have hbP_ab := hbShift_anti_bounds δ_pos h12_pos h1k_pos h32_pos
      have hbP_pot : blockShiftPotential (bShift δ_pos) < blockShiftPotential b := by
        have hcnt := hinteriorCount_le δ_pos
        have hvals_le : (interiorVals (bShift δ_pos)).card ≤ (interiorVals b).card := by
          have hsub := interiorVals_shift_subset b (bShift δ_pos) v₁ v₂
            (insert (v₁ + δ_pos / wA) (insert (v₂ - δ_pos / wB) S_rest))
            (fun i h1 h2 hp hk' =>
              Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hS_rest_in i h1 h2 hp hk')))
            (hbShift_keep δ_pos)
            (fun i hi _ _ => by simp only [bShift, hi, ↓reduceIte]; exact Finset.mem_insert_self _ _)
            (fun i hi _ _ => by
              simp only [bShift, hi, ne_of_lt hv2_lt_v1, ↓reduceIte]
              exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          have h1 : (insert (v₁ + δ_pos / wA) (insert (v₂ - δ_pos / wB) S_rest)).card ≤
              S_rest.card + 2 :=
            (Finset.card_insert_le (v₁ + δ_pos / wA) (insert (v₂ - δ_pos / wB) S_rest)).trans
              (Nat.succ_le_succ (Finset.card_insert_le (v₂ - δ_pos / wB) S_rest))
          exact ((Finset.card_le_card hsub).trans h1).trans (by omega)
        dsimp only [blockShiftPotential]
        rcases min_cases (wA * ((k : ℝ) - v₁)) (wB * (v₂ - v₃)) with ⟨hmin, _⟩ | ⟨hmin, _⟩
        · have hhit : v₁ + δ_pos / wA = k := by
            dsimp only [δ_pos]; rw [hmin]; field_simp [hwA.ne']; ring
          have ha := (Finset.mem_filter.mp hAne.choose_spec).2
          have hdrop := interiorCount_drop_of_hit b (bShift δ_pos) v₁ v₂ (hbShift_keep δ_pos)
            hv1_bnd hv2_bnd (Or.inl ha) (Or.inr (by simp only [bShift, ha, ↓reduceIte, hhit]; rfl))
          omega
        · have hhit : v₂ - δ_pos / wB = v₃ := by
            dsimp only [δ_pos]; rw [hmin]; field_simp [hwB.ne']; ring
          by_cases hv3_zero : v₃ = 0
          · have hb' := (Finset.mem_filter.mp hBne.choose_spec).2
            have hdrop := interiorCount_drop_of_hit b (bShift δ_pos) v₁ v₂ (hbShift_keep δ_pos)
              hv1_bnd hv2_bnd (Or.inr hb')
              (Or.inl (by simp only [bShift, hb', ne_of_lt hv2_lt_v1, ↓reduceIte, hhit, hv3_zero]; rfl))
            omega
          · have h3ne : S_rest.Nonempty := by by_contra hne3; simp [v₃, hne3] at hv3_zero
            have hv3_in : v₃ ∈ S_rest := by
              dsimp only [v₃]; simp only [h3ne, ↓reduceDIte]; exact Finset.max'_mem _ h3ne
            have hsub_vals := interiorVals_shift_subset b (bShift δ_pos) v₁ v₂
              (insert (v₁ + δ_pos / wA) S_rest)
              (fun i h1 h2 hp hk' => Finset.mem_insert_of_mem (hS_rest_in i h1 h2 hp hk'))
              (hbShift_keep δ_pos)
              (fun i hi _ _ => by simp only [bShift, hi, ↓reduceIte]; exact Finset.mem_insert_self _ _)
              (fun i hi _ _ => by
                simp only [bShift, hi, ne_of_lt hv2_lt_v1, ↓reduceIte, hhit]
                exact Finset.mem_insert_of_mem hv3_in)
            have hvals_lt := (Finset.card_le_card hsub_vals).trans (Finset.card_insert_le _ _)
            omega
      have ihM := ih (blockShiftPotential (bShift (-δ_neg))) (lt_of_lt_of_le hbM_pot hN)
        (bShift (-δ_neg)) le_rfl hbM_ab.1 hbM_ab.2 (hbShift_sum (-δ_neg))
      have ihP := ih (blockShiftPotential (bShift δ_pos)) (lt_of_lt_of_le hbP_pot hN)
        (bShift δ_pos) le_rfl hbP_ab.1 hbP_ab.2 (hbShift_sum δ_pos)
      let t : ℝ := δ_neg / (δ_neg + δ_pos)
      have hden_t : 0 < δ_neg + δ_pos := add_pos hδ_neg_pos hδ_pos_pos
      have ht0 : 0 ≤ t := div_nonneg hδ_neg_pos.le hden_t.le
      have ht1 : t ≤ 1 := (div_le_one hden_t).mpr (by linarith)
      have hcomb_b : ∀ i : Fin k, (1 - t) * bShift (-δ_neg) i + t * bShift δ_pos i = b i := fun i => by
        dsimp only [bShift, t]; split_ifs with h1 h2
        · rw [h1]; field_simp [hden_t.ne', hwA.ne']; ring
        · rw [h2]; field_simp [hden_t.ne', hwB.ne']; ring
        · field_simp [hden_t.ne']; ring
      have hpt : ∀ i : Fin k, (2 : ℝ) ^ (i.val : ℝ) * (2 : ℝ) ^ (b i) ≤
          (1 - t) * ((2 : ℝ) ^ (i.val : ℝ) * (2 : ℝ) ^ (bShift (-δ_neg) i)) +
            t * ((2 : ℝ) ^ (i.val : ℝ) * (2 : ℝ) ^ (bShift δ_pos i)) := fun i => by
        have hc := two_rpow_convex_comb (x := bShift (-δ_neg) i) (y := bShift δ_pos i) ht0 ht1
        rw [hcomb_b i] at hc
        have hm := mul_le_mul_of_nonneg_left hc (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2) i.val)
        exact hm.trans_eq (by ring)
      calc (∑ i : Fin k, (2 : ℝ) ^ (i.val : ℝ) * (2 : ℝ) ^ (b i))
          ≤ ∑ i : Fin k, ((1 - t) * ((2 : ℝ) ^ (i.val : ℝ) * (2 : ℝ) ^ (bShift (-δ_neg) i)) +
              t * ((2 : ℝ) ^ (i.val : ℝ) * (2 : ℝ) ^ (bShift δ_pos i))) :=
            Finset.sum_le_sum fun i _ => hpt i
        _ = (1 - t) * (∑ i : Fin k, (2 : ℝ) ^ (i.val : ℝ) * (2 : ℝ) ^ (bShift (-δ_neg) i)) +
              t * (∑ i : Fin k, (2 : ℝ) ^ (i.val : ℝ) * (2 : ℝ) ^ (bShift δ_pos i)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ (1 - t) * (((2 : ℝ) ^ k - 1) * (2 : ℝ) ^ (u / (k : ℝ))) +
              t * (((2 : ℝ) ^ k - 1) * (2 : ℝ) ^ (u / (k : ℝ))) :=
            add_le_add (mul_le_mul_of_nonneg_left ihM (by linarith)) (mul_le_mul_of_nonneg_left ihP ht0)
        _ = ((2 : ℝ) ^ k - 1) * (2 : ℝ) ^ (u / (k : ℝ)) := by ring



/-- **BHHKK18 Theorem 3.10 (Theorem A.1):**
For `k ≥ 1` and antitone `b : Fin k → ℝ` with `0 ≤ b i ≤ k` and `∑ i, b i = u`,
`∑ i : Fin k, 2^(i : ℝ) * 2^(b i) ≤ (2^k - 1) * 2^(u / k)`. -/
theorem bhhkk18_theorem_3_10 {k : Nat} (hk : 1 ≤ k) (b : Fin k → ℝ) (u : ℝ)
    (hb0 : ∀ i, 0 ≤ b i) (hbk : ∀ i, b i ≤ k) (hanti : Antitone b) (hsum : ∑ i, b i = u) :
    ∑ i : Fin k, (2 : ℝ) ^ (i.val : ℝ) * (2 : ℝ) ^ (b i) ≤
      ((2 : ℝ) ^ k - 1) * (2 : ℝ) ^ (u / (k : ℝ)) :=
  bhhkk18_thm_A1_blockShift hk u (blockShiftPotential b) b le_rfl
    (fun _ _ h => hanti h) (fun i => ⟨hb0 i, hbk i⟩) hsum

end NumericalAndBlockShift

/-! ## Section 3: Row-Echelon Slice Projection, Lemma 3.6, & Corollary 3.11 -/

section SubspaceCapture

/-- Explicit alias for `d`-mode tensors of side `k` over `ZMod 2`. -/
abbrev TSpace (d k : Nat) : Type :=
  TensorSpace (ZMod 2) d k

/-- `Module.finrank (ZMod 2) (TSpace d k) = k ^ d` and `Fintype.card (TSpace d k) = 2 ^ (k ^ d)`. -/
theorem card_tspace (d k : Nat) :
    Fintype.card (TSpace d k) = 2 ^ (k ^ d) := by
  simp [TSpace, TensorSpace, ZMod.card, Fintype.card_fin]

/-- Exact `Module.finrank (ZMod 2) V` from `Fintype.card V = 2 ^ (finrank V)` for finite
`ZMod 2`-subspaces `U : Submodule (ZMod 2) V`. -/
theorem card_submodule_zmod2 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (U : Submodule (ZMod 2) V) [DecidablePred (· ∈ U)] :
    (Finset.univ.filter (fun v : V => v ∈ U)).card = 2 ^ Module.finrank (ZMod 2) U := by
  classical
  have hcard : Fintype.card U = 2 ^ Module.finrank (ZMod 2) U := by
    have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := U)
    simpa [ZMod.card] using h
  rw [← hcard]
  have hfilt : (Finset.univ.filter (fun v : V => v ∈ U)).card =
      (Finset.univ.map (Function.Embedding.subtype (· ∈ U))).card := by
    congr 1
    ext v
    simp
  rw [hfilt, Finset.card_map]
  rfl

/-- Slice projection `π_i : TSpace (d + 1) k →ₗ[ZMod 2] TSpace d k` fixing the first mode to `i`. -/
def sliceProj {d k : Nat} (i : Fin k) : TSpace (d + 1) k →ₗ[ZMod 2] TSpace d k where
  toFun v idx := v (Fin.cons i idx)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Tensor product of head vector `y : Fin k → ZMod 2` with `w : TSpace d k`. -/
def headTensor {d k : Nat} (y : Fin k → ZMod 2) (w : TSpace d k) : TSpace (d + 1) k :=
  fun idx => y (idx 0) * w (Fin.tail idx)

/-- `headTensor` evaluates on `Fin.cons i idx` to `y i * w idx`. -/
@[simp] theorem sliceProj_headTensor {d k : Nat} (i : Fin k) (y : Fin k → ZMod 2)
    (w : TSpace d k) :
    sliceProj i (headTensor y w) = y i • w := by
  ext idx
  simp [sliceProj, headTensor]

/-- `headTensor` decomposes `rankOneTensor v` via `Fin.cons` / `Fin.tail`. -/
theorem headTensor_rankOne {d k : Nat} (v : Fin (d + 1) → Fin k → ZMod 2) :
    headTensor (v 0) (rankOneTensor (Fin.tail v)) = rankOneTensor v := by
  ext idx
  simp only [headTensor, rankOneTensor]
  rw [Fin.prod_univ_succ (fun m : Fin (d + 1) => v m (idx m))]
  rfl

/-- A tensor `v : TSpace (d + 1) k` vanishes iff every coordinate slice `sliceProj i v` vanishes. -/
theorem eq_zero_of_forall_sliceProj_eq_zero {d k : Nat} {v : TSpace (d + 1) k}
    (hv : ∀ i : Fin k, sliceProj i v = 0) : v = 0 := by
  ext idx
  have hcons : Fin.cons (idx 0) (Fin.tail idx) = idx := Fin.cons_self_tail idx
  rw [← hcons]
  exact congrFun (hv (idx 0)) (Fin.tail idx)

/-- Coordinate-prefix kernel filtration inside `U : Submodule (ZMod 2) (TSpace (d + 1) k)`:
vectors in `U` whose slices `0, ..., m - 1` vanish. -/
def kernelPrefix {d k : Nat} (U : Submodule (ZMod 2) (TSpace (d + 1) k)) (m : Nat) :
    Submodule (ZMod 2) (TSpace (d + 1) k) where
  carrier := { v | v ∈ U ∧ ∀ i : Fin k, i.val < m → sliceProj i v = 0 }
  zero_mem' := ⟨U.zero_mem, fun _ _ => by simp⟩
  add_mem' ha hb := ⟨U.add_mem ha.1 hb.1, fun i hi => by
    rw [map_add, ha.2 i hi, hb.2 i hi, add_zero]⟩
  smul_mem' c _ ha := ⟨U.smul_mem c ha.1, fun i hi => by
    rw [map_smul, ha.2 i hi, smul_zero]⟩

/-- Row-echelon slice subspace `U_j := sliceProj j '' (kernelPrefix U j.val)`. -/
def echelonSubspace {d k : Nat} (U : Submodule (ZMod 2) (TSpace (d + 1) k)) (j : Fin k) :
    Submodule (ZMod 2) (TSpace d k) :=
  Submodule.map (sliceProj j) (kernelPrefix U j.val)

/-- `kernelPrefix U 0 = U`. -/
@[simp] theorem kernelPrefix_zero {d k : Nat} (U : Submodule (ZMod 2) (TSpace (d + 1) k)) :
    kernelPrefix U 0 = U := by
  ext v
  simp [kernelPrefix]

/-- `kernelPrefix U k = ⊥`. -/
@[simp] theorem kernelPrefix_all {d k : Nat} (U : Submodule (ZMod 2) (TSpace (d + 1) k)) :
    kernelPrefix U k = ⊥ := by
  ext v
  simp only [kernelPrefix, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    Set.mem_ofPred_eq, Submodule.mem_bot]
  constructor
  · rintro ⟨_, hv⟩
    exact eq_zero_of_forall_sliceProj_eq_zero fun i => hv i i.isLt
  · rintro rfl
    exact ⟨U.zero_mem, fun _ _ => by simp⟩

/-- Finrank telescope step:
`finrank (kernelPrefix U j.val) = finrank (echelonSubspace U j) + finrank (kernelPrefix U (j.val + 1))`. -/
theorem finrank_kernelPrefix_step {d k : Nat} (U : Submodule (ZMod 2) (TSpace (d + 1) k))
    (j : Fin k) :
    Module.finrank (ZMod 2) (kernelPrefix U j.val) =
      Module.finrank (ZMod 2) (echelonSubspace U j) +
        Module.finrank (ZMod 2) (kernelPrefix U (j.val + 1)) := by
  let φ : kernelPrefix U j.val →ₗ[ZMod 2] TSpace d k :=
    (sliceProj j).domRestrict (kernelPrefix U j.val)
  have hrange : LinearMap.range φ = echelonSubspace U j := by
    ext w
    simp [φ, echelonSubspace, Submodule.mem_map]
  have hker_eq : LinearMap.ker φ =
      Submodule.comap (kernelPrefix U j.val).subtype (kernelPrefix U (j.val + 1)) := by
    ext v
    change sliceProj j v.1 = 0 ↔ v.1 ∈ kernelPrefix U (j.val + 1)
    constructor
    · intro h0
      refine ⟨v.2.1, fun i hi => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq
      · exact v.2.2 i hlt
      · have hij : i = j := Fin.ext heq
        subst hij
        exact h0
    · rintro ⟨_, hv⟩
      exact hv j (Nat.lt_succ_self _)
  have hsub_le : kernelPrefix U (j.val + 1) ≤ kernelPrefix U j.val := by
    intro v hv
    exact ⟨hv.1, fun i hi => hv.2 i (Nat.lt_succ_of_lt hi)⟩
  have hker_equiv : LinearMap.ker φ ≃ₗ[ZMod 2] kernelPrefix U (j.val + 1) :=
    { toFun := fun v => ⟨v.1.1, by
        have hv : ↑v ∈ Submodule.comap (kernelPrefix U j.val).subtype (kernelPrefix U (j.val + 1)) :=
          hker_eq ▸ v.2
        exact Submodule.mem_comap.mp hv⟩
      invFun := fun v => ⟨⟨v.1, hsub_le v.2⟩, by
        rw [hker_eq, Submodule.mem_comap]
        exact v.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange, hker_equiv.finrank_eq] at hrn
  exact hrn.symm

/-- Row-echelon dimension sum identity (`BHHKK18 §3.2`):
`∑ j : Fin k, finrank (echelonSubspace U j) = finrank U`. -/
theorem sum_finrank_echelonSubspace_eq {d k : Nat}
    (U : Submodule (ZMod 2) (TSpace (d + 1) k)) :
    (∑ j : Fin k, Module.finrank (ZMod 2) (echelonSubspace U j)) =
      Module.finrank (ZMod 2) U := by
  have htele : ∀ m : Nat, m ≤ k →
      (∑ j : Fin k, if j.val < m then Module.finrank (ZMod 2) (echelonSubspace U j) else 0) +
        Module.finrank (ZMod 2) (kernelPrefix U m) =
      Module.finrank (ZMod 2) U := by
    intro m hm
    induction m with
    | zero =>
        simp only [Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero, zero_add]
        rw [kernelPrefix_zero]
    | succ m ih =>
        have hmk : m < k := hm
        have hm_le : m ≤ k := Nat.le_of_lt hmk
        let jm : Fin k := ⟨m, hmk⟩
        have hsplit :
            (∑ j : Fin k, if j.val < m + 1 then Module.finrank (ZMod 2) (echelonSubspace U j) else 0) =
              (∑ j : Fin k, if j.val < m then Module.finrank (ZMod 2) (echelonSubspace U j) else 0) +
                Module.finrank (ZMod 2) (echelonSubspace U jm) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ jm)]
          have hjm_cond : (if jm.val < m + 1 then Module.finrank (ZMod 2) (echelonSubspace U jm) else 0) =
              Module.finrank (ZMod 2) (echelonSubspace U jm) := by
            simp [jm]
          rw [hjm_cond]
          have hrest :
              ∑ j ∈ Finset.univ.erase jm,
                  (if j.val < m + 1 then Module.finrank (ZMod 2) (echelonSubspace U j) else 0) =
                ∑ j ∈ Finset.univ,
                  (if j.val < m then Module.finrank (ZMod 2) (echelonSubspace U j) else 0) := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ jm)]
            have hjm0 : (if jm.val < m then Module.finrank (ZMod 2) (echelonSubspace U jm) else 0) = 0 := by
              simp [jm]
            rw [hjm0, zero_add]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hne : j ≠ jm := (Finset.mem_erase.mp hj).1
            have hne_val : j.val ≠ m := fun h => hne (Fin.ext h)
            have hiff : j.val < m + 1 ↔ j.val < m := by omega
            simp [hiff]
          rw [hrest, add_comm]
        have hstep := finrank_kernelPrefix_step U jm
        change Module.finrank (ZMod 2) (kernelPrefix U m) =
          Module.finrank (ZMod 2) (echelonSubspace U jm) +
            Module.finrank (ZMod 2) (kernelPrefix U (m + 1)) at hstep
        linarith [ih hm_le]
  have hdone := htele k le_rfl
  simp only [Fin.isLt, ↓reduceIte] at hdone
  rw [kernelPrefix_all, finrank_bot, add_zero] at hdone
  exact hdone

/- Bundled linear right-inverse lift `echelonLiftAux U j` into `kernelPrefix U j.val`
acting as a section of `sliceProj j` on `echelonSubspace U j`. -/
private noncomputable def echelonLiftAux {d k : Nat}
    (U : Submodule (ZMod 2) (TSpace (d + 1) k)) (j : Fin k) :
    { f : TSpace d k →ₗ[ZMod 2] TSpace (d + 1) k //
      (∀ w, f w ∈ kernelPrefix U j.val) ∧
      (∀ w, w ∈ echelonSubspace U j → sliceProj j (f w) = w) } := by
  classical
  let φ : kernelPrefix U j.val →ₗ[ZMod 2] echelonSubspace U j :=
    (sliceProj j).restrict (p := kernelPrefix U j.val) (q := echelonSubspace U j)
      (fun v hv => Submodule.mem_map.mpr ⟨v, hv, rfl⟩)
  have hsurj : Function.Surjective φ := by
    rintro ⟨w, hw⟩
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hw
    exact ⟨⟨v, hv⟩, rfl⟩
  let s := Classical.choose
    (LinearMap.exists_rightInverse_of_surjective φ (LinearMap.range_eq_top.mpr hsurj))
  have hs := Classical.choose_spec
    (LinearMap.exists_rightInverse_of_surjective φ (LinearMap.range_eq_top.mpr hsurj))
  let hc := Submodule.exists_isCompl (echelonSubspace U j)
  let W := Classical.choose hc
  have hcomp : IsCompl (echelonSubspace U j) W := Classical.choose_spec hc
  let f : TSpace d k →ₗ[ZMod 2] TSpace (d + 1) k :=
    ((kernelPrefix U j.val).subtype.comp s).comp
      (Submodule.projectionOnto (echelonSubspace U j) W hcomp)
  refine ⟨f, fun w => SetLike.coe_mem _, fun w hw => ?_⟩
  have hp : Submodule.projectionOnto (echelonSubspace U j) W hcomp w = ⟨w, hw⟩ :=
    Submodule.projectionOnto_apply_left hcomp ⟨w, hw⟩
  have hφ := LinearMap.congr_fun hs ⟨w, hw⟩
  change sliceProj j ((kernelPrefix U j.val).subtype
    (s (Submodule.projectionOnto (echelonSubspace U j) W hcomp w))) = w
  rw [hp]
  exact congrArg Subtype.val hφ

/- Auxiliary linear right-inverse lift `echelonLift U j : TSpace d k →ₗ[ZMod 2] TSpace (d + 1) k`. -/
private noncomputable def echelonLift {d k : Nat}
    (U : Submodule (ZMod 2) (TSpace (d + 1) k)) (j : Fin k) :
    TSpace d k →ₗ[ZMod 2] TSpace (d + 1) k :=
  (echelonLiftAux U j).1

private theorem echelonLift_mem_kernelPrefix {d k : Nat}
    (U : Submodule (ZMod 2) (TSpace (d + 1) k)) (j : Fin k) (w : TSpace d k) :
    echelonLift U j w ∈ kernelPrefix U j.val :=
  (echelonLiftAux U j).2.1 w

private theorem sliceProj_echelonLift_eq_self {d k : Nat}
    (U : Submodule (ZMod 2) (TSpace (d + 1) k)) (j : Fin k) {w : TSpace d k}
    (hw : w ∈ echelonSubspace U j) :
    sliceProj j (echelonLift U j w) = w :=
  (echelonLiftAux U j).2.2 w hw

/- Echelon remainder `echelonRem U v m` obtained by greedily peeling off coordinates `0, ..., m - 1`
using `echelonLift`. -/
private noncomputable def echelonRem {d k : Nat}
    (U : Submodule (ZMod 2) (TSpace (d + 1) k)) (v : TSpace (d + 1) k) :
    Nat → TSpace (d + 1) k
  | 0 => v
  | m + 1 =>
      if h : m < k then
        let jm : Fin k := ⟨m, h⟩
        echelonRem U v m - echelonLift U jm (sliceProj jm (echelonRem U v m))
      else
        echelonRem U v m

/-- Echelon coordinate vector `u_i = sliceProj i (echelonRem U v i.val)` (matching `u_i` in
`BHHKK18 Claims 3.8–3.9`). -/
noncomputable def echelonCoord {d k : Nat}
    (U : Submodule (ZMod 2) (TSpace (d + 1) k)) (v : TSpace (d + 1) k) (i : Fin k) :
    TSpace d k :=
  sliceProj i (echelonRem U v i.val)

/-- Echelon upper-triangular map `ψ_{i j} : TSpace d k →ₗ[ZMod 2] TSpace d k` (`i > j`). -/
noncomputable def echelonPsi {d k : Nat}
    (U : Submodule (ZMod 2) (TSpace (d + 1) k)) (i j : Fin k) :
    TSpace d k →ₗ[ZMod 2] TSpace d k :=
  (sliceProj i).comp (echelonLift U j)

private theorem echelonRem_locality {d k : Nat}
    (U : Submodule (ZMod 2) (TSpace (d + 1) k)) (v₁ v₂ : TSpace (d + 1) k) :
    ∀ m : Nat, (∀ j : Fin k, j.val < m → sliceProj j v₁ = sliceProj j v₂) →
      ∀ i : Fin k, i.val ≥ m →
        sliceProj i (echelonRem U v₁ m) - sliceProj i v₁ =
          sliceProj i (echelonRem U v₂ m) - sliceProj i v₂
  | 0, _, _, _ => by simp [echelonRem]
  | m + 1, hv, i, hi => by
      have hm_lt : ∀ j : Fin k, j.val < m → sliceProj j v₁ = sliceProj j v₂ :=
        fun j hj => hv j (Nat.lt_succ_of_lt hj)
      by_cases hmk : m < k
      · let jm : Fin k := ⟨m, hmk⟩
        have ih_m := echelonRem_locality U v₁ v₂ m hm_lt jm (le_rfl)
        have hv_m : sliceProj jm v₁ = sliceProj jm v₂ := hv jm (Nat.lt_succ_self m)
        have hrem_m : sliceProj jm (echelonRem U v₁ m) = sliceProj jm (echelonRem U v₂ m) := by
          have h1 := ih_m
          rw [hv_m] at h1
          exact sub_left_inj.mp h1
        have ih_i := echelonRem_locality U v₁ v₂ m hm_lt i (Nat.le_of_succ_le hi)
        simp only [echelonRem, hmk, ↓reduceDIte, map_sub]
        have hlift_eq :
            sliceProj i (echelonLift U jm (sliceProj jm (echelonRem U v₁ m))) =
              sliceProj i (echelonLift U jm (sliceProj jm (echelonRem U v₂ m))) := by
          rw [hrem_m]
        rw [hlift_eq]
        abel_nf
        have hsub : sliceProj i (echelonRem U v₁ m) - sliceProj i v₁ =
            sliceProj i (echelonRem U v₂ m) - sliceProj i v₂ := ih_i
        have hadd : sliceProj i (echelonRem U v₁ m) + (-sliceProj i v₁) =
            sliceProj i (echelonRem U v₂ m) + (-sliceProj i v₂) := by
          simpa [sub_eq_add_neg] using hsub
        linear_combination ih_i
      · simp only [echelonRem, hmk, ↓reduceDIte]
        exact echelonRem_locality U v₁ v₂ m hm_lt i (Nat.le_of_succ_le hi)

private theorem filter_univ_fin_lt_succ {k m : Nat} (hm : m < k) :
    (Finset.univ.filter fun j : Fin k => j.val < m + 1) =
      insert ⟨m, hm⟩ (Finset.univ.filter fun j : Fin k => j.val < m) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · intro hlt
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h | h
    · exact Or.inr h
    · exact Or.inl (Fin.ext h)
  · rintro (rfl | hlt)
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt hlt

private theorem card_filter_update_split {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [Zero α] (i₀ : ι) (P : (ι → α) → Prop) [DecidablePred P]
    [DecidablePred fun f : ι → α => f i₀ = 0 ∧ P f]
    (hP : ∀ f w, P (Function.update f i₀ w) ↔ P f) :
    (Finset.univ.filter P).card =
      Fintype.card α * (Finset.univ.filter (fun f => f i₀ = 0 ∧ P f)).card := by
  classical
  let splitFn : (ι → α) → (ι → α) × α := fun f => (Function.update f i₀ 0, f i₀)
  have hinj : Function.Injective splitFn := fun f₁ f₂ h => by
    ext j
    by_cases hj : j = i₀
    · subst hj; exact congrArg Prod.snd h
    · simpa [splitFn, Function.update_of_ne hj] using congrFun (congrArg Prod.fst h) j
  have himg : (Finset.univ.filter P).image splitFn =
      (Finset.univ.filter fun f => f i₀ = 0 ∧ P f) ×ˢ (Finset.univ : Finset α) := by
    ext ⟨f₀, w⟩
    rw [Finset.mem_image, Finset.mem_product]
    constructor
    · rintro ⟨f, hf, hsp⟩
      have hf0 : Function.update f i₀ 0 = f₀ := congrArg Prod.fst hsp
      subst hf0
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp,
        (hP f 0).mpr (Finset.mem_filter.mp hf).2⟩, Finset.mem_univ _⟩
    · rintro ⟨hf0, _⟩
      obtain ⟨h0, hPf0⟩ := (Finset.mem_filter.mp hf0).2
      refine ⟨Function.update f₀ i₀ w, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hP f₀ w).mpr hPf0⟩, Prod.ext ?_ (by simp [splitFn])⟩
      ext j
      by_cases hj : j = i₀
      · subst hj; simpa [splitFn] using h0.symm
      · simp [splitFn, Function.update_of_ne hj]
  have hc := Finset.card_image_of_injective (Finset.univ.filter P) hinj
  rw [himg, Finset.card_product, Finset.card_univ, mul_comm] at hc
  exact hc.symm

private theorem card_filter_fiber_update {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] [Zero α] (i₀ : ι) (P0 : (ι → α) → Prop) (P1 : (ι → α) → α → Prop)
    [DecidablePred P0] [DecidablePred fun f : ι → α => P0 f ∧ P1 f (f i₀)]
    [DecidablePred fun f : ι → α => f i₀ = 0 ∧ P0 f]
    [∀ f, DecidablePred fun w : α => P1 f w]
    (hP0 : ∀ f w, P0 (Function.update f i₀ w) ↔ P0 f)
    (hP1 : ∀ f w, P1 (Function.update f i₀ 0) w ↔ P1 f w) :
    (Finset.univ.filter (fun f => P0 f ∧ P1 f (f i₀))).card =
      ∑ f₀ ∈ Finset.univ.filter (fun f => f i₀ = 0 ∧ P0 f),
        (Finset.univ.filter (fun w => P1 f₀ w)).card := by
  classical
  let splitFn : (ι → α) → (ι → α) × α := fun f => (Function.update f i₀ 0, f i₀)
  have hinj : Function.Injective splitFn := fun f₁ f₂ h => by
    ext j
    by_cases hj : j = i₀
    · subst hj; exact congrArg Prod.snd h
    · simpa [splitFn, Function.update_of_ne hj] using congrFun (congrArg Prod.fst h) j
  rw [← Finset.card_image_of_injective _ hinj, ← Finset.card_sigma]
  refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩)
    (fun p hp => by
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hp
      have hf' := (Finset.mem_filter.mp hf).2
      exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simp [splitFn], (hP0 f 0).mpr hf'.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hP1 f (f i₀)).mpr hf'.2⟩⟩)
    (fun _ _ _ _ h => Prod.ext (congrArg Sigma.fst h) (congrArg Sigma.snd h))
    (fun p hp => by
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨(p.1, p.2), Finset.mem_image.mpr ⟨Function.update p.1 i₀ p.2,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hP0 p.1 p.2).mpr hp.1.2, ?_⟩,
        Prod.ext ?_ (by simp [splitFn])⟩, rfl⟩
      · have hupd : Function.update (Function.update p.1 i₀ p.2) i₀ 0 = p.1 := by
          rw [Function.update_idem, Function.update_eq_self_iff.mpr hp.1.1.symm]
        rw [Function.update_self]
        refine (hP1 (Function.update p.1 i₀ p.2) p.2).mp ?_
        rw [hupd]; exact hp.2
      · ext j
        by_cases hj : j = i₀
        · subst hj; simpa [splitFn] using hp.1.1.symm
        · simp [splitFn, Function.update_of_ne hj])

private theorem echelonRem_slice_eq {d k : Nat}
    (U : Submodule (ZMod 2) (TSpace (d + 1) k)) (v : TSpace (d + 1) k) :
    ∀ m : Nat, m ≤ k → ∀ i : Fin k, m ≤ i.val →
      sliceProj i (echelonRem U v m) =
        sliceProj i v - ∑ j : Fin k with j.val < m, echelonPsi U i j (echelonCoord U v j)
  | 0, _, i, _ => by simp [echelonRem]
  | m + 1, hm, i, hi => by
      have hmk : m < k := hm
      have ih := echelonRem_slice_eq U v m (Nat.le_of_lt hmk) i (Nat.le_of_succ_le hi)
      let jm : Fin k := ⟨m, hmk⟩
      have hnotin : jm ∉ Finset.univ.filter (fun j : Fin k => j.val < m) := by simp [jm]
      simp only [echelonRem, hmk, ↓reduceDIte, map_sub]
      rw [ih, filter_univ_fin_lt_succ hmk, Finset.sum_insert hnotin]
      change sliceProj i v - ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < m),
          echelonPsi U i j (echelonCoord U v j) -
        echelonPsi U i jm (echelonCoord U v jm) =
        sliceProj i v - (echelonPsi U i jm (echelonCoord U v jm) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < m),
            echelonPsi U i j (echelonCoord U v j))
      abel

private theorem echelonRem_mem_kernelPrefix {d k : Nat}
    (U : Submodule (ZMod 2) (TSpace (d + 1) k)) {v : TSpace (d + 1) k} (hv : v ∈ U) :
    ∀ m : Nat, m ≤ k → echelonRem U v m ∈ kernelPrefix U m
  | 0, _ => by simpa [echelonRem] using hv
  | m + 1, hm => by
      have hmk : m < k := hm
      have ih := echelonRem_mem_kernelPrefix U hv m (Nat.le_of_lt hmk)
      let jm : Fin k := ⟨m, hmk⟩
      have hmem_m : echelonCoord U v jm ∈ echelonSubspace U jm := by
        exact Submodule.mem_map.mpr ⟨echelonRem U v m, ih, rfl⟩
      have hlift_mem : echelonLift U jm (echelonCoord U v jm) ∈ kernelPrefix U m :=
        echelonLift_mem_kernelPrefix U jm _
      have hsub_mem : echelonRem U v (m + 1) ∈ kernelPrefix U m := by
        simp only [echelonRem, hmk, ↓reduceDIte]
        exact (kernelPrefix U m).sub_mem ih hlift_mem
      refine ⟨hsub_mem.1, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · exact hsub_mem.2 i hlt
      · have hij : i = jm := Fin.ext heq
        subst hij
        simp only [echelonRem, hmk, ↓reduceDIte, map_sub]
        have hself := sliceProj_echelonLift_eq_self U jm hmem_m
        change sliceProj jm (echelonRem U v jm.val) -
          sliceProj jm (echelonLift U jm (echelonCoord U v jm)) = 0
        rw [hself]
        exact sub_self _

/-- **BHHKK18 Claim 3.8:**
If `v ∈ U`, then for every `i : Fin k`, `echelonCoord U v i ∈ echelonSubspace U i` and
`sliceProj i v = echelonCoord U v i + ∑ j < i, echelonPsi U i j (echelonCoord U v j)`. -/
theorem bhhkk18_claim_3_8 {d k : Nat} (U : Submodule (ZMod 2) (TSpace (d + 1) k))
    {v : TSpace (d + 1) k} (hv : v ∈ U) (i : Fin k) :
    echelonCoord U v i ∈ echelonSubspace U i ∧
      sliceProj i v = echelonCoord U v i +
        ∑ j : Fin k with j.val < i.val, echelonPsi U i j (echelonCoord U v j) := by
  have hrem := echelonRem_mem_kernelPrefix U hv i.val (Nat.le_of_lt i.isLt)
  have hmem : echelonCoord U v i ∈ echelonSubspace U i :=
    Submodule.mem_map.mpr ⟨echelonRem U v i.val, hrem, rfl⟩
  have hslice := echelonRem_slice_eq U v i.val (Nat.le_of_lt i.isLt) i (le_rfl)
  change echelonCoord U v i =
    sliceProj i v - ∑ j : Fin k with j.val < i.val, echelonPsi U i j (echelonCoord U v j) at hslice
  exact ⟨hmem, sub_eq_iff_eq_add.mp hslice.symm⟩

open Classical in
/-- **BHHKK18 Claim 3.9 (Exact Counting Form):**
For every `z : TSpace d k`, the number of `y : Fin k → ZMod 2` with `headTensor y z ∈ U` is at most
`2 ^ #{i : Fin k | z ∈ echelonSubspace U i}`. -/
theorem bhhkk18_claim_3_9 {d k : Nat} (U : Submodule (ZMod 2) (TSpace (d + 1) k))
    (z : TSpace d k) :
    (Finset.univ.filter (fun y : Fin k → ZMod 2 => headTensor y z ∈ U)).card ≤
      2 ^ (Finset.univ.filter (fun i : Fin k => z ∈ echelonSubspace U i)).card := by
  let predGood : (Fin k → ZMod 2) → Nat → Prop := fun y m =>
    ∀ i : Fin k, i.val < m → echelonCoord U (headTensor y z) i ∈ echelonSubspace U i
  have hcoord_update_lt : ∀ (y : Fin k → ZMod 2) (i₀ : Fin k) (b : ZMod 2) (i : Fin k),
      i.val < i₀.val →
      echelonCoord U (headTensor (Function.update y i₀ b) z) i =
        echelonCoord U (headTensor y z) i := by
    intro y i₀ b i hi
    have hloc := echelonRem_locality U (headTensor (Function.update y i₀ b) z)
      (headTensor y z) i.val (fun j hj => by
        simp [sliceProj_headTensor, Function.update_of_ne (Fin.ne_of_lt (lt_trans hj hi))])
      i le_rfl
    have hsi : sliceProj i (headTensor (Function.update y i₀ b) z) = sliceProj i (headTensor y z) := by
      simp [sliceProj_headTensor, Function.update_of_ne (Fin.ne_of_lt hi)]
    change sliceProj i (echelonRem U (headTensor (Function.update y i₀ b) z) i.val) -
        sliceProj i (headTensor (Function.update y i₀ b) z) =
      sliceProj i (echelonRem U (headTensor y z) i.val) - sliceProj i (headTensor y z) at hloc
    rw [hsi] at hloc
    exact sub_left_inj.mp hloc
  have hcoord_update_at : ∀ (y : Fin k → ZMod 2) (i₀ : Fin k) (b : ZMod 2),
      echelonCoord U (headTensor (Function.update y i₀ b) z) i₀ -
          (Function.update y i₀ b i₀) • z =
        echelonCoord U (headTensor y z) i₀ - y i₀ • z := by
    intro y i₀ b
    have hloc := echelonRem_locality U (headTensor (Function.update y i₀ b) z)
      (headTensor y z) i₀.val (fun j hj => by
        simp [sliceProj_headTensor, Function.update_of_ne (Fin.ne_of_lt hj)])
      i₀ le_rfl
    simpa [echelonCoord, sliceProj_headTensor] using hloc
  have hgood_ind : ∀ m : Nat, m ≤ k →
      (Finset.univ.filter (fun y : Fin k → ZMod 2 => predGood y m)).card ≤
        2 ^ (k - m + (Finset.univ.filter (fun i : Fin k => i.val < m ∧ z ∈ echelonSubspace U i)).card) := by
    intro m hm
    induction m with
    | zero =>
        simp only [Nat.sub_zero, Nat.not_lt_zero, false_and, Finset.filter_false, Finset.card_empty,
          add_zero]
        have hle := Finset.card_filter_le Finset.univ (fun y : Fin k → ZMod 2 => predGood y 0)
        simpa [Fintype.card_fun, ZMod.card, Fintype.card_fin] using hle
    | succ m ih =>
        have hmk : m < k := hm
        have hm_le : m ≤ k := Nat.le_of_lt hmk
        let i₀ : Fin k := ⟨m, hmk⟩
        have hfilt_step :
            (Finset.univ.filter (fun i : Fin k => i.val < m + 1 ∧ z ∈ echelonSubspace U i)) =
              if z ∈ echelonSubspace U i₀ then
                insert i₀ (Finset.univ.filter (fun i : Fin k => i.val < m ∧ z ∈ echelonSubspace U i))
              else
                Finset.univ.filter (fun i : Fin k => i.val < m ∧ z ∈ echelonSubspace U i) := by
          split_ifs with hz <;> ext i <;>
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, i₀]
          · constructor
            · rintro ⟨hi, hzi⟩
              rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq
              · exact Or.inr ⟨hlt, hzi⟩
              · exact Or.inl (Fin.ext heq)
            · rintro (rfl | ⟨hlt, hzi⟩)
              · exact ⟨Nat.lt_succ_self _, hz⟩
              · exact ⟨Nat.lt_succ_of_lt hlt, hzi⟩
          · constructor
            · rintro ⟨hi, hzi⟩
              rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq
              · exact ⟨hlt, hzi⟩
              · exact absurd (Fin.ext (show i.val = i₀.val from heq) ▸ hzi) hz
            · rintro ⟨hlt, hzi⟩; exact ⟨Nat.lt_succ_of_lt hlt, hzi⟩
        by_cases hz : z ∈ echelonSubspace U i₀
        · have hsub : (Finset.univ.filter (fun y : Fin k → ZMod 2 => predGood y (m + 1))) ⊆
              (Finset.univ.filter (fun y : Fin k → ZMod 2 => predGood y m)) := fun y hy => by
            rw [Finset.mem_filter] at hy ⊢
            exact ⟨Finset.mem_univ _, fun i hi => hy.2 i (Nat.lt_succ_of_lt hi)⟩
          have hcard_s :
              (Finset.univ.filter (fun i : Fin k => i.val < m + 1 ∧ z ∈ echelonSubspace U i)).card =
                (Finset.univ.filter (fun i : Fin k => i.val < m ∧ z ∈ echelonSubspace U i)).card + 1 := by
            have hni : i₀ ∉ Finset.univ.filter (fun i : Fin k => i.val < m ∧ z ∈ echelonSubspace U i) := by
              simp [i₀]
            rw [hfilt_step]
            simp only [hz, ↓reduceIte]
            exact Finset.card_insert_of_notMem hni
          rw [show k - (m + 1) +
                (Finset.univ.filter (fun i : Fin k => i.val < m + 1 ∧ z ∈ echelonSubspace U i)).card =
              k - m +
                (Finset.univ.filter (fun i : Fin k => i.val < m ∧ z ∈ echelonSubspace U i)).card by
            rw [hcard_s]; omega]
          exact (Finset.card_le_card hsub).trans (ih hm_le)
        · have hcard_s :
              (Finset.univ.filter (fun i : Fin k => i.val < m + 1 ∧ z ∈ echelonSubspace U i)).card =
                (Finset.univ.filter (fun i : Fin k => i.val < m ∧ z ∈ echelonSubspace U i)).card := by
            rw [hfilt_step]; simp only [hz, ↓reduceIte]
          let T₀ := Finset.univ.filter (fun y : Fin k → ZMod 2 => y i₀ = 0 ∧ predGood y m)
          let T_m := Finset.univ.filter (fun y : Fin k → ZMod 2 => predGood y m)
          let T_next := Finset.univ.filter (fun y : Fin k → ZMod 2 => predGood y (m + 1))
          have hpred_loc : ∀ y w, predGood (Function.update y i₀ w) m ↔ predGood y m := fun y w => by
            constructor <;> intro h i hi <;>
              [rw [← hcoord_update_lt y i₀ w i hi]; rw [hcoord_update_lt y i₀ w i hi]] <;> exact h i hi
          have hT0_eq : 2 * T₀.card = T_m.card := by
            have hsp := card_filter_update_split i₀ (fun y => predGood y m) hpred_loc
            rw [ZMod.card] at hsp; exact hsp.symm
          have hTnext_le : T_next.card ≤ T₀.card := by
            refine Finset.card_le_card_of_injOn (fun y => Function.update y i₀ 0) (fun y hy => by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, fun i hi => ?_⟩
              rw [hcoord_update_lt y i₀ 0 i hi]
              exact (Finset.mem_filter.mp hy).2 i (Nat.lt_succ_of_lt hi)) ?_
            intro y₁ hy1 y₂ hy2 heq0
            have hm1 := (Finset.mem_filter.mp hy1).2 i₀ (Nat.lt_succ_self _)
            have hm2 := (Finset.mem_filter.mp hy2).2 i₀ (Nat.lt_succ_self _)
            by_cases hb : y₁ i₀ = y₂ i₀
            · ext j; by_cases hj : j = i₀
              · subst hj; exact hb
              · simpa [Function.update_of_ne hj] using congrFun heq0 j
            · exfalso
              have hdiff_coord :
                  echelonCoord U (headTensor y₁ z) i₀ - y₁ i₀ • z =
                    echelonCoord U (headTensor y₂ z) i₀ - y₂ i₀ • z := by
                have h1 := hcoord_update_at y₁ i₀ 0; have h2 := hcoord_update_at y₂ i₀ 0
                dsimp only at heq0
                rw [heq0] at h1; rw [← h1, ← h2]
              have hsub_mem : (y₁ i₀ - y₂ i₀) • z ∈ echelonSubspace U i₀ := by
                rw [sub_smul, (sub_eq_sub_iff_sub_eq_sub.mp hdiff_coord).symm]
                exact (echelonSubspace U i₀).sub_mem hm1 hm2
              have hnz : y₁ i₀ - y₂ i₀ = 1 := by
                rcases zmod2_eq_zero_or_one (y₁ i₀) with h1 | h1 <;>
                  rcases zmod2_eq_zero_or_one (y₂ i₀) with h2 | h2 <;> simp_all
              rw [hnz, one_smul] at hsub_mem; exact hz hsub_mem
          have htwo : 2 * T_next.card ≤
              2 * 2 ^ (k - (m + 1) +
                (Finset.univ.filter (fun i : Fin k => i.val < m + 1 ∧ z ∈ echelonSubspace U i)).card) := by
            have hexp :
                k - m +
                    (Finset.univ.filter (fun i : Fin k => i.val < m ∧ z ∈ echelonSubspace U i)).card =
                  k - (m + 1) +
                    (Finset.univ.filter (fun i : Fin k => i.val < m + 1 ∧ z ∈ echelonSubspace U i)).card + 1 := by
              rw [hcard_s]; omega
            calc 2 * T_next.card ≤ 2 * T₀.card := Nat.mul_le_mul_left 2 hTnext_le
              _ = T_m.card := hT0_eq
              _ ≤ 2 ^ (k - m +
                    (Finset.univ.filter (fun i : Fin k => i.val < m ∧ z ∈ echelonSubspace U i)).card) := ih hm_le
              _ = 2 * 2 ^ (k - (m + 1) +
                    (Finset.univ.filter (fun i : Fin k => i.val < m + 1 ∧ z ∈ echelonSubspace U i)).card) := by
                  rw [hexp, pow_succ']
          exact Nat.le_of_mul_le_mul_left htwo (by decide)
  have hsub_all : (Finset.univ.filter (fun y : Fin k → ZMod 2 => headTensor y z ∈ U)) ⊆
      (Finset.univ.filter (fun y : Fin k → ZMod 2 => predGood y k)) := by
    intro y hy
    rw [Finset.mem_filter] at hy ⊢
    exact ⟨Finset.mem_univ _, fun i _ => (bhhkk18_claim_3_8 U hy.2 i).1⟩
  have hdone := (Finset.card_le_card hsub_all).trans (hgood_ind k le_rfl)
  simpa using hdone

/-- Auxiliary descending permutation existence on `Fin k → Nat` (self-contained, 0 extra imports). -/
private theorem exists_antitone_perm :
    ∀ {k : Nat} (f : Fin k → Nat), ∃ σ : Equiv.Perm (Fin k), Antitone (f ∘ σ)
  | 0, _ => ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | k + 1, f => by
      obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
      let sw : Equiv.Perm (Fin (k + 1)) := Equiv.swap 0 m
      have hm0 : ∀ i : Fin (k + 1), f (sw i) ≤ f (sw 0) := by
        intro i
        have hsw0 : sw 0 = m := Equiv.swap_apply_left 0 m
        rw [hsw0]
        exact hm _ (Finset.mem_univ _)
      obtain ⟨τ, hτ⟩ := exists_antitone_perm (fun j : Fin k => f (sw j.succ))
      let ext : Equiv.Perm (Fin (k + 1)) :=
        { toFun := Fin.cases 0 (fun j => (τ j).succ)
          invFun := Fin.cases 0 (fun j => (τ.symm j).succ)
          left_inv := fun i => by induction i using Fin.cases with | zero => rfl | succ j => simp
          right_inv := fun i => by induction i using Fin.cases with | zero => rfl | succ j => simp }
      refine ⟨ext.trans sw, ?_⟩
      intro a b hab
      induction a using Fin.cases with
      | zero => exact hm0 _
      | succ ja =>
          induction b using Fin.cases with
          | zero =>
              exfalso
              exact (Nat.not_lt.mpr hab) (Fin.succ_pos ja)
          | succ jb =>
              have hle : ja ≤ jb := Fin.succ_le_succ_iff.mp hab
              exact hτ hle

/-- Inductive probability envelope `f_{d, k}(u)` in `BHHKK18 Lemma 3.6`. -/
noncomputable def bhhkk18F (d k : Nat) (u : ℝ) : ℝ :=
  1 - (1 - (1 : ℝ) / (2 : ℝ) ^ k) ^ (d - 1) +
    (1 - (1 : ℝ) / (2 : ℝ) ^ k) ^ (d - 1) *
      (2 : ℝ) ^ (u / ((k : ℝ) ^ (d - 1))) / (2 : ℝ) ^ k

/-- Clean simplified form of `bhhkk18F d k u`:
`1 - (1 - 1/2^k)^{d-1} + (1 - 1/2^k)^{d-1} * 2^{u / k^{d-1}} / 2^k`. -/
theorem bhhkk18F_eq (d k : Nat) (u : ℝ) :
    bhhkk18F d k u =
      1 - (1 - (1 : ℝ) / (2 : ℝ) ^ k) ^ (d - 1) +
        (1 - (1 : ℝ) / (2 : ℝ) ^ k) ^ (d - 1) *
          (2 : ℝ) ^ (u / ((k : ℝ) ^ (d - 1))) / (2 : ℝ) ^ k :=
  rfl

open Classical in
/-- Inductive bound `Pr[rankOneTensor x ∈ U] ≤ bhhkk18F d k (finrank U)` (`BHHKK18 Lemma 3.6`,
stronger invariant). -/
theorem bhhkk18_lemma_3_6_strong :
    ∀ (d : Nat) {k : Nat}, 1 ≤ d → 1 ≤ k →
      ∀ (U : Submodule (ZMod 2) (TSpace d k)),
        ((Finset.univ.filter (fun x : Fin d → Fin k → ZMod 2 => rankOneTensor x ∈ U)).card : ℝ) /
            ((2 : ℝ) ^ (d * k)) ≤
          bhhkk18F d k (Module.finrank (ZMod 2) U : ℝ)
  | 0, _, hd, _, _ => absurd hd (by omega)
  | 1, k, _, hk, U => by
      rw [bhhkk18F_eq]
      simp only [Nat.sub_self, pow_zero, sub_self, zero_add, one_mul, div_one]
      let eT : TSpace 1 k ≃ₗ[ZMod 2] (Fin k → ZMod 2) :=
        { toFun := fun v j => v (fun _ => j)
          invFun := fun y idx => y (idx 0)
          left_inv := fun v => by
            ext idx
            have hidx : (fun _ : Fin 1 => idx 0) = idx := by ext m; fin_cases m; rfl
            change v (fun _ => idx 0) = v idx
            rw [hidx]
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hcard_map :
          (Finset.univ.filter (fun x : Fin 1 → Fin k → ZMod 2 => rankOneTensor x ∈ U)).card =
            (Finset.univ.filter (fun y : Fin k → ZMod 2 => eT.symm y ∈ U)).card := by
        refine Finset.card_bij (fun x _ => x 0)
          (fun x hx => by
            rw [Finset.mem_filter] at hx ⊢
            refine ⟨Finset.mem_univ _, ?_⟩
            have heq : eT.symm (x 0) = rankOneTensor x := by
              ext idx; simp [eT, rankOneTensor]
            rw [heq]
            exact hx.2)
          (fun x₁ _ x₂ _ h => by ext m i; fin_cases m; exact congrFun h i)
          (fun y hy => by
            rw [Finset.mem_filter] at hy
            refine ⟨fun _ => y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
            have heq : rankOneTensor (fun _ : Fin 1 => y) = eT.symm y := by
              ext idx; simp [eT, rankOneTensor]
            rw [heq]
            exact hy.2)
      have hcardU :
          (Finset.univ.filter (fun y : Fin k → ZMod 2 => eT.symm y ∈ U)).card =
            2 ^ Module.finrank (ZMod 2) U := by
        have hsub : (Finset.univ.filter (fun y : Fin k → ZMod 2 => eT.symm y ∈ U)).card =
            (Finset.univ.filter (fun v : TSpace 1 k => v ∈ U)).card := by
          refine Finset.card_bij (fun y _ => eT.symm y)
            (fun y hy => by
              rw [Finset.mem_filter] at hy ⊢; exact ⟨Finset.mem_univ _, hy.2⟩)
            (fun _ _ _ _ h => eT.symm.injective h)
            (fun v hv => by
              rw [Finset.mem_filter] at hv
              exact ⟨eT v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hv.2⟩, by simp⟩)
        rw [hsub, card_submodule_zmod2]
      rw [hcard_map, hcardU]
      push_cast
      rw [← Real.rpow_natCast (2 : ℝ) (Module.finrank (ZMod 2) U)]
  | d + 2, k, _, hk, U => by
      let Uj := echelonSubspace U
      have hbij :
          (Finset.univ.filter (fun x : Fin (d + 2) → Fin k → ZMod 2 => rankOneTensor x ∈ U)).card =
            ∑ z : (Fin (d + 1) → Fin k → ZMod 2),
              (Finset.univ.filter (fun y : Fin k → ZMod 2 =>
                headTensor y (rankOneTensor z) ∈ U)).card := by
        let splitX : (Fin (d + 2) → Fin k → ZMod 2) →
            (Fin (d + 1) → Fin k → ZMod 2) × (Fin k → ZMod 2) := fun x => (Fin.tail x, x 0)
        have hinj : Function.Injective splitX := fun x₁ x₂ h => by
          have h0 : x₁ 0 = x₂ 0 := congrArg Prod.snd h
          have ht : Fin.tail x₁ = Fin.tail x₂ := congrArg Prod.fst h
          rw [← Fin.cons_self_tail x₁, ← Fin.cons_self_tail x₂, h0, ht]
        rw [← Finset.card_image_of_injective _ hinj, ← Finset.card_sigma]
        refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩)
          (fun p hp => by
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
            exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by simpa [splitX, headTensor_rankOne] using (Finset.mem_filter.mp hx).2⟩⟩)
          (fun _ _ _ _ h => Prod.ext (congrArg Sigma.fst h) (congrArg Sigma.snd h))
          (fun p hp => by
            simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
            refine ⟨(p.1, p.2), Finset.mem_image.mpr ⟨Fin.cons p.2 p.1, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, (headTensor_rankOne (Fin.cons p.2 p.1)).symm ▸ hp⟩, by simp [splitX]⟩, rfl⟩)
      have hclaim39 :
          (Finset.univ.filter (fun x : Fin (d + 2) → Fin k → ZMod 2 => rankOneTensor x ∈ U)).card ≤
            ∑ z : (Fin (d + 1) → Fin k → ZMod 2),
              2 ^ (Finset.univ.filter (fun i : Fin k => rankOneTensor z ∈ Uj i)).card :=
        hbij ▸ Finset.sum_le_sum fun z _ => bhhkk18_claim_3_9 U (rankOneTensor z)
      have hprod_expand : ∀ z : (Fin (d + 1) → Fin k → ZMod 2),
          2 ^ (Finset.univ.filter (fun i : Fin k => rankOneTensor z ∈ Uj i)).card =
            ∑ A : Finset (Fin k),
              if ∀ i ∈ A, rankOneTensor z ∈ Uj i then (1 : Nat) else 0 := fun z => by
        have h1 : (2 : Nat) ^ (Finset.univ.filter (fun i : Fin k => rankOneTensor z ∈ Uj i)).card =
            ∏ i : Fin k, (1 + if rankOneTensor z ∈ Uj i then (1 : Nat) else 0) := by
          have hdisj : Disjoint (Finset.univ.filter (fun i : Fin k => rankOneTensor z ∈ Uj i))
              (Finset.univ.filter (fun i : Fin k => rankOneTensor z ∉ Uj i)) :=
            Finset.disjoint_filter.mpr fun _ _ h h' => h' h
          have hsplit : (Finset.univ : Finset (Fin k)) =
              Finset.univ.filter (fun i => rankOneTensor z ∈ Uj i) ∪
                Finset.univ.filter (fun i => rankOneTensor z ∉ Uj i) := by
            ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
            exact Classical.em _
          conv_rhs => rw [hsplit, Finset.prod_union hdisj]
          have hp1 : ∏ i ∈ Finset.univ.filter (fun i : Fin k => rankOneTensor z ∈ Uj i),
              (1 + if rankOneTensor z ∈ Uj i then (1 : Nat) else 0) =
              2 ^ (Finset.univ.filter (fun i : Fin k => rankOneTensor z ∈ Uj i)).card := by
            calc ∏ i ∈ Finset.univ.filter (fun i : Fin k => rankOneTensor z ∈ Uj i),
                  (1 + if rankOneTensor z ∈ Uj i then (1 : Nat) else 0)
                = ∏ _i ∈ Finset.univ.filter (fun i : Fin k => rankOneTensor z ∈ Uj i), (2 : Nat) :=
                    Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2]
              _ = _ := by simp
          have hp2 : ∏ i ∈ Finset.univ.filter (fun i : Fin k => rankOneTensor z ∉ Uj i),
              (1 + if rankOneTensor z ∈ Uj i then (1 : Nat) else 0) = 1 := by
            calc ∏ i ∈ Finset.univ.filter (fun i : Fin k => rankOneTensor z ∉ Uj i),
                  (1 + if rankOneTensor z ∈ Uj i then (1 : Nat) else 0)
                = ∏ _i ∈ Finset.univ.filter (fun i : Fin k => rankOneTensor z ∉ Uj i), (1 : Nat) :=
                    Finset.prod_congr rfl fun i hi => by
                      have hni : rankOneTensor z ∉ Uj i := (Finset.mem_filter.mp hi).2
                      simp only [hni, ↓reduceIte, add_zero]
              _ = 1 := by simp
          rw [hp1, hp2, mul_one]
        rw [h1, Finset.prod_one_add, show (Finset.univ : Finset (Fin k)).powerset = Finset.univ by ext; simp]
        refine Finset.sum_congr rfl fun A _ => ?_
        split_ifs with hA
        · exact Finset.prod_eq_one fun i hi => by simp [hA i hi]
        · push Not at hA; obtain ⟨i, hiA, hni⟩ := hA; exact Finset.prod_eq_zero hiA (by simp [hni])
      have hsum_swap :
          (∑ z : (Fin (d + 1) → Fin k → ZMod 2),
              2 ^ (Finset.univ.filter (fun i : Fin k => rankOneTensor z ∈ Uj i)).card) =
            ∑ A : Finset (Fin k),
              (Finset.univ.filter (fun z : Fin (d + 1) → Fin k → ZMod 2 =>
                ∀ i ∈ A, rankOneTensor z ∈ Uj i)).card := by
        simp_rw [hprod_expand]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun A _ => (Finset.card_filter _ _).symm
      obtain ⟨σ, hσ_anti⟩ := exists_antitone_perm (fun j : Fin k => Module.finrank (ZMod 2) (Uj j))
      have AEmpty_plus :
          ∑ A ∈ Finset.univ.erase (∅ : Finset (Fin k)),
              (Finset.univ.filter (fun z : Fin (d + 1) → Fin k → ZMod 2 =>
                ∀ i ∈ A, rankOneTensor z ∈ Uj i)).card ≤
            ∑ j : Fin k, 2 ^ j.val *
              (Finset.univ.filter (fun z : Fin (d + 1) → Fin k → ZMod 2 =>
                rankOneTensor z ∈ Uj (σ j))).card := by
        let maxPre : Finset (Fin k) → Fin k := fun A =>
          if h : A.Nonempty then (Finset.univ.filter fun j : Fin k => σ j ∈ A).max'
            (let ⟨i, hi⟩ := h; ⟨σ.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hi⟩⟩)
          else ⟨0, hk⟩
        have hfib : ∀ j : Fin k,
            ((Finset.univ.erase (∅ : Finset (Fin k))).filter (fun A => maxPre A = j)).card ≤ 2 ^ j.val := by
          intro j
          let T_j := (Finset.univ.filter (fun r : Fin k => r < j)).powerset.image (fun B => (insert j B).image σ)
          have hsub_T : (Finset.univ.erase (∅ : Finset (Fin k))).filter (fun A => maxPre A = j) ⊆ T_j := by
            intro A hA
            have hAne : A.Nonempty :=
              Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp (Finset.mem_filter.mp hA).1).1
            let S_A := Finset.univ.filter (fun r : Fin k => σ r ∈ A)
            have hSAne : S_A.Nonempty :=
              let ⟨i, hi⟩ := hAne; ⟨σ.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hi⟩⟩
            have hj_eq : S_A.max' hSAne = j := by
              simpa [maxPre, hAne, ↓reduceDIte, S_A] using (Finset.mem_filter.mp hA).2
            refine Finset.mem_image.mpr ⟨S_A.erase j, Finset.mem_powerset.mpr fun r hr =>
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                lt_of_le_of_ne (hj_eq ▸ Finset.le_max' S_A r (Finset.mem_of_mem_erase hr))
                  (Finset.mem_erase.mp hr).1⟩, ?_⟩
            rw [Finset.insert_erase (hj_eq ▸ Finset.max'_mem S_A hSAne)]
            ext i; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, S_A]
            exact ⟨fun ⟨r, hr, hr'⟩ => hr' ▸ hr, fun hi => ⟨σ.symm i, by simpa using hi, by simp⟩⟩
          have hcard_lt : (Finset.univ.filter (fun r : Fin k => r < j)).card = j.val := by
            have hsub : Finset.univ.filter (fun r : Fin k => r < j) =
                (Finset.univ : Finset (Fin j.val)).image
                  (fun m => (⟨m.val, lt_trans m.isLt j.isLt⟩ : Fin k)) := by
              ext r
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
              exact ⟨fun hr => ⟨⟨r.val, hr⟩, rfl⟩, fun ⟨m, hm⟩ => hm ▸ m.isLt⟩
            have hinj : Function.Injective (fun m : Fin j.val => (⟨m.val, lt_trans m.isLt j.isLt⟩ : Fin k)) :=
              fun _ _ h => Fin.ext (congrArg (Fin.val : Fin k → Nat) h)
            rw [hsub, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
          exact ((Finset.card_le_card hsub_T).trans Finset.card_image_le).trans_eq
            (by rw [Finset.card_powerset, hcard_lt])
        calc ∑ A ∈ Finset.univ.erase (∅ : Finset (Fin k)),
                (Finset.univ.filter (fun z : Fin (d + 1) → Fin k → ZMod 2 =>
                  ∀ i ∈ A, rankOneTensor z ∈ Uj i)).card
            = ∑ j : Fin k, ∑ A ∈ (Finset.univ.erase (∅ : Finset (Fin k))).filter (fun A => maxPre A = j),
                (Finset.univ.filter (fun z : Fin (d + 1) → Fin k → ZMod 2 =>
                  ∀ i ∈ A, rankOneTensor z ∈ Uj i)).card :=
                Eq.symm (Finset.sum_fiberwise_of_maps_to
                  (f := fun A : Finset (Fin k) =>
                    (Finset.univ.filter (fun z : Fin (d + 1) → Fin k → ZMod 2 =>
                      ∀ i ∈ A, rankOneTensor z ∈ Uj i)).card)
                  (s := Finset.univ.erase (∅ : Finset (Fin k))) (t := Finset.univ) (g := maxPre)
                  (fun _ _ => Finset.mem_univ _))
          _ ≤ ∑ j : Fin k, ∑ _A ∈ (Finset.univ.erase (∅ : Finset (Fin k))).filter (fun A => maxPre A = j),
                (Finset.univ.filter (fun z : Fin (d + 1) → Fin k → ZMod 2 =>
                  rankOneTensor z ∈ Uj (σ j))).card :=
              Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun A hA => by
                have hAne : A.Nonempty :=
                  Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp (Finset.mem_filter.mp hA).1).1
                let S_A := Finset.univ.filter (fun r : Fin k => σ r ∈ A)
                have hSAne : S_A.Nonempty :=
                  let ⟨i, hi⟩ := hAne; ⟨σ.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hi⟩⟩
                have hj_eq : S_A.max' hSAne = j := by
                  simpa [maxPre, hAne, ↓reduceDIte, S_A] using (Finset.mem_filter.mp hA).2
                have hjS : j ∈ S_A := hj_eq ▸ Finset.max'_mem S_A hSAne
                have hj_mem : σ j ∈ A := (Finset.mem_filter.mp hjS).2
                exact Finset.card_le_card fun z hz => Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2 (σ j) hj_mem⟩
          _ ≤ ∑ j : Fin k, 2 ^ j.val *
                (Finset.univ.filter (fun z : Fin (d + 1) → Fin k → ZMod 2 =>
                  rankOneTensor z ∈ Uj (σ j))).card := Finset.sum_le_sum fun j _ => by
                rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ (hfib j)
      have htotal_nat :
          (Finset.univ.filter (fun x : Fin (d + 2) → Fin k → ZMod 2 => rankOneTensor x ∈ U)).card ≤
            2 ^ ((d + 1) * k) +
              ∑ j : Fin k, 2 ^ j.val *
                (Finset.univ.filter (fun z : Fin (d + 1) → Fin k → ZMod 2 =>
                  rankOneTensor z ∈ Uj (σ j))).card := by
        have hsplit0 :
            (∑ A : Finset (Fin k),
                (Finset.univ.filter (fun z : Fin (d + 1) → Fin k → ZMod 2 =>
                  ∀ i ∈ A, rankOneTensor z ∈ Uj i)).card) =
              2 ^ ((d + 1) * k) +
                ∑ A ∈ Finset.univ.erase (∅ : Finset (Fin k)),
                  (Finset.univ.filter (fun z : Fin (d + 1) → Fin k → ZMod 2 =>
                    ∀ i ∈ A, rankOneTensor z ∈ Uj i)).card := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin k)))]
          congr 1; simp only [Finset.notMem_empty, false_implies, implies_true, Finset.filter_true,
            Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
          rw [← pow_mul, mul_comm k (d + 1)]
        exact (hclaim39.trans hsum_swap.le).trans (hsplit0 ▸ Nat.add_le_add_left AEmpty_plus _)
      have htotal_real :
          ((Finset.univ.filter (fun x : Fin (d + 2) → Fin k → ZMod 2 => rankOneTensor x ∈ U)).card : ℝ) /
              ((2 : ℝ) ^ ((d + 2) * k)) ≤
            (1 / (2 : ℝ) ^ k) * (1 + ∑ j : Fin k, (2 : ℝ) ^ j.val *
              bhhkk18F (d + 1) k (Module.finrank (ZMod 2) (Uj (σ j)) : ℝ)) := by
        have hih_sum :
            ∑ j : Fin k, (2 : ℝ) ^ j.val *
                (((Finset.univ.filter (fun z : Fin (d + 1) → Fin k → ZMod 2 =>
                  rankOneTensor z ∈ Uj (σ j))).card : ℝ) / ((2 : ℝ) ^ ((d + 1) * k))) ≤
              ∑ j : Fin k, (2 : ℝ) ^ j.val *
                bhhkk18F (d + 1) k (Module.finrank (ZMod 2) (Uj (σ j)) : ℝ) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
            (bhhkk18_lemma_3_6_strong (d + 1) (by omega) hk (Uj (σ j))) (by positivity)
        have hcast :
            ((Finset.univ.filter (fun x : Fin (d + 2) → Fin k → ZMod 2 => rankOneTensor x ∈ U)).card : ℝ) ≤
              (2 : ℝ) ^ ((d + 1) * k) *
                (1 + ∑ j : Fin k, (2 : ℝ) ^ j.val *
                  bhhkk18F (d + 1) k (Module.finrank (ZMod 2) (Uj (σ j)) : ℝ)) := by
          have h1 : ((Finset.univ.filter (fun x : Fin (d + 2) → Fin k → ZMod 2 =>
                rankOneTensor x ∈ U)).card : ℝ) ≤
              (2 : ℝ) ^ ((d + 1) * k) + ∑ j : Fin k, (2 : ℝ) ^ j.val *
                ((Finset.univ.filter (fun z : Fin (d + 1) → Fin k → ZMod 2 =>
                  rankOneTensor z ∈ Uj (σ j))).card : ℝ) := by exact_mod_cast htotal_nat
          have h2 : ∑ j : Fin k, (2 : ℝ) ^ j.val *
                ((Finset.univ.filter (fun z : Fin (d + 1) → Fin k → ZMod 2 =>
                  rankOneTensor z ∈ Uj (σ j))).card : ℝ) =
              (2 : ℝ) ^ ((d + 1) * k) *
                ∑ j : Fin k, (2 : ℝ) ^ j.val *
                  (((Finset.univ.filter (fun z : Fin (d + 1) → Fin k → ZMod 2 =>
                    rankOneTensor z ∈ Uj (σ j))).card : ℝ) / ((2 : ℝ) ^ ((d + 1) * k))) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by field_simp
          calc ((Finset.univ.filter (fun x => rankOneTensor x ∈ U)).card : ℝ)
              ≤ (2 : ℝ) ^ ((d + 1) * k) + ∑ j : Fin k, (2 : ℝ) ^ j.val *
                  ((Finset.univ.filter (fun z => rankOneTensor z ∈ Uj (σ j))).card : ℝ) := h1
            _ = (2 : ℝ) ^ ((d + 1) * k) * (1 + ∑ j : Fin k, (2 : ℝ) ^ j.val *
                  (((Finset.univ.filter (fun z => rankOneTensor z ∈ Uj (σ j))).card : ℝ) /
                    ((2 : ℝ) ^ ((d + 1) * k)))) := by rw [h2, mul_add, mul_one]
            _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [hih_sum]) (by positivity)
        have hpow_split : (2 : ℝ) ^ ((d + 2) * k) = (2 : ℝ) ^ k * (2 : ℝ) ^ ((d + 1) * k) := by
          rw [← pow_add, show k + (d + 1) * k = (d + 2) * k by ring]
        rw [hpow_split, div_le_iff₀ (by positivity)]
        calc ((Finset.univ.filter (fun x => rankOneTensor x ∈ U)).card : ℝ)
            ≤ (2 : ℝ) ^ ((d + 1) * k) * (1 + ∑ j : Fin k, (2 : ℝ) ^ j.val *
                bhhkk18F (d + 1) k (Module.finrank (ZMod 2) (Uj (σ j)) : ℝ)) := hcast
          _ = 1 / (2 : ℝ) ^ k * (1 + ∑ j : Fin k, (2 : ℝ) ^ j.val *
                bhhkk18F (d + 1) k (Module.finrank (ZMod 2) (Uj (σ j)) : ℝ)) *
                ((2 : ℝ) ^ k * (2 : ℝ) ^ ((d + 1) * k)) := by
              have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
              field_simp [h2k]
      let p : ℝ := 1 - 1 / (2 : ℝ) ^ k
      let α : ℝ := 1 - p ^ d
      let β : ℝ := p ^ d / (2 : ℝ) ^ k
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hkd_pos : (0 : ℝ) < (k : ℝ) ^ d := by positivity
      let b : Fin k → ℝ := fun j => (Module.finrank (ZMod 2) (Uj (σ j)) : ℝ) / (k : ℝ) ^ d
      let u_tilde : ℝ := (Module.finrank (ZMod 2) U : ℝ) / (k : ℝ) ^ d
      have hb0 : ∀ j, 0 ≤ b j := fun j => by positivity
      have hbk : ∀ j, b j ≤ (k : ℝ) := by
        intro j
        rw [div_le_iff₀ hkd_pos]
        have hfin_ts : Module.finrank (ZMod 2) (TSpace (d + 1) k) = k ^ (d + 1) := by
          have hcard := card_tspace (d + 1) k
          have hcr := Module.card_eq_pow_finrank (K := ZMod 2) (V := TSpace (d + 1) k)
          rw [ZMod.card, hcard] at hcr
          exact Nat.pow_right_injective (by decide : 1 < 2) hcr.symm
        have hle_nat : Module.finrank (ZMod 2) (Uj (σ j)) ≤ k ^ (d + 1) := by
          rw [← hfin_ts]; exact Submodule.finrank_le _
        calc (Module.finrank (ZMod 2) (Uj (σ j)) : ℝ) ≤ (k ^ (d + 1) : ℕ) := by exact_mod_cast hle_nat
          _ = (k : ℝ) * (k : ℝ) ^ d := by push_cast; rw [pow_succ']
      have hbanti : Antitone b := by
        intro j₁ j₂ hj
        exact div_le_div_of_nonneg_right (by exact_mod_cast hσ_anti hj) hkd_pos.le
      have hbsum : ∑ j : Fin k, b j = u_tilde := by
        dsimp only [b, u_tilde]
        rw [← Finset.sum_div]
        congr 1
        have hsum_nat : (∑ j : Fin k, Module.finrank (ZMod 2) (Uj (σ j))) =
            Module.finrank (ZMod 2) U := by
          rw [Equiv.sum_comp σ (fun i => Module.finrank (ZMod 2) (Uj i))]
          exact sum_finrank_echelonSubspace_eq U
        exact_mod_cast hsum_nat
      have h310 := bhhkk18_theorem_3_10 hk b u_tilde hb0 hbk hbanti hbsum
      have hsum_geom : (∑ j : Fin k, (2 : ℝ) ^ j.val) = (2 : ℝ) ^ k - 1 := by
        rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (2 : ℝ) ^ j) k]
        have hg := geom_sum_mul (2 : ℝ) k
        linarith
      have hpow_eq : ∀ j : Fin k,
          bhhkk18F (d + 1) k (Module.finrank (ZMod 2) (Uj (σ j)) : ℝ) =
            α + β * (2 : ℝ) ^ (b j) := by
        intro j
        rw [bhhkk18F_eq]
        dsimp only [α, β, p, b]
        simp only [Nat.add_sub_cancel]
        rw [mul_div_right_comm]
      have hp_nonneg : 0 ≤ p := by
        dsimp only [p]
        have h2k1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.one_le_pow k 2 (by decide)
        have : 1 / (2 : ℝ) ^ k ≤ 1 := (div_le_one (by positivity)).mpr h2k1
        linarith
      have hpd_nonneg : 0 ≤ p ^ d := pow_nonneg hp_nonneg d
      have hp_le1 : p ≤ 1 := by
        dsimp only [p]
        have h0 : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ k := by positivity
        linarith
      have hα_nonneg : 0 ≤ α := by
        dsimp only [α]
        have : p ^ d ≤ 1 := pow_le_one₀ hp_nonneg hp_le1
        linarith
      have hβ_nonneg : 0 ≤ β := by dsimp only [β]; positivity
      have h2f_eq : ∀ j : Fin k, (2 : ℝ) ^ j.val = (2 : ℝ) ^ (j.val : ℝ) :=
        fun j => (Real.rpow_natCast 2 j.val).symm
      have hsumF_le :
          (∑ j : Fin k, (2 : ℝ) ^ j.val *
              bhhkk18F (d + 1) k (Module.finrank (ZMod 2) (Uj (σ j)) : ℝ)) ≤
            α * ((2 : ℝ) ^ k - 1) +
              β * (((2 : ℝ) ^ k - 1) * (2 : ℝ) ^ (u_tilde / (k : ℝ))) := by
        have hm310 := mul_le_mul_of_nonneg_left h310 hβ_nonneg
        calc ∑ j : Fin k, (2 : ℝ) ^ j.val *
                bhhkk18F (d + 1) k (Module.finrank (ZMod 2) (Uj (σ j)) : ℝ)
            = ∑ j : Fin k, ((2 : ℝ) ^ j.val * α + β * ((2 : ℝ) ^ (j.val : ℝ) * (2 : ℝ) ^ (b j))) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [hpow_eq j, h2f_eq j]; ring
          _ = α * (∑ j : Fin k, (2 : ℝ) ^ j.val) +
                β * (∑ j : Fin k, (2 : ℝ) ^ (j.val : ℝ) * (2 : ℝ) ^ (b j)) := by
                rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
                ring
          _ ≤ α * ((2 : ℝ) ^ k - 1) +
                β * (((2 : ℝ) ^ k - 1) * (2 : ℝ) ^ (u_tilde / (k : ℝ))) := by
                rw [hsum_geom]; linarith
      have hu_eq : u_tilde / (k : ℝ) = (Module.finrank (ZMod 2) U : ℝ) / ((k : ℝ) ^ (d + 1)) := by
        dsimp only [u_tilde]
        rw [div_div, pow_succ]
      have hfinal_eq :
          (1 / (2 : ℝ) ^ k) *
              (1 + (α * ((2 : ℝ) ^ k - 1) +
                β * (((2 : ℝ) ^ k - 1) * (2 : ℝ) ^ (u_tilde / (k : ℝ))))) =
            bhhkk18F (d + 2) k (Module.finrank (ZMod 2) U : ℝ) := by
        rw [bhhkk18F_eq, hu_eq]
        simp only [show d + 2 - 1 = d + 1 by omega]
        set K : ℝ := (2 : ℝ) ^ k
        set Q : ℝ := p ^ d
        set E : ℝ := (2 : ℝ) ^ ((Module.finrank (ZMod 2) U : ℝ) / ((k : ℝ) ^ (d + 1)))
        have hK_ne : K ≠ 0 := by positivity
        have hpK : 1 / K = 1 - p := by dsimp only [p, K]; ring
        have hKm1 : (K - 1) / K = p := by dsimp only [p, K]; rw [sub_div, div_self hK_ne]
        have hα_def : α = 1 - Q := rfl
        have hβ_def : β = Q / K := rfl
        calc (1 / K) * (1 + (α * (K - 1) + β * ((K - 1) * E)))
            = (1 - Q) * ((K - 1) / K) + (1 / K) + Q * ((K - 1) / K) * E / K := by
                rw [hα_def, hβ_def]; field_simp [hK_ne]; ring
          _ = (1 - Q) * p + (1 - p) + Q * p * E / K := by rw [hKm1, hpK]
          _ = 1 - (Q * p) + (Q * p) * E / K := by ring
          _ = 1 - p ^ (d + 1) + p ^ (d + 1) * E / K := by
                have hqp : Q * p = p ^ (d + 1) := by dsimp only [Q]; rw [pow_succ]
                rw [hqp]
      calc ((Finset.univ.filter (fun x : Fin (d + 2) → Fin k → ZMod 2 => rankOneTensor x ∈ U)).card : ℝ) /
            ((2 : ℝ) ^ ((d + 2) * k))
          ≤ (1 / (2 : ℝ) ^ k) * (1 + ∑ j : Fin k, (2 : ℝ) ^ j.val *
              bhhkk18F (d + 1) k (Module.finrank (ZMod 2) (Uj (σ j)) : ℝ)) := htotal_real
        _ ≤ (1 / (2 : ℝ) ^ k) *
              (1 + (α * ((2 : ℝ) ^ k - 1) +
                β * (((2 : ℝ) ^ k - 1) * (2 : ℝ) ^ (u_tilde / (k : ℝ))))) :=
              mul_le_mul_of_nonneg_left (by linarith [hsumF_le]) (by positivity)
        _ = bhhkk18F (d + 2) k (Module.finrank (ZMod 2) U : ℝ) := hfinal_eq

open Classical in
/-- **BHHKK18 Lemma 3.6:**
For `1 ≤ d`, `1 ≤ k`, and any subspace `U : Submodule (ZMod 2) (TSpace d k)`,
`Pr_{x}[rankOneTensor x ∈ U] ≤ d / 2^k + 2^{finrank U / k^{d-1}} / 2^k`. -/
theorem bhhkk18_lemma_3_6 {d k : Nat} (hd : 1 ≤ d) (hk : 1 ≤ k)
    (U : Submodule (ZMod 2) (TSpace d k)) :
    ((Finset.univ.filter (fun x : Fin d → Fin k → ZMod 2 => rankOneTensor x ∈ U)).card : ℝ) /
        ((2 : ℝ) ^ (d * k)) ≤
      (d : ℝ) / (2 : ℝ) ^ k +
        (2 : ℝ) ^ ((Module.finrank (ZMod 2) U : ℝ) / ((k : ℝ) ^ (d - 1))) / (2 : ℝ) ^ k := by
  have hstr := bhhkk18_lemma_3_6_strong d hd hk U
  rw [bhhkk18F_eq] at hstr
  let p : ℝ := 1 - (1 : ℝ) / (2 : ℝ) ^ k
  have hp0 : 0 ≤ p := by
    dsimp only [p]
    have : (1 : ℝ) / (2 : ℝ) ^ k ≤ 1 := (div_le_one (by positivity)).mpr
      (by exact_mod_cast Nat.one_le_pow k 2 (by decide))
    linarith
  have hp1 : p ≤ 1 := by
    dsimp only [p]
    have : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ k := by positivity
    linarith
  have hbern : ∀ m : Nat, 1 - p ^ m ≤ (m : ℝ) * (1 - p) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        have hpm : 0 ≤ p ^ m := pow_nonneg hp0 m
        have h1p : 0 ≤ 1 - p := by linarith
        calc 1 - p ^ (m + 1) = (1 - p ^ m) + p ^ m * (1 - p) := by ring
          _ ≤ (m : ℝ) * (1 - p) + 1 * (1 - p) :=
              add_le_add ih (mul_le_mul_of_nonneg_right (pow_le_one₀ hp0 hp1) h1p)
          _ = ((m + 1 : Nat) : ℝ) * (1 - p) := by push_cast; ring
  have h1m : 1 - p ^ (d - 1) ≤ (d : ℝ) / (2 : ℝ) ^ k := by
    have hb := hbern (d - 1)
    have h1p_eq : 1 - p = 1 / (2 : ℝ) ^ k := by dsimp only [p]; ring
    rw [h1p_eq] at hb
    calc 1 - p ^ (d - 1) ≤ ((d - 1 : Nat) : ℝ) * (1 / (2 : ℝ) ^ k) := hb
      _ ≤ (d : ℝ) * (1 / (2 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le d 1) (by positivity)
      _ = (d : ℝ) / (2 : ℝ) ^ k := by ring
  have hpow_le1 : p ^ (d - 1) ≤ 1 := pow_le_one₀ hp0 hp1
  have hterm2 : p ^ (d - 1) * (2 : ℝ) ^ ((Module.finrank (ZMod 2) U : ℝ) / ((k : ℝ) ^ (d - 1))) /
      (2 : ℝ) ^ k ≤
      (2 : ℝ) ^ ((Module.finrank (ZMod 2) U : ℝ) / ((k : ℝ) ^ (d - 1))) / (2 : ℝ) ^ k := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact mul_le_of_le_one_left (Real.rpow_nonneg (by positivity) _) hpow_le1
  have hb_le : bhhkk18F d k (Module.finrank (ZMod 2) U : ℝ) ≤
      (d : ℝ) / (2 : ℝ) ^ k +
        (2 : ℝ) ^ ((Module.finrank (ZMod 2) U : ℝ) / ((k : ℝ) ^ (d - 1))) / (2 : ℝ) ^ k := by
    rw [bhhkk18F_eq]
    exact add_le_add h1m hterm2
  exact hstr.trans hb_le

/-- Span of the first `m` random rank-1 tensors in `TSpace d k`. -/
noncomputable def spanPrefixTensors {d k t : Nat} (X : Fin t → Fin d → Fin k → ZMod 2)
    (m : Nat) : Submodule (ZMod 2) (TSpace d k) :=
  Submodule.span (ZMod 2)
    (Set.range (fun j : {j : Fin t // j.val < m} => rankOneTensor (X j.1)))

open Classical in
/-- **BHHKK18 Corollary 3.11:**
For `1 ≤ d`, `1 ≤ k`, and `r ≤ t`, if `X_1, ..., X_t ∈ (𝔽₂^k)^d` are independent uniform tuples,
`Pr[dim(span{⊗_j X_{i,j}}) = r] ≤ C(t, r) * ((d + 2^{t / k^{d-1}}) / 2^k)^{t - r}`. -/
theorem bhhkk18_corollary_3_11 {d k t r : Nat} (hd : 1 ≤ d) (hk : 1 ≤ k) (hrt : r ≤ t) :
    ((Finset.univ.filter (fun X : Fin t → Fin d → Fin k → ZMod 2 =>
        Module.finrank (ZMod 2) (spanPrefixTensors X t) = r)).card : ℝ) /
        ((2 : ℝ) ^ (t * (d * k))) ≤
      (Nat.choose t r : ℝ) *
        (((d : ℝ) + (2 : ℝ) ^ ((t : ℝ) / ((k : ℝ) ^ (d - 1)))) / (2 : ℝ) ^ k) ^ (t - r) := by
  let q : ℝ := ((d : ℝ) + (2 : ℝ) ^ ((t : ℝ) / ((k : ℝ) ^ (d - 1)))) / (2 : ℝ) ^ k
  have hq_nonneg : 0 ≤ q := by positivity
  let badPref : Finset (Fin t) → Nat → (Fin t → Fin d → Fin k → ZMod 2) → Prop :=
    fun I m X => ∀ i : Fin t, i.val < m → i ∈ I → rankOneTensor (X i) ∈ spanPrefixTensors X i.val
  have hspan_update : ∀ (X : Fin t → Fin d → Fin k → ZMod 2) (i₀ : Fin t) (w : Fin d → Fin k → ZMod 2)
      (m : Nat), m ≤ i₀.val →
      spanPrefixTensors (Function.update X i₀ w) m = spanPrefixTensors X m := by
    intro X i₀ w m hm
    dsimp only [spanPrefixTensors]
    congr 1
    ext T
    simp only [Set.mem_range]
    constructor <;> rintro ⟨⟨j, hj⟩, rfl⟩ <;> refine ⟨⟨j, hj⟩, ?_⟩
    · have hne : j ≠ i₀ := Fin.ne_of_lt (Fin.lt_def.mpr (lt_of_lt_of_le hj hm))
      simp [Function.update_of_ne hne]
    · have hne : j ≠ i₀ := Fin.ne_of_lt (Fin.lt_def.mpr (lt_of_lt_of_le hj hm))
      simp [Function.update_of_ne hne]
  have hfinrank_prefix : ∀ (X : Fin t → Fin d → Fin k → ZMod 2) (m : Nat), m ≤ t →
      Module.finrank (ZMod 2) (spanPrefixTensors X m) ≤ m := by
    intro X m hm
    have hsub : (Set.range (fun j : {j : Fin t // j.val < m} => rankOneTensor (X j.1))).toFinset ⊆
        (Finset.univ.filter (fun j : Fin t => j.val < m)).image (fun j => rankOneTensor (X j)) := by
      intro T hT
      obtain ⟨⟨j, hj⟩, rfl⟩ := Set.mem_toFinset.mp hT
      exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
    calc Module.finrank (ZMod 2) (spanPrefixTensors X m)
        ≤ (Set.range (fun j : {j : Fin t // j.val < m} => rankOneTensor (X j.1))).toFinset.card :=
          finrank_span_le_card _
      _ ≤ ((Finset.univ.filter (fun j : Fin t => j.val < m)).image (fun j => rankOneTensor (X j))).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ.filter (fun j : Fin t => j.val < m)).card := Finset.card_image_le
      _ ≤ (Finset.range m).card := by
          refine Finset.card_le_card_of_injOn Fin.val (fun j hj => by
            rw [Finset.mem_coe, Finset.mem_filter] at hj
            exact Finset.mem_coe.mpr (Finset.mem_range.mpr hj.2))
            (fun _ _ _ _ h => Fin.ext h)
      _ = m := Finset.card_range m
  have hbad_I : ∀ (I : Finset (Fin t)) (m : Nat), m ≤ t →
      ((Finset.univ.filter (fun X : Fin t → Fin d → Fin k → ZMod 2 => badPref I m X)).card : ℝ) /
          ((2 : ℝ) ^ (t * (d * k))) ≤ q ^ (I.filter (fun i : Fin t => i.val < m)).card := by
    intro I m hm
    induction m with
    | zero =>
        simp only [Nat.not_lt_zero, Finset.filter_false, Finset.card_empty, pow_zero]
        rw [div_le_one (by positivity)]
        have hcard_univ : (Finset.univ : Finset (Fin t → Fin d → Fin k → ZMod 2)).card = 2 ^ (t * (d * k)) := by
          simp only [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
          rw [← pow_mul, ← pow_mul]; congr 1; ring
        exact_mod_cast (Finset.card_filter_le _ _).trans_eq hcard_univ
    | succ m ih =>
        have hmt : m < t := hm; have hm_le : m ≤ t := Nat.le_of_lt hmt
        let i₀ : Fin t := ⟨m, hmt⟩
        by_cases hi₀ : i₀ ∈ I
        · have hfilt_succ :
              (I.filter (fun i : Fin t => i.val < m + 1)).card =
                (I.filter (fun i : Fin t => i.val < m)).card + 1 := by
            have heq : I.filter (fun i : Fin t => i.val < m + 1) =
                insert i₀ (I.filter (fun i : Fin t => i.val < m)) := by
              ext i; simp only [Finset.mem_filter, Finset.mem_insert, i₀]
              constructor
              · rintro ⟨hi, hlt⟩
                rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h1 | h2
                · exact Or.inr ⟨hi, h1⟩
                · exact Or.inl (Fin.ext h2)
              · rintro (rfl | ⟨hi, hlt⟩)
                · exact ⟨hi₀, Nat.lt_succ_self _⟩
                · exact ⟨hi, Nat.lt_succ_of_lt hlt⟩
            rw [heq, Finset.card_insert_of_notMem (by simp [i₀])]
          rw [hfilt_succ, pow_succ]
          let T₀ := Finset.univ.filter (fun X : Fin t → Fin d → Fin k → ZMod 2 => X i₀ = 0 ∧ badPref I m X)
          let T_m := Finset.univ.filter (fun X : Fin t → Fin d → Fin k → ZMod 2 => badPref I m X)
          let T_next := Finset.univ.filter (fun X : Fin t → Fin d → Fin k → ZMod 2 => badPref I (m + 1) X)
          have hbad_loc : ∀ (X : Fin t → Fin d → Fin k → ZMod 2) (w : Fin d → Fin k → ZMod 2),
              badPref I m (Function.update X i₀ w) ↔ badPref I m X := fun X w => by
            constructor <;> intro h i hi hiI
            · have hii0 : i ≠ i₀ := Fin.ne_of_lt (Fin.lt_def.mpr hi)
              rw [← hspan_update X i₀ w i.val hi.le, ← Function.update_of_ne hii0 w X]
              exact h i hi hiI
            · have hii0 : i ≠ i₀ := Fin.ne_of_lt (Fin.lt_def.mpr hi)
              rw [hspan_update X i₀ w i.val hi.le, Function.update_of_ne hii0]
              exact h i hi hiI
          have hT_m_eq : T_m.card = 2 ^ (d * k) * T₀.card := by
            have hsp := card_filter_update_split i₀ (fun X => badPref I m X) hbad_loc
            simpa [Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul, mul_comm] using hsp
          have hT_next_sum : T_next.card = ∑ X₀ ∈ T₀,
              (Finset.univ.filter (fun w : Fin d → Fin k → ZMod 2 =>
                rankOneTensor w ∈ spanPrefixTensors X₀ i₀.val)).card := by
            have heq_next : T_next = Finset.univ.filter (fun X =>
                badPref I m X ∧ rankOneTensor (X i₀) ∈ spanPrefixTensors X i₀.val) := by
              ext X; simp only [T_next, Finset.mem_filter, Finset.mem_univ, true_and]; constructor
              · exact fun h => ⟨fun i hi hiI => h i (Nat.lt_succ_of_lt hi) hiI, h i₀ (Nat.lt_succ_self m) hi₀⟩
              · rintro ⟨hm, h0⟩ i hi hiI
                rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq
                · exact hm i hlt hiI
                · exact (Fin.ext (show i.val = i₀.val from heq)) ▸ h0
            rw [heq_next]
            exact card_filter_fiber_update i₀ (badPref I m)
              (fun X w => rankOneTensor w ∈ spanPrefixTensors X i₀.val) hbad_loc
              (fun X w => by rw [hspan_update X i₀ 0 i₀.val le_rfl])
          have hbound_each : ∀ X₀ ∈ T₀,
              ((Finset.univ.filter (fun w : Fin d → Fin k → ZMod 2 =>
                rankOneTensor w ∈ spanPrefixTensors X₀ i₀.val)).card : ℝ) ≤ q * (2 : ℝ) ^ (d * k) := by
            intro X₀ _
            have h36 := bhhkk18_lemma_3_6 hd hk (spanPrefixTensors X₀ i₀.val)
            have hfin_le : Module.finrank (ZMod 2) (spanPrefixTensors X₀ i₀.val) ≤ t :=
              (hfinrank_prefix X₀ i₀.val hm_le).trans hm_le
            have hpow_mono :
                (2 : ℝ) ^ ((Module.finrank (ZMod 2) (spanPrefixTensors X₀ i₀.val) : ℝ) / ((k : ℝ) ^ (d - 1))) ≤
                (2 : ℝ) ^ ((t : ℝ) / ((k : ℝ) ^ (d - 1))) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num)
                (div_le_div_of_nonneg_right (by exact_mod_cast hfin_le) (by positivity))
            have hq_step : ((Finset.univ.filter (fun w =>
                rankOneTensor w ∈ spanPrefixTensors X₀ i₀.val)).card : ℝ) / ((2 : ℝ) ^ (d * k)) ≤ q := by
              refine h36.trans ?_; dsimp only [q]
              have hdiv_le := div_le_div_of_nonneg_right hpow_mono (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)
              rw [add_div]; linarith
            exact (div_le_iff₀ (by positivity)).mp hq_step
          have hT_next_real : (T_next.card : ℝ) ≤ (q * (2 : ℝ) ^ (d * k)) * (T₀.card : ℝ) := by
            calc (T_next.card : ℝ)
                = ∑ X₀ ∈ T₀, ((Finset.univ.filter (fun w : Fin d → Fin k → ZMod 2 =>
                    rankOneTensor w ∈ spanPrefixTensors X₀ i₀.val)).card : ℝ) := by exact_mod_cast hT_next_sum
              _ ≤ ∑ _X₀ ∈ T₀, (q * (2 : ℝ) ^ (d * k)) := Finset.sum_le_sum hbound_each
              _ = (q * (2 : ℝ) ^ (d * k)) * (T₀.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          have hT0_real : (2 : ℝ) ^ (d * k) * (T₀.card : ℝ) = (T_m.card : ℝ) := by exact_mod_cast hT_m_eq.symm
          calc (T_next.card : ℝ) / (2 : ℝ) ^ (t * (d * k))
              ≤ ((q * (2 : ℝ) ^ (d * k)) * (T₀.card : ℝ)) / (2 : ℝ) ^ (t * (d * k)) :=
                  div_le_div_of_nonneg_right hT_next_real (by positivity)
            _ = q * ((T_m.card : ℝ) / (2 : ℝ) ^ (t * (d * k))) := by rw [mul_assoc, hT0_real]; ring
            _ ≤ q * q ^ (I.filter (fun i : Fin t => i.val < m)).card :=
                  mul_le_mul_of_nonneg_left (ih hm_le) hq_nonneg
            _ = q ^ (I.filter (fun i : Fin t => i.val < m)).card * q := mul_comm _ _
        · have hfilt_eq : I.filter (fun i : Fin t => i.val < m + 1) = I.filter (fun i : Fin t => i.val < m) := by
            ext i; simp only [Finset.mem_filter]; constructor
            · rintro ⟨hiI, hlt⟩; refine ⟨hiI, ?_⟩
              rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h1 | h2
              · exact h1
              · exact absurd (Fin.ext (show i.val = i₀.val from h2) ▸ hiI) hi₀
            · rintro ⟨hiI, hlt⟩; exact ⟨hiI, Nat.lt_succ_of_lt hlt⟩
          have hbad_eq : ∀ X, badPref I (m + 1) X ↔ badPref I m X := fun X => by
            constructor
            · exact fun h i hi hiI => h i (Nat.lt_succ_of_lt hi) hiI
            · intro h i hi hiI
              rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h1 | h2
              · exact h i h1 hiI
              · exact absurd (Fin.ext (show i.val = i₀.val from h2) ▸ hiI) hi₀
          simp_rw [hfilt_eq, hbad_eq]; exact ih hm_le
  have hfinrank_step_jump : ∀ (X : Fin t → Fin d → Fin k → ZMod 2) (i : Fin t),
      Module.finrank (ZMod 2) (spanPrefixTensors X (i.val + 1)) =
        if rankOneTensor (X i) ∈ spanPrefixTensors X i.val then
          Module.finrank (ZMod 2) (spanPrefixTensors X i.val)
        else
          Module.finrank (ZMod 2) (spanPrefixTensors X i.val) + 1 := fun X i => by
    have hsp_eq : spanPrefixTensors X (i.val + 1) =
        spanPrefixTensors X i.val ⊔ Submodule.span (ZMod 2) {rankOneTensor (X i)} := by
      dsimp only [spanPrefixTensors]; rw [← Submodule.span_union]; congr 1; ext T
      simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]; constructor
      · rintro ⟨⟨j, hj⟩, rfl⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | heq
        · exact Or.inl ⟨⟨j, hlt⟩, rfl⟩
        · exact Or.inr (congrArg (fun idx => rankOneTensor (X idx)) (Fin.ext heq))
      · rintro (⟨⟨j, hj⟩, rfl⟩ | rfl)
        · exact ⟨⟨j, Nat.lt_succ_of_lt hj⟩, rfl⟩
        · exact ⟨⟨i, Nat.lt_succ_self _⟩, rfl⟩
    rw [hsp_eq]; split_ifs with hmem
    · rw [sup_eq_left.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem))]
    · have hinf : spanPrefixTensors X i.val ⊓ Submodule.span (ZMod 2) {rankOneTensor (X i)} = ⊥ := by
        rw [eq_bot_iff]; rintro T ⟨hT1, hT2⟩
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hT2
        rcases zmod2_eq_zero_or_one c with rfl | rfl
        · simp
        · exfalso; exact hmem (one_smul (ZMod 2) (rankOneTensor (X i)) ▸ hT1)
      have hdim_line : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {rankOneTensor (X i)}) = 1 :=
        finrank_span_singleton fun h0 => hmem (h0 ▸ (spanPrefixTensors X i.val).zero_mem)
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq
        (spanPrefixTensors X i.val) (Submodule.span (ZMod 2) {rankOneTensor (X i)})
      rwa [hinf, finrank_bot, add_zero, hdim_line] at hmod
  have hcount_jumps : ∀ (X : Fin t → Fin d → Fin k → ZMod 2),
      Module.finrank (ZMod 2) (spanPrefixTensors X t) =
        (Finset.univ.filter (fun i : Fin t => rankOneTensor (X i) ∉ spanPrefixTensors X i.val)).card := fun X => by
    have htele : ∀ m : Nat, m ≤ t → Module.finrank (ZMod 2) (spanPrefixTensors X m) =
        (Finset.univ.filter (fun i : Fin t => i.val < m ∧ rankOneTensor (X i) ∉ spanPrefixTensors X i.val)).card := by
      intro m hm; induction m with
      | zero =>
          have hr : Set.range (fun j : {j : Fin t // j.val < 0} => rankOneTensor (X j.1)) = ∅ :=
            Set.range_eq_empty_iff.mpr ⟨fun ⟨_, hj⟩ => Nat.not_lt_zero _ hj⟩
          rw [spanPrefixTensors, hr, Submodule.span_empty]; simp
      | succ m ih =>
          let i₀ : Fin t := ⟨m, hm⟩
          have hjump := hfinrank_step_jump X i₀
          change Module.finrank (ZMod 2) (spanPrefixTensors X (m + 1)) =
            if rankOneTensor (X i₀) ∈ spanPrefixTensors X m then
              Module.finrank (ZMod 2) (spanPrefixTensors X m)
            else Module.finrank (ZMod 2) (spanPrefixTensors X m) + 1 at hjump
          rw [hjump, ih (Nat.le_of_lt hm)]
          by_cases hmem : rankOneTensor (X i₀) ∈ spanPrefixTensors X m
          · simp only [hmem, ↓reduceIte]; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · exact fun ⟨hlt, hn⟩ => ⟨Nat.lt_succ_of_lt hlt, hn⟩
            · rintro ⟨hlt, hn⟩; refine ⟨?_, hn⟩
              rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h1 | h2
              · exact h1
              · exfalso; exact hn ((Fin.ext (show i.val = i₀.val from h2)) ▸ hmem)
          · simp only [hmem, ↓reduceIte]
            have heq : Finset.univ.filter (fun i : Fin t =>
                  i.val < m + 1 ∧ rankOneTensor (X i) ∉ spanPrefixTensors X i.val) =
                insert i₀ (Finset.univ.filter (fun i : Fin t =>
                  i.val < m ∧ rankOneTensor (X i) ∉ spanPrefixTensors X i.val)) := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, i₀]
              constructor
              · rintro ⟨hlt, hn⟩
                rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h1 | h2
                · exact Or.inr ⟨h1, hn⟩
                · exact Or.inl (Fin.ext h2)
              · rintro (rfl | ⟨hlt, hn⟩)
                · exact ⟨Nat.lt_succ_self _, hmem⟩
                · exact ⟨Nat.lt_succ_of_lt hlt, hn⟩
            rw [heq, Finset.card_insert_of_notMem (by simp [i₀])]
    simpa using htele t le_rfl
  have hsub_union :
      (Finset.univ.filter (fun X : Fin t → Fin d → Fin k → ZMod 2 =>
          Module.finrank (ZMod 2) (spanPrefixTensors X t) = r)) ⊆
        (Finset.univ.powersetCard (t - r)).biUnion (fun I =>
          Finset.univ.filter (fun X => badPref I t X)) := fun X hX => by
    let I := Finset.univ.filter (fun i : Fin t => rankOneTensor (X i) ∈ spanPrefixTensors X i.val)
    let J := Finset.univ.filter (fun i : Fin t => rankOneTensor (X i) ∉ spanPrefixTensors X i.val)
    have hdisj : Disjoint I J := Finset.disjoint_filter.mpr fun _ _ h hn => hn h
    have hunion : I ∪ J = Finset.univ := by
      ext i; simp only [I, J, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Classical.em _
    have hsum_card : I.card + J.card = t := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hJ : J.card = r := (hcount_jumps X).symm.trans (Finset.mem_filter.mp hX).2
    refine Finset.mem_biUnion.mpr ⟨I, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i _ hi => (Finset.mem_filter.mp hi).2⟩⟩
  calc ((Finset.univ.filter (fun X : Fin t → Fin d → Fin k → ZMod 2 =>
          Module.finrank (ZMod 2) (spanPrefixTensors X t) = r)).card : ℝ) / ((2 : ℝ) ^ (t * (d * k)))
      ≤ ∑ I ∈ Finset.univ.powersetCard (t - r),
          ((Finset.univ.filter (fun X => badPref I t X)).card : ℝ) / ((2 : ℝ) ^ (t * (d * k))) := by
          rw [← Finset.sum_div]; refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (Finset.card_le_card hsub_union).trans Finset.card_biUnion_le
    _ ≤ ∑ I ∈ Finset.univ.powersetCard (t - r), q ^ (t - r) := Finset.sum_le_sum fun I hI => by
          simpa [(Finset.mem_powersetCard.mp hI).2] using hbad_I I t le_rfl
    _ = ((Finset.univ.powersetCard (t - r)).card : ℝ) * q ^ (t - r) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = (Nat.choose t r : ℝ) * q ^ (t - r) := by
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.choose_symm hrt]

end SubspaceCapture

/-! ## Section 4: Random Rank-1 Tensor Sums & Correlation of Random `d`-Linear Forms -/

section RandomRankOneAndCorrelation

/-- Equivalence flattening `d` blocks of size `k` into `Fin (d * k) → ZMod 2`. -/
def mArgEquiv (d k : Nat) : MArg (ZMod 2) (fun _ : Fin d => k) ≃ (Fin (d * k) → ZMod 2) where
  toFun x p := x (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
  invFun y m j := y (finProdFinEquiv (m, j))
  left_inv x := by
    ext m j
    change x (finProdFinEquiv.symm (finProdFinEquiv (m, j))).1
      (finProdFinEquiv.symm (finProdFinEquiv (m, j))).2 = x m j
    rw [Equiv.symm_apply_apply]
  right_inv y := by
    ext p
    change y (finProdFinEquiv (finProdFinEquiv.symm p)) = y p
    rw [Equiv.apply_symm_apply]

private theorem finrank_spanPrefixTensors_le {d k t : Nat}
    (X : Fin t → Fin d → Fin k → ZMod 2) :
    Module.finrank (ZMod 2) (spanPrefixTensors X t) ≤ t := by
  classical
  have hsub : (Set.range (fun j : {j : Fin t // j.val < t} => rankOneTensor (X j.1))).toFinset ⊆
      Finset.univ.image (fun j : Fin t => rankOneTensor (X j)) := fun T hT => by
    obtain ⟨⟨j, _⟩, rfl⟩ := Set.mem_toFinset.mp hT
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  exact ((finrank_span_le_card _).trans (Finset.card_le_card hsub)).trans
    (Finset.card_image_le.trans (by simp))

open Classical in
private theorem rankOne_sum_zero_fiber_card (d' k t : Nat) :
    (Finset.univ.filter (fun X : Fin t → Fin (d' + 2) → Fin k → ZMod 2 =>
        ∑ i : Fin t, rankOneTensor (X i) = (0 : TSpace (d' + 2) k))).card ≤
      ∑ r ∈ Finset.range (t + 1),
        (Finset.univ.filter (fun X_tail : Fin t → Fin (d' + 1) → Fin k → ZMod 2 =>
          Module.finrank (ZMod 2) (spanPrefixTensors X_tail t) = r)).card * 2 ^ (k * (t - r)) := by
  let linComb : (Fin t → Fin (d' + 1) → Fin k → ZMod 2) →
      (Fin t → ZMod 2) →ₗ[ZMod 2] TSpace (d' + 1) k := fun X_tail =>
    { toFun := fun c => ∑ i : Fin t, c i • rankOneTensor (X_tail i)
      map_add' := fun _ _ => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  have hrange_eq : ∀ X_tail : Fin t → Fin (d' + 1) → Fin k → ZMod 2,
      LinearMap.range (linComb X_tail) = spanPrefixTensors X_tail t := fun X_tail => by
    ext T; rw [LinearMap.mem_range]; constructor
    · rintro ⟨c, rfl⟩
      dsimp only [linComb, LinearMap.coe_mk, AddHom.coe_mk]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ (c i) (Submodule.subset_span ⟨⟨i, i.isLt⟩, rfl⟩)
    · intro hT
      dsimp only [spanPrefixTensors] at hT
      induction hT using Submodule.span_induction with
      | mem x hx =>
          rcases hx with ⟨⟨j, _⟩, rfl⟩
          refine ⟨fun i => if i = j then 1 else 0, ?_⟩
          change (∑ i : Fin t, (if i = j then (1 : ZMod 2) else 0) • rankOneTensor (X_tail i)) =
            rankOneTensor (X_tail j)
          simp
      | zero => exact ⟨0, by simp [linComb]⟩
      | add x y _ _ ihx ihy =>
          obtain ⟨cx, rfl⟩ := ihx; obtain ⟨cy, rfl⟩ := ihy; exact ⟨cx + cy, map_add _ _ _⟩
      | smul a x _ ihx => obtain ⟨cx, rfl⟩ := ihx; exact ⟨a • cx, map_smul _ _ _⟩
  have hker_card : ∀ X_tail : Fin t → Fin (d' + 1) → Fin k → ZMod 2,
      (Finset.univ.filter (fun X_col : Fin k → Fin t → ZMod 2 =>
        ∀ ℓ : Fin k, linComb X_tail (X_col ℓ) = 0)).card =
        2 ^ (k * (t - Module.finrank (ZMod 2) (spanPrefixTensors X_tail t))) := fun X_tail => by
    have hft : Module.finrank (ZMod 2) (Fin t → ZMod 2) = t := by
      have hcr := Module.card_eq_pow_finrank (K := ZMod 2) (V := Fin t → ZMod 2)
      simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin] at hcr
      exact Nat.pow_right_injective (by decide : 1 < 2) hcr.symm
    have hdimK : Module.finrank (ZMod 2) (LinearMap.ker (linComb X_tail)) =
        t - Module.finrank (ZMod 2) (spanPrefixTensors X_tail t) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker (linComb X_tail)
      have hle := finrank_spanPrefixTensors_le X_tail
      rw [hrange_eq X_tail, hft] at hrn; omega
    have hcardK : Fintype.card (LinearMap.ker (linComb X_tail)) =
        2 ^ (t - Module.finrank (ZMod 2) (spanPrefixTensors X_tail t)) := by
      have hc := Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker (linComb X_tail))
      rwa [ZMod.card, hdimK] at hc
    have hbij : (Finset.univ.filter (fun X_col : Fin k → Fin t → ZMod 2 =>
        ∀ ℓ : Fin k, linComb X_tail (X_col ℓ) = 0)).card =
        Fintype.card (Fin k → LinearMap.ker (linComb X_tail)) :=
      Finset.card_bij (fun X_col hX ℓ => ⟨X_col ℓ, LinearMap.mem_ker.mpr ((Finset.mem_filter.mp hX).2 ℓ)⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => funext fun ℓ => congrArg Subtype.val (congrFun h ℓ))
        (fun f _ => ⟨fun ℓ => (f ℓ).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun ℓ => LinearMap.mem_ker.mp (f ℓ).2⟩, rfl⟩)
    rw [hbij, Fintype.card_fun, Fintype.card_fin, hcardK, ← pow_mul, mul_comm]
  let splitHd : (Fin t → Fin (d' + 2) → Fin k → ZMod 2) ≃
      (Fin t → Fin (d' + 1) → Fin k → ZMod 2) × (Fin k → Fin t → ZMod 2) :=
    { toFun := fun X => (fun i => Fin.tail (X i), fun ℓ i => X i 0 ℓ)
      invFun := fun p i => Fin.cons (fun ℓ => p.2 ℓ i) (p.1 i)
      left_inv := fun X => by ext i m ℓ; induction m using Fin.cases with | zero => rfl | succ _ => rfl
      right_inv := fun ⟨p₁, p₂⟩ => by ext <;> rfl }
  have himpl : ∀ X : Fin t → Fin (d' + 2) → Fin k → ZMod 2,
      (∑ i : Fin t, rankOneTensor (X i) = (0 : TSpace (d' + 2) k)) →
      ∀ ℓ : Fin k, linComb (splitHd X).1 ((splitHd X).2 ℓ) = 0 := fun X hzero ℓ => by
    have hsp := congrArg (sliceProj (d := d' + 1) (k := k) ℓ) hzero
    rw [map_sum, map_zero] at hsp
    dsimp only [linComb, LinearMap.coe_mk, AddHom.coe_mk, splitHd, Equiv.coe_fn_mk]
    convert hsp using 1
    exact Finset.sum_congr rfl fun i _ => by rw [← headTensor_rankOne (X i), sliceProj_headTensor]
  have hcount_le :
      (Finset.univ.filter (fun X : Fin t → Fin (d' + 2) → Fin k → ZMod 2 =>
        ∑ i : Fin t, rankOneTensor (X i) = (0 : TSpace (d' + 2) k))).card ≤
      ∑ X_tail : Fin t → Fin (d' + 1) → Fin k → ZMod 2,
        2 ^ (k * (t - Module.finrank (ZMod 2) (spanPrefixTensors X_tail t))) := by
    calc (Finset.univ.filter (fun X => ∑ i, rankOneTensor (X i) = 0)).card
        ≤ (Finset.univ.filter (fun X : Fin t → Fin (d' + 2) → Fin k → ZMod 2 =>
            ∀ ℓ : Fin k, linComb (splitHd X).1 ((splitHd X).2 ℓ) = 0)).card :=
            Finset.card_le_card fun X hX =>
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, himpl X (Finset.mem_filter.mp hX).2⟩
      _ = ∑ X_tail, (Finset.univ.filter (fun X_col : Fin k → Fin t → ZMod 2 =>
            ∀ ℓ : Fin k, linComb X_tail (X_col ℓ) = 0)).card := by
            rw [← Finset.card_sigma]
            exact Finset.card_bij (fun X _ => ⟨(splitHd X).1, (splitHd X).2⟩)
              (fun _ hX => Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hX).2⟩⟩)
              (fun _ _ _ _ h => splitHd.injective (Prod.ext (congrArg Sigma.fst h) (congrArg Sigma.snd h)))
              (fun s hs => ⟨splitHd.symm (s.1, s.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                by simpa using (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).2).2⟩, by simp⟩)
      _ = _ := Finset.sum_congr rfl fun X_tail _ => hker_card X_tail
  have hfib_sum :
      (∑ X_tail : Fin t → Fin (d' + 1) → Fin k → ZMod 2,
        2 ^ (k * (t - Module.finrank (ZMod 2) (spanPrefixTensors X_tail t)))) =
      ∑ r ∈ Finset.range (t + 1),
        (Finset.univ.filter (fun X_tail : Fin t → Fin (d' + 1) → Fin k → ZMod 2 =>
          Module.finrank (ZMod 2) (spanPrefixTensors X_tail t) = r)).card * 2 ^ (k * (t - r)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (t + 1))
      (g := fun X_tail => Module.finrank (ZMod 2) (spanPrefixTensors X_tail t))
      (fun X_tail _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (finrank_spanPrefixTensors_le X_tail)))]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_congr rfl fun X_tail hX => by rw [(Finset.mem_filter.mp hX).2],
      Finset.sum_const, smul_eq_mul]
  exact hcount_le.trans hfib_sum.le

private theorem prob_sum_binomial_le {p q : ℝ} (t : Nat) (c : Nat → ℝ)
    (hc : ∀ r ≤ t, c r ≤ (Nat.choose t r : ℝ) * (p ^ r * q ^ (t - r))) :
    ∑ r ∈ Finset.range (t + 1), c r ≤ (p + q) ^ t := by
  calc ∑ r ∈ Finset.range (t + 1), c r
      ≤ ∑ r ∈ Finset.range (t + 1), (Nat.choose t r : ℝ) * (p ^ r * q ^ (t - r)) :=
          Finset.sum_le_sum fun r hr => hc r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
    _ = ∑ r ∈ Finset.range (t + 1), p ^ r * q ^ (t - r) * (Nat.choose t r : ℝ) :=
          Finset.sum_congr rfl fun _ _ => by ring
    _ = (p + q) ^ t := (add_pow p q t).symm

private theorem rankOne_sum_zero_prob_fiber_le (d' k t : Nat) (hk : 1 ≤ k) :
    ((Finset.univ.filter (fun X : Fin t → Fin (d' + 2) → Fin k → ZMod 2 =>
        ∑ i : Fin t, rankOneTensor (X i) = (0 : TSpace (d' + 2) k))).card : ℝ) /
        ((2 : ℝ) ^ (t * ((d' + 2) * k))) ≤
      (((d' + 2 : ℝ) + (2 : ℝ) ^ ((t : ℝ) / ((k : ℝ) ^ d'))) / (2 : ℝ) ^ k) ^ t := by
  classical
  let q : ℝ := ((d' + 1 : ℝ) + (2 : ℝ) ^ ((t : ℝ) / ((k : ℝ) ^ d'))) / (2 : ℝ) ^ k
  let D : ℝ := (2 : ℝ) ^ (t * ((d' + 2) * k))
  let D1 : ℝ := (2 : ℝ) ^ (t * ((d' + 1) * k))
  let fibCnt : Nat → ℝ := fun r =>
    ((Finset.univ.filter (fun X_tail : Fin t → Fin (d' + 1) → Fin k → ZMod 2 =>
      Module.finrank (ZMod 2) (spanPrefixTensors X_tail t) = r)).card : ℝ)
  have hpow_den : D = (2 : ℝ) ^ (t * k) * D1 := by
    dsimp only [D, D1]
    rw [← pow_add, show t * k + t * ((d' + 1) * k) = t * ((d' + 2) * k) by ring]
  have hterm : ∀ r ≤ t,
      fibCnt r * ((2 : ℝ) ^ (k * (t - r))) / D ≤
        (Nat.choose t r : ℝ) * ((1 / (2 : ℝ) ^ k) ^ r * q ^ (t - r)) := fun r hrt => by
    have hcor : fibCnt r / D1 ≤ (Nat.choose t r : ℝ) * q ^ (t - r) := by
      have h0 := bhhkk18_corollary_3_11 (d := d' + 1) (k := k) (t := t) (r := r) (by omega) hk hrt
      simpa only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Finset.filter_congr_decidable] using h0
    have h2split : ((2 : ℝ) ^ (k * (t - r))) / (2 : ℝ) ^ (t * k) = (1 / (2 : ℝ) ^ k) ^ r := by
      have htk : (2 : ℝ) ^ (t * k) = (2 : ℝ) ^ (k * (t - r)) * (2 : ℝ) ^ (k * r) := by
        rw [← pow_add]; congr 1
        have h1 : r + (t - r) = t := Nat.add_sub_cancel' hrt
        nlinarith
      rw [htk, div_mul_eq_div_div, div_self (by positivity), one_div, one_div, inv_pow, ← pow_mul]
    have hrearr : fibCnt r * ((2 : ℝ) ^ (k * (t - r))) / D =
        (fibCnt r / D1) * ((1 / (2 : ℝ) ^ k) ^ r) := by
      rw [hpow_den, ← h2split]; ring
    rw [hrearr]
    exact (mul_le_mul_of_nonneg_right hcor (by positivity)).trans_eq (by ring)
  have hfib_cast :
      ((Finset.univ.filter (fun X : Fin t → Fin (d' + 2) → Fin k → ZMod 2 =>
        ∑ i : Fin t, rankOneTensor (X i) = (0 : TSpace (d' + 2) k))).card : ℝ) ≤
      ∑ r ∈ Finset.range (t + 1), fibCnt r * ((2 : ℝ) ^ (k * (t - r))) := by
    have hnat := Nat.cast_le (α := ℝ).mpr (rankOne_sum_zero_fiber_card d' k t)
    simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hnat
    exact hnat
  have hsum_le : ∑ r ∈ Finset.range (t + 1), fibCnt r * ((2 : ℝ) ^ (k * (t - r))) / D ≤
      (1 / (2 : ℝ) ^ k + q) ^ t :=
    prob_sum_binomial_le t (fun r => fibCnt r * ((2 : ℝ) ^ (k * (t - r))) / D) hterm
  have hdiv : ((Finset.univ.filter (fun X : Fin t → Fin (d' + 2) → Fin k → ZMod 2 =>
        ∑ i : Fin t, rankOneTensor (X i) = (0 : TSpace (d' + 2) k))).card : ℝ) / D ≤
      (1 / (2 : ℝ) ^ k + q) ^ t :=
    ((div_le_div_of_nonneg_right hfib_cast (by positivity : 0 ≤ D)).trans_eq (Finset.sum_div _ _ _)).trans hsum_le
  refine hdiv.trans_eq ?_
  dsimp only [q]
  rw [← add_div, show (1 : ℝ) + ((d' + 1 : ℝ) + (2 : ℝ) ^ ((t : ℝ) / ((k : ℝ) ^ d'))) =
    (d' + 2 : ℝ) + (2 : ℝ) ^ ((t : ℝ) / ((k : ℝ) ^ d')) by ring]

/-- **BHHKK18 Theorem 3.4 (Repaired):**
For `1 ≤ d`, `1 ≤ k`, `0 < ε`, `(d : ℝ) < 2 ^ (ε * (k : ℝ) / 5)`,
`(t : ℝ) < (ε / 5) * (k : ℝ) ^ (d - 1)`, and the repaired threshold `(10 : ℝ) < 3 * ε * (k : ℝ)`,
if `{x^{(i,j)}}` are independent uniform in `𝔽₂^k`,
`Pr[∑_{i : Fin t} rankOneTensor (X i) = 0] ≤ 2 ^ (-(1 - ε / 2) * (k : ℝ) * (t : ℝ))`. -/
theorem bhhkk18_theorem_3_4 {d k t : Nat} (hd : 1 ≤ d) (hk : 1 ≤ k) {ε : ℝ}
    (_hε : 0 < ε) (hd_bnd : (d : ℝ) < (2 : ℝ) ^ (ε * (k : ℝ) / 5))
    (ht_bnd : (t : ℝ) < (ε / 5) * (k : ℝ) ^ (d - 1))
    (h10 : (10 : ℝ) < 3 * ε * (k : ℝ)) :
    ((Finset.univ.filter (fun X : Fin t → Fin d → Fin k → ZMod 2 =>
        ∑ i : Fin t, rankOneTensor (X i) = (0 : TSpace d k))).card : ℝ) /
        ((2 : ℝ) ^ (t * (d * k))) ≤
      (2 : ℝ) ^ (-(1 - ε / 2) * (k : ℝ) * (t : ℝ)) := by
  classical
  by_cases ht0 : t = 0
  · subst ht0
    simp only [Nat.zero_mul, pow_zero, div_one, Nat.cast_zero, mul_zero, Real.rpow_zero]
    have hle := Finset.card_filter_le Finset.univ
      (fun X : Fin 0 → Fin d → Fin k → ZMod 2 => ∑ i : Fin 0, rankOneTensor (X i) = (0 : TSpace d k))
    exact_mod_cast hle.trans_eq (by simp)
  rcases Nat.eq_or_lt_of_le hd with rfl | hd2
  · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
    have h1r : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
    have ht_simp : (t : ℝ) < ε / 5 := by simpa using ht_bnd
    have hε5 : 5 < ε := by linarith
    have hrhs : (1 : ℝ) ≤ (2 : ℝ) ^ (-(1 - ε / 2) * (k : ℝ) * (t : ℝ)) :=
      Real.one_le_rpow (by norm_num) (mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg k)) (Nat.cast_nonneg t))
    have hlhs : ((Finset.univ.filter (fun X : Fin t → Fin 1 → Fin k → ZMod 2 =>
          ∑ i : Fin t, rankOneTensor (X i) = (0 : TSpace 1 k))).card : ℝ) / ((2 : ℝ) ^ (t * (1 * k))) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hcu : (Finset.univ : Finset (Fin t → Fin 1 → Fin k → ZMod 2)).card = 2 ^ (t * (1 * k)) := by
        simp only [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
        rw [← pow_mul, ← pow_mul]; congr 1; ring
      exact_mod_cast hcu ▸ Finset.card_filter_le Finset.univ _
    exact hlhs.trans hrhs
  obtain ⟨d', hd_eq⟩ := Nat.exists_eq_add_of_le hd2
  have hd_val : d = d' + 2 := by omega
  subst hd_val
  have hprob_sum := rankOne_sum_zero_prob_fiber_le d' k t hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hkd_pos : (0 : ℝ) < (k : ℝ) ^ d' := by positivity
  have ht_exp_lt : (t : ℝ) / ((k : ℝ) ^ d') < ε * (k : ℝ) / 5 := by
    have h1 : (t : ℝ) < (ε / 5) * ((k : ℝ) ^ (d' + 1)) := by simpa [Nat.add_sub_cancel] using ht_bnd
    rw [div_lt_iff₀ hkd_pos]
    calc (t : ℝ) < (ε / 5) * ((k : ℝ) ^ (d' + 1)) := h1
      _ = (ε * (k : ℝ) / 5) * ((k : ℝ) ^ d') := by rw [pow_succ]; ring
  have hnum_lt : ((d' + 2 : ℝ) + (2 : ℝ) ^ ((t : ℝ) / ((k : ℝ) ^ d'))) ≤ (2 : ℝ) ^ (ε * (k : ℝ) / 2) := by
    have h2t := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) ht_exp_lt
    have hsum2 : (d' + 2 : ℝ) + (2 : ℝ) ^ ((t : ℝ) / ((k : ℝ) ^ d')) ≤ 2 * (2 : ℝ) ^ (ε * (k : ℝ) / 5) := by
      have hd_lt : (d' + 2 : ℝ) < (2 : ℝ) ^ (ε * (k : ℝ) / 5) := by exact_mod_cast hd_bnd
      linarith
    have h2mul : (2 : ℝ) * (2 : ℝ) ^ (ε * (k : ℝ) / 5) = (2 : ℝ) ^ (1 + ε * (k : ℝ) / 5) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one]
    exact hsum2.trans (h2mul ▸ Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have hbase_le : ((d' + 2 : ℝ) + (2 : ℝ) ^ ((t : ℝ) / ((k : ℝ) ^ d'))) / (2 : ℝ) ^ k ≤
      (2 : ℝ) ^ (-(1 - ε / 2) * (k : ℝ)) := by
    refine (div_le_div_of_nonneg_right hnum_lt (by positivity)).trans_eq ?_
    rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_sub (by norm_num)]; congr 1; ring
  have hpow_le : (((d' + 2 : ℝ) + (2 : ℝ) ^ ((t : ℝ) / ((k : ℝ) ^ d'))) / (2 : ℝ) ^ k) ^ t ≤
      (2 : ℝ) ^ (-(1 - ε / 2) * (k : ℝ) * (t : ℝ)) := by
    calc (((d' + 2 : ℝ) + (2 : ℝ) ^ ((t : ℝ) / ((k : ℝ) ^ d'))) / (2 : ℝ) ^ k) ^ t
        ≤ ((2 : ℝ) ^ (-(1 - ε / 2) * (k : ℝ))) ^ t := pow_le_pow_left₀ (by positivity) hbase_le t
      _ = ((2 : ℝ) ^ (-(1 - ε / 2) * (k : ℝ))) ^ (t : ℝ) := (Real.rpow_natCast _ t).symm
      _ = (2 : ℝ) ^ (-(1 - ε / 2) * (k : ℝ) * (t : ℝ)) := by rw [← Real.rpow_mul (by norm_num)]
  exact hprob_sum.trans hpow_le

/-- Exact `t`-th moment identity `𝔼_T [(corr(evalMTensor T, P))^t] ≤ Pr[∑ ⊗ X^{(i,j)} = 0]`
(with exact equality when `P = 0`). -/
theorem expect_fnCorrQ_pow_le {d k t : Nat} (P : MArg (ZMod 2) (fun _ : Fin d => k) → ZMod 2) :
    (∑ T : MTensor (ZMod 2) (fun _ : Fin d => k), (fnCorrQ (evalMTensor T) P : ℝ) ^ t) /
        ((2 : ℝ) ^ (k ^ d)) ≤
      ((Finset.univ.filter (fun X : Fin t → Fin d → Fin k → ZMod 2 =>
        ∑ i : Fin t, rankOneTensor (X i) = (0 : TSpace d k))).card : ℝ) / ((2 : ℝ) ^ (t * (d * k))) := by
  classical
  let dims : Fin d → Nat := fun _ => k
  have hcard_arg : Fintype.card (MArg (ZMod 2) dims) = 2 ^ (d * k) := by
    simp [dims, Fintype.card_pi, ZMod.card, Finset.prod_const, ← pow_mul, mul_comm]
  have hcard_mt : Fintype.card (MTensor (ZMod 2) dims) = 2 ^ (k ^ d) := by
    simp [dims, MTensor, ZMod.card, Fintype.card_fin]
  have hQ :
      (∑ T : MTensor (ZMod 2) dims, (fnCorrQ (evalMTensor T) P) ^ t) ≤
        ((Finset.univ.filter (fun X : Fin t → Fin d → Fin k → ZMod 2 =>
          ∑ i : Fin t, rankOneTensor (X i) = (0 : TSpace d k))).card : ℚ) *
          (2 ^ (k ^ d) : ℚ) / ((2 : ℚ) ^ (t * (d * k))) := by
    have hT_pow : ∀ T : MTensor (ZMod 2) dims,
        (fnCorrQ (evalMTensor T) P) ^ t =
          (∑ X : Fin t → MArg (ZMod 2) dims, (z2Sign (∑ i : Fin t, (evalMTensor T (X i) - P (X i))) : ℚ)) /
            ((2 : ℚ) ^ (t * (d * k))) := fun T => by
      rw [fnCorrQ, fnBiasQ, div_pow, hcard_arg, Finset.sum_pow']
      congr 1
      · refine Finset.sum_congr rfl fun X _ => ?_; rw [z2Sign_sum]; push_cast; rfl
      · push_cast; rw [← pow_mul, mul_comm (d * k) t]
    simp_rw [hT_pow]; rw [← Finset.sum_div, Finset.sum_comm]
    have hswap :
        (∑ X : Fin t → MArg (ZMod 2) dims, ∑ T : MTensor (ZMod 2) dims,
          (z2Sign (∑ i : Fin t, (evalMTensor T (X i) - P (X i))) : ℚ)) ≤
        ((Finset.univ.filter (fun X : Fin t → Fin d → Fin k → ZMod 2 =>
          ∑ i : Fin t, rankOneTensor (X i) = (0 : TSpace d k))).card : ℚ) * (2 ^ (k ^ d) : ℚ) := by
      have hterm : ∀ X : Fin t → Fin d → Fin k → ZMod 2,
          (∑ T : MTensor (ZMod 2) dims,
            (z2Sign (∑ i : Fin t, (evalMTensor T (X i) - P (X i))) : ℚ)) ≤
          if ∑ i : Fin t, rankOneTensor (X i) = (0 : TSpace d k) then (2 ^ (k ^ d) : ℚ) else 0 := fun X => by
        let sumR : TSpace d k := ∑ i : Fin t, rankOneTensor (X i)
        let L : MTensor (ZMod 2) dims →ₗ[ZMod 2] ZMod 2 :=
          { toFun := fun T => ∑ idx : (Fin d → Fin k), T idx * sumR idx
            map_add' := fun _ _ => by simp [add_mul, Finset.sum_add_distrib]
            map_smul' := fun _ _ => by simp [smul_eq_mul, mul_assoc, Finset.mul_sum] }
        have hsum_eq : ∀ T : MTensor (ZMod 2) dims,
            (∑ i : Fin t, (evalMTensor T (X i) - P (X i))) = (- ∑ i : Fin t, P (X i)) + L T := fun T => by
          rw [Finset.sum_sub_distrib, sub_eq_neg_add]; congr 1
          simp only [evalMTensor, L, LinearMap.coe_mk, AddHom.coe_mk]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun idx _ => ?_
          rw [← Finset.mul_sum]; congr 1
          simp [sumR, rankOneTensor, Finset.sum_apply]
        have hfact :
            (∑ T : MTensor (ZMod 2) dims, (z2Sign (∑ i : Fin t, (evalMTensor T (X i) - P (X i))) : ℚ)) =
              (z2Sign (- ∑ i : Fin t, P (X i)) : ℚ) * (∑ T : MTensor (ZMod 2) dims, (z2Sign (L T) : ℚ)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun T _ => by rw [hsum_eq T, z2Sign_add]; push_cast; rfl
        rw [hfact]
        have hL_iff : L = 0 ↔ sumR = 0 := by
          constructor
          · intro hL0; ext idx₀; simpa [L, Finset.sum_ite_eq'] using LinearMap.congr_fun hL0
              (fun idx => if idx = idx₀ then 1 else 0)
          · intro hs0; ext T; simp [L, hs0]
        have horth := sum_z2Sign_linearMap_eq_zero_or_ne L
        by_cases hs0 : sumR = 0
        · simp only [sumR] at hs0; simp only [hs0, ↓reduceIte]; rw [horth.1 (hL_iff.mpr hs0), hcard_mt]
          have hsign : (z2Sign (- ∑ i : Fin t, P (X i)) : ℚ) ≤ 1 := by
            rcases zmod2_eq_zero_or_one (- ∑ i : Fin t, P (X i)) with h | h <;> simp [h]
          push_cast
          exact (mul_le_mul_of_nonneg_right hsign (pow_nonneg (by norm_num) _)).trans_eq (one_mul _)
        · simp only [sumR] at hs0; simp only [hs0, ↓reduceIte]
          rw [horth.2 (fun h => hs0 (hL_iff.mp h)), mul_zero]
      calc (∑ X : Fin t → MArg (ZMod 2) dims, ∑ T : MTensor (ZMod 2) dims,
              (z2Sign (∑ i : Fin t, (evalMTensor T (X i) - P (X i))) : ℚ))
          = ∑ X : Fin t → Fin d → Fin k → ZMod 2, ∑ T : MTensor (ZMod 2) dims,
              (z2Sign (∑ i : Fin t, (evalMTensor T (X i) - P (X i))) : ℚ) := rfl
        _ ≤ ∑ X : Fin t → Fin d → Fin k → ZMod 2,
              if ∑ i : Fin t, rankOneTensor (X i) = (0 : TSpace d k) then (2 ^ (k ^ d) : ℚ) else 0 :=
            Finset.sum_le_sum fun X _ => hterm X
        _ = ((Finset.univ.filter (fun X : Fin t → Fin d → Fin k → ZMod 2 =>
              ∑ i : Fin t, rankOneTensor (X i) = (0 : TSpace d k))).card : ℚ) * (2 ^ (k ^ d) : ℚ) := by
            simp [Finset.sum_ite]
    exact div_le_div_of_nonneg_right hswap (pow_nonneg (by norm_num) _)
  have hR : (∑ T : MTensor (ZMod 2) dims, (fnCorrQ (evalMTensor T) P : ℝ) ^ t) ≤
      ((Finset.univ.filter (fun X : Fin t → Fin d → Fin k → ZMod 2 =>
        ∑ i : Fin t, rankOneTensor (X i) = (0 : TSpace d k))).card : ℝ) *
        ((2 : ℝ) ^ (k ^ d)) / ((2 : ℝ) ^ (t * (d * k))) := by
    simpa using (Rat.cast_le (K := ℝ)).mpr hQ
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact (le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (t * (d * k)))).mp hR

private theorem markov_finset_abs_pow {α : Type*} [Fintype α] [Nonempty α]
    (g : α → ℝ) (t : Nat) (θ M : ℝ) (hθ : 0 < θ)
    (hpow : ∀ a : α, |g a| ^ t = (g a) ^ t)
    (hm : (∑ a : α, (g a) ^ t) / (Fintype.card α : ℝ) ≤ M) :
    ((Finset.univ.filter (fun a : α => θ ≤ |g a|)).card : ℝ) / (Fintype.card α : ℝ) ≤ M / θ ^ t := by
  classical
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  have hsum_filt : ((Finset.univ.filter (fun a : α => θ ≤ |g a|)).card : ℝ) * θ ^ t ≤ ∑ a : α, (g a) ^ t := by
    calc ((Finset.univ.filter (fun a : α => θ ≤ |g a|)).card : ℝ) * θ ^ t
        = ∑ _a ∈ Finset.univ.filter (fun a : α => θ ≤ |g a|), θ ^ t := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ a ∈ Finset.univ.filter (fun a : α => θ ≤ |g a|), (g a) ^ t := Finset.sum_le_sum fun a ha => by
          rw [← hpow a]; exact pow_le_pow_left₀ hθ.le (Finset.mem_filter.mp ha).2 t
      _ ≤ ∑ a : α, (g a) ^ t := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun a _ _ => by rw [← hpow a]; exact pow_nonneg (abs_nonneg _) t)
  rw [div_le_div_iff₀ hcard_pos (pow_pos hθ t)]
  exact hsum_filt.trans ((div_le_iff₀ hcard_pos).mp hm)

/-- **BHHKK18 Theorem 3.2 (Repaired `t = ⌊ε k^{d-1} / 10⌋` & `10 < 3 ε k`):**
For `1 ≤ d`, `1 ≤ k`, `0 < ε`, `d < 2^{εk/5}`, and `10 < 3 ε k`, setting
`t = ⌊ε k^{d-1} / 10⌋` gives
`Pr_T [bias(T) ≥ 2^{-(1 - ε)k}] ≤ 2^{-(ε/2) k t}` (and `≤ 2^{-(ε^2 / 40) k^d}` for
`20 ≤ ε k^{d-1}`). -/
theorem bhhkk18_theorem_3_2 {d k : Nat} (hd : 1 ≤ d) (hk : 1 ≤ k) {ε : ℝ}
    (hε : 0 < ε) (hd_bnd : (d : ℝ) < (2 : ℝ) ^ (ε * (k : ℝ) / 5))
    (h10 : (10 : ℝ) < 3 * ε * (k : ℝ)) :
    let t := Nat.floor (ε * (k : ℝ) ^ (d - 1) / 10)
    ((Finset.univ.filter (fun T : MTensor (ZMod 2) (fun _ : Fin d => k) =>
        (2 : ℝ) ^ (-(1 - ε) * (k : ℝ)) ≤ fnBiasR (evalMTensor T))).card : ℝ) / ((2 : ℝ) ^ (k ^ d)) ≤
      (2 : ℝ) ^ (-(ε / 2) * (k : ℝ) * (t : ℝ)) ∧
    (20 ≤ ε * (k : ℝ) ^ (d - 1) →
      ((Finset.univ.filter (fun T : MTensor (ZMod 2) (fun _ : Fin d => k) =>
          (2 : ℝ) ^ (-(1 - ε) * (k : ℝ)) ≤ fnBiasR (evalMTensor T))).card : ℝ) / ((2 : ℝ) ^ (k ^ d)) ≤
        (2 : ℝ) ^ (-(ε ^ 2 / 40) * (k : ℝ) ^ d)) := by
  classical
  intro t
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have ht_bnd : (t : ℝ) < (ε / 5) * (k : ℝ) ^ (d - 1) := by
    have hfl : (t : ℝ) ≤ ε * (k : ℝ) ^ (d - 1) / 10 := Nat.floor_le (by positivity)
    have hpos : 0 < ε * (k : ℝ) ^ (d - 1) := by positivity
    linarith
  have h34 := bhhkk18_theorem_3_4 hd hk hε hd_bnd ht_bnd h10
  have hmom :
      (∑ T : MTensor (ZMod 2) (fun _ : Fin d => k), (fnBiasR (evalMTensor T)) ^ t) / ((2 : ℝ) ^ (k ^ d)) ≤
        (2 : ℝ) ^ (-(1 - ε / 2) * (k : ℝ) * (t : ℝ)) := by
    have hcor := expect_fnCorrQ_pow_le (d := d) (k := k) (t := t) 0
    have heq : ∀ T : MTensor (ZMod 2) (fun _ : Fin d => k), fnCorrQ (evalMTensor T) 0 = fnBiasQ (evalMTensor T) :=
      fun T => by simp [fnCorrQ]
    simp_rw [heq] at hcor; exact hcor.trans h34
  have hnonneg : ∀ T : MTensor (ZMod 2) (fun _ : Fin d => k), 0 ≤ fnBiasR (evalMTensor T) := fun T => by
    obtain ⟨d', hd'⟩ := Nat.exists_eq_add_of_le hd
    have hd1 : d = d' + 1 := by omega
    subst hd1; rw [fnBiasR, fnBiasQ_evalMTensor_eq_biasQ]; exact_mod_cast (biasQ_bounds T).1
  let θ : ℝ := (2 : ℝ) ^ (-(1 - ε) * (k : ℝ))
  have hmarkov := markov_finset_abs_pow (fun T : MTensor (ZMod 2) (fun _ : Fin d => k) =>
      fnBiasR (evalMTensor T)) t θ ((2 : ℝ) ^ (-(1 - ε / 2) * (k : ℝ) * (t : ℝ)))
    (Real.rpow_pos_of_pos (by norm_num) _) (fun T => by rw [abs_of_nonneg (hnonneg T)])
    (by simpa [MTensor, ZMod.card, Fintype.card_fin] using hmom)
  have hfilt_eq : Finset.univ.filter (fun T : MTensor (ZMod 2) (fun _ : Fin d => k) => θ ≤ fnBiasR (evalMTensor T)) =
      Finset.univ.filter (fun T : MTensor (ZMod 2) (fun _ : Fin d => k) => θ ≤ |fnBiasR (evalMTensor T)|) := by
    ext T; simp [abs_of_nonneg (hnonneg T)]
  have hdiv_eq : (2 : ℝ) ^ (-(1 - ε / 2) * (k : ℝ) * (t : ℝ)) / θ ^ t = (2 : ℝ) ^ (-(ε / 2) * (k : ℝ) * (t : ℝ)) := by
    dsimp only [θ]; rw [← Real.rpow_natCast _ t, ← Real.rpow_mul (by norm_num), ← Real.rpow_sub (by norm_num)]
    congr 1; ring
  have hmain :
      ((Finset.univ.filter (fun T : MTensor (ZMod 2) (fun _ : Fin d => k) =>
          θ ≤ fnBiasR (evalMTensor T))).card : ℝ) / ((2 : ℝ) ^ (k ^ d)) ≤
        (2 : ℝ) ^ (-(ε / 2) * (k : ℝ) * (t : ℝ)) := by
    rw [hfilt_eq, ← hdiv_eq]; simpa [MTensor, ZMod.card, Fintype.card_fin] using hmarkov
  refine ⟨hmain, fun h20 => hmain.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)⟩
  have hfl_ge : ε * (k : ℝ) ^ (d - 1) / 20 ≤ (t : ℝ) := by
    have hlt := Nat.lt_floor_add_one (ε * (k : ℝ) ^ (d - 1) / 10)
    change ε * (k : ℝ) ^ (d - 1) / 10 < (t : ℝ) + 1 at hlt; linarith
  have hk_pow : (k : ℝ) * (k : ℝ) ^ (d - 1) = (k : ℝ) ^ d := by
    conv_rhs => rw [(Nat.sub_add_cancel hd).symm, pow_succ']
  calc -(ε / 2) * (k : ℝ) * (t : ℝ)
      ≤ -(ε / 2) * (k : ℝ) * (ε * (k : ℝ) ^ (d - 1) / 20) := by
          have h0 : 0 ≤ (ε / 2) * (k : ℝ) := by positivity
          nlinarith
    _ = -(ε ^ 2 / 40) * ((k : ℝ) * (k : ℝ) ^ (d - 1)) := by ring
    _ = -(ε ^ 2 / 40) * (k : ℝ) ^ d := by rw [hk_pow]

open Classical in
/-- **BHHKK18 Theorem 3.1 (Quantitative Union Bound, Repaired `t_even` & `10 < 3 ε k`):**
For `2 ≤ d`, `1 ≤ k`, `2 * ℓ ≤ d`, `0 < ε`, `d < 2^{εk/5}`, and `10 < 3 ε k`, setting even
`t_even = 2 * ⌊ε k^{d-1} / 20⌋`, the fraction of `d`-linear forms correlating at level
`≥ 2^{-(1 - ε)k}` with SOME `MultilinearPoly (d * k) ℓ` (or `MvPolynomial` of `totalDegree ≤ ℓ`)
is at most `2 ^ ((2 e k)^{d/2} - (ε/2) k t_even)` (and `≤ 2 ^ ((2 e k)^{d/2} - (ε^2/40) k^d)`
for `40 ≤ ε k^{d-1}`). -/
theorem bhhkk18_theorem_3_1_quantitative {d k ℓ : Nat} (hd : 2 ≤ d) (hk : 1 ≤ k)
    (hℓ : 2 * ℓ ≤ d) {ε : ℝ} (hε : 0 < ε) (hd_bnd : (d : ℝ) < (2 : ℝ) ^ (ε * (k : ℝ) / 5))
    (h10 : (10 : ℝ) < 3 * ε * (k : ℝ)) :
    let t := 2 * Nat.floor (ε * (k : ℝ) ^ (d - 1) / 20)
    ((Finset.univ.filter (fun T : MTensor (ZMod 2) (fun _ : Fin d => k) =>
        ∃ p : MvPolynomial (Fin (d * k)) (ZMod 2), p.totalDegree ≤ ℓ ∧
          (2 : ℝ) ^ (-(1 - ε) * (k : ℝ)) ≤
            |fnCorrR (evalMTensor T ∘ (mArgEquiv d k).symm)
              (fun x => MvPolynomial.eval x p)|)).card : ℝ) / ((2 : ℝ) ^ (k ^ d)) ≤
      (2 : ℝ) ^ ((2 * Real.exp 1 * (k : ℝ)) ^ ((d : ℝ) / 2) - (ε / 2) * (k : ℝ) * (t : ℝ)) ∧
    (40 ≤ ε * (k : ℝ) ^ (d - 1) →
      ((Finset.univ.filter (fun T : MTensor (ZMod 2) (fun _ : Fin d => k) =>
          ∃ p : MvPolynomial (Fin (d * k)) (ZMod 2), p.totalDegree ≤ ℓ ∧
            (2 : ℝ) ^ (-(1 - ε) * (k : ℝ)) ≤
              |fnCorrR (evalMTensor T ∘ (mArgEquiv d k).symm)
                (fun x => MvPolynomial.eval x p)|)).card : ℝ) / ((2 : ℝ) ^ (k ^ d)) ≤
        (2 : ℝ) ^ ((2 * Real.exp 1 * (k : ℝ)) ^ ((d : ℝ) / 2) - (ε ^ 2 / 40) * (k : ℝ) ^ d)) := by
  intro t
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have ht_bnd : (t : ℝ) < (ε / 5) * (k : ℝ) ^ (d - 1) := by
    have hfl := Nat.floor_le (by positivity : 0 ≤ ε * (k : ℝ) ^ (d - 1) / 20)
    have hpos : 0 < ε * (k : ℝ) ^ (d - 1) := by positivity
    dsimp only [t]; push_cast; linarith
  have h34 := bhhkk18_theorem_3_4 (by omega) hk hε hd_bnd ht_bnd h10
  let θ : ℝ := (2 : ℝ) ^ (-(1 - ε) * (k : ℝ))
  have hsingle : ∀ P : MultilinearPoly (d * k) ℓ,
      ((Finset.univ.filter (fun T : MTensor (ZMod 2) (fun _ : Fin d => k) =>
        θ ≤ |fnCorrR (evalMTensor T) (fun x => evalMultilinearPoly P (mArgEquiv d k x))|)).card : ℝ) /
        ((2 : ℝ) ^ (k ^ d)) ≤ (2 : ℝ) ^ (-(ε / 2) * (k : ℝ) * (t : ℝ)) := fun P => by
    let Pf := fun x => evalMultilinearPoly P (mArgEquiv d k x)
    have hmom := (expect_fnCorrQ_pow_le (d := d) (k := k) (t := t) Pf).trans h34
    have hmk := markov_finset_abs_pow (fun T : MTensor (ZMod 2) (fun _ : Fin d => k) => fnCorrR (evalMTensor T) Pf)
      t θ ((2 : ℝ) ^ (-(1 - ε / 2) * (k : ℝ) * (t : ℝ))) (Real.rpow_pos_of_pos (by norm_num) _)
      (fun T => by
        have ht_even : Even t := ⟨Nat.floor (ε * (k : ℝ) ^ (d - 1) / 20), by dsimp [t]; ring⟩
        exact ht_even.pow_abs _)
      (by simpa [MTensor, ZMod.card, Fintype.card_fin, fnCorrR] using hmom)
    have hdiv_eq : (2 : ℝ) ^ (-(1 - ε / 2) * (k : ℝ) * (t : ℝ)) / θ ^ t = (2 : ℝ) ^ (-(ε / 2) * (k : ℝ) * (t : ℝ)) := by
      dsimp only [θ]; rw [← Real.rpow_natCast _ t, ← Real.rpow_mul (by norm_num), ← Real.rpow_sub (by norm_num)]
      congr 1; ring
    rw [hdiv_eq] at hmk; simpa [MTensor, ZMod.card, Fintype.card_fin] using hmk
  have hcorr_equiv : ∀ (T : MTensor (ZMod 2) (fun _ : Fin d => k)) (f g : (Fin (d * k) → ZMod 2) → ZMod 2),
      (∀ x, f x = g x) →
      fnCorrR (evalMTensor T ∘ (mArgEquiv d k).symm) f = fnCorrR (evalMTensor T) (fun x => g (mArgEquiv d k x)) := by
    intro T f g hfg; simp only [fnCorrR, fnCorrQ, fnBiasQ]
    rw [Fintype.card_congr (mArgEquiv d k).symm]; congr 2
    rw [← Equiv.sum_comp (mArgEquiv d k)]; exact Finset.sum_congr rfl fun x _ => by simp [hfg]
  have hsub :
      (Finset.univ.filter (fun T : MTensor (ZMod 2) (fun _ : Fin d => k) =>
        ∃ p : MvPolynomial (Fin (d * k)) (ZMod 2), p.totalDegree ≤ ℓ ∧
          θ ≤ |fnCorrR (evalMTensor T ∘ (mArgEquiv d k).symm) (fun x => MvPolynomial.eval x p)|)) ⊆
      (Finset.univ : Finset (MultilinearPoly (d * k) ℓ)).biUnion (fun P =>
        Finset.univ.filter (fun T : MTensor (ZMod 2) (fun _ : Fin d => k) =>
          θ ≤ |fnCorrR (evalMTensor T) (fun x => evalMultilinearPoly P (mArgEquiv d k x))|)) := fun T hT => by
    obtain ⟨p, hpdeg, hθ⟩ := (Finset.mem_filter.mp hT).2
    obtain ⟨P, hP⟩ := mvPoly_to_multilinearPoly p hpdeg
    refine Finset.mem_biUnion.mpr ⟨P, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rwa [← hcorr_equiv T _ _ hP]
  have hcard_mp : (Fintype.card (MultilinearPoly (d * k) ℓ) : ℝ) ≤
      (2 : ℝ) ^ ((2 * Real.exp 1 * (k : ℝ)) ^ ((d : ℝ) / 2)) := by
    rw [card_multilinearPoly, card_subsets_card_le]; push_cast; rw [← Real.rpow_natCast (2 : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (sum_choose_le_exp_pow hd hk hℓ)
  have hunion :
      ((Finset.univ.filter (fun T : MTensor (ZMod 2) (fun _ : Fin d => k) =>
          ∃ p : MvPolynomial (Fin (d * k)) (ZMod 2), p.totalDegree ≤ ℓ ∧
            θ ≤ |fnCorrR (evalMTensor T ∘ (mArgEquiv d k).symm) (fun x => MvPolynomial.eval x p)|)).card : ℝ) /
          ((2 : ℝ) ^ (k ^ d)) ≤
        (2 : ℝ) ^ ((2 * Real.exp 1 * (k : ℝ)) ^ ((d : ℝ) / 2) - (ε / 2) * (k : ℝ) * (t : ℝ)) := by
    calc _ ≤ (∑ P : MultilinearPoly (d * k) ℓ,
              ((Finset.univ.filter (fun T : MTensor (ZMod 2) (fun _ : Fin d => k) =>
                θ ≤ |fnCorrR (evalMTensor T) (fun x => evalMultilinearPoly P (mArgEquiv d k x))|)).card : ℝ) /
              ((2 : ℝ) ^ (k ^ d))) := by
            rw [← Finset.sum_div]; refine div_le_div_of_nonneg_right ?_ (by positivity)
            exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ _P : MultilinearPoly (d * k) ℓ, (2 : ℝ) ^ (-(ε / 2) * (k : ℝ) * (t : ℝ)) :=
            Finset.sum_le_sum fun P _ => hsingle P
      _ = (Fintype.card (MultilinearPoly (d * k) ℓ) : ℝ) * (2 : ℝ) ^ (-(ε / 2) * (k : ℝ) * (t : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      _ ≤ (2 : ℝ) ^ ((2 * Real.exp 1 * (k : ℝ)) ^ ((d : ℝ) / 2)) * (2 : ℝ) ^ (-(ε / 2) * (k : ℝ) * (t : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard_mp (by positivity)
      _ = _ := by rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  refine ⟨hunion, fun h40 => hunion.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)⟩
  have hfl_ge : ε * (k : ℝ) ^ (d - 1) / 40 ≤ Nat.floor (ε * (k : ℝ) ^ (d - 1) / 20) := by
    have hlt := Nat.lt_floor_add_one (ε * (k : ℝ) ^ (d - 1) / 20); linarith
  have hk_pow : (k : ℝ) * (k : ℝ) ^ (d - 1) = (k : ℝ) ^ d := by
    conv_rhs => rw [(Nat.sub_add_cancel (by omega : 1 ≤ d)).symm, pow_succ']
  have ht_ge : ε * (k : ℝ) ^ (d - 1) / 20 ≤ (t : ℝ) := by dsimp only [t]; push_cast; linarith
  have hexp : -(ε / 2) * (k : ℝ) * (t : ℝ) ≤ -(ε ^ 2 / 40) * (k : ℝ) ^ d := by
    calc -(ε / 2) * (k : ℝ) * (t : ℝ)
        ≤ -(ε / 2) * (k : ℝ) * (ε * (k : ℝ) ^ (d - 1) / 20) := by
            have h0 : 0 ≤ (ε / 2) * (k : ℝ) := by positivity
            nlinarith
      _ = -(ε ^ 2 / 40) * ((k : ℝ) * (k : ℝ) ^ (d - 1)) := by ring
      _ = -(ε ^ 2 / 40) * (k : ℝ) ^ d := by rw [hk_pow]
  linarith

open Classical in
/-- **BHHKK18 Theorem 3.1 (Asymptotic `d = o(n / log n)`):**
If `d m ∣ n m`, `2 ≤ d m`, `2 * ℓ m ≤ d m`, `n m → ∞`, and `d m * log(n m) / n m → 0`, then for
every `ε, δ > 0`, with probability `> 1 - δ` over `f : (𝔽₂^{n/d})^d → 𝔽₂`, every degree-`≤ ℓ`
polynomial has correlation `< 2^{-(1 - ε) n / d}`. -/
theorem bhhkk18_theorem_3_1_asymptotic (d ℓ n : Nat → Nat)
    (hd_div : ∀ m, d m ∣ n m) (hd2 : ∀ m, 2 ≤ d m) (hℓ : ∀ m, 2 * ℓ m ≤ d m)
    (hn_top : Filter.Tendsto n Filter.atTop Filter.atTop)
    (hsparse : Filter.Tendsto (fun m => (d m : ℝ) * Real.log (n m : ℝ) / (n m : ℝ))
      Filter.atTop (nhds 0))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ m in Filter.atTop,
      let k := n m / d m
      ((Finset.univ.filter (fun T : MTensor (ZMod 2) (fun _ : Fin (d m) => k) =>
          ∃ p : MvPolynomial (Fin (d m * k)) (ZMod 2), p.totalDegree ≤ ℓ m ∧
            (2 : ℝ) ^ (-(1 - ε) * (k : ℝ)) ≤
              |fnCorrR (evalMTensor T ∘ (mArgEquiv (d m) k).symm)
                (fun x => MvPolynomial.eval x p)|)).card : ℝ) / ((2 : ℝ) ^ (k ^ (d m))) < δ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have h_n_ge4 : ∀ᶠ m in Filter.atTop, 4 ≤ n m := hn_top (Filter.eventually_ge_atTop 4)
  have h_k_top : Filter.Tendsto (fun m => ((n m / d m : Nat) : ℝ)) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]; intro b
    let B : ℝ := max (b / Real.log 4) 1
    have hB_pos : 0 < B := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    filter_upwards [h_n_ge4, hsparse.eventually (gt_mem_nhds (by positivity : 0 < 1 / B))] with m hm4 hsm
    have hm1 : 1 ≤ n m := by omega
    have hlog4_le : Real.log 4 ≤ Real.log (n m : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hm4)
    have hd_pos : (0 : ℝ) < (d m : ℝ) := by exact_mod_cast (by have := hd2 m; omega : 0 < d m)
    have hn_pos : (0 : ℝ) < (n m : ℝ) := by exact_mod_cast hm1
    have hk_eq : ((n m / d m : Nat) : ℝ) = (n m : ℝ) / (d m : ℝ) := Nat.cast_div (hd_div m) hd_pos.ne'
    have hs_pos : 0 < (d m : ℝ) * Real.log (n m : ℝ) / (n m : ℝ) :=
      div_pos (mul_pos hd_pos (hlog4_pos.trans_le hlog4_le)) hn_pos
    rw [hk_eq]
    calc b ≤ B * Real.log 4 := (div_le_iff₀ hlog4_pos).mp (le_max_left _ _)
      _ = Real.log 4 / (1 / B) := by field_simp [hB_pos.ne']
      _ ≤ Real.log (n m : ℝ) / ((d m : ℝ) * Real.log (n m : ℝ) / (n m : ℝ)) :=
          div_le_div₀ (hlog4_pos.trans_le hlog4_le).le hlog4_le hs_pos hsm.le
      _ = (n m : ℝ) / (d m : ℝ) := by
          have hlog_ne : Real.log (n m : ℝ) ≠ 0 := (hlog4_pos.trans_le hlog4_le).ne'
          field_simp [hlog_ne, hn_pos.ne', hd_pos.ne']
  let K_thr : ℝ := max 1 (max (10 / (3 * ε) + 1) (max (40 / ε)
    (max (2 * Real.exp 1) (max (160 * Real.exp 1 / ε ^ 2) ((80 / ε ^ 2) * (1 - Real.log δ / Real.log 2))))))
  filter_upwards [h_n_ge4, h_k_top (Filter.eventually_ge_atTop K_thr),
    hsparse.eventually (gt_mem_nhds (by positivity : 0 < ε * Real.log 2 / 5))] with m hm4 hmK hmsp
  set k : Nat := n m / d m
  have hk_ge1 : 1 ≤ k := by exact_mod_cast ((le_max_left _ _).trans hmK : (1 : ℝ) ≤ (k : ℝ))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_ge1
  have h10 : (10 : ℝ) < 3 * ε * (k : ℝ) := by
    have h1 : 10 / (3 * ε) + 1 ≤ (k : ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans hmK)
    have h1lt : 10 / (3 * ε) < (k : ℝ) := by linarith
    exact ((div_lt_iff₀ (by positivity : 0 < 3 * ε)).mp h1lt).trans_eq (by ring)
  have hk40 : 40 / ε ≤ (k : ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hmK))
  have h40 : 40 ≤ ε * (k : ℝ) ^ (d m - 1) := by
    have h1 : 40 ≤ ε * (k : ℝ) := ((div_le_iff₀ hε).mp hk40).trans_eq (by ring)
    have hkpow : (k : ℝ) ≤ (k : ℝ) ^ (d m - 1) :=
      (pow_one _).symm.le.trans (pow_le_pow_right₀ (by exact_mod_cast hk_ge1) (by have := hd2 m; omega))
    nlinarith
  have hd_bnd : (d m : ℝ) < (2 : ℝ) ^ (ε * (k : ℝ) / 5) := by
    have hd_pos : (0 : ℝ) < (d m : ℝ) := by exact_mod_cast (by have := hd2 m; omega : 0 < d m)
    have hn_pos : (0 : ℝ) < (n m : ℝ) := by exact_mod_cast (by omega : 0 < n m)
    have hlogd : Real.log (d m : ℝ) ≤ Real.log (n m : ℝ) :=
      Real.log_le_log hd_pos (by exact_mod_cast Nat.le_of_dvd (by omega) (hd_div m))
    have hlogd_lt : Real.log (d m : ℝ) < ε * (k : ℝ) * Real.log 2 / 5 := by
      have hk_eq : (k : ℝ) = (n m : ℝ) / (d m : ℝ) := Nat.cast_div (hd_div m) hd_pos.ne'
      have h1 : (d m : ℝ) * Real.log (d m : ℝ) / (n m : ℝ) < ε * Real.log 2 / 5 :=
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlogd hd_pos.le) hn_pos.le).trans_lt hmsp
      have h2 : (d m : ℝ) * Real.log (d m : ℝ) < ε * Real.log 2 / 5 * (n m : ℝ) := (div_lt_iff₀ hn_pos).mp h1
      rw [hk_eq]
      exact lt_of_mul_lt_mul_right (by
        calc Real.log (d m : ℝ) * (d m : ℝ) < ε * Real.log 2 / 5 * (n m : ℝ) := by linarith
          _ = (ε * ((n m : ℝ) / (d m : ℝ)) * Real.log 2 / 5) * (d m : ℝ) := by
              field_simp [hd_pos.ne']) hd_pos.le
    rw [← Real.exp_log hd_pos, Real.rpow_def_of_pos (by norm_num)]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hquant := (bhhkk18_theorem_3_1_quantitative (hd2 m) hk_ge1 (hℓ m) hε hd_bnd h10).2 h40
  have h2ek_le1 : 2 * Real.exp 1 / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hmK))))
  have h2ek_small : 2 * Real.exp 1 / (k : ℝ) ≤ ε ^ 2 / 80 := by
    have hk_big : 160 * Real.exp 1 / ε ^ 2 ≤ (k : ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hmK))))
    rw [div_le_div_iff₀ hk_pos (by norm_num)]
    linarith [(div_le_iff₀ (by positivity : 0 < ε ^ 2)).mp hk_big]
  have hpoly_small : (2 * Real.exp 1 * (k : ℝ)) ^ ((d m : ℝ) / 2) ≤ (ε ^ 2 / 80) * (k : ℝ) ^ d m := by
    have hsplit : (2 * Real.exp 1 * (k : ℝ)) ^ ((d m : ℝ) / 2) =
        (2 * Real.exp 1 / (k : ℝ)) ^ ((d m : ℝ) / 2) * (k : ℝ) ^ d m := by
      rw [← Real.rpow_natCast (k : ℝ) (d m)]
      have hsub : (2 * Real.exp 1 * (k : ℝ)) = (2 * Real.exp 1 / (k : ℝ)) * ((k : ℝ) ^ (2 : ℝ)) := by
        rw [Real.rpow_two]; field_simp [hk_pos.ne']
      rw [hsub, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hk_pos.le]; congr 2; ring
    have hd_half : (1 : ℝ) ≤ (d m : ℝ) / 2 := by
      have hd2r : (2 : ℝ) ≤ (d m : ℝ) := by exact_mod_cast hd2 m
      linarith
    have hpow1 : (2 * Real.exp 1 / (k : ℝ)) ^ ((d m : ℝ) / 2) ≤ 2 * Real.exp 1 / (k : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_ge (by positivity) h2ek_le1 hd_half).trans_eq (Real.rpow_one _)
    exact hsplit ▸ mul_le_mul_of_nonneg_right (hpow1.trans h2ek_small) (by positivity)
  have hexp_neg : (2 * Real.exp 1 * (k : ℝ)) ^ ((d m : ℝ) / 2) - (ε ^ 2 / 40) * (k : ℝ) ^ d m <
      Real.log δ / Real.log 2 := by
    have hkd : (k : ℝ) ≤ (k : ℝ) ^ d m :=
      (pow_one _).symm.le.trans (pow_le_pow_right₀ (by exact_mod_cast hk_ge1) (by have := hd2 m; omega))
    have htail_k : (80 / ε ^ 2) * (1 - Real.log δ / Real.log 2) ≤ (k : ℝ) :=
      (le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hmK))))
    have hprod_ge : 1 - Real.log δ / Real.log 2 ≤ (ε ^ 2 / 80) * (k : ℝ) ^ d m := by
      calc 1 - Real.log δ / Real.log 2 = (ε ^ 2 / 80) * ((80 / ε ^ 2) * (1 - Real.log δ / Real.log 2)) := by
            field_simp [hε.ne']
        _ ≤ (ε ^ 2 / 80) * (k : ℝ) ^ d m := mul_le_mul_of_nonneg_left (htail_k.trans hkd) (by positivity)
    linarith
  have hfinal_lt : (2 : ℝ) ^ ((2 * Real.exp 1 * (k : ℝ)) ^ ((d m : ℝ) / 2) - (ε ^ 2 / 40) * (k : ℝ) ^ d m) < δ := by
    have hrhs : δ = (2 : ℝ) ^ (Real.log δ / Real.log 2) := by
      rw [Real.rpow_def_of_pos (by norm_num), mul_div_cancel₀ _ hlog2.ne', Real.exp_log hδ]
    exact hrhs ▸ Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp_neg
  exact hquant.trans_lt hfinal_lt

end RandomRankOneAndCorrelation

end PNP.BHHKK18SubspaceTensorProbCore

