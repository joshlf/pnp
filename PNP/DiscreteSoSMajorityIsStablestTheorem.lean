/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.Bobkov97DiscreteCubeIsoperimetryCore
import PNP.Borell1DHeatFlowAndStabilityCore

/-!
# Discrete and Sum-of-Squares Majority-is-Stablest & Quantitative Gaussian Stability
1. **SoS (`§1`):** `IsSoS`, `PseudoExpectation`, `aeval`, Cauchy–Schwarz, `dmn16_sos_cube_degree_le_bound`.
2. **DMN '16 (`§2`):** De–Mossel–Neeman (*STOC '13* `doi:10.1145/2488608.2488668`, *ToC* **12**(4)
   `doi:10.4086/toc.2016.v012a004`): `dmn16_fourier_sos_hypercontractivity_2_4`,
   `dmn16_discrete_majority_is_stablest`, `dmn16_sos_majority_is_stablest_certificate`.
3. **Robust Stability (`§3`):** Mossel–Neeman (*JEMS* **17**(2) `doi:10.4171/JEMS/507`) & Eldan
   (*Invent. Math.* **201**(2) `doi:10.1007/s00222-014-0556-6`): `gaussian_halfspace_saturates_borell`,
   `eldan15_symmetric_slab_witness`, `mn15_l1_halfspace_of_centroidDeficit`.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators

namespace PNP.DiscreteSoS
open PNP.Bobkov97 PNP.Borell1D PNP.MOO10HypercontractivityInvarianceCore
open PNP.MOO10LowInfluenceGaussianInvarianceCore PNP.MOO10NoiseStabilityInvarianceTheorem
private abbrev BN (n : ℕ) := Fin n → Bool
private abbrev RN (n : ℕ) := Fin n → ℝ
private abbrev MP (V : Type*) := MvPolynomial V ℝ
private abbrev MB (n : ℕ) := MvPolynomial (Fin n → Bool) ℝ
private abbrev Rn (m : ℕ) := Finset.range (m + 1)
private noncomputable abbrev cexI (r : ℝ) : ℂ := Complex.exp ((r : ℂ) * Complex.I)
local notation "MC" => MvPolynomial.C
local notation "gQ" => gaussianQuadrant
local notation "gIP" => gaussianIsoProfile
local notation "sGQ" => stdGaussianQuantile
local notation "ME" => MvPolynomial.eval
local notation "sGP" => stdGaussianPi
local notation "sGD" => stdGaussianPDF
local notation "nCh" => Nat.choose
local notation "fCn" => Fin.cons
local notation "rSq" => Real.sqrt
local notation "fUp" => Function.update
local notation "bQ" => bivQ
local notation "eB" => expectBool
local notation "nK" => noiseKernel
local notation "fC" => fourierCoeff
local notation "bVS" => boolVecToSign
local notation "sG" => stdGaussian
local notation "cG" => correlatedGaussian
local notation "tdA" => MvPolynomial.totalDegree_add
local notation "tdS" => MvPolynomial.totalDegree_sub
local notation "tdM" => MvPolynomial.totalDegree_mul
local notation "tdSm" => MvPolynomial.totalDegree_smul_le
local notation "tdP" => MvPolynomial.totalDegree_pow
local notation "tdFS" => MvPolynomial.totalDegree_finsetSum_le
local notation "sCg" => Finset.sum_congr rfl
local notation "sLe" => Finset.sum_le_sum
local notation "sNn" => Finset.sum_nonneg
local notation "mpF" => MvPolynomial.funext
local notation "fRg" => Finset.range
local notation "fUn" => Finset.univ
local notation "fAbS" => Finset.abs_sum_le_sum_abs
local notation "nLl" => mul_le_of_le_one_left
local notation "nLr" => mul_le_of_le_one_right
local notation "nKnn" => noiseKernel_nonneg
local notation "nK1" => sum_noiseKernel_eq_one
local notation "iInd" => MeasureTheory.integral_indicator
local notation "gQLj" => gaussianQuadrant_lipschitz_joint
local notation "hdSGQ" => hasDerivAt_stdGaussianQuantile
local notation "ePRad" => expectProd_rademacher_eq_expectBool
local notation "aLA" => add_le_add
local notation "mLM" => mul_le_mul
local notation "sCm" => Finset.sum_comm
local notation "pUS" => Fin.prod_univ_succ
local notation "rRVS" => rademacherRV_isStandard
local macro "mpS" : tactic =>
  `(tactic| (simp only [MvPolynomial.smul_eq_C_mul, map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_natCast,
    map_ofNat, MvPolynomial.eval_C]))
local macro "mpR" : tactic => `(tactic| (mpS; ring))
local macro "psv" : tactic => `(tactic| positivity)
private lemma smC {V} (a : ℝ) (P : MP V) : a • P = MC a * P := by simp only [MvPolynomial.smul_eq_C_mul]
private lemma chMul2 {V} : (MC (1 / 2 : ℝ) : MP V) * 2 = 1 := by rw [← map_ofNat (MC : ℝ →+* _) 2, ← map_mul]; norm_num
private lemma sumEqU {α M} [Fintype α] [AddCommMonoid M] (a : α) (f : α → M) (h : ∀ b, b ≠ a → f b = 0) :
    ∑ b, f b = f a := Finset.sum_eq_single a (fun b _ => h b) fun ha => absurd (Finset.mem_univ a) ha
private lemma sumSub {α M} [Fintype α] [Subsingleton α] [AddCommMonoid M] (a : α) (f : α → M) : ∑ b, f b = f a :=
  sumEqU a f fun _ hb => absurd (Subsingleton.elim _ a) hb
private lemma mlL {a b c : ℝ} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := mul_le_mul_of_nonneg_left h hc
private lemma mlR {a b c : ℝ} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := mul_le_mul_of_nonneg_right h hc
private lemma dlR {a b c : ℝ} (h : a ≤ b) (hc : 0 ≤ c) : a / c ≤ b / c := div_le_div_of_nonneg_right h hc
private lemma nmL (k : ℕ) {a b : ℕ} (h : a ≤ b) : k * a ≤ k * b := Nat.mul_le_mul_left k h
private lemma nAL {a b c d : ℕ} (h₁ : a ≤ b) (h₂ : c ≤ d) : a + c ≤ b + d := Nat.add_le_add h₁ h₂
private lemma mNn {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := mul_nonneg ha hb
private lemma adNn {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := add_nonneg ha hb
private lemma sqNn (a : ℝ) : 0 ≤ a ^ 2 := sq_nonneg a
private lemma rSq2 {x : ℝ} (h : 0 ≤ x) : Real.sqrt x ^ 2 = x := Real.sq_sqrt h
private lemma mUn {α} [Fintype α] (a : α) : a ∈ Finset.univ := Finset.mem_univ a
private lemma mRn {m i : ℕ} (h : i ∈ Rn m) : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 h)
private lemma aNn (x : ℝ) : 0 ≤ |x| := abs_nonneg x
private lemma aOn {x : ℝ} (hx : 0 ≤ x) : |x| = x := abs_of_nonneg hx
private lemma sAdd {α β} [AddCommMonoid β] {s : Finset α} {f g : α → β} :
    ∑ x ∈ s, (f x + g x) = ∑ x ∈ s, f x + ∑ x ∈ s, g x := Finset.sum_add_distrib
private lemma sSub {α β} [AddCommGroup β] {s : Finset α} {f g : α → β} :
    ∑ x ∈ s, (f x - g x) = ∑ x ∈ s, f x - ∑ x ∈ s, g x := Finset.sum_sub_distrib f g
private lemma mSum {α β} [NonUnitalNonAssocSemiring β] {s : Finset α} {f : α → β} {a : β} :
    a * ∑ x ∈ s, f x = ∑ x ∈ s, a * f x := Finset.mul_sum s f a
private lemma sMul {α β} [NonUnitalNonAssocSemiring β] {s : Finset α} {f : α → β} {a : β} :
    (∑ x ∈ s, f x) * a = ∑ x ∈ s, f x * a := Finset.sum_mul s f a
private lemma smSum {α R M} [AddCommMonoid M] [DistribSMul R M] {s : Finset α} {r : R} {f : α → M} :
    r • ∑ x ∈ s, f x = ∑ x ∈ s, r • f x := Finset.smul_sum
private lemma eC {V} {x : V → ℝ} {a : ℝ} : ME x (MC a) = a := by simp
private lemma sRS {G} [AddCommMonoid G] {f : ℕ → G} (n) : ∑ i ∈ fRg (n + 1), f i = ∑ i ∈ fRg n, f i + f n :=
  Finset.sum_range_succ f n
private lemma ltL {a b c : ℝ} (h : a < b) (hle : b ≤ c) : a < c := lt_of_lt_of_le h hle
private lemma ltR {a b c : ℝ} (hle : a ≤ b) (h : b < c) : a < c := lt_of_le_of_lt hle h
private lemma cardB (n : ℕ) : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
private lemma mvtAt {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hd : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t) :
    ∃ c ∈ Set.Ioo a b, f' c = (f b - f a) / (b - a) :=
  exists_hasDerivAt_eq_slope f f' hab (fun t ht => (hd t ht).continuousAt.continuousWithinAt) fun t ht =>
    hd t ⟨ht.1.le, ht.2.le⟩
private lemma pos1s {ρ : ℝ} (h : |ρ| < 1) : 0 < 1 - ρ ^ 2 := one_sub_sq_pos_of_abs_lt_one h
section PseudoExpectationAlgebra
/-- `IsSoS V d P`: `P = ∑ j, (q j)^2` with `2 * (q j).totalDegree ≤ d` for all `j`. -/
def IsSoS (V : Type*) (d : ℕ) (P : MvPolynomial V ℝ) : Prop :=
  ∃ (m : ℕ) (q : Fin m → MP V), (∀ j, 2 * (q j).totalDegree ≤ d) ∧ P = ∑ j, q j ^ 2
/-- Zero is a degree-`≤ d` Sum-of-Squares polynomial. -/
lemma isSoS_zero (V : Type*) (d : ℕ) : IsSoS V d 0 := ⟨0, Fin.elim0, fun j => Fin.elim0 j, by simp⟩
/-- Any square `Q^2` with `2 * Q.totalDegree ≤ d` is in `IsSoS V d`. -/
lemma isSoS_sq {V : Type*} {d : ℕ} {Q : MvPolynomial V ℝ} (hQ : 2 * Q.totalDegree ≤ d) : IsSoS V d (Q ^ 2) :=
  ⟨1, fun _ => Q, fun _ => hQ, by simp⟩
/-- A nonnegative constant `C c` (`0 ≤ c`) is in `IsSoS V d`. -/
lemma isSoS_C {V : Type*} (d : ℕ) {c : ℝ} (hc : 0 ≤ c) : IsSoS V d (MvPolynomial.C c) :=
  ⟨1, fun _ => MC (rSq c), fun _ => by simp, by simp [← map_pow, rSq2 hc]⟩
/-- Monotonicity of `IsSoS` in the degree bound `d`. -/
lemma isSoS_mono {V : Type*} {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {P : MvPolynomial V ℝ} (hP : IsSoS V d₁ P) : IsSoS V d₂ P :=
  let ⟨m, q, hdeg, eq⟩ := hP; ⟨m, q, fun j => (hdeg j).trans hd, eq⟩
/-- Sums of `IsSoS V d` polynomials stay in `IsSoS V d`. -/
lemma isSoS_add {V : Type*} {d : ℕ} {P Q : MvPolynomial V ℝ} (hP : IsSoS V d P) (hQ : IsSoS V d Q) : IsSoS V d
  (P + Q) := by
  obtain ⟨m₁, q₁, hd₁, rfl⟩ := hP; obtain ⟨m₂, q₂, hd₂, rfl⟩ := hQ
  refine ⟨m₁ + m₂, Fin.addCases q₁ q₂, fun j => ?_, by rw [Fin.sum_univ_add]; simp [Fin.addCases]⟩
  induction j using Fin.addCases with | left i => simpa using hd₁ i | right i => simpa using hd₂ i
/-- Scaling by a nonnegative real scalar `c ≥ 0` preserves `IsSoS V d`. -/
lemma isSoS_smul {V : Type*} {d : ℕ} {c : ℝ} (hc : 0 ≤ c) {P : MvPolynomial V ℝ} (hP : IsSoS V d P) : IsSoS V d
  (c • P) := by
  obtain ⟨m, q, hd, rfl⟩ := hP; refine ⟨m, fun j => rSq c • q j, fun j => (nmL 2 (tdSm _ _)).trans (hd j), ?_⟩
  rw [smSum]; refine sCg fun j _ => ?_; simp only [smC]; rw [mul_pow, ← map_pow, rSq2 hc]
/-- Finite sums of `IsSoS V d` polynomials remain in `IsSoS V d`. -/
lemma isSoS_finsetSum {V ι : Type*} {d : ℕ} (s : Finset ι) {F : ι → MvPolynomial V ℝ} (hF : ∀ i ∈ s,
  IsSoS V d (F i)) : IsSoS V d (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isSoS_zero V d
  | insert a s ha ih => rw [Finset.sum_insert ha]; exact isSoS_add (hF a (Finset.mem_insert_self a s)) (ih fun i hi =>
    hF i (Finset.mem_insert_of_mem hi))
/-- Products of SoS polynomials add their degree bounds. -/
lemma isSoS_mul {V : Type*} {d₁ d₂ : ℕ} {P Q : MvPolynomial V ℝ} (hP : IsSoS V d₁ P) (hQ : IsSoS V d₂ Q) : IsSoS V
  (d₁ + d₂) (P * Q) := by
  obtain ⟨m₁, q₁, hd₁, rfl⟩ := hP; obtain ⟨m₂, q₂, hd₂, rfl⟩ := hQ; rw [sMul]; refine isSoS_finsetSum fUn fun i _ => ?_
  rw [mSum]; refine isSoS_finsetSum fUn fun j _ => ?_; rw [← mul_pow];
  exact isSoS_sq ((nmL 2 (tdM _ _)).trans (by rw [mul_add]; exact aLA (hd₁ i) (hd₂ j)))
/-- Degree bound under multivariate substitution `MvPolynomial.aeval g`. -/
lemma totalDegree_aeval_le {W V : Type*} (g : W → MP V) (k : ℕ) (hg : ∀ w, (g w).totalDegree ≤ k)
    (P : MP W) : (MvPolynomial.aeval g P).totalDegree ≤ k * P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine tdFS fun s hs => ?_; rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
  refine (tdM _ _).trans ?_; rw [MvPolynomial.totalDegree_C, zero_add, map_finsuppProd]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ((sLe fun w _ =>
    ?_).trans ((by rw [← mSum]; exact nmL k (MvPolynomial.le_totalDegree hs))))
  dsimp only; rw [map_pow, MvPolynomial.aeval_X]; exact (tdP _ _).trans ((nmL (s w) (hg w)).trans_eq (mul_comm _ _))
/-- `IsSoS` pulls back cleanly along any bounded-degree substitution `MvPolynomial.aeval g`. -/
lemma isSoS_aeval {W V : Type*} {d k : ℕ} (g : W → MvPolynomial V ℝ)
    (hg : ∀ w, (g w).totalDegree ≤ k) {P : MvPolynomial W ℝ} (hP : IsSoS W d P) :
    IsSoS V (k * d) (MvPolynomial.aeval g P) := by
  obtain ⟨m, q, hd, rfl⟩ := hP; refine ⟨m, fun j => MvPolynomial.aeval g (q j), fun j => ?_, by simp⟩
  have h1 := nmL 2 (totalDegree_aeval_le g k hg (q j))
  calc 2 * (MvPolynomial.aeval g (q j)).totalDegree ≤ 2 * (k * (q j).totalDegree) := h1
    _ = k * (2 * (q j).totalDegree) := by ring
    _ ≤ k * d := nmL k (hd j)
/-- Degree-`D` `ℝ`-linear pseudoexpectation normalized at `1` and nonnegative on degree-`≤ D/2` squares. -/
structure PseudoExpectation (V : Type*) (D : ℕ) where
  -- Underlying `ℝ`-linear functional on polynomials.
  val : MvPolynomial V ℝ → ℝ
  -- Additivity `𝔼̃[P + Q] = 𝔼̃[P] + 𝔼̃[Q]`.
  map_add : ∀ P Q, val (P + Q) = val P + val Q
  -- Scalar homogeneity `𝔼̃[c • P] = c * 𝔼̃[P]`.
  map_smul : ∀ (c : ℝ) P, val (c • P) = c * val P
  -- Normalization `𝔼̃[1] = 1`.
  map_one : val 1 = 1
  -- Positivity on bounded-degree squares `2 * deg(Q) ≤ D → 0 ≤ 𝔼̃[Q²]`.
  nonneg_sq : ∀ Q : MvPolynomial V ℝ, 2 * Q.totalDegree ≤ D → 0 ≤ val (Q ^ 2)
namespace PseudoExpectation
/-- Zero preservation `𝔼̃[0] = 0`. -/
@[simp] lemma map_zero {V : Type*} {D : ℕ} (PE : PseudoExpectation V D) : PE.val 0 = 0 := by
  have h := PE.map_smul 0 0; simpa using h
/-- Negation preservation `𝔼̃[-P] = -𝔼̃[P]`. -/
@[simp] lemma map_neg {V : Type*} {D : ℕ} (PE : PseudoExpectation V D) (P : MvPolynomial V ℝ) :
    PE.val (-P) = -PE.val P := by have h := PE.map_smul (-1) P; simpa using h
/-- Subtraction preservation `𝔼̃[P - Q] = 𝔼̃[P] - 𝔼̃[Q]`. -/
lemma map_sub {V : Type*} {D : ℕ} (PE : PseudoExpectation V D) (P Q : MvPolynomial V ℝ) :
    PE.val (P - Q) = PE.val P - PE.val Q := by rw [sub_eq_add_neg, PE.map_add, PE.map_neg]; ring
/-- Evaluation on constant polynomials `𝔼̃[C c] = c`. -/
@[simp] lemma map_C {V : Type*} {D : ℕ} (PE : PseudoExpectation V D) (c : ℝ) : PE.val (MvPolynomial.C c) = c := by
  rw [← mul_one (MC c), ← smC, PE.map_smul, PE.map_one, mul_one]
/-- Linearity over finite sums. -/
lemma map_finsetSum {V ι : Type*} {D : ℕ} (PE : PseudoExpectation V D) (s : Finset ι)
    (F : ι → MvPolynomial V ℝ) : PE.val (∑ i ∈ s, F i) = ∑ i ∈ s, PE.val (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert a s ha ih => rw [Finset.sum_insert ha, PE.map_add, ih, Finset.sum_insert ha]
/-- Nonnegativity of any degree-`≤ D` pseudoexpectation on `IsSoS V D` polynomials. -/
lemma nonneg_isSoS {V : Type*} {D : ℕ} (PE : PseudoExpectation V D) {P : MvPolynomial V ℝ}
    (hP : IsSoS V D P) : 0 ≤ PE.val P := by
  obtain ⟨m, q, hd, rfl⟩ := hP; rw [PE.map_finsetSum]; exact sNn fun j _ => PE.nonneg_sq (q j) (hd j)
/-- Monotonicity under SoS differences: `Q - P ∈ IsSoS V D → 𝔼̃[P] ≤ 𝔼̃[Q]`. -/
lemma le_of_isSoS {V : Type*} {D : ℕ} (PE : PseudoExpectation V D) {P Q : MvPolynomial V ℝ}
    (h : IsSoS V D (Q - P)) : PE.val P ≤ PE.val Q := by have hnn := PE.nonneg_isSoS h; rw [PE.map_sub] at hnn; linarith
/-- Pseudoexpectation Cauchy–Schwarz: `𝔼̃[PQ]² ≤ 𝔼̃[P²] 𝔼̃[Q²]` for `2 deg P, 2 deg Q ≤ D`. -/
theorem pseudoExpect_cauchy_schwarz {V : Type*} {D : ℕ} (PE : PseudoExpectation V D) {P Q : MP V}
    (hP : 2 * P.totalDegree ≤ D) (hQ : 2 * Q.totalDegree ≤ D) : PE.val (P * Q) ^ 2 ≤ PE.val (P ^ 2) *
      PE.val (Q ^ 2) := by
  let a := PE.val (Q ^ 2); let b := PE.val (P * Q); let c := PE.val (P ^ 2); have ha0 : 0 ≤ a := PE.nonneg_sq Q hQ
  have hquad : ∀ t : ℝ, 0 ≤ c - 2 * t * b + t ^ 2 * a := fun t => by
    have hnn := PE.nonneg_sq (P - t • Q) ((nmL 2 (tdS _ _)).trans
      (by rw [mul_max_of_nonneg _ _ (by omega)]; exact max_le hP ((nmL 2 (tdSm _ _)).trans hQ)))
    rw [show (P - t • Q) ^ 2 = P ^ 2 - (2 * t) • (P * Q) + (t ^ 2) • (Q ^ 2) by mpR, PE.map_add, PE.map_sub,
      PE.map_smul, PE.map_smul] at hnn; linarith
  rcases eq_or_lt_of_le ha0 with ha_zero | ha_pos
  · by_cases hb_zero : b = 0; { dsimp [a, b, c] at ha_zero hb_zero ⊢; rw [hb_zero, ← ha_zero]; norm_num }
    · have ht := hquad ((c + 1) / (2 * b)); rw [show c - 2 * ((c + 1) / (2 * b)) * b + ((c + 1) / (2 * b)) ^ 2 * a = -1
      by rw [← ha_zero]; field_simp [hb_zero]; ring] at ht; linarith
  · have hmul := mNn (hquad (b / a)) ha_pos.le; rw [show (c - 2 * (b / a) * b + (b / a) ^ 2 * a) * a = c * a - b ^ 2 by
      field_simp [ha_pos.ne']; ring] at hmul; linarith
/-- Any actual point evaluation `x : V → ℝ` defines a genuine `PseudoExpectation` at every degree. -/
noncomputable def evalPE {V : Type*} (D : ℕ) (x : V → ℝ) : PseudoExpectation V D :=
  { val := fun P => ME x P, map_add := fun P Q => _root_.map_add (ME x) P Q,
    map_smul := fun c P => by rw [smC, _root_.map_mul, eC], map_one := _root_.map_one (ME x),
    nonneg_sq := fun Q _ => by rw [map_pow]; exact sqNn _ }
/-- Pullback of a pseudoexpectation along a bounded-degree substitution `MvPolynomial.aeval g`. -/
noncomputable def pullback {V W : Type*} {D : ℕ} (PE : PseudoExpectation V D) (g : W → MP V) (k D' : ℕ)
    (hg : ∀ w, (g w).totalDegree ≤ k) (hD : k * D' ≤ D) : PseudoExpectation W D' :=
  { val := fun P => PE.val (MvPolynomial.aeval g P)
    map_add := fun P Q => (congrArg PE.val (_root_.map_add (MvPolynomial.aeval g) P Q)).trans (PE.map_add _ _)
    map_smul := fun c P => by
      rw [Algebra.smul_def, _root_.map_mul, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq, ← smC, PE.map_smul]
    map_one := (congrArg PE.val (_root_.map_one (MvPolynomial.aeval g))).trans PE.map_one
    nonneg_sq := fun Q hQ => by
      rw [map_pow]; exact PE.nonneg_sq _ (Nat.le_trans ((nmL 2 (totalDegree_aeval_le g k hg Q)).trans
        ((by ring : 2 * (k * Q.totalDegree) = k * (2 * Q.totalDegree)) ▸ nmL k hQ)) hD) }
local notation "PEp" => PseudoExpectation
private lemma mAd {V} {D : ℕ} (PE : PEp V D) (P Q : MP V) : PE.val (P + Q) = PE.val P + PE.val Q := PE.map_add P Q
private lemma mSb {V} {D : ℕ} (PE : PEp V D) (P Q : MP V) : PE.val (P - Q) = PE.val P - PE.val Q := PE.map_sub P Q
private lemma mSm {V} {D : ℕ} (PE : PEp V D) (c : ℝ) (P : MP V) : PE.val (c • P) = c * PE.val P := PE.map_smul c P
private lemma mFS {V ι} {D : ℕ} (PE : PEp V D) (s : Finset ι) (F : ι → MP V) : PE.val (∑ i ∈ s, F i) = ∑ i ∈ s,
  PE.val (F i) := PE.map_finsetSum s F
private lemma nSoS {V} {D : ℕ} (PE : PEp V D) {P : MP V} (h : IsSoS V D P) : 0 ≤ PE.val P := PE.nonneg_isSoS h
end PseudoExpectation
/-- Degree-`4` SoS quartic-to-tail identity over `1 - (L + H)² ≥ 0`. -/
lemma dmn16_sos_cube_degree_le_bound {V : Type*} (L H : MP V) (d₀ : ℕ) (hL : L.totalDegree ≤ d₀)
  (hH : H.totalDegree ≤ d₀) :
    IsSoS V (4 * d₀) (4 • L ^ 4 + 4 • H ^ 2 - (L + H) ^ 4 - (4 : ℝ) • ((1 - (L + H) ^ 2) * H ^ 2)) := by
  let δ := L + H; let s2 := rSq 2; let t := 1 / s2; have hδ : δ.totalDegree ≤ d₀ := (tdA L H).trans (max_le hL hH)
  have hdeg1 : 2 * (δ * (L - H)).totalDegree ≤ 4 * d₀ := by
    have := (tdM δ (L - H)).trans (nAL hδ ((tdS L H).trans (max_le hL hH))); omega
  have hdeg2 : 2 * (t • δ ^ 2 - s2 • L ^ 2).totalDegree ≤ 4 * d₀ := by
    have := (tdS (t • δ ^ 2) (s2 • L ^ 2)).trans (max_le ((tdSm _ _).trans ((tdP δ 2).trans (nmL 2 hδ)))
      ((tdSm _ _).trans ((tdP L 2).trans (nmL 2 hL)))); omega
  have hid : (4 • L ^ 4 + 4 • H ^ 2 - δ ^ 4 - (4 : ℝ) • ((1 - δ ^ 2) * H ^ 2)) = (2 : ℝ) • (δ * (L - H)) ^ 2 +
    (2 : ℝ) • (t • δ ^ 2 - s2 • L ^ 2) ^ 2 := by
    have hs2 : s2 ^ 2 = (2 : ℝ) := rSq2 (by norm_num);
    have hinv : t ^ 2 = (1 / 2 : ℝ) := (by dsimp [t]; rw [div_pow, one_pow, hs2])
    have hcr : t * s2 = (1 : ℝ) := one_div_mul_cancel (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
    simp only [smC]; rw [show MC (2 : ℝ) * (MC t * δ ^ 2 - MC s2 * L ^ 2) ^ 2 = MC (2 * t ^ 2) * δ ^ 4 - MC
      (4 * (t * s2)) * (δ ^ 2 * L ^ 2) + MC (2 * s2 ^ 2) * L ^ 4 by
      simp only [map_mul, map_pow, map_ofNat]; ring, hinv, hcr, hs2]; norm_num; simp only [map_ofNat]; dsimp [δ]; ring
  rw [hid]; exact isSoS_add (isSoS_smul (by norm_num) (isSoS_sq hdeg1)) (isSoS_smul (by norm_num) (isSoS_sq hdeg2))
end PseudoExpectationAlgebra
local notation "PEp" => PseudoExpectation
local notation "sFS" => isSoS_finsetSum
section DMN16DiscreteSoS
/-! ## Section 2: `DMN '13/'16` SoS Hypercontractivity, Discrete Majority-is-Stablest, & `O(1)`-SoS Certificate -/
/-- Boolean sign factor `(-1)^{b}` as a real scalar (`false ↦ 1`, `true ↦ -1`). -/
def boolSgn (b : Bool) : ℝ := if b then -1 else 1
/-- Sign factor at `false`. -/
@[simp] lemma boolSgn_false : boolSgn false = 1 := rfl
/-- Sign factor at `true`. -/
@[simp] lemma boolSgn_true : boolSgn true = -1 := rfl
/-- Sign factor squares to `1`. -/
lemma boolSgn_mul_self (b : Bool) : boolSgn b * boolSgn b = 1 := by cases b <;> simp
/-- Hamming weight `|{i | s i = true}|` of `s : Fin n → Bool`. -/
def boolWt {n : ℕ} (s : Fin n → Bool) : ℕ := ∑ i : Fin n, if s i then 1 else 0
local notation "bW" => boolWt
/-- Walsh character `χ_s(x) = ∏_i (-1)^{s_i ∧ x_i}` on `Fin n → Bool`. -/
def boolChi {n : ℕ} (s x : Fin n → Bool) : ℝ := ∏ i : Fin n, boolSgn (s i && x i)
/-- Hamming weight decomposition under `Fin.cons`. -/
lemma boolWt_cons {n : ℕ} (a : Bool) (s : Fin n → Bool) :
    boolWt (Fin.cons a s : Fin (n + 1) → Bool) = (if a then 1 else 0) + boolWt s := by
  simp only [boolWt, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
/-- Walsh character decomposition under `Fin.cons`. -/
lemma boolChi_cons {n : ℕ} (a b : Bool) (s y : Fin n → Bool) :
    boolChi (Fin.cons a s : Fin (n + 1) → Bool) (Fin.cons b y) = boolSgn (a && b) * boolChi s y := by
  simp [boolChi, Fin.prod_univ_succ]
/-- Orthogonality of Walsh characters on `{0, 1}ⁿ`. -/
lemma boolChi_orthogonal {n : ℕ} (s t : Fin n → Bool) :
    ∑ x : Fin n → Bool, boolChi s x * boolChi t x = if s = t then (2 : ℝ) ^ n else 0 := by
  have h1 : ∀ x : BN n, boolChi s x * boolChi t x = ∏ i, boolSgn (s i && x i) * boolSgn (t i && x i) := fun x => by
    unfold boolChi; rw [← Finset.prod_mul_distrib]
  simp_rw [h1, ← Fintype.prod_sum (fun i (b : Bool) => boolSgn (s i && b) * boolSgn (t i && b))]
  have hcoord : ∀ i : Fin n, (∑ b : Bool, boolSgn (s i && b) * boolSgn (t i && b)) = if s i = t i then (2 : ℝ) else 0 :=
    fun i => by (cases s i <;> cases t i <;> simp); all_goals norm_num
  simp_rw [hcoord]; by_cases hst : s = t; subst hst; simp [Fintype.card_fin]
  simp only [hst, ↓reduceIte]; obtain ⟨i, hi⟩ : ∃ i, s i ≠ t i := (by by_contra h; push Not at h; exact hst (funext h))
  exact Finset.prod_eq_zero (mUn i) (by simp [hi])
private def boolConsEq (n : ℕ) : Bool × (BN n) ≃ (BN (n + 1)) :=
  { toFun := fun p => fCn p.1 p.2, invFun := fun x => (x 0, fun j => x j.succ),
    left_inv := fun p => by ext <;> simp, right_inv := fun x => by ext i; cases i using Fin.cases <;> simp }
/-- Split sum over `Fin (n + 1) → Bool` by head bit. -/
lemma sum_boolCons {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) : ∑ x : Fin (n + 1) → Bool, f x =
    (∑ y : Fin n → Bool, f (Fin.cons false y)) + ∑ y : Fin n → Bool, f (Fin.cons true y) := by
  rw [← Equiv.sum_comp (boolConsEq n), Fintype.sum_prod_type, Fintype.sum_bool]; simp [boolConsEq, add_comm]
/-- Split polynomial sum over `Fin (n + 1) → Bool` by head bit. -/
lemma sum_boolCons_poly {V : Type*} {n : ℕ} (f : (Fin (n + 1) → Bool) → MP V) : ∑ x : Fin (n + 1) → Bool, f x =
    (∑ y : Fin n → Bool, f (Fin.cons false y)) + ∑ y : Fin n → Bool, f (Fin.cons true y) := by
  rw [← Equiv.sum_comp (boolConsEq n), Fintype.sum_prod_type, Fintype.sum_bool]; simp [boolConsEq, add_comm]
/-- Symbolic Fourier noise polynomial `T_ρ A (x) = ∑_s ρ^{|s|} χ_s(x) A_s` in `MvPolynomial V ℝ`. -/
noncomputable def noisePolyV {V : Type*} (n : ℕ) (ρ : ℝ)
    (A : (Fin n → Bool) → MvPolynomial V ℝ) (x : Fin n → Bool) : MvPolynomial V ℝ :=
  ∑ s : BN n, (ρ ^ bW s * boolChi s x) • A s
local notation "nPV" => noisePolyV
/-- Noise operator preserves degree bounds in `MvPolynomial V ℝ`. -/
lemma totalDegree_noisePolyV_le {V : Type*} (n : ℕ) (ρ : ℝ)
    {A : (Fin n → Bool) → MvPolynomial V ℝ} {d₀ : ℕ} (hA : ∀ s, (A s).totalDegree ≤ d₀)
    (x : Fin n → Bool) : (noisePolyV n ρ A x).totalDegree ≤ d₀ := by
  refine tdFS fun s _ => ?_; exact (tdSm _ _).trans (hA s)
/-- Inductive decomposition of `noisePolyV` along head coordinate. -/
lemma noisePolyV_cons {V : Type*} (n : ℕ) (ρ : ℝ)
    (A : (Fin (n + 1) → Bool) → MvPolynomial V ℝ) (b : Bool) (y : Fin n → Bool) :
    noisePolyV (n + 1) ρ A (Fin.cons b y) = noisePolyV n ρ (fun s => A (Fin.cons false s)) y +
        (boolSgn b * ρ) • noisePolyV n ρ (fun s => A (Fin.cons true s)) y := by
  unfold noisePolyV; rw [sum_boolCons_poly]; congr 1
  · refine sCg fun s _ => ?_; simp [boolWt_cons, boolChi_cons]
  · rw [smSum]; refine sCg fun s _ => ?_; rw [boolWt_cons, boolChi_cons, smul_smul]
    simp only [↓reduceIte, pow_add, pow_one, Bool.true_and]; ring_nf
private lemma hcExpPt {V : Type*} {ρ : ℝ} (hρ2 : ρ ^ 2 = 1 / 3) (u₀ u₁ v₀ v₁ : MP V) :
    (u₀ + MC ρ * u₁) ^ 2 * (v₀ + MC ρ * v₁) ^ 2 + (u₀ - MC ρ * u₁) ^ 2 * (v₀ - MC ρ * v₁) ^ 2 =
    (2 : ℝ) • (u₀ ^ 2 * v₀ ^ 2) + (2 / 3 : ℝ) • (u₀ ^ 2 * v₁ ^ 2 + u₁ ^ 2 * v₀ ^ 2) + (2 / 9 : ℝ) • (u₁ ^ 2 * v₁ ^ 2) +
      (8 / 3 : ℝ) • (u₀ * u₁ * v₀ * v₁) :=
  mpF fun v => by
    have h4 : ρ ^ 4 = 1 / 9 := (by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hρ2]; norm_num)
    let a₀ := ME v u₀; let a₁ := ME v u₁; let b₀ := ME v v₀; let b₁ := ME v v₁; mpS
    rw [show (a₀ + ρ * a₁) ^ 2 * (b₀ + ρ * b₁) ^ 2 + (a₀ - ρ * a₁) ^ 2 * (b₀ - ρ * b₁) ^ 2 =
      2 * (a₀ ^ 2 * b₀ ^ 2) + 2 * ρ ^ 2 * (a₀ ^ 2 * b₁ ^ 2 + a₁ ^ 2 * b₀ ^ 2) + 2 * ρ ^ 4 * (a₁ ^ 2 * b₁ ^ 2) + 8 *
        ρ ^ 2 * (a₀ * a₁ * b₀ * b₁) by ring, hρ2, h4]; ring
/-- **DMN '16 Degree-4 SoS `(2, 4)`-Hypercontractivity** over degree-`≤ d₀` indeterminates `A, B`. -/
theorem dmn16_fourier_sos_hypercontractivity_2_4 {V : Type*} : ∀ (n d₀ : ℕ) (A B : (Fin n → Bool) → MP V),
      (∀ s, (A s).totalDegree ≤ d₀) → (∀ s, (B s).totalDegree ≤ d₀) → IsSoS V (4 * d₀)
        ((∑ s : Fin n → Bool, A s ^ 2) * (∑ s : Fin n → Bool, B s ^ 2) - (2⁻¹ ^ n : ℝ) • ∑ x : Fin n → Bool,
            noisePolyV n (1 / Real.sqrt 3) A x ^ 2 * noisePolyV n (1 / Real.sqrt 3) B x ^ 2)
  | 0, d₀, A, B, _, _ => by
    let z : BN 0 := Fin.elim0; have hn : ∀ C : (BN 0) → MP V, nPV 0 (1 / rSq 3) C z = C z := fun C => by
      unfold noisePolyV; rw [sumSub z]; simp [boolWt, boolChi]
    rw [sumSub z, sumSub z, sumSub z, hn A, hn B]; simp; exact isSoS_zero V (4 * d₀)
  | n + 1, d₀, A, B, hA, hB => by
    let ρ := 1 / rSq 3; let H := @noisePolyV V (n + 1) ρ; let p2 : ℝ := 2⁻¹ ^ n
    let A₀ := fun s => A (fCn false s); let A₁ := fun s => A (fCn true s); let B₀ := fun s => B (fCn false s);
    let B₁ := fun s => B (fCn true s)
    let U₀ := nPV n ρ A₀; let U₁ := nPV n ρ A₁; let V₀ := nPV n ρ B₀; let V₁ := nPV n ρ B₁
    let S (C : (BN n) → MP V) := ∑ s, C s ^ 2; let P (X Y : (BN n) → MP V) := p2 • ∑ y, X y ^ 2 * Y y ^ 2
    have hρ2 : ρ ^ 2 = 1 / 3 := (by dsimp [ρ]; rw [div_pow, one_pow, rSq2 (by norm_num)]); have hexp_pt : ∀ y : BN n,
      H A (fCn false y) ^ 2 * H B (fCn false y) ^ 2 + H A (fCn true y) ^ 2 * H B (fCn true y) ^ 2 =
        (2 : ℝ) • (U₀ y ^ 2 * V₀ y ^ 2) + (2 / 3 : ℝ) • (U₀ y ^ 2 * V₁ y ^ 2 + U₁ y ^ 2 * V₀ y ^ 2) +
          (2 / 9 : ℝ) • (U₁ y ^ 2 * V₁ y ^ 2) + (8 / 3 : ℝ) • (U₀ y * U₁ y * V₀ y * V₁ y) := fun y => by
      dsimp [H]; simp only [noisePolyV_cons, boolSgn_false, boolSgn_true, one_mul, neg_one_mul]
      have hsm (c : ℝ) (x y : MP V) : x + c • y = x + MC c * y := by simp [smC]
      have hsn (c : ℝ) (x y : MP V) : x + (-c) • y = x - MC c * y := by simp [smC, sub_eq_add_neg]
      rw [hsn ρ (U₀ y) (U₁ y), hsn ρ (V₀ y) (V₁ y), hsm ρ (U₀ y) (U₁ y), hsm ρ (V₀ y) (V₁ y)];
      exact hcExpPt hρ2 (U₀ y) (U₁ y) (V₀ y) (V₁ y)
    have hLHS1 : (∑ s : BN (n + 1), A s ^ 2) * (∑ s : BN (n + 1),
      B s ^ 2) = S A₀ * S B₀ + S A₀ * S B₁ + S A₁ * S B₀ + S A₁ * S B₁ := by
      rw [sum_boolCons_poly (fun s => A s ^ 2), sum_boolCons_poly (fun s => B s ^ 2)]; dsimp only [S, A₀, A₁, B₀, B₁];
      ring
    have hLHS2 : (2⁻¹ ^ (n + 1) : ℝ) • ∑ x : BN (n + 1), H A x ^ 2 * H B x ^ 2 =
        P U₀ V₀ + (p2 / 3) • ∑ y, U₀ y ^ 2 * V₁ y ^ 2 + (p2 / 3) • ∑ y, U₁ y ^ 2 * V₀ y ^ 2 + (p2 / 9) • ∑ y,
          U₁ y ^ 2 * V₁ y ^ 2 + (4 / 3 * p2) • ∑ y, U₀ y * U₁ y * V₀ y * V₁ y := by
      rw [sum_boolCons_poly (fun x => H A x ^ 2 * H B x ^ 2),
        show (∑ y, H A (fCn false y) ^ 2 * H B (fCn false y) ^ 2) + ∑ y, H A (fCn true y) ^ 2 * H B (fCn true y) ^ 2 =
          ∑ y, (H A (fCn false y) ^ 2 * H B (fCn false y) ^ 2 + H A (fCn true y) ^ 2 * H B
            (fCn true y) ^ 2) from sAdd.symm, sCg fun y _ => hexp_pt y]
      dsimp only [P, p2]; simp only [smul_add, sAdd, ← smSum, smul_smul];
      exact mpF fun _ => by simp only [map_add, map_mul, smC, eC, pow_succ']; ring
    have h_tail : ((2 / 3 : ℝ) * p2) • ∑ y : BN n, (U₀ y * V₁ y - U₁ y * V₀ y) ^ 2 =
        ((2 / 3 : ℝ) * p2) • ∑ y, U₀ y ^ 2 * V₁ y ^ 2 + ((2 / 3 : ℝ) * p2) • ∑ y,
          U₁ y ^ 2 * V₀ y ^ 2 - (4 / 3 * p2) • ∑ y, U₀ y * U₁ y * V₀ y * V₁ y := by
      rw [show ∑ y, (U₀ y * V₁ y - U₁ y * V₀ y) ^ 2 = ∑ y,
        (U₀ y ^ 2 * V₁ y ^ 2 + U₁ y ^ 2 * V₀ y ^ 2 - (2 : ℝ) • (U₀ y * U₁ y * V₀ y * V₁ y)) from sCg fun _ _ =>
        mpF fun _ => by mpR]
      simp only [sAdd, sSub, ← smSum, smul_add, smul_sub, smul_smul]; exact mpF fun _ => by mpR
    have hsplit : (∑ s : BN (n + 1), A s ^ 2) * (∑ s : BN (n + 1), B s ^ 2) - (2⁻¹ ^ (n + 1) : ℝ) • ∑ x : BN (n + 1),
      H A x ^ 2 * H B x ^ 2 =
        (S A₀ * S B₀ - P U₀ V₀) + (S A₀ * S B₁ - P U₀ V₁) + (S A₁ * S B₀ - P U₁ V₀) + (S A₁ * S B₁ - P U₁ V₁) +
        ((2 / 3 : ℝ) * p2) • ∑ y : BN n, (U₀ y * V₁ y - U₁ y * V₀ y) ^ 2 + ((8 / 9 : ℝ) * p2) • ∑ y : BN n,
          (U₁ y * V₁ y) ^ 2 := by
      rw [hLHS1, hLHS2, h_tail]; dsimp only [P]; exact mpF fun _ => by mpR
    rw [hsplit];
    have hdu : ∀ C : (BN n) → MP V, (∀ s, (C s).totalDegree ≤ d₀) → ∀ y, (nPV n ρ C y).totalDegree ≤ d₀ := fun _ hC y =>
      totalDegree_noisePolyV_le n ρ hC y
    have hA₀ : ∀ s, (A₀ s).totalDegree ≤ d₀ := fun _ => hA _; have hA₁ : ∀ s, (A₁ s).totalDegree ≤ d₀ := fun _ => hA _
    have hB₀ : ∀ s, (B₀ s).totalDegree ≤ d₀ := fun _ => hB _; have hB₁ : ∀ s, (B₁ s).totalDegree ≤ d₀ := fun _ => hB _
    have hdc : ∀ y : BN n, 2 * (U₀ y * V₁ y - U₁ y * V₀ y).totalDegree ≤ 4 * d₀ := fun y => by
      have ha := (tdM (U₀ y) (V₁ y)).trans (nAL (hdu A₀ hA₀ y) (hdu B₁ hB₁ y))
      have hb := (tdM (U₁ y) (V₀ y)).trans (nAL (hdu A₁ hA₁ y) (hdu B₀ hB₀ y)); have := (tdS _ _).trans (max_le ha hb);
      omega
    have hdp : ∀ y : BN n, 2 * (U₁ y * V₁ y).totalDegree ≤ 4 * d₀ := fun y => by
      have := (tdM (U₁ y) (V₁ y)).trans (nAL (hdu A₁ hA₁ y) (hdu B₁ hB₁ y)); omega
    let ih := @dmn16_fourier_sos_hypercontractivity_2_4 V n d₀
    exact isSoS_add (isSoS_add (isSoS_add (isSoS_add (isSoS_add (ih A₀ B₀ hA₀ hB₀) (ih A₀ B₁ hA₀ hB₁)) (ih A₁ B₀ hA₁
      hB₀)) (ih A₁ B₁ hA₁ hB₁))
      (isSoS_smul (by psv) (sFS fUn fun y _ => isSoS_sq (hdc y)))) (isSoS_smul (by psv) (sFS fUn fun y _ =>
        isSoS_sq (hdp y)))
/-- **DMN '16 Degree-`k` SoS Bonami–Beckner `(2, 4)` Inequality** truncated at weight `≤ k`. -/
theorem dmn16_sos_bonami_beckner_deg_le {V : Type*} (n k d₀ : ℕ)
    (A : (Fin n → Bool) → MP V) (hA : ∀ s, (A s).totalDegree ≤ d₀) : IsSoS V (4 * d₀)
      ((3 : ℝ) ^ (2 * k) • (∑ s : Fin n → Bool, if boolWt s ≤ k then A s ^ 2 else 0) ^ 2 -
        (2⁻¹ ^ n : ℝ) • ∑ x : Fin n → Bool, noisePolyV n 1 (fun s => if boolWt s ≤ k then A s else 0) x ^ 4) := by
  let A_lo := fun s => if bW s ≤ k then A s else 0; let A_sc := fun s => (rSq 3) ^ bW s • A_lo s
  have hAlo_deg : ∀ s, (A_lo s).totalDegree ≤ d₀ := fun s => by dsimp [A_lo]; split_ifs; exact hA s; simp
  have hhc := dmn16_fourier_sos_hypercontractivity_2_4 n d₀ A_sc A_sc (fun s => (tdSm _ _).trans (hAlo_deg s)) (fun s =>
    (tdSm _ _).trans (hAlo_deg s))
  have hpow4 : ∀ x : BN n, nPV n (1 / rSq 3) A_sc x ^ 2 * nPV n (1 / rSq 3) A_sc x ^ 2 = nPV n 1 A_lo x ^ 4 :=
    fun x => by
    have hn : nPV n (1 / rSq 3) A_sc x = nPV n 1 A_lo x := by
      unfold noisePolyV; refine sCg fun s _ => ?_; dsimp [A_sc]; rw [smul_smul]
      rw [show (1 / rSq 3) ^ bW s * boolChi s x * rSq 3 ^ bW s = ((1 / rSq 3) * rSq 3) ^ bW s * boolChi s x by
        rw [mul_pow]; ring,
        one_div_mul_cancel (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)).ne']
    rw [hn]; ring
  simp_rw [hpow4] at hhc
  have hsq_gap : IsSoS V (4 * d₀) ((3 : ℝ) ^ (2 * k) • (∑ s : BN n, A_lo s ^ 2) ^ 2 - (∑ s : BN n,
    A_sc s ^ 2) ^ 2) := by
    have hsc : ∑ s : BN n, A_sc s ^ 2 = ∑ s : BN n, (3 : ℝ) ^ bW s • A_lo s ^ 2 :=
      sCg fun s _ => by dsimp [A_sc]; rw [smC, mul_pow, ← map_pow, pow_right_comm, rSq2 (by norm_num), ← smC]
    have hrhs : (3 : ℝ) ^ (2 * k) • (∑ s : BN n, A_lo s ^ 2) ^ 2 - (∑ s : BN n, A_sc s ^ 2) ^ 2 =
        ∑ s : BN n, ∑ t : BN n, ((3 : ℝ) ^ (2 * k) - (3 : ℝ) ^ (bW s + bW t)) • (A_lo s * A_lo t) ^ 2 := by
      rw [hsc, sq, sq, sMul, sMul, smSum, ← sSub]; refine sCg fun s _ => ?_; rw [mSum, smSum, mSum, ← sSub];
      exact sCg fun t _ => by mpS; rw [pow_add]; ring
    rw [hrhs]; refine sFS fUn fun s _ => sFS fUn fun t _ => ?_; by_cases hs : bW s ≤ k <;> by_cases ht : bW t ≤ k
    · exact isSoS_smul (sub_nonneg.2 (pow_le_pow_right₀ (by norm_num) (by omega))) (isSoS_sq (by
        have := (tdM (A_lo s) (A_lo t)).trans (nAL (hAlo_deg s) (hAlo_deg t)); omega))
    all_goals (simp only [A_lo, hs, ht, ↓reduceIte, mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, smul_zero]; exact isSoS_zero V (4 * d₀))
  rw [show ∑ s : BN n, (if bW s ≤ k then A s ^ 2 else 0) = ∑ s, A_lo s ^ 2 from sCg fun s _ =>
    by dsimp [A_lo]; split_ifs <;> simp]
  convert isSoS_add hsq_gap hhc using 1; ring
/-! ## Section 2B: `DMN '13/'16` Purely Discrete Inductive Majority-is-Stablest -/
private lemma expNhGt : (1 / 2 : ℝ) < Real.exp (-1 / 2) := by
  have h1 : Real.exp (1 / 2 : ℝ) < 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := (by
      rw [← Real.exp_nat_mul]; norm_num;
      exact Real.exp_one_lt_d9.trans (by norm_num) : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2)
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.exp_neg, inv_eq_one_div];
  exact (lt_div_iff₀ (Real.exp_pos (1 / 2 : ℝ))).2 (by linarith)
/-- Uniform lower bound `I(p) ≥ ε / 8` for `0 < ε ≤ 1 / 2` and `p ∈ [ε, 1 - ε]`. -/
lemma gaussianIsoProfile_ge_div_eight {ε p : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hp0 : ε ≤ p) (hp1 : p ≤ 1 - ε) : ε /
  8 ≤ gaussianIsoProfile p := by
  have hhalf_ge : ∀ q : ℝ, ε ≤ q → q ≤ 1 / 2 → ε / 8 ≤ gIP q := fun q hq0 hq1 => by
    have hqp : 0 < q := ltL hε0 hq0; have hqlt : q < 1 := (by linarith); by_cases hcdf : q ≤ stdGaussianCDF (-1)
    · have hmono := strictMonoOn_stdGaussianQuantile.le_iff_le ⟨hqp, hqlt⟩ ⟨stdGaussianCDF_pos (-1),
      stdGaussianCDF_lt_one (-1)⟩
      rw [stdGaussianQuantile_stdGaussianCDF] at hmono; have hu := hmono.2 hcdf
      linarith [gaussianIsoProfile_ge_mills hqp hq1,
        mlL (by rw [abs_of_nonpos (by linarith)]; linarith : 1 ≤ |sGQ q|) hqp.le]
    · push Not at hcdf; have hmono := strictMonoOn_stdGaussianQuantile.lt_iff_lt ⟨stdGaussianCDF_pos (-1),
      stdGaussianCDF_lt_one (-1)⟩ ⟨hqp, hqlt⟩
      rw [stdGaussianQuantile_stdGaussianCDF] at hmono; have hgt := hmono.2 hcdf;
      have hle0 := stdGaussianQuantile_le_zero_of_le_half hqp hq1; have hpdf_ge : sGD (-1) ≤ gIP q := by
        rw [show gIP q = sGD (sGQ q) by simp only [gaussianIsoProfile, hqp, hqlt, and_self, ↓reduceIte],
          ← stdGaussianPDF_neg]
        simp only [stdGaussianPDF, gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one];
        exact mlL (Real.exp_le_exp.2 (by nlinarith)) (by psv)
      have hpi : (1 / 3 : ℝ) ≤ (√(2 * Real.pi))⁻¹ := by
        rw [← one_div]; exact (le_div_iff₀ (Real.sqrt_pos.2 (by psv))).2 (by
          nlinarith [show √(2 * Real.pi) ^ 2 < 3 ^ 2 by rw [rSq2 (by psv)]; linarith [Real.pi_lt_four],
          Real.sqrt_nonneg (2 * Real.pi)])
      have hpdf_1 : (1 / 6 : ℝ) ≤ sGD (-1) := by
        simp only [stdGaussianPDF, gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one];
        rw [show -((-1 : ℝ) ^ 2) / 2 = -1 / 2 by ring]; nlinarith [expNhGt, hpi]
      linarith
  rcases le_total p (1 / 2) with hp | hp; exact hhalf_ge p hp0 hp; rw [← gaussianIsoProfile_one_sub p];
  exact hhalf_ge (1 - p) (by linarith) (by linarith)
local notation "gIP8" => gaussianIsoProfile_ge_div_eight
/-- Uniform bound `|Φ⁻¹(p)| ≤ 1 / (2 ε)` for `0 < ε ≤ 1 / 2` and `p ∈ [ε, 1 - ε]`. -/
lemma abs_stdGaussianQuantile_le_of_mem_Icc {ε p : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hp0 : ε ≤ p) (hp1 : p ≤ 1 - ε)
  : |stdGaussianQuantile p| ≤ 1 / (2 * ε) := by
  have hp_pos : 0 < p := ltL hε0 hp0; have hp_lt1 : p < 1 := (by linarith)
  have hhalf : ∀ q : ℝ, ε ≤ q → q ≤ 1 / 2 → |sGQ q| ≤ 1 / (2 * ε) := fun q hq0 hq1 => by
    have hq_pos : 0 < q := ltL hε0 hq0; have hmills := gaussianIsoProfile_ge_mills hq_pos hq1
    have hI_le : gIP q ≤ 1 / 2 := by
      have hlt : gIP q ≤ (√(2 * Real.pi))⁻¹ := by
        simp only [gaussianIsoProfile, hq_pos, (by linarith : q < 1), and_self, ↓reduceIte, stdGaussianPDF,
          gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
        exact nLr (by psv) (Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sqNn _))
          (by norm_num)))
      have hpi : (√(2 * Real.pi))⁻¹ ≤ 1 / 2 := by
        rw [← one_div]; exact (div_le_iff₀ (Real.sqrt_pos.2 (by psv))).2 (by
          nlinarith [show (2 : ℝ) ^ 2 ≤ √(2 * Real.pi) ^ 2 by rw [rSq2 (by psv)]; linarith [Real.pi_gt_three],
          Real.sqrt_nonneg (2 * Real.pi)])
      linarith
    rw [le_div_iff₀ (by psv : 0 < 2 * ε)]; linarith [(mlR hq0 (aNn _)).trans (hmills.trans hI_le)]
  rcases le_total p (1 / 2) with hp | hp; exact hhalf p hp0 hp;
  rw [← neg_neg (sGQ p), abs_neg, ← stdGaussianQuantile_one_sub hp_pos hp_lt1];
  exact hhalf (1 - p) (by linarith) (by linarith)
private lemma mvtAbs {f f' : ℝ → ℝ} {a b x y M : ℝ} (_hab : a < b) (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b)
  (_hM : 0 ≤ M)
    (hd : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t) (hbd : ∀ t ∈ Set.Icc a b,
      |f' t| ≤ M) : |f y - f x| ≤ M * |y - x| := by
  wlog hxy : x ≤ y generalizing x y; { rw [abs_sub_comm (f y), abs_sub_comm y]; exact this hy hx (le_of_not_ge hxy) }
  rcases eq_or_lt_of_le hxy with rfl | hlt; · simp
  · obtain ⟨c, hcI, hslope⟩ := mvtAt hlt fun t ht => hd t ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩
    have heq : f y - f x = f' c * (y - x) := by
      have hne : y - x ≠ 0 := sub_ne_zero.2 hlt.ne'; field_simp [hne] at hslope ⊢; linarith
    rw [heq, abs_mul]; exact mlR (hbd c ⟨hx.1.trans hcI.1.le, hcI.2.le.trans hy.2⟩) (aNn _)
/-- Uniform Lipschitz constant `L(ρ, ε)` for second-derivative Borell kernels on `[ε, 1 - ε]²`. -/
noncomputable def borellHessLipConst (ρ ε : ℝ) : ℝ := let Bq := (2 * Real.pi * √(1 - ρ ^ 2))⁻¹
  let Qm := 1 / (2 * ε); let Im := ε / 8; let Lb := Bq * (2 * Qm / ((1 - ρ ^ 2) * Im))
  (Lb * Im + 2 * Bq * Qm) / Im ^ 3
local notation "bHL" => borellHessLipConst
/-- Nonnegativity of `borellHessLipConst ρ ε`. -/
lemma borellHessLipConst_nonneg {ρ ε : ℝ} (hρ : |ρ| < 1) (hε0 : 0 < ε) : 0 ≤ borellHessLipConst ρ ε := by
  have h1ρ := pos1s hρ; unfold borellHessLipConst; dsimp; psv
private lemma bHLnn {ρ ε : ℝ} (hρ : |ρ| < 1) (hε : 0 < ε) : 0 ≤ bHL ρ ε := borellHessLipConst_nonneg hρ hε
private lemma bqLeInv {ρ a b : ℝ} (hρ : |ρ| < 1) : bQ ρ a b ≤ (2 * Real.pi * √(1 - ρ ^ 2))⁻¹ := by
  have h1ρ := pos1s hρ; unfold bivQ bivariateGaussianPDF;
  refine (mlL (Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg ?_ (by psv))) (by psv)).trans_eq (mul_one _)
  have hρ2 : ρ ^ 2 ≤ 1 := (by have := abs_lt.1 hρ; nlinarith); nlinarith [sqNn (sGQ a - ρ * sGQ b), sqNn (sGQ b)]
private lemma hdBqF {ρ a b : ℝ} (hρ : |ρ| < 1) (ha0 : 0 < a) (ha1 : a < 1) : HasDerivAt (fun x =>
  bQ ρ x b) (bQ ρ a b * (-(sGQ a - ρ * sGQ b) / (1 - ρ ^ 2)) * (gIP a)⁻¹) a := by
  have h1ρ := pos1s hρ; have hq := hdSGQ ha0 ha1;
  have hIa : gIP a = sGD (sGQ a) := (by simp only [gaussianIsoProfile, ha0, ha1, and_self, ↓reduceIte]); let β := sGQ b
  have hexp : HasDerivAt (fun x => -(sGQ x ^ 2 - 2 * ρ * sGQ x * β + β ^ 2) / (2 * (1 - ρ ^ 2)))
      (-(2 * sGQ a - 2 * ρ * β) / (2 * (1 - ρ ^ 2)) * (gIP a)⁻¹) a :=
    (((((hq.pow 2).sub ((hq.const_mul (2 * ρ)).mul_const β)).add_const (β ^ 2)).neg).div_const
      (2 * (1 - ρ ^ 2))).congr_deriv
      (by rw [hIa]; simp [pow_one]; ring)
  refine (hexp.exp.const_mul (2 * Real.pi * √(1 - ρ ^ 2))⁻¹).congr_deriv ?_; unfold bivQ bivariateGaussianPDF;
  dsimp [β]; field_simp [h1ρ.ne']
private lemma bhLipAd (ρ ε : ℝ) (hε : ε ≠ 0) : ((2 * Real.pi * √(1 - ρ ^ 2))⁻¹ *
  (2 * (1 / (2 * ε)) / ((1 - ρ ^ 2) * (ε / 8)))) / (ε / 8) ^ 2 +
      2 * (2 * Real.pi * √(1 - ρ ^ 2))⁻¹ * (1 / (2 * ε)) / (ε / 8) ^ 3 = bHL ρ ε := by
  have hIm : (ε / 8 : ℝ) ≠ 0 := div_ne_zero hε (by norm_num); unfold borellHessLipConst; dsimp only; field_simp [hIm]
private lemma hDivLip (Bq Qm Im Lb L Δ n₁ n₂ d₁ d₂ : ℝ) (hIm : 0 < Im) (hBq0 : 0 ≤ Bq) (hLb0 : 0 ≤ Lb) (hΔ : 0 ≤ Δ)
    (hconst : Lb / Im ^ 2 + 2 * Bq * Qm / Im ^ 3 = L) (hn2 : 0 ≤ n₂) (hb2 : n₂ ≤ Bq) (hd1 : Im ^ 2 ≤ d₁)
    (hnd : |n₁ - n₂| ≤ Lb * Δ) (hinv : |1 / d₁ - 1 / d₂| ≤ (2 * Qm / Im ^ 3) * Δ) : |n₁ / d₁ - n₂ / d₂| ≤ L * Δ := by
  have hd1p : 0 < d₁ := ltL (sq_pos_of_pos hIm) hd1;
  rw [show n₁ / d₁ - n₂ / d₂ = (n₁ - n₂) / d₁ + n₂ * (1 / d₁ - 1 / d₂) by ring]
  have ht1 : |(n₁ - n₂) / d₁| ≤ (Lb / Im ^ 2) * Δ := by
    rw [abs_div, abs_of_pos hd1p, div_eq_mul_inv]
    exact (mLM hnd ((inv_le_inv₀ hd1p (sq_pos_of_pos hIm)).2 hd1) (inv_nonneg.2 hd1p.le) (mNn hLb0 hΔ)).trans_eq
      (by ring)
  have ht2 : |n₂ * (1 / d₁ - 1 / d₂)| ≤ (2 * Bq * Qm / Im ^ 3) * Δ := by
    rw [abs_mul, aOn hn2]; exact (mLM hb2 hinv (aNn _) hBq0).trans_eq (by ring)
  exact (abs_add_le _ _).trans ((aLA ht1 ht2).trans_eq (by rw [← add_mul, hconst]))
private lemma hLip {ρ ε a₁ a₂ b₁ b₂ : ℝ} (hρ : |ρ| < 1) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (ha₁ : a₁ ∈ Set.Icc ε (1 - ε)) (ha₂ : a₂ ∈ Set.Icc ε (1 - ε)) (hb₁ : b₁ ∈ Set.Icc ε (1 - ε))
      (hb₂ : b₂ ∈ Set.Icc ε (1 - ε)) :
    |bQ ρ a₁ b₁ / gIP a₁ ^ 2 - bQ ρ a₂ b₂ / gIP a₂ ^ 2| ≤ bHL ρ ε * (|a₁ - a₂| + |b₁ - b₂|) ∧
    |bQ ρ a₁ b₁ / (gIP a₁ * gIP b₁) - bQ ρ a₂ b₂ / (gIP a₂ * gIP b₂)| ≤ bHL ρ ε * (|a₁ - a₂| + |b₁ - b₂|) := by
  let I := Set.Icc ε (1 - ε); have h1ρ := pos1s hρ; have hab : ε < 1 - ε := (by linarith)
  let Bq := (2 * Real.pi * √(1 - ρ ^ 2))⁻¹; let Qm := 1 / (2 * ε); let Im := ε / 8
  let Lb := Bq * (2 * Qm / ((1 - ρ ^ 2) * Im)); let C := bHL ρ ε; let I₁ := gIP a₁; let I₂ := gIP a₂; let J₁ := gIP b₁;
  let J₂ := gIP b₂; have hIm0 : 0 < Im := (by dsimp [Im]; psv); have hBq0 : 0 ≤ Bq := (by dsimp [Bq]; psv)
  have hQm0 : 0 ≤ Qm := (by dsimp [Qm]; psv); have hLb0 : 0 ≤ Lb := (by dsimp [Lb]; psv)
  have hI_ge : ∀ x ∈ I, Im ≤ gIP x := fun _ hx => gIP8 hε0 hε1.le hx.1 hx.2
  have hQ_le : ∀ x ∈ I, |sGQ x| ≤ Qm := fun _ hx => abs_stdGaussianQuantile_le_of_mem_Icc hε0 hε1.le hx.1 hx.2
  have hb1 : ∀ x₁ ∈ I, ∀ x₂ ∈ I, ∀ y ∈ I, |bQ ρ x₁ y - bQ ρ x₂ y| ≤ Lb * |x₁ - x₂| := fun x₁ hx1 x₂ hx2 y hy =>
    mvtAbs (f := fun x => bQ ρ x y) hab hx2 hx1 hLb0 (fun t ht =>
      hdBqF hρ (ltL hε0 ht.1) (by linarith [ht.2])) fun t ht => by
      have hnum : |-(sGQ t - ρ * sGQ y)| ≤ 2 * Qm := by
        rw [abs_neg];
        exact (abs_sub _ _).trans (by rw [abs_mul]; nlinarith [hQ_le t ht, hQ_le y hy, aNn (sGQ y), hρ.le])
      rw [abs_mul, abs_mul, aOn (bivQ_pos hρ _ _).le, abs_div, abs_inv, aOn h1ρ.le, aOn (gaussianIsoProfile_nonneg t)]
      exact (mLM (mLM (bqLeInv (hρ := hρ) (a := t) (b := y)) (dlR hnum h1ρ.le) (div_nonneg (aNn _) h1ρ.le) hBq0)
        ((inv_le_inv₀ (ltL hIm0 (hI_ge t ht)) hIm0).2 (hI_ge t ht)) (inv_nonneg.2 (gaussianIsoProfile_nonneg t))
          (by psv)).trans_eq
          (by dsimp [Lb, Bq]; field_simp [h1ρ.ne', hIm0.ne', (Real.sqrt_pos.2 h1ρ).ne'])
  have hb_lip : |bQ ρ a₁ b₁ - bQ ρ a₂ b₂| ≤ Lb * (|a₁ - a₂| + |b₁ - b₂|) := by
    have h2 : |bQ ρ a₂ b₁ - bQ ρ a₂ b₂| ≤ Lb * |b₁ - b₂| := by
      rw [bivQ_symm ρ a₂ b₁, bivQ_symm ρ a₂ b₂]; exact hb1 b₁ hb₁ b₂ hb₂ a₂ ha₂
    linarith only [hb1 a₁ ha₁ a₂ ha₂ b₁ hb₁, h2, abs_sub_le (bQ ρ a₁ b₁) (bQ ρ a₂ b₁) (bQ ρ a₂ b₂)]
  have hI_lip : ∀ x₁ ∈ I, ∀ x₂ ∈ I, |gIP x₁ - gIP x₂| ≤ Qm * |x₁ - x₂| := fun _ hx1 _ hx2 =>
    mvtAbs hab hx2 hx1 hQm0 (fun t ht => hasDerivAt_gaussianIsoProfile (ltL hε0 ht.1) (by linarith [ht.2])) fun t ht =>
      by rw [abs_neg]; exact hQ_le t ht
  have hinvP : ∀ {x₁ x₂ y₁ y₂ d₁ d₂ : ℝ},
    Im ≤ x₁ → Im ≤ x₂ → Im ≤ y₁ → Im ≤ y₂ → |x₂ - x₁| ≤ Qm * d₁ → |y₂ - y₁| ≤ Qm * d₂ → |1 / (x₁ * y₁) - 1 /
    (x₂ * y₂)| ≤ (Qm / Im ^ 3) * (d₁ + d₂) := by
    intro x₁ x₂ y₁ y₂ d₁ d₂ hx1 hx2 hy1 hy2 hdx hdy; have hfrac : ∀ {u v w s dl : ℝ},
      Im ≤ u → Im ≤ v → Im ≤ w → |s| ≤ Qm * dl → |s / (u * v * w)| ≤ (Qm / Im ^ 3) * dl :=
      fun {u v w s dl} hu hv hw hds => by
      have hp3 : Im ^ 3 ≤ u * v * w := by
        rw [show Im ^ 3 = Im * Im * Im by ring];
        exact mLM (mLM hu hv hIm0.le (hIm0.le.trans hu)) hw hIm0.le (mNn (hIm0.le.trans hu) (hIm0.le.trans hv))
      rw [abs_div, aOn (mNn (mNn (hIm0.le.trans hu) (hIm0.le.trans hv)) (hIm0.le.trans hw))];
      exact (div_le_div₀ ((aNn _).trans hds) hds (pow_pos hIm0 3) hp3).trans_eq (by ring)
    rw [show 1 / (x₁ * y₁) - 1 / (x₂ * y₂) = (x₂ - x₁) / (x₁ * x₂ * y₁) + (y₂ - y₁) / (x₂ * y₁ * y₂) by
      field_simp [(ltL hIm0 hx1).ne', (ltL hIm0 hx2).ne', (ltL hIm0 hy1).ne', (ltL hIm0 hy2).ne']; ring]
    exact (abs_add_le _ _).trans ((aLA (hfrac hx1 hx2 hy1 hdx) (hfrac hx2 hy1 hy2 hdy)).trans_eq (by ring))
  have hconst := bhLipAd ρ ε hε0.ne'; have hΔ : 0 ≤ |a₁ - a₂| + |b₁ - b₂| := adNn (aNn _) (aNn _)
  have hIa1 := hI_ge a₁ ha₁; have hIa2 := hI_ge a₂ ha₂; have hIb1 := hI_ge b₁ hb₁; have hIb2 := hI_ge b₂ hb₂
  have hIa : |I₂ - I₁| ≤ Qm * |a₁ - a₂| := abs_sub_comm I₁ I₂ ▸ hI_lip a₁ ha₁ a₂ ha₂;
  have hIb : |J₂ - J₁| ≤ Qm * |b₁ - b₂| := abs_sub_comm J₁ J₂ ▸ hI_lip b₁ hb₁ b₂ hb₂
  have hinv1 : |1 / I₁ ^ 2 - 1 / I₂ ^ 2| ≤ (2 * Qm / Im ^ 3) * (|a₁ - a₂| + |b₁ - b₂|) := by
    rw [sq, sq];
    exact (hinvP hIa1 hIa2 hIa1 hIa2 hIa hIa).trans ((mlL (le_add_of_nonneg_right (aNn _)) (by psv)).trans_eq'
      (by ring))
  have hinv2 : |1 / (I₁ * J₁) - 1 / (I₂ * J₂)| ≤ (2 * Qm / Im ^ 3) * (|a₁ - a₂| + |b₁ - b₂|) :=
    (hinvP hIa1 hIa2 hIb1 hIb2 hIa hIb).trans (mlR (by rw [mul_div_assoc]; linarith [show 0 ≤ Qm / Im ^ 3 by psv]) hΔ)
  exact ⟨hDivLip Bq Qm Im Lb C _ _ _ (I₁ ^ 2) (I₂ ^ 2) hIm0 hBq0 hLb0 hΔ hconst (bivariateGaussianPDF_nonneg _ _)
    (bqLeInv hρ) (pow_le_pow_left₀ hIm0.le hIa1 2) hb_lip hinv1,
    hDivLip Bq Qm Im Lb C _ _ _ (I₁ * J₁) (I₂ * J₂) hIm0 hBq0 hLb0 hΔ hconst (bivariateGaussianPDF_nonneg _ _)
      (bqLeInv hρ) (by rw [sq]; exact mLM hIa1 hIb1 hIm0.le (hIm0.le.trans hIa1)) hb_lip hinv2⟩
private lemma hdGqc {ρ t a' b' : ℝ} (hρ : |ρ| < 1) {a b : ℝ → ℝ} (ha0 : 0 < a t) (ha1 : a t < 1) (hb0 : 0 < b t)
  (hb1 : b t < 1)
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) : HasDerivAt (fun s =>
      gQ ρ (a s) (b s)) (qDeriv1 ρ (a t) (b t) * a' + qDeriv2 ρ (a t) (b t) * b') t := by
  have hev : ∀ᶠ s in nhds t, gQ ρ (a s) (b s) = corrOrthant ρ (sGQ (a s)) (sGQ (b s)) :=
    ((ha.continuousAt.eventually (isOpen_Ioo.mem_nhds ⟨ha0, ha1⟩)).and
      (hb.continuousAt.eventually (isOpen_Ioo.mem_nhds ⟨hb0, hb1⟩))).mono fun s ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ =>
      gaussianQuadrant_eq_corrOrthant h1 h2 h3 h4
  refine ((hasDerivAt_corrOrthant_comp hρ ((hdSGQ ha0 ha1).comp t ha)
    ((hdSGQ hb0 hb1).comp t hb)).congr_of_eventuallyEq hev).congr_deriv ?_
  dsimp only [Function.comp_def]; unfold qDeriv2 qDeriv1 qIntegrand
  rw [← mul_assoc _ (sGD (sGQ (a t)))⁻¹ a', mul_assoc _ (sGD (sGQ (a t))) (sGD (sGQ (a t)))⁻¹,
    mul_inv_cancel₀ (stdGaussianPDF_ne_zero _), mul_one,
    ← mul_assoc _ (sGD (sGQ (b t)))⁻¹ b', mul_assoc _ (sGD (sGQ (b t))) (sGD (sGQ (b t)))⁻¹,
      mul_inv_cancel₀ (stdGaussianPDF_ne_zero _), mul_one]
private lemma abs6Cub (x y : ℝ) : (|x| + |y|) * (x ^ 2 + 2 * |x| * |y| + y ^ 2) ≤ 6 * (|x| ^ 3 + |y| ^ 3) := by
  have hm : x ^ 2 + 2 * |x| * |y| + y ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by nlinarith [sqNn (|x| - |y|), sq_abs x, sq_abs y]
  have h1 : (|x| + |y|) * (x ^ 2 + y ^ 2) ≤ 2 * (|x| ^ 3 + |y| ^ 3) := by
    nlinarith [sq_abs x, sq_abs y, sqNn (|x| - |y|), aNn x, aNn y]
  nlinarith [aNn x, aNn y]
private lemma qD1_comp {ρ ε u u' v v' t : ℝ} {fn gn : ℝ → ℝ} (hρ : |ρ| < 1) (hε0 : 0 < ε)
    (hu : u ∈ Set.Icc ε (1 - ε)) (hv : v ∈ Set.Icc ε (1 - ε)) (hfn : fn t = u) (hgn : gn t = v)
    (hdu : HasDerivAt fn u' t) (hdv : HasDerivAt gn v' t) : HasDerivAt (fun s => qDeriv1 ρ (fn s) (gn s))
      ((-ρ * bQ ρ u v / gIP u ^ 2) * u' + (bQ ρ u v / (gIP u * gIP v)) * v') t := by
  have hu0 : 0 < u := ltL hε0 hu.1; have hu1 : u < 1 := (by linarith [hu.2])
  have hv0 : 0 < v := ltL hε0 hv.1; have hv1 : v < 1 := (by linarith [hv.2]); let α := sGQ u; let β := sGQ v
  have hcdf : HasDerivAt (fun s => qDeriv1 ρ (fn s) (gn s))
      (sGD ((β - ρ * α) / √(1 - ρ ^ 2)) * (((sGD β)⁻¹ * v' - ρ * ((sGD α)⁻¹ * u')) / √(1 - ρ ^ 2))) t := by
    simpa only [Function.comp_def, Pi.sub_apply, qDeriv1, α, β, hfn, hgn] using (hasDerivAt_stdGaussianCDF _).comp t
      ((((hdSGQ (hgn.symm ▸ hv0) (hgn.symm ▸ hv1)).comp t hdv).sub
        (((hdSGQ (hfn.symm ▸ hu0) (hfn.symm ▸ hu1)).comp t hdu).const_mul ρ)).div_const √(1 - ρ ^ 2))
  refine hcdf.congr_deriv ?_; unfold bivQ; rw [(by simp [gaussianIsoProfile, hu0, hu1, α] : gIP u = sGD α),
    (by simp [gaussianIsoProfile, hv0, hv1, β] : gIP v = sGD β), ← stdGaussianPDF_cond_div_sqrt_eq hρ α β]
  field_simp [stdGaussianPDF_ne_zero α, stdGaussianPDF_ne_zero β, (Real.sqrt_pos.2 (pos1s hρ)).ne']; ring
private lemma twoPtHcLip {ρ ε a b a' b' da db σ : ℝ} (hρ : |ρ| < 1) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (ha' : a' ∈ Set.Icc ε (1 - ε)) (ha : a ∈ Set.Icc ε (1 - ε)) (hb' : b' ∈ Set.Icc ε (1 - ε))
      (hb : b ∈ Set.Icc ε (1 - ε)) (hdist : |a' - a| + |b' - b| ≤ |da| + |db|) (hσ : σ = 1 ∨ σ = -1) :
    let Q2 (u v : ℝ) := -ρ * bQ ρ u v / gIP u ^ 2; let Q12 (u v : ℝ) := bQ ρ u v / (gIP u * gIP v)
    let Hc (σ' u v : ℝ) := Q2 u v * da ^ 2 + 2 * σ' * Q12 u v * (da * db) + Q2 v u * db ^ 2
    |Hc σ a' b' - Hc σ a b| ≤ 6 * bHL ρ ε * (|da| ^ 3 + |db| ^ 3) := by
  intro Q2 Q12 Hc; let L := bHL ρ ε; have hLnn : 0 ≤ L := bHLnn hρ hε0
  have hL1 := hLip hρ hε0 hε1 ha' ha hb' hb; have hL2 := hLip hρ hε0 hε1 hb' hb ha' ha
  have hq : ∀ {u₀ v₀ u₁ v₁ : ℝ}, |u₀ - u₁| + |v₀ - v₁| ≤ |da| + |db| →
      |bQ ρ u₀ v₀ / gIP u₀ ^ 2 - bQ ρ u₁ v₁ / gIP u₁ ^ 2| ≤ L * (|u₀ - u₁| + |v₀ - v₁|) →
      |Q2 u₀ v₀ - Q2 u₁ v₁| ≤ L * (|da| + |db|) := fun {u₀ v₀ u₁ v₁} hd hB => by
    dsimp only [Q2]; rw [show -ρ * bQ ρ u₀ v₀ / gIP u₀ ^ 2 - -ρ * bQ ρ u₁ v₁ / gIP u₁ ^ 2 =
      (-ρ) * (bQ ρ u₀ v₀ / gIP u₀ ^ 2 - bQ ρ u₁ v₁ / gIP u₁ ^ 2) by ring, abs_mul, abs_neg]
    exact (mLM hρ.le (hB.trans (mlL hd hLnn)) (aNn _) zero_le_one).trans_eq (one_mul _)
  have hσ_abs : |σ| = 1 := (by rcases hσ with rfl | rfl <;> norm_num)
  have t1 : |(Q2 a' b' - Q2 a b) * da ^ 2| ≤ L * (|da| + |db|) * da ^ 2 := by
    rw [abs_mul, aOn (sqNn da)]; exact mlR (hq hdist hL1.1) (sqNn _)
  have t3 : |(Q2 b' a' - Q2 b a) * db ^ 2| ≤ L * (|da| + |db|) * db ^ 2 := by
    rw [abs_mul, aOn (sqNn db)]; exact mlR (hq (by linarith only [hdist]) hL2.1) (sqNn _)
  have t2 : |2 * σ * (Q12 a' b' - Q12 a b) * (da * db)| ≤ L * (|da| + |db|) * (2 * |da| * |db|) := by
    rw [abs_mul (2 * σ * _), abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), hσ_abs, mul_one, abs_mul da db,
      mul_comm 2 _, mul_assoc _ 2]
    exact (mlR (hL1.2.trans (mlL hdist hLnn)) (by psv)).trans_eq (by ring)
  rw [show Hc σ a' b' - Hc σ a b = (Q2 a' b' - Q2 a b) * da ^ 2 + (2 * σ * (Q12 a' b' - Q12 a b)) * (da * db) +
    (Q2 b' a' - Q2 b a) * db ^ 2 by dsimp [Hc]; ring]
  exact ((abs_add_le _ _).trans (aLA (abs_add_le _ _) le_rfl)).trans
    ((by linarith only [t1, t2, t3] : _ ≤ L * ((|da| + |db|) * (da ^ 2 + 2 * |da| * |db| + db ^ 2))).trans
      ((mlL (abs6Cub da db) hLnn).trans_eq (by ring)))
/-- Exact 2-point `gaussianQuadrant` Taylor bound via symmetric 2nd-order MVT with `Φ'(0) = 0` and `Φ''(0) ≤ 0`. -/
theorem twoPoint_gaussianQuadrant_bound {ρ ε a b da db : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hε0 : 0 < ε)
    (hε1 : ε < 1 / 2) (ha0 : ε ≤ a + da) (ha1 : a + da ≤ 1 - ε) (ha2 : ε ≤ a - da) (ha3 : a - da ≤ 1 - ε)
    (hb0 : ε ≤ b + db) (hb1 : b + db ≤ 1 - ε) (hb2 : ε ≤ b - db) (hb3 : b - db ≤ 1 - ε) :
    ((1 + ρ) / 4) * (gaussianQuadrant ρ (a + da) (b + db) + gaussianQuadrant ρ (a - da) (b - db)) +
      ((1 - ρ) / 4) * (gaussianQuadrant ρ (a + da) (b - db) + gaussianQuadrant ρ (a - da) (b + db)) ≤
      gaussianQuadrant ρ a b + (6 * borellHessLipConst ρ ε) * (|da| ^ 3 + |db| ^ 3) := by
  have hρ : |ρ| < 1 := abs_lt.2 ⟨by linarith, hρ1⟩; let I := Set.Icc ε (1 - ε)
  have haI : a ∈ I := ⟨by linarith, by linarith⟩; have hbI : b ∈ I := ⟨by linarith, by linarith⟩
  have hseg : ∀ {x dx s : ℝ},
    s ∈ Set.Icc (-1 : ℝ) 1 → ε ≤ x + dx → x + dx ≤ 1 - ε → ε ≤ x - dx → x - dx ≤ 1 - ε → x + s * dx ∈ I :=
    fun hs _ _ _ _ => ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩
  let fa (s z : ℝ) := a + s * z * da; let fb (s z : ℝ) := b + s * z * db
  have hseg4 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s : ℝ, s = 1 ∨ s = -1 → fa s t ∈ I ∧ fb s t ∈ I := fun t ht s hs => by
    have hst : s * t ∈ Set.Icc (-1 : ℝ) 1 := by
      rcases hs with rfl | rfl <;> exact ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
    exact ⟨by simpa [fa, mul_assoc] using hseg hst ha0 ha1 ha2 ha3,
      by simpa [fb, mul_assoc] using hseg hst hb0 hb1 hb2 hb3⟩
  let L := bHL ρ ε; have hLnn : 0 ≤ L := bHLnn hρ hε0; let E := 6 * L * (|da| ^ 3 + |db| ^ 3)
  let Q2 (u v : ℝ) := -ρ * bQ ρ u v / gIP u ^ 2; let Q12 (u v : ℝ) := bQ ρ u v / (gIP u * gIP v)
  let Hc (σ u v : ℝ) := Q2 u v * da ^ 2 + 2 * σ * Q12 u v * (da * db) + Q2 v u * db ^ 2
  let p := (1 + ρ) / 4; let q := (1 - ρ) / 4; let d1 := qDeriv1 ρ; let d2 := qDeriv2 ρ
  let P1 : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl; let N1 : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := Or.inr rfl
  let Φ (t : ℝ) := p * (gQ ρ (fa 1 t) (fb 1 t) + gQ ρ (fa (-1) t) (fb (-1) t)) + q *
    (gQ ρ (fa 1 t) (fb (-1) t) + gQ ρ (fa (-1) t) (fb 1 t))
  let Φ' (t : ℝ) :=
    p * ((d1 (fa 1 t) (fb 1 t) - d1 (fa (-1) t) (fb (-1) t)) * da + (d2 (fa 1 t) (fb 1 t) - d2 (fa (-1) t)
    (fb (-1) t)) * db) +
    q * ((d1 (fa 1 t) (fb (-1) t) - d1 (fa (-1) t) (fb 1 t)) * da + (-d2 (fa 1 t) (fb (-1) t) + d2 (fa (-1) t)
      (fb 1 t)) * db)
  let Φ'' (t : ℝ) := p * (Hc 1 (fa 1 t) (fb 1 t) + Hc 1 (fa (-1) t) (fb (-1) t)) + q *
    (Hc (-1) (fa 1 t) (fb (-1) t) + Hc (-1) (fa (-1) t) (fb 1 t))
  have hdl : ∀ t x dx s : ℝ, HasDerivAt (fun z => x + s * z * dx) (s * dx) t := fun t x dx s => by
    simpa using (((hasDerivAt_id' t).const_mul s).mul_const dx).const_add x
  have hdiff_Φ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Φ (Φ' t) t := fun t ht => by
    have hq : ∀ {s₁ s₂ : ℝ}, s₁ = 1 ∨ s₁ = -1 → s₂ = 1 ∨ s₂ = -1 → HasDerivAt (fun s => gQ ρ (fa s₁ s) (fb s₂ s))
          (d1 (fa s₁ t) (fb s₂ t) * (s₁ * da) + d2 (fa s₁ t) (fb s₂ t) * (s₂ * db)) t := fun {s₁ s₂} hs1 hs2 =>
      let ⟨hu, _⟩ := hseg4 t ht s₁ hs1; let ⟨_, hv⟩ := hseg4 t ht s₂ hs2;
      hdGqc hρ (ltL hε0 hu.1) (by linarith [hu.2]) (ltL hε0 hv.1) (by linarith [hv.2]) (hdl t _ _ _) (hdl t _ _ _)
    exact (((((hq P1 P1).add (hq N1 N1)).const_mul p).add
      (((hq P1 N1).add (hq N1 P1)).const_mul q)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ =>
        by dsimp [Φ, fa, fb])).congr_deriv (by dsimp [Φ', fa, fb]; simp only [one_mul, neg_one_mul]; ring)
  have hdiff_Φ' : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Φ' (Φ'' t) t := fun t ht => by
    have hc : ∀ {s₁ s₂ : ℝ}, s₁ = 1 ∨ s₁ = -1 → s₂ = 1 ∨ s₂ = -1 →
        HasDerivAt (fun s =>
          d1 (fa s₁ s) (fb s₂ s)) (Q2 (fa s₁ t) (fb s₂ t) * (s₁ * da) + Q12 (fa s₁ t) (fb s₂ t) * (s₂ * db)) t ∧
        HasDerivAt (fun s =>
          d2 (fa s₁ s) (fb s₂ s)) (Q12 (fa s₁ t) (fb s₂ t) * (s₁ * da) + Q2 (fb s₂ t) (fa s₁ t) * (s₂ * db)) t :=
      fun {s₁ s₂} hs1 hs2 => let ⟨hu, _⟩ := hseg4 t ht s₁ hs1; let ⟨_, hv⟩ := hseg4 t ht s₂ hs2
      ⟨qD1_comp hρ hε0 hu hv rfl rfl (hdl t _ _ _) (hdl t _ _ _),
        (qD1_comp hρ hε0 hv hu (fn := fun s => fb s₂ s) (gn := fun s =>
        fa s₁ s) rfl rfl (hdl t _ _ _) (hdl t _ _ _)).congr_deriv
        (by dsimp only [Q2, Q12, fa, fb]; rw [bivQ_symm ρ (b + s₂ * t * db) (a + s₁ * t * da)]; ring)⟩
    have h11 := hc P1 P1; have h22 := hc N1 N1; have h12 := hc P1 N1; have h21 := hc N1 P1
    refine ((((((h11.1.sub h22.1).mul_const da).add ((h11.2.sub h22.2).mul_const db)).const_mul p).add
        ((((h12.1.sub h21.1).mul_const da).add ((h12.2.neg.add h21.2).mul_const db)).const_mul q)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => by simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Φ'])).congr_deriv ?_
    dsimp only [Φ'', Hc, Q2, Q12, fa, fb]; simp only [one_mul, neg_mul, ← sub_eq_add_neg]; ring
  obtain ⟨c, hcI, hs1⟩ := mvtAt zero_lt_one hdiff_Φ;
  obtain ⟨d, hdI, hs2⟩ := mvtAt hcI.1 fun t ht => hdiff_Φ' t ⟨ht.1, ht.2.trans hcI.2.le⟩
  have hΦ_diff : Φ 1 - Φ 0 = c * Φ'' d := by
    rw [(by simpa using hs1.symm : Φ 1 - Φ 0 = Φ' c), ← sub_zero (Φ' c),
      ← (by dsimp only [Φ', fa, fb]; simp : Φ' 0 = 0), hs2, sub_zero, mul_comm c _, div_mul_cancel₀ _ hcI.1.ne']
  have hΦ''0_le : Φ'' 0 ≤ 0 := by
    have hid : Hc ρ a b = -ρ * bQ ρ a b * (da / gIP a - db / gIP b) ^ 2 := by
      dsimp only [Hc, Q2, Q12]; rw [bivQ_symm ρ b a]
      field_simp [(gaussianIsoProfile_pos (ltL hε0 haI.1) (by linarith [haI.2])).ne',
        (gaussianIsoProfile_pos (ltL hε0 hbI.1) (by linarith [hbI.2])).ne']; ring
    rw [show Φ'' 0 = Hc ρ a b by dsimp only [Φ'', Hc, fa, fb]; simp; ring, hid]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hρ0)
      (bivariateGaussianPDF_nonneg _ _)) (sqNn _)
  have hd_Icc : d ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hdI.1], hdI.2.le.trans hcI.2.le⟩
  have hsd : ∀ s : ℝ, s = 1 ∨ s = -1 → |s * d| ≤ 1 := fun s hs => by
    rcases hs with rfl | rfl <;> simp only [one_mul, neg_mul, abs_neg] <;> exact abs_le.2 hd_Icc
  have hH_diff : ∀ σ s₁ s₂ : ℝ,
    σ = 1 ∨ σ = -1 → s₁ = 1 ∨ s₁ = -1 → s₂ = 1 ∨ s₂ = -1 → |Hc σ (fa s₁ d) (fb s₂ d) - Hc σ a b| ≤ E :=
    fun σ s₁ s₂ hσ hs₁ hs₂ => by
    have hs1_le := hsd s₁ hs₁; have hs2_le := hsd s₂ hs₂; have hdist : |fa s₁ d - a| + |fb s₂ d - b| ≤ |da| + |db| := by
      dsimp only [fa, fb]; rw [add_sub_cancel_left, add_sub_cancel_left, abs_mul (s₁ * d), abs_mul (s₂ * d)];
      exact aLA (nLl (aNn _) hs1_le) (nLl (aNn _) hs2_le)
    exact twoPtHcLip hρ hε0 hε1 (hseg (abs_le.1 hs1_le) ha0 ha1 ha2 ha3) haI
      (hseg (abs_le.1 hs2_le) hb0 hb1 hb2 hb3) hbI hdist hσ
  have hΦ''_diff : Φ'' d - Φ'' 0 ≤ E := by
    have hb := fun σ s₁ s₂ hσ hs₁ hs₂ => (abs_le.1 (hH_diff σ s₁ s₂ hσ hs₁ hs₂)).2
    rw [show Φ'' d - Φ'' 0 = p * ((Hc 1 (fa 1 d) (fb 1 d) - Hc 1 a b) + (Hc 1 (fa (-1) d) (fb (-1) d) - Hc 1 a b)) +
        q * ((Hc (-1) (fa 1 d) (fb (-1) d) - Hc (-1) a b) + (Hc (-1) (fa (-1) d) (fb 1 d) - Hc (-1) a b)) by
          dsimp only [Φ'', Hc, fa, fb]; ring]
    exact (aLA (mlL (aLA (hb 1 1 1 P1 P1 P1) (hb 1 (-1) (-1) P1 N1 N1)) (by dsimp [p]; linarith))
      (mlL (aLA (hb (-1) 1 (-1) N1 P1 N1) (hb (-1) (-1) 1 N1 N1 P1)) (by dsimp [q]; linarith))).trans_eq
        (by dsimp [p, q]; ring)
  have hres : Φ 1 - Φ 0 ≤ E := hΦ_diff ▸ (mlL (by linarith only [hΦ''0_le, hΦ''_diff] : Φ'' d ≤ E) hcI.1.le).trans
    (by linarith only [mlR hcI.2.le (by dsimp [E]; psv : 0 ≤ E)])
  linarith only [hres, (by
      dsimp only [Φ, fa, fb, p, q]; simp;
      ring : Φ 1 = ((1 + ρ) / 4) * (gQ ρ (a + da) (b + db) + gQ ρ (a - da) (b - db)) + ((1 - ρ) / 4) * (gQ ρ (a +
      da) (b - db) + gQ ρ (a - da) (b + db))), (by dsimp only [Φ, fa, fb]; simp; ring : Φ 0 = gQ ρ a b)]
/-- Discrete coordinate partial derivative `∂_i f(y) = (f(y[i := false]) - f(y[i := true])) / 2`. -/
noncomputable def cubeDeriv {n : ℕ} (i : Fin n) (f : (Fin n → Bool) → ℝ) (y : Fin n → Bool) : ℝ :=
  (f (fUp y i false) - f (fUp y i true)) / 2
local notation "cD" => cubeDeriv
private lemma cdAvg0 {n : ℕ} (f : (BN (n + 1)) → ℝ) (j : Fin n) (y : BN n) : cD j (fun z =>
      (f (fCn false z) + f (fCn true z)) / 2) y = (cD j.succ f (fCn false y) + cD j.succ f (fCn true y)) / 2 := by
  unfold cubeDeriv; have hf : ∀ b0 b : Bool, Fin.cons (α := fun _ =>
    Bool) b0 (fUp y j b) = fUp (Fin.cons (α := fun _ => Bool) b0 y) j.succ b := fun b0 b => by
    ext k; cases k using Fin.cases with
    | zero => rw [Function.update_of_ne (Fin.succ_ne_zero j).symm]; rfl
    | succ k' => simp [Function.update, Fin.succ_inj]
  simp only [hf false false, hf false true, hf true false, hf true true]; ring
private lemma jCub2 (u v : ℝ) : |(u + v) / 2| ^ 3 ≤ (|u| ^ 3 + |v| ^ 3) / 2 := by
  have h1 : |(u + v) / 2| ≤ (|u| + |v|) / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; exact dlR (abs_add_le u v) (by norm_num)
  exact (pow_le_pow_left₀ (aNn _) h1 3).trans (by nlinarith [sqNn (|u| - |v|), aNn u, aNn v])
/-- Correlated Boolean expectation `𝔼_{(x,y) ~ ρ}[F(x, y)]` using `MOO10.noiseKernel`. -/
noncomputable def expectBoolCorr {n : ℕ} (ρ : ℝ) (F : (Fin n → Bool) → (Fin n → Bool) → ℝ) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ * ∑ x : BN n, ∑ y : BN n, nK ρ x y * F x y
local notation "eBC" => expectBoolCorr
private lemma ebcAdd {n : ℕ} (ρ : ℝ) (F G : (BN n) → (BN n) → ℝ) : eBC ρ (fun x y =>
  F x y + G x y) = eBC ρ F + eBC ρ G := by unfold expectBoolCorr; simp_rw [mul_add, sAdd]; ring
private lemma ebcMono {n : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {F G : (BN n) → (BN n) → ℝ} (hFG : ∀ x y,
  F x y ≤ G x y) : eBC ρ F ≤ eBC ρ G := by
  unfold expectBoolCorr; exact mlL (sLe fun x _ => sLe fun y _ => mlL (hFG x y) (nKnn (by linarith) hρ1 x y)) (by psv)
private lemma ebCons {n : ℕ} (f : (BN (n + 1)) → ℝ) : eB f = (eB (fun y => f (fCn false y)) + eB (fun y =>
  f (fCn true y))) / 2 := by unfold expectBool; rw [sum_boolCons, pow_succ', mul_inv]; ring
private lemma ebcCons {n : ℕ} (ρ : ℝ) (F : (BN (n + 1)) → (BN (n + 1)) → ℝ) :
    eBC ρ F = eBC ρ (fun y₁ y₂ => ((1 + ρ) / 4) * (F (fCn false y₁) (fCn false y₂) + F (fCn true y₁) (fCn true y₂)) +
      ((1 - ρ) / 4) * (F (fCn false y₁) (fCn true y₂) + F (fCn true y₁) (fCn false y₂))) := by
  unfold expectBoolCorr; rw [sum_boolCons];
  have hsplit : ∀ x₁ : Bool, ∑ z₁ : BN n, ∑ x₂ : BN (n + 1), nK ρ (fCn x₁ z₁) x₂ * F (fCn x₁ z₁) x₂ =
      ∑ z₁ : BN n, ∑ z₂ : BN n, nK ρ z₁ z₂ *
        (((1 + ρ * boolToSign x₁) / 2) * F (fCn x₁ z₁) (fCn false z₂) + ((1 - ρ * boolToSign x₁) / 2) * F (fCn x₁ z₁)
        (fCn true z₂)) := fun x₁ => by
    refine sCg fun z₁ _ => ?_; rw [sum_boolCons, ← sAdd]; refine sCg fun z₂ _ => ?_
    have hk : ∀ x₂ : Bool, nK ρ (fCn x₁ z₁) (fCn x₂ z₂) = ((1 + ρ * boolToSign x₁ * boolToSign x₂) / 2) * nK ρ z₁ z₂ :=
      fun x₂ => by
      unfold noiseKernel; rw [pUS];
      cases x₁ <;> cases x₂ <;> simp only [boolToSign, Fin.cons_zero, Fin.cons_succ, Bool.true_eq_false,
        Bool.false_eq_true, ↓reduceIte] <;> ring
    rw [hk false, hk true]; cases x₁ <;> simp only [boolToSign, Bool.false_eq_true, ↓reduceIte] <;> ring
  rw [hsplit false, hsplit true, ← sAdd, pow_succ', mul_inv, mul_comm (2⁻¹ : ℝ) ((2 : ℝ) ^ n)⁻¹, mul_assoc]; congr 1
  rw [mSum]; refine sCg fun z₁ _ => ?_; rw [← sAdd, mSum]; refine sCg fun z₂ _ => ?_; simp [boolToSign]; ring
private lemma ebcL {n : ℕ} {ρ : ℝ} (_hρ : |ρ| ≤ 1) (f : (BN n) → ℝ) : eBC ρ (fun x _ => f x) = eB f := by
  unfold expectBoolCorr expectBool; congr 1; refine sCg fun x _ => ?_; rw [← sMul, nK1, one_mul]
private lemma ebcR {n : ℕ} {ρ : ℝ} (_hρ : |ρ| ≤ 1) (g : (BN n) → ℝ) : eBC ρ (fun _ y => g y) = eB g := by
  unfold expectBoolCorr expectBool; congr 1; rw [sCm]; refine sCg fun y _ => ?_; rw [← sMul]
  have hsym : ∑ x : BN n, nK ρ x y = 1 := by
    simp_rw [fun x =>
    show noiseKernel ρ x y = noiseKernel ρ y x by
      unfold noiseKernel; exact Finset.prod_congr rfl fun _ _ => by simp_rw [eq_comm]]; exact nK1 ρ y
  rw [hsym, one_mul]
/-- Discrete inductive Borell inequality on `{0, 1}ⁿ` for `[ε, 1 - ε]`-valued functions (no CLT invariance). -/
theorem discrete_borell_induction : ∀ (n : ℕ) {ρ ε : ℝ}, 0 ≤ ρ → ρ < 1 → 0 < ε → ε < 1 / 2 →
      ∀ (f g : (Fin n → Bool) → ℝ), (∀ x, ε ≤ f x ∧ f x ≤ 1 - ε) → (∀ y, ε ≤ g y ∧ g y ≤ 1 - ε) →
      expectBoolCorr ρ (fun x y => gaussianQuadrant ρ (f x) (g y)) ≤ gaussianQuadrant ρ (expectBool f) (expectBool g) +
        (6 * borellHessLipConst ρ ε) * ∑ i : Fin n, (expectBool (fun y => |cubeDeriv i f y| ^ 3) + expectBool (fun y =>
          |cubeDeriv i g y| ^ 3))
  | 0, ρ, ε, _, _, _, _, f, g, _, _ => by
    have hs : ∀ h : (BN 0) → ℝ, eB h = h Fin.elim0 := fun h => by
      unfold expectBool; rw [sumSub Fin.elim0]; simp [pow_zero]
    unfold expectBoolCorr; rw [hs f, hs g, sumSub Fin.elim0, sumSub Fin.elim0]; simp [noiseKernel]
  | n + 1, ρ, ε, hρ0, hρ1, hε0, hε1, f, g, hf, hg => by
    let a (y : BN n) := (f (fCn false y) + f (fCn true y)) / 2;
    let da (y : BN n) := (f (fCn false y) - f (fCn true y)) / 2
    let b (y : BN n) := (g (fCn false y) + g (fCn true y)) / 2;
    let db (y : BN n) := (g (fCn false y) - g (fCn true y)) / 2; let L := 6 * bHL ρ ε
    have hmid : ∀ {h : (BN (n + 1)) → ℝ}, (∀ x, ε ≤ h x ∧ h x ≤ 1 - ε) → ∀ y,
      ε ≤ (h (fCn false y) + h (fCn true y)) / 2 ∧ (h (fCn false y) + h (fCn true y)) / 2 ≤ 1 - ε :=
      fun hh y => ⟨by linarith [(hh (fCn false y)).1, (hh (fCn true y)).1],
        by linarith [(hh (fCn false y)).2, (hh (fCn true y)).2]⟩
    have hpt : ∀ y₁ y₂ : BN n,
      ((1 + ρ) / 4) * (gQ ρ (f (fCn false y₁)) (g (fCn false y₂)) + gQ ρ (f (fCn true y₁)) (g (fCn true y₂))) +
        ((1 - ρ) / 4) * (gQ ρ (f (fCn false y₁)) (g (fCn true y₂)) + gQ ρ (f (fCn true y₁)) (g (fCn false y₂))) ≤
          gQ ρ (a y₁) (b y₂) + L * (|da y₁| ^ 3 + |db y₂| ^ 3) := fun y₁ y₂ => by
      have hf0 : a y₁ + da y₁ = f (fCn false y₁) := (by dsimp [a, da]; ring);
      have hf1 : a y₁ - da y₁ = f (fCn true y₁) := (by dsimp [a, da]; ring)
      have hg0 : b y₂ + db y₂ = g (fCn false y₂) := (by dsimp [b, db]; ring);
      have hg1 : b y₂ - db y₂ = g (fCn true y₂) := (by dsimp [b, db]; ring); rw [← hf0, ← hf1, ← hg0, ← hg1]
      exact twoPoint_gaussianQuadrant_bound hρ0 hρ1 hε0 hε1 (hf0 ▸ (hf _).1) (hf0 ▸ (hf _).2) (hf1 ▸ (hf _).1)
        (hf1 ▸ (hf _).2) (hg0 ▸ (hg _).1) (hg0 ▸ (hg _).2) (hg1 ▸ (hg _).1) (hg1 ▸ (hg _).2)
    have hρ_abs : |ρ| ≤ 1 := abs_le.2 ⟨by linarith, hρ1.le⟩;
    have hstep1 := (ebcCons ρ (fun x y => gQ ρ (f x) (g y))).le.trans (ebcMono hρ0 hρ1.le hpt)
    have hcorr_err : eBC ρ (fun y₁ y₂ => L * (|da y₁| ^ 3 + |db y₂| ^ 3)) = L * (eB (fun y₁ =>
      |da y₁| ^ 3) + eB (fun y₂ => |db y₂| ^ 3)) := by
      have hcm : ∀ u : (BN n) → ℝ, eB (fun y => L * u y) = L * eB u := fun u => by unfold expectBool; rw [← mSum]; ring
      rw [show (fun y₁ y₂ : Fin n → Bool => L * (|da y₁| ^ 3 + |db y₂| ^ 3)) = fun y₁ y₂ =>
        L * |da y₁| ^ 3 + L * |db y₂| ^ 3 by ext; ring, ebcAdd, ebcL hρ_abs _, ebcR hρ_abs _, hcm, hcm]; ring
    have hmean_eq : ∀ h : (BN (n + 1)) → ℝ, eB (fun y => (h (fCn false y) + h (fCn true y)) / 2) = eB h := fun h => by
      rw [ebCons h]; unfold expectBool; simp_rw [div_eq_mul_inv, add_mul, sAdd, ← sMul]; ring
    have hd0_eq : ∀ h : (BN (n + 1)) → ℝ, eB (fun y => |(h (fCn false y) - h (fCn true y)) / 2| ^ 3) = eB (fun y =>
      |cD 0 h y| ^ 3) := fun h => by
      rw [ebCons (fun y => |cD 0 h y| ^ 3)]
      have hc : ∀ b0 : Bool, (fun y : Fin n → Bool => |cD 0 h (fCn b0 y)| ^ 3) = fun y =>
        |(h (fCn false y) - h (fCn true y)) / 2| ^ 3 := fun b0 => funext fun y => by
        unfold cubeDeriv; have h0 : ∀ b : Bool, fUp (Fin.cons (α := fun _ => Bool) b0 y) 0 b = fCn b y := fun b => by
          ext k; cases k using Fin.cases <;> simp
        rw [h0 false, h0 true]
      rw [hc false, hc true]; ring
    have hsucc : ∀ h : (BN (n + 1)) → ℝ, ∑ j : Fin n,
      eB (fun y => |cD j (fun z => (h (fCn false z) + h (fCn true z)) / 2) y| ^ 3) ≤ ∑ j : Fin n,
      eB (fun y => |cD j.succ h y| ^ 3) := fun h => sLe fun j _ => by
      rw [ebCons (fun y => |cD j.succ h y| ^ 3)]
      have hmono : eB (fun y => |cD j (fun z => (h (fCn false z) + h (fCn true z)) / 2) y| ^ 3) ≤ eB (fun y =>
        (|cD j.succ h (fCn false y)| ^ 3 + |cD j.succ h (fCn true y)| ^ 3) / 2) := by
        unfold expectBool; exact mlL (sLe fun y _ => by rw [cdAvg0]; exact jCub2 _ _) (by psv)
      exact hmono.trans_eq (by unfold expectBool; simp_rw [div_eq_mul_inv, add_mul, sAdd, ← sMul]; ring)
    have hCnn : 0 ≤ L := mNn (by norm_num) (bHLnn (abs_lt.2 ⟨by linarith, hρ1⟩) hε0);
    have hih := discrete_borell_induction n hρ0 hρ1 hε0 hε1 a b (hmid hf) (hmid hg)
    rw [ebcAdd, hcorr_err, hd0_eq f, hd0_eq g] at hstep1; rw [hmean_eq f, hmean_eq g, sAdd] at hih
    have hfa := mlL (hsucc f) hCnn; have hgb := mlL (hsucc g) hCnn
    rw [sAdd, Fin.sum_univ_succ, Fin.sum_univ_succ]; nlinarith
private lemma nsEbc {n : ℕ} (ρ : ℝ) (f : (BN n) → ℝ) : noiseStab ρ f = eBC ρ (fun x y => f x * f y) := by
  rw [noiseStab_eq_expectBool_mul]; unfold expectBool expectBoolCorr
  congr 1; refine sCg fun x _ => ?_; dsimp only; rw [noiseOp_eq_kernel_sum, mSum]; exact sCg fun y _ => by ring
private lemma cdFcEq {n : ℕ} (i : Fin n) (f : (BN n) → ℝ) (y : BN n) :
    cD i f y = evalPoly (fun T : Finset (Fin n) => if i ∈ T then 0 else fC f (insert i T)) (bVS y) := by
  unfold cubeDeriv; rw [← fourier_expansion f (fUp y i false), ← fourier_expansion f (fUp y i true)]
  unfold evalPoly; rw [← sSub, Finset.sum_div]
  have hterm : ∀ S : Finset (Fin n), (fC f S * monomial S (bVS (fUp y i false)) -
      fC f S * monomial S (bVS (fUp y i true))) / 2 =
      if i ∈ S then fC f S * monomial (S.erase i) (bVS y) else 0 := fun S => by
    by_cases hi : i ∈ S
    · have hp : ∀ b : Bool, monomial S (bVS (fUp y i b)) = boolToSign b * monomial (S.erase i) (bVS y) := fun b => by
        unfold monomial; rw [← Finset.mul_prod_erase S _ hi]
        exact congrArg₂ (· * ·) (by simp [boolVecToSign, Function.update]) (Finset.prod_congr rfl fun j hj =>
          by simp [boolVecToSign, Function.update, (Finset.mem_erase.1 hj).1])
      simp [hi, hp false, hp true, boolToSign]
    · have heq : monomial S (bVS (fUp y i false)) = monomial S (bVS (fUp y i true)) := by
        unfold monomial; exact Finset.prod_congr rfl fun j hj => by
          simp [boolVecToSign, Function.update, (show j ≠ i from fun h => hi (h ▸ hj))]
      simp [hi, heq]
  simp_rw [hterm];
  rw [← Finset.sum_filter, show (∑ T : Finset (Fin n), (if i ∈ T then 0 else fC f (insert i T)) * monomial T (bVS y)) =
      ∑ T ∈ Finset.filter (fun T : Finset (Fin n) => i ∉ T) fUn, fC f (insert i T) * monomial T (bVS y) by
        rw [Finset.sum_filter]; exact sCg fun T _ => by split_ifs <;> simp]
  exact Finset.sum_bij (fun S _ => S.erase i) (fun _ _ => by simp [Finset.mem_erase])
    (fun S₁ h₁ S₂ h₂ heq =>
      by rw [← Finset.insert_erase (Finset.mem_filter.1 h₁).2, ← Finset.insert_erase (Finset.mem_filter.1 h₂).2, heq])
    (fun T hT => ⟨insert i T, Finset.mem_filter.2 ⟨mUn _, Finset.mem_insert_self _ _⟩,
      Finset.erase_insert (Finset.mem_filter.1 hT).2⟩)
    (fun S hS => by rw [Finset.insert_erase (Finset.mem_filter.1 hS).2])
private lemma mpwInv1 {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) : ∀ m : ℕ, (m : ℝ) * r ^ m ≤ 1 / (1 - r)
  | 0 => by simp; linarith
  | m + 1 => by
    have hsum : (1 - r) * ∑ j ∈ Rn m, r ^ j = 1 - r ^ (m + 1) := (by linarith [geom_sum_mul r (m + 1)])
    have hle : ((m + 1 : ℕ) : ℝ) * r ^ m ≤ ∑ j ∈ Rn m, r ^ j :=
      (by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] : ((m + 1 : ℕ) : ℝ) * r ^ m = ∑ _j ∈ Rn m,
        r ^ m).trans_le (sLe fun _ hj => pow_le_pow_of_le_one hr0 hr1.le (mRn hj))
    have h1 : (1 - r) * (((m + 1 : ℕ) : ℝ) * r ^ m) ≤ 1 := (by nlinarith [pow_nonneg hr0 (m + 1)])
    exact (pow_succ r m ▸ mlL (nLr (pow_nonneg hr0 m) hr1.le) (by psv)).trans
      ((le_div_iff₀ (by linarith)).2 (by linarith))
private lemma tdX1 {V : Type*} (v : V) : (MvPolynomial.X v : MP V).totalDegree ≤ 1 := (MvPolynomial.totalDegree_X v).le
private lemma sCh (n k : ℕ) : (k + 1) * nCh (n + 1) (k + 1) = (n + 1) * nCh n k :=
  (mul_comm _ _).trans (Nat.add_one_mul_choose_eq n k).symm
private lemma ch1L (m j : ℕ) (hj : j ≤ m) : (m + 1 - j) * nCh (m + 1) j = (m + 1) * nCh m j := by
  have h := sCh m (m - j);
  rw [Nat.choose_symm hj, show m - j + 1 = m + 1 - j by omega, Nat.choose_symm (by omega : j ≤ m + 1)] at h;
  simpa [mul_comm] using h
private lemma ch2L (m j : ℕ) : (j + 2) * (j + 1) * nCh (m + 2) (j + 2) = (m + 2) * (m + 1) * nCh m j := by
  have h1 := sCh (m + 1) (j + 1); have h2 := sCh m j
  calc (j + 2) * (j + 1) * nCh (m + 2) (j + 2) = (j + 1) * ((j + 2) * nCh (m + 2) (j + 2)) := by ring
    _ = (m + 2) * ((j + 1) * nCh (m + 1) (j + 1)) := by rw [h1]; ring
    _ = (m + 2) * (m + 1) * nCh m j := by rw [h2]; ring
private lemma lpFin {α : Type*} [CommMonoid α] : ∀ L : List α, L.prod = ∏ i : Fin L.length, L.get i
  | [] => by simp
  | x :: xs => by
        rw [List.prod_cons, show (∏ i : Fin (x :: xs).length, (x :: xs).get i) = (x :: xs).get 0 * ∏ i : Fin xs.length,
        (x :: xs).get i.succ from pUS (fun i : Fin (xs.length + 1) => (x :: xs).get i), List.get_cons_zero, lpFin xs];
        rfl
private def bNotEq : Bool ≃ Bool := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
/-! ## Section 2C: `DMN '16` Explicit `O(poly(1/η, 1/(1-ρ)))`-Degree SoS Certificate -/
/-- Index variable `f(x)` on `{0, 1}^n` in `MvPolynomial (Fin n → Bool) ℝ`. -/
noncomputable def fIndPoly {n : ℕ} (x : Fin n → Bool) : MvPolynomial (Fin n → Bool) ℝ := MvPolynomial.X x
/-- Symbolic expectation polynomial `𝔼[F] = 2^{-n} ∑_x F_x` (degree `1`). -/
noncomputable def expectIndPoly (n : ℕ) : MvPolynomial (Fin n → Bool) ℝ := ((2 : ℝ) ^ n)⁻¹ • ∑ x : BN n, fIndPoly x
local notation "eIP" => expectIndPoly
/-- Symbolic Walsh–Fourier coefficient `F̂(s) = 2^{-n} ∑_x χ_s(x) F_x` (degree `1`). -/
noncomputable def fourierIndPoly {n : ℕ} (s : Fin n → Bool) : MvPolynomial (Fin n → Bool) ℝ :=
  ((2 : ℝ) ^ n)⁻¹ • ∑ x : BN n, boolChi s x • fIndPoly x
/-- Symbolic coordinate-`i` influence polynomial `Inf_i(F) = ∑_{s_i = true} F̂(s)²` (degree `2`). -/
noncomputable def infIndPoly {n : ℕ} (i : Fin n) : MvPolynomial (Fin n → Bool) ℝ :=
  ∑ s : BN n, if s i then fourierIndPoly s ^ 2 else 0
local notation "iIP" => infIndPoly
/-- Symbolic noise-stability polynomial `Stab_ρ(F) = ∑_s ρ^{|s|} F̂(s)²` (degree `2`). -/
noncomputable def noiseStabIndPoly {n : ℕ} (ρ : ℝ) : MvPolynomial (Fin n → Bool) ℝ :=
  ∑ s : BN n, (ρ ^ bW s) • fourierIndPoly s ^ 2
local notation "fP" => fIndPoly
local notation "χP" => fourierIndPoly
/-- Bijection between Boolean indicator masks `s : Fin n → Bool` and subsets `S : Finset (Fin n)`. -/
def boolToFinset {n : ℕ} : (Fin n → Bool) ≃ Finset (Fin n) where
  toFun s := Finset.univ.filter fun i => s i = true
  invFun S i := decide (i ∈ S)
  left_inv s := funext fun i => by cases h : s i <;> simp [h]
  right_inv S := by ext i; simp
local notation "bTF" => boolToFinset
/-- Cardinality of `boolToFinset s` equals `boolWt s`. -/
lemma boolToFinset_card {n : ℕ} (s : Fin n → Bool) : (boolToFinset s).card = boolWt s := by
  unfold boolWt; dsimp [boolToFinset]; rw [Finset.card_filter]
/-- Equivalence between `boolChi s x` and `monomial`. -/
lemma boolChi_eq_monomial {n : ℕ} (s x : Fin n → Bool) : boolChi s x = monomial (boolToFinset s) (boolVecToSign x) := by
  unfold boolChi monomial boolVecToSign boolToSign boolSgn boolToFinset
  rw [← Finset.prod_filter_mul_prod_filter_not fUn (fun i => s i = true) (fun i => if s i && x i then (-1 : ℝ) else 1),
    Finset.prod_congr rfl (fun i hi => by
        simp [(Finset.mem_filter.1 hi).2] : ∀ i ∈ Finset.univ.filter (fun i => s i = true),
        (if s i && x i then (-1 : ℝ) else 1) = if x i then (-1 : ℝ) else 1),
    Finset.prod_eq_one (fun i hi => by
        simp [Bool.eq_false_iff.2 (Finset.mem_filter.1 hi).2] : ∀ i ∈ Finset.univ.filter (fun i => ¬s i = true),
        (if s i && x i then (-1 : ℝ) else 1) = 1), mul_one]; rfl
/-- Point evaluation of `fourierIndPoly s` recovers `fourierCoeff`. -/
lemma eval_fourierIndPoly {n : ℕ} (f : (Fin n → Bool) → ℝ) (s : Fin n → Bool) : MvPolynomial.eval f (fourierIndPoly s) =
  fourierCoeff f (boolToFinset s) := by
  unfold fourierIndPoly fourierCoeff expectBool fIndPoly; simp only [smC, map_mul, eC, map_sum, MvPolynomial.eval_X]
  exact congrArg _ (sCg fun x _ => by rw [boolChi_eq_monomial, mul_comm])
/-- Point evaluation of `infIndPoly i` recovers `infCoord`. -/
lemma eval_infIndPoly {n : ℕ} (f : (Fin n → Bool) → ℝ) (i : Fin n) : MvPolynomial.eval f (infIndPoly i) =
  infCoord (fourierCoeff f) i := by
  unfold infIndPoly infCoord; rw [map_sum, show ∑ s : BN n, ME f (if s i then χP s ^ 2 else 0) = ∑ s : BN n,
    if i ∈ bTF s then fC f (bTF s) ^ 2 else 0 from sCg fun s _ => by
    have hm : (i ∈ bTF s) ↔ s i = true := (by simp [boolToFinset]);
    by_cases hi : s i = true <;> simp [hi, mt hm.1, map_pow, eval_fourierIndPoly, hm], Finset.sum_filter]
  exact Fintype.sum_equiv bTF _ _ fun _ => rfl
/-- Point evaluation of `noiseStabIndPoly ρ` recovers `noiseStab`. -/
lemma eval_noiseStabIndPoly {n : ℕ} (ρ : ℝ) (f : (Fin n → Bool) → ℝ) : MvPolynomial.eval f (noiseStabIndPoly ρ) =
  noiseStab ρ f := by
  unfold noiseStabIndPoly noiseStab; rw [map_sum, show ∑ s : BN n, ME f ((ρ ^ bW s) • χP s ^ 2) = ∑ s : BN n,
    ρ ^ (bTF s).card * fC f (bTF s) ^ 2 from sCg fun s _ => by
    simp only [smC, map_mul, eC, map_pow, eval_fourierIndPoly, boolToFinset_card]]
  exact Fintype.sum_equiv bTF _ _ fun _ => rfl
private lemma tdFI {n : ℕ} (s : BN n) : (χP s).totalDegree ≤ 1 := by
  unfold fourierIndPoly fIndPoly; exact (tdSm _ _).trans (tdFS fun x _ => (tdSm _ _).trans (tdX1 x))
/-- Degree-`D` Boolean-cube pseudoexpectation with `[0, 1]` box constraints, mean `μ`, and low-influence SoS. -/
structure IsBoolCubeLowInfPE (n : ℕ) (μ τ₀ : ℝ) (D : ℕ) (PE : PseudoExpectation (Fin n → Bool) D) : Prop where
  -- Exact mean constraint `P * (𝔼[F] - μ) = 0` in `PE` up to degree `D`.
  mean_eq : ∀ P : MvPolynomial (Fin n → Bool) ℝ, P.totalDegree + 1 ≤ D → PE.val (P * (expectIndPoly n -
    MvPolynomial.C μ)) = 0
  -- Positivity over `[0, 1]^{2^n}` box multipliers `(∏ F_x) * (∏ (1 - F_y)) * Q²`.
  box_nonneg : ∀ (a b : ℕ) (φ : Fin a → Fin n → Bool) (ψ : Fin b → Fin n → Bool) (Q : MvPolynomial (Fin n → Bool) ℝ),
    a + b + 2 * Q.totalDegree ≤ D → 0 ≤ PE.val ((∏ j : Fin a, fIndPoly (φ j)) * (∏ k : Fin b, (1 - fIndPoly (ψ k))) *
      Q ^ 2)
  -- Low-influence SoS constraint `0 ≤ 𝔼̃[Q² · (τ₀ - Inf_i(F))]` for `2 deg(Q) + 2 ≤ D`.
  low_inf_sos : ∀ (i : Fin n) (Q : MvPolynomial (Fin n → Bool) ℝ), 2 * Q.totalDegree + 2 ≤ D → 0 ≤ PE.val (Q ^ 2 *
    (MvPolynomial.C τ₀ - infIndPoly i))
local notation "LIp" => IsBoolCubeLowInfPE
/-- Any `[0, 1]`-valued `f` with mean `μ` and `max_i Inf_i(f) ≤ τ₀` yields `IsBoolCubeLowInfPE` via `evalPE`. -/
lemma evalPE_isBoolCubeLowInfPE {n : ℕ} {μ τ₀ : ℝ} (D : ℕ) {f : (Fin n → Bool) → ℝ}
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hμ : expectBool f = μ) (hinf : ∀ i : Fin n, infCoord (fourierCoeff f) i ≤ τ₀) :
    IsBoolCubeLowInfPE n μ τ₀ D (PseudoExpectation.evalPE D f) :=
  { mean_eq := fun _ _ =>
    by
      simp [PseudoExpectation.evalPE,
      show ME f (eIP n) = μ by
        unfold expectIndPoly fIndPoly; rw [smC, map_mul, eC, map_sum]; simp_rw [MvPolynomial.eval_X]; exact hμ],
    box_nonneg := fun a b φ ψ Q _ => by
      dsimp [PseudoExpectation.evalPE, fIndPoly];
      simp only [map_mul, map_prod, map_pow, map_sub, map_one, MvPolynomial.eval_X]
      exact mNn (mNn (Finset.prod_nonneg fun j _ => (hf (φ j)).1) (Finset.prod_nonneg fun k _ =>
        by linarith [(hf (ψ k)).2])) (sqNn _),
    low_inf_sos := fun i Q _ => by
      dsimp [PseudoExpectation.evalPE]; simp only [map_mul, map_pow, map_sub, eC, eval_infIndPoly];
      exact mNn (sqNn _) (sub_nonneg.2 (hinf i)) }
/-- Uniform `n`-dictator pseudoexpectation separating degree-`2` from degree-`6` low-influence SoS. -/
noncomputable def randomDictatorPE (n D : ℕ) (hn : 1 ≤ n) : PseudoExpectation (Fin n → Bool) D :=
  { val := fun P => (n : ℝ)⁻¹ * ∑ i : Fin n, ME (fun x => if x i then (0 : ℝ) else 1) P,
    map_add := fun P Q => by
      simp_rw [map_add, sAdd]; ring, map_smul := fun c P => by simp only [smC, map_mul, eC, ← mSum]; ring,
    map_one := by
      simp_rw [map_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one];
      field_simp [Nat.cast_ne_zero.2 (by omega : n ≠ 0)],
    nonneg_sq := fun Q _ => mNn (by psv) (sNn fun _ _ => by rw [map_pow]; exact sqNn _) }
private lemma sum0j {n : ℕ} (j : Fin n) (F : Finset (Fin n) → ℝ) (hF : ∀ S, S ≠ ∅ → S ≠ {j} → F S = 0) :
    ∑ S : Finset (Fin n), F S = F ∅ + F {j} :=
  (Finset.sum_subset (Finset.subset_univ ({∅, {j}} : Finset (Finset (Fin n)))) fun S _ hS => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hS; exact hF S hS.1 hS.2).symm.trans
    (Finset.sum_pair (Finset.singleton_ne_empty j).symm)
/-- **`DMN '16` Degree-6 Lower Bound:** `randomDictatorPE` beats Borell (`3/8 > 1/3`) under deg-2 low influence. -/
theorem dmn16_deg6_rules_out_random_dictator {n : ℕ} (hn : 1 ≤ n) {τ₀ : ℝ} (hτ0 : 0 < τ₀) (hτ1 : τ₀ < 1 / 4)
    (hnτ : 1 / (4 * τ₀) ≤ (n : ℝ)) (i : Fin n) : let PE := randomDictatorPE n 6 hn
    (PE.val (eIP n) = 1 / 2) ∧ (∀ i₀ : Fin n, PE.val (iIP i₀) ≤ τ₀) ∧
    (PE.val (noiseStabIndPoly (1 / 2)) = 3 / 8 ∧ 1 / 3 < PE.val (noiseStabIndPoly (1 / 2))) ∧
    PE.val (iIP i ^ 2 * (MC τ₀ - iIP i)) < 0 := by
  intro PE; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn; let d (j : Fin n) (x : BN n) : ℝ := if x j then 0 else 1
  have hd_four : ∀ (j : Fin n) (S : Finset (Fin n)),
    fC (d j) S = if S = ∅ then 1 / 2 else if S = {j} then 1 / 2 else 0 :=
    fun j S => by
    let cf (T : Finset (Fin n)) : ℝ := if T = ∅ then 1 / 2 else if T = {j} then 1 / 2 else 0
    have heq : d j = evalPoly cf ∘ bVS := funext fun x => by
      dsimp [evalPoly]; have hs0 := sum0j j (fun T => cf T * monomial T (bVS x)) fun T h0 hj => by simp [cf, h0, hj]
      have hrhs : cf ∅ * monomial ∅ (bVS x) + cf {j} * monomial {j} (bVS x) = (1 + bVS x j) / 2 := by
        simp [cf, monomial]; ring
      dsimp [d, boolVecToSign, boolToSign] at hs0 hrhs ⊢; rw [hs0, hrhs]; cases x j <;> norm_num
    unfold fourierCoeff; rw [show (fun x => d j x * monomial S (bVS x)) =
        fun x => evalPoly cf (bVS x) * evalPoly (fun T => if T = S then 1 else 0) (bVS x) by
        ext x; rw [← Function.comp_apply (f := evalPoly _), ← heq]; simp [evalPoly],
      ← ePRad (fun v => evalPoly cf v * evalPoly (fun T => if T = S then 1 else 0) v),
      expectProd_evalPoly_mul (E := rademacherEnsemble n) (fun _ => rRVS)]; simp [cf]
  have hd_mean : ∀ j : Fin n, eB (d j) = 1 / 2 := fun j => by simpa [fourierCoeff, monomial_empty] using hd_four j ∅
  have hd_inf : ∀ j i₀ : Fin n, infCoord (fC (d j)) i₀ = if j = i₀ then 1 / 4 else 0 := fun j i₀ => by
    unfold infCoord; simp_rw [hd_four j]; by_cases hij : j = i₀
    · subst hij; rw [Finset.sum_eq_single ({j} : Finset (Fin n)) (fun S hSf hS => by
        simp [Finset.ne_empty_of_mem (Finset.mem_filter.1 hSf).2, hS])
        (fun h => (h (Finset.mem_filter.2 ⟨mUn _, Finset.mem_singleton_self j⟩)).elim)]; simp; norm_num
    · rw [Finset.sum_eq_zero fun S hSf => by
        have hi := (Finset.mem_filter.1 hSf).2; simp [Finset.ne_empty_of_mem hi, show S ≠ {j} from fun h =>
          hij (by subst h; exact (Finset.mem_singleton.1 hi).symm)]]
      simp [hij]
  have hd_stab : ∀ j : Fin n, noiseStab (1 / 2) (d j) = 3 / 8 := fun j => by
    unfold noiseStab; simp_rw [hd_four j]; rw [sum0j j _ fun S h0 hj => by simp [h0, hj]]; simp; norm_num
  have hsc_u : ∀ c : ℝ, (n : ℝ)⁻¹ * ∑ _ : Fin n, c = c := fun c => by simp; field_simp [hn_pos.ne']
  have hmean : PE.val (eIP n) = 1 / 2 := by
    have hev : ∀ j : Fin n, ME (d j) (eIP n) = 1 / 2 := fun j => by
      unfold expectIndPoly fIndPoly; rw [smC, map_mul, eC, map_sum]; simp_rw [MvPolynomial.eval_X]; exact hd_mean j
    change (n : ℝ)⁻¹ * ∑ j : Fin n, ME (d j) (eIP n) = 1 / 2; simp_rw [hev]; exact hsc_u _
  have hinf2 : ∀ i₀ : Fin n, PE.val (iIP i₀) ≤ τ₀ := fun i₀ => by
    change (n : ℝ)⁻¹ * ∑ j : Fin n, ME (d j) (iIP i₀) ≤ τ₀
    simp only [eval_infIndPoly, hd_inf, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [show (n : ℝ)⁻¹ * (1 / 4) = 1 / (4 * (n : ℝ)) by ring, div_le_iff₀ (by psv)]
    have hmul := mlR hnτ (by psv : 0 ≤ 4 * τ₀)
    rw [show 1 / (4 * τ₀) * (4 * τ₀) = 1 by field_simp [hτ0.ne']] at hmul; linarith
  have hstab : PE.val (noiseStabIndPoly (1 / 2)) = 3 / 8 := by
    change (n : ℝ)⁻¹ * ∑ j : Fin n, ME (d j) (noiseStabIndPoly (1 / 2)) = 3 / 8
    simp_rw [eval_noiseStabIndPoly, hd_stab]; exact hsc_u _
  have hdeg6 : PE.val (iIP i ^ 2 * (MC τ₀ - iIP i)) < 0 := by
    change (n : ℝ)⁻¹ * ∑ j : Fin n, ME (d j) (iIP i ^ 2 * (MC τ₀ - iIP i)) < 0
    have hev : ∀ j : Fin n, ME (d j) (iIP i ^ 2 * (MC τ₀ - iIP i)) = if j = i then (1 / 16 : ℝ) * (τ₀ - 1 / 4) else 0 :=
      fun j => by
        rw [map_mul, map_pow, map_sub, eC, eval_infIndPoly, hd_inf j i]; by_cases hji : j = i <;> simp [hji]; norm_num
    simp only [hev, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; exact mul_neg_of_pos_of_neg (by psv) (by linarith)
  exact ⟨hmean, hinf2, ⟨hstab, by linarith⟩, hdeg6⟩
/-- Nonnegative combination of Boolean-cube box generators `{fIndPoly x, 1 - fIndPoly x}`. -/
def IsBoxLinearForm {n : ℕ} (w : MvPolynomial (Fin n → Bool) ℝ) : Prop :=
  ∃ (c₁ c₂ : (BN n) → ℝ), (∀ x, 0 ≤ c₁ x ∧ 0 ≤ c₂ x) ∧ w = ∑ x : BN n, c₁ x • fP x + ∑ x : BN n, c₂ x • (1 - fP x)
local notation "Bx" => IsBoxLinearForm
private lemma bxDeg {n : ℕ} {w : MB n} (hw : Bx w) : w.totalDegree ≤ 1 := by
  obtain ⟨c₁, c₂, _, rfl⟩ := hw;
  refine (tdA _ _).trans (max_le (tdFS fun x _ => (tdSm _ _).trans (by unfold fIndPoly; exact tdX1 x))
    (tdFS fun x _ => (tdSm _ _).trans ((tdS _ _).trans (max_le (by simp) (by unfold fIndPoly; exact tdX1 x)))))
private lemma bxSplH {V : Type*} {n : ℕ} (P Q₁ W Q₂ : MP V) (c₁ c₂ : (BN n) → ℝ) (f : (BN n) → MP V) :
    P * Q₁ * ((∑ x : BN n, c₁ x • f x + ∑ x : BN n, c₂ x • (1 - f x)) * W) * Q₂ =
      (∑ x : BN n, c₁ x • ((f x * P) * Q₁ * W * Q₂)) + (∑ x : BN n, c₂ x • (P * ((1 - f x) * Q₁) * W * Q₂)) := by
  simp only [add_mul, mul_add, mSum, sMul, smC]; congr 1 <;> exact sCg fun _ _ => by ring
private lemma bxNN {n D : ℕ} {μ τ₀ : ℝ} {PE : PEp (BN n) D} (hPE : LIp n μ τ₀ D PE) :
    ∀ (r : ℕ) (w : Fin r → MB n) (Q : MB n), (∀ l, Bx (w l)) → r + 2 * Q.totalDegree ≤ D → 0 ≤ PE.val ((∏ l : Fin r,
      w l) * Q ^ 2) := by
  intro r w Q hw hdeg; have hgen : ∀ (a b : ℕ) (φ : Fin a → BN n) (ψ : Fin b → BN n) (r' : ℕ) (w' : Fin r' → MB n),
      (∀ l, Bx (w' l)) → a + b + r' + 2 * Q.totalDegree ≤ D → 0 ≤ PE.val ((∏ j : Fin a, fP (φ j)) * (∏ k : Fin b,
        (1 - fP (ψ k))) * (∏ l : Fin r', w' l) * Q ^ 2) := by
    intro a b φ ψ r' w' hw' hdeg'; induction r' generalizing a b with
    | zero => simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]; exact hPE.box_nonneg a b φ ψ Q (by omega)
    | succ r' ih =>
      obtain ⟨c₁, c₂, hc, hweq⟩ := hw' 0
      rw [pUS, hweq, bxSplH (∏ j : Fin a, fP (φ j)) (∏ k : Fin b, (1 - fP (ψ k))) (∏ l : Fin r',
        w' l.succ) (Q ^ 2) c₁ c₂ fP, PE.mAd, PE.mFS, PE.mFS]
      refine adNn (sNn fun x _ => ?_) (sNn fun x _ => ?_)
      · rw [PE.mSm, show fP x * ∏ j : Fin a, fP (φ j) = ∏ j : Fin (a + 1), fP (Fin.cons (α := fun _ => BN n) x φ j)
        from (pUS (fun j : Fin (a + 1) => fP (Fin.cons (α := fun _ => BN n) x φ j))).symm]
        exact mNn (hc x).1 (ih (a + 1) b (Fin.cons (α := fun _ => BN n) x φ) ψ (fun l => w' l.succ) (fun l =>
          hw' l.succ) (by omega))
      · rw [PE.mSm, show (1 - fP x) * ∏ k : Fin b, (1 - fP (ψ k)) = ∏ k : Fin (b + 1), (1 - fP (Fin.cons (α := fun _ =>
        BN n) x ψ k)) from (pUS (fun k : Fin (b + 1) => 1 - fP (Fin.cons (α := fun _ => BN n) x ψ k))).symm]
        exact mNn (hc x).2 (ih a (b + 1) φ (Fin.cons (α := fun _ => BN n) x ψ) (fun l => w' l.succ) (fun l =>
          hw' l.succ) (by omega))
  simpa using hgen 0 0 Fin.elim0 Fin.elim0 r w hw (by omega)
private lemma bxNN1 {n D : ℕ} {μ τ₀ : ℝ} {PE : PEp (BN n) D} (hPE : LIp n μ τ₀ D PE) {w : MB n} (hw : Bx w) (hD : 1 ≤ D)
  : 0 ≤ PE.val w := by
  simpa [Fin.prod_univ_one] using bxNN hPE 1 ![w] 1 (fun l => by fin_cases l; exact hw) (by simp [hD])
private lemma bxNN2 {n D : ℕ} {μ τ₀ : ℝ} {PE : PEp (BN n) D} (hPE : LIp n μ τ₀ D PE) {w₁ w₂ : MB n} (hw₁ : Bx w₁)
  (hw₂ : Bx w₂) (hD : 2 ≤ D) : 0 ≤ PE.val (w₁ * w₂) := by
  simpa [Fin.prod_univ_two] using bxNN hPE 2 ![w₁, w₂] 1 (fun l => by fin_cases l; exact hw₁; exact hw₂) (by simp [hD])
private lemma bxSqLe1 {n D : ℕ} {μ τ₀ : ℝ} {PE : PEp (BN n) D} (hPE : LIp n μ τ₀ D PE) {w : MB n} (h1 : Bx (1 - w))
  (h2 : Bx (1 + w)) (hD : 2 ≤ D) : PE.val (w ^ 2) ≤ 1 := by
  have hp := bxNN2 hPE h1 h2 hD; rwa [show (1 - w) * (1 + w) = 1 - w ^ 2 by ring, PE.mSb, PE.map_one, sub_nonneg] at hp
private lemma bxPrdSq {n D : ℕ} {μ τ₀ : ℝ} {PE : PEp (BN n) D} (hPE : LIp n μ τ₀ D PE) (L : List (MB n)) (hL : ∀ x ∈ L,
  Bx x) {Q : MB n} (hQ : L.length + 2 * Q.totalDegree ≤ D) : 0 ≤ PE.val (L.prod * Q ^ 2) := by
  have h := bxNN hPE L.length (fun l => L.get l) Q (fun l => hL _ (List.get_mem _ _)) hQ; rwa [← lpFin] at h
private lemma d1Deg {n : ℕ} {d : MB n} (hdp : Bx (MC (1 / 2 : ℝ) + d)) : d.totalDegree ≤ 1 := by
  rw [show d = (MC (1 / 2 : ℝ) + d) - MC (1 / 2 : ℝ) by ring]; exact (tdS _ _).trans (max_le (bxDeg hdp) (by simp))
private lemma bxF1 {n : ℕ} (x : BN n) : Bx (fP x) :=
  ⟨fun z => if z = x then 1 else 0, fun _ => 0, fun z => ⟨by dsimp; split_ifs <;> norm_num, le_rfl⟩, by simp⟩
private lemma bx1F1 {n : ℕ} (x : BN n) : Bx (1 - fP x) :=
  ⟨fun _ => 0, fun z => if z = x then 1 else 0, fun z => ⟨le_rfl, by dsimp; split_ifs <;> norm_num⟩, by simp⟩
private lemma gIcc {ε : ℝ} (_hε0 : 0 < ε) (hε1 : ε < 1 / 2) (m idx : ℕ) (hm : 1 ≤ m) (hi : idx ≤ m) : ε + (1 - 2 * ε) *
  ((idx : ℝ) / m) ∈ Set.Icc ε (1 - ε) := by
  have : 0 ≤ (idx : ℝ) / m ∧ (idx : ℝ) / m ≤ 1 := ⟨by psv, (div_le_one (Nat.cast_pos.2 hm)).2 (by exact_mod_cast hi)⟩
  constructor <;> nlinarith [hε1]
private lemma gI01 {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (m idx : ℕ) (hm : 1 ≤ m) (hi : idx ≤ m) : 0 ≤ ε +
  (1 - 2 * ε) * ((idx : ℝ) / m) ∧ ε + (1 - 2 * ε) * ((idx : ℝ) / m) ≤ 1 := by
  have h := gIcc hε0 hε1 m idx hm hi; exact ⟨by linarith [h.1], by linarith [h.2]⟩
/-- Univariate Bernstein basis polynomial `B_{j, m}(w) = C(m, j) w^j (1 - w)^{m - j}`. -/
noncomputable def bernsteinPoly {V : Type*} (m j : ℕ) (w : MvPolynomial V ℝ) : MvPolynomial V ℝ :=
  (nCh m j : ℝ) • (w ^ j * (1 - w) ^ (m - j))
local notation "bP" => bernsteinPoly
private lemma sumB1 {V : Type*} (m : ℕ) (w : MP V) : ∑ j ∈ Rn m, bP m j w = 1 := by
  unfold bernsteinPoly; have hid : (w + (1 - w)) ^ m = 1 := (by simp); conv_rhs => rw [← hid, add_pow w (1 - w) m]
  exact sCg fun _ _ => by simp only [smC, ← map_natCast (MC : ℝ →+* MP V)]; ring
private lemma sumBMn {V : Type*} (m : ℕ) (hm : 1 ≤ m) (w : MP V) : ∑ j ∈ Rn m, (j : ℝ) • bP m j w = (m : ℝ) • w := by
  unfold bernsteinPoly; obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [Finset.sum_range_succ']; simp only [Nat.cast_zero, zero_smul, add_zero]
  have hid : ((m' + 1 : ℕ) : ℝ) • (w * (w + (1 - w)) ^ m') = ((m' + 1 : ℕ) : ℝ) • w := (by simp)
  conv_rhs => rw [← hid, add_pow w (1 - w) m', mSum, smSum]
  refine sCg fun j _ => ?_;
  have hch : ((j + 1 : ℕ) : ℝ) * (nCh (m' + 1) (j + 1) : ℝ) = ((m' + 1 : ℕ) : ℝ) * (nCh m' j : ℝ) :=
    (by exact_mod_cast sCh m' j)
  rw [show m' + 1 - (j + 1) = m' - j by omega]; simp only [smC, pow_succ, Nat.succ_eq_add_one]
  exact mpF fun v => by mpS; linear_combination (ME v w ^ j * ME v w * (1 - ME v w) ^ (m' - j)) * hch
private lemma bPolyBxNN {n D m j : ℕ} {μ τ₀ : ℝ} {PE : PEp (BN n) D} (hPE : LIp n μ τ₀ D PE) {w₁ w₂ : MB n}
    (hw₁ : Bx w₁) (h1w₁ : Bx (1 - w₁)) (hw₂ : Bx w₂) (h1w₂ : Bx (1 - w₂)) {k : ℕ} (hj : j ≤ m) (hk : k ≤ m)
    {Q : MB n} (hdeg : 2 * m + 2 * Q.totalDegree ≤ D) : 0 ≤ PE.val (bP m j w₁ * bP m k w₂ * Q ^ 2) := by
  unfold bernsteinPoly;
  let L := List.replicate j w₁ ++ List.replicate (m - j) (1 - w₁) ++ List.replicate k w₂ ++ List.replicate (m - k)
    (1 - w₂)
  have hlen : L.length = 2 * m := (by dsimp [L]; simp; omega);
  have hprod : L.prod = w₁ ^ j * (1 - w₁) ^ (m - j) * (w₂ ^ k * (1 - w₂) ^ (m - k)) := (by dsimp [L]; simp; ring)
  have hbox_L : ∀ x ∈ L, Bx x := fun x hx => by
    dsimp [L] at hx; simp only [List.mem_append, List.mem_replicate] at hx;
    rcases hx with (((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) <;> assumption
  rw [show ((nCh m j : ℝ) • (w₁ ^ j * (1 - w₁) ^ (m - j))) * ((nCh m k : ℝ) •
    (w₂ ^ k * (1 - w₂) ^ (m - k))) * Q ^ 2 = ((nCh m j : ℝ) * (nCh m k : ℝ)) • (L.prod * Q ^ 2) by
      rw [hprod]; mpR, PE.mSm]
  exact mNn (by psv) (bxPrdSq hPE L hbox_L (by omega))
private lemma bxCvSh {n : ℕ} {ε : ℝ} (_hε0 : 0 < ε) (hε1 : ε < 1 / 2) {c : (BN n) → ℝ} (hc0 : ∀ y,
  0 ≤ c y) (hc1 : ∑ y : BN n, c y = 1) :
    let u := ∑ y : BN n, c y • ((1 - 2 * ε) • fP y + MC ε); let w := (1 - 2 * ε)⁻¹ • (u - MC ε); Bx w ∧ Bx (1 - w) := by
  intro u w; have h12ε : 0 < 1 - 2 * ε := (by linarith); have hw_eq : w = ∑ y : BN n, c y • fP y := by
    dsimp only [w, u];
    simp_rw [smul_add, sAdd, ← Finset.sum_smul, hc1, one_smul, add_sub_cancel_right, smSum, smul_smul];
    exact sCg fun _ _ => by congr 1; field_simp [h12ε.ne']
  have h1w_eq : 1 - w = ∑ y : BN n, c y • (1 - fP y) := by
    rw [hw_eq]; conv_lhs => rw [(by rw [← Finset.sum_smul, hc1, one_smul] : (1 : MB n) = ∑ y : BN n, c y • (1 : MB n))]
    rw [← sSub]; exact sCg fun _ _ => by rw [smul_sub]
  exact ⟨⟨c, fun _ => 0, fun y => ⟨hc0 y, le_rfl⟩, by rw [hw_eq]; simp⟩,
    ⟨fun _ => 0, c, fun y => ⟨le_rfl, hc0 y⟩, by rw [h1w_eq]; simp⟩⟩
private lemma bVarBd {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    let β (j : ℕ) := (nCh m j : ℝ) * s ^ j * (1 - s) ^ (m - j)
    (∑ j ∈ Rn m, β j = 1) ∧ (∑ j ∈ Rn m, (j : ℝ) / m * β j = s) ∧ ∑ j ∈ Rn m,
      |(j : ℝ) / m - s| * β j ≤ 1 / (2 * rSq m) := by
  intro β; have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hβ_nn : ∀ j, 0 ≤ β j := fun j => mNn (mNn (Nat.cast_nonneg _) (pow_nonneg hs0 _)) (pow_nonneg (by linarith) _)
  have h1 : ∑ j ∈ Rn m, β j = 1 := by
    simpa [bernsteinPoly, β, map_sum, mul_assoc] using congrArg (ME (fun _ : Unit =>
      s)) (sumB1 m (MvPolynomial.X () : MP Unit))
  have hmean : ∑ j ∈ Rn m, (j : ℝ) / m * β j = s := by
    have he := congrArg (ME (fun _ : Unit => s)) (sumBMn m hm (MvPolynomial.X () : MP Unit))
    simp only [bernsteinPoly, smC, map_sum, map_mul, eC, MvPolynomial.eval_X, map_pow, map_sub, map_one] at he
    rw [show ∑ j ∈ Rn m, (j : ℝ) / m * β j = (m : ℝ)⁻¹ * ∑ j ∈ Rn m,
      (j : ℝ) * ((nCh m j : ℝ) * (s ^ j * (1 - s) ^ (m - j))) by
      rw [mSum]; exact sCg fun _ _ => by dsimp [β]; ring, he]; field_simp [hm0]
  have hvar : ∑ j ∈ Rn m, ((j : ℝ) / m - s) ^ 2 * β j = s * (1 - s) / m := by
    have h2 : ∑ j ∈ Rn m, ((j : ℝ) * ((j : ℝ) - 1)) * β j = (m : ℝ) * ((m : ℝ) - 1) * s ^ 2 := by
      rcases le_or_gt m 1 with hm1 | hm2; rw [show m = 1 by omega]; simp [Rn, sRS, β]
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
      rw [show Rn (k + 2) = fRg (k + 3) from rfl, Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, sub_self, mul_zero, zero_add]
      rw [← (by simp : ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) * s ^ 2 * (s + (1 - s)) ^ k =
        ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) * s ^ 2), add_pow, mSum]
      refine sCg fun j _ => ?_; have hc1R : ((j + 2 : ℕ) : ℝ) * (((j + 2 : ℕ) : ℝ) - 1) * (nCh (k + 2) (j + 2) : ℝ) =
          ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) * (nCh k j : ℝ) := by
        have h1 := congrArg (Nat.cast (R := ℝ)) (ch2L k j); push_cast at h1 ⊢; linarith
      dsimp [β]; rw [show k + 2 - (j + 2) = k - j by omega,
        show ((j + 1 + 1 : ℕ) : ℝ) * (((j + 1 + 1 : ℕ) : ℝ) - 1) *
          ((nCh (k + 2) (j + 2) : ℝ) * s ^ (j + 2) * (1 - s) ^ (k - j)) =
          (((j + 2 : ℕ) : ℝ) * (((j + 2 : ℕ) : ℝ) - 1) * (nCh (k + 2) (j + 2) : ℝ)) *
            (s ^ (j + 2) * (1 - s) ^ (k - j)) by
          push_cast; ring, hc1R]; push_cast; rw [pow_add s j 2]; ring
    have hsq_exp : ∑ j ∈ Rn m, ((j : ℝ) / m - s) ^ 2 * β j =
        (m : ℝ)⁻¹ ^ 2 * ∑ j ∈ Rn m, ((j : ℝ) * ((j : ℝ) - 1)) * β j +
          ((m : ℝ)⁻¹ - 2 * s) * ∑ j ∈ Rn m, ((j : ℝ) / m) * β j + s ^ 2 * ∑ j ∈ Rn m, β j := by
      simp_rw [mSum, ← sAdd]; exact sCg fun _ _ => by field_simp [hm0]; ring
    rw [hsq_exp, h2, hmean, h1]; field_simp [hm0]; ring
  refine ⟨h1, hmean, ?_⟩
  have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Rn m) (fun j => |(j : ℝ) / m - s| * rSq (β j)) (fun j => rSq (β j))
  rw [show ∑ j ∈ Rn m, (|(j : ℝ) / m - s| * rSq (β j)) * rSq (β j) = ∑ j ∈ Rn m, |(j : ℝ) / m - s| * β j from
      sCg fun j _ => by rw [mul_assoc, Real.mul_self_sqrt (hβ_nn j)],
    show ∑ j ∈ Rn m, (|(j : ℝ) / m - s| * rSq (β j)) ^ 2 = s * (1 - s) / m from by
      rw [← hvar]; exact sCg fun j _ => by rw [mul_pow, sq_abs, rSq2 (hβ_nn j)],
    show ∑ j ∈ Rn m, rSq (β j) ^ 2 = 1 from by rw [← h1]; exact sCg fun j _ => rSq2 (hβ_nn j), mul_one] at hsq
  have h4 : (∑ j ∈ Rn m, |(j : ℝ) / m - s| * β j) ^ 2 ≤ (1 / (2 * rSq m)) ^ 2 := by
    rw [div_pow, one_pow, mul_pow, rSq2 (Nat.cast_nonneg m)]
    exact (hsq.trans (dlR (by nlinarith [sqNn (s - 1 / 2)] : s * (1 - s) ≤ 1 / 4) (Nat.cast_nonneg _))).trans_eq
      (by ring)
  nlinarith [h4, sNn fun (j : ℕ) (_ : j ∈ Rn m) => mNn (aNn ((j : ℝ) / m - s)) (hβ_nn j),
    div_nonneg zero_le_one (mNn (by norm_num : (0 : ℝ) ≤ 2) (Real.sqrt_nonneg m))]
private lemma bApp2d {ρ ε : ℝ} (hρ : |ρ| < 1) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (m : ℕ) (hm : 1 ≤ m) (a b : ℝ) (ha : ε ≤ a ∧ a ≤ 1 - ε) (hb : ε ≤ b ∧ b ≤ 1 - ε) :
    let s1 := (a - ε) / (1 - 2 * ε); let s2 := (b - ε) / (1 - 2 * ε)
    let g : ℕ → ℝ := fun j => ε + (1 - 2 * ε) * ((j : ℝ) / m)
    |∑ j ∈ Rn m, ∑ k ∈ Rn m, gQ ρ (g j) (g k) * ((nCh m j : ℝ) * s1 ^ j * (1 - s1) ^ (m - j)) *
        ((nCh m k : ℝ) * s2 ^ k * (1 - s2) ^ (m - k)) - gQ ρ a b| ≤ 4 / rSq m := by
  intro s1 s2 g; have h12ε : 0 < 1 - 2 * ε := (by linarith); let Q := gQ ρ
  have hs1 : 0 ≤ s1 ∧ s1 ≤ 1 := ⟨div_nonneg (by linarith) h12ε.le, (div_le_one h12ε).2 (by linarith)⟩
  have hs2 : 0 ≤ s2 ∧ s2 ≤ 1 := ⟨div_nonneg (by linarith) h12ε.le, (div_le_one h12ε).2 (by linarith)⟩
  let β (j : ℕ) (s : ℝ) := (nCh m j : ℝ) * s ^ j * (1 - s) ^ (m - j)
  have hβ_nn : ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 → ∀ j, 0 ≤ β j s := fun hs0 _ j =>
    mNn (mNn (Nat.cast_nonneg _) (pow_nonneg hs0 _)) (pow_nonneg (by linarith) _)
  obtain ⟨hs1_sum, _, hcs1⟩ := bVarBd hm hs1.1 hs1.2; obtain ⟨hs2_sum, _, hcs2⟩ := bVarBd hm hs2.1 hs2.2
  have hg01 := fun j hj => gI01 hε0 hε1 m j hm hj
  have hdiff : ∑ j ∈ Rn m, ∑ k ∈ Rn m, Q (g j) (g k) * β j s1 * β k s2 - Q a b =
      ∑ j ∈ Rn m, ∑ k ∈ Rn m, (Q (g j) (g k) - Q a b) * (β j s1 * β k s2) := by
    have hsum1 : ∑ j ∈ Rn m, ∑ k ∈ Rn m, Q a b * (β j s1 * β k s2) = Q a b := by
      rw [show (∑ j ∈ Rn m, ∑ k ∈ Rn m, Q a b * (β j s1 * β k s2)) =
        ∑ j ∈ Rn m, (Q a b * β j s1) * ∑ k ∈ Rn m, β k s2 from sCg fun j _ => by
          rw [mSum]; exact sCg fun _ _ => by ring]
      simp_rw [show (∑ k ∈ Rn m, β k s2) = 1 from hs2_sum, mul_one]
      rw [← mSum, show (∑ j ∈ Rn m, β j s1) = 1 from hs1_sum, mul_one]
    conv_lhs => rhs; rw [← hsum1]
    rw [← sSub]; exact sCg fun j _ => by rw [← sSub]; exact sCg fun k _ => by ring
  have hgap : ∀ (c sc : ℝ), sc = (c - ε) / (1 - 2 * ε) → ∀ j, |g j - c| ≤ |(j : ℝ) / m - sc| := fun c sc hc j => by
    subst hc; dsimp [g]; rw [show ε + (1 - 2 * ε) * ((j : ℝ) / m) - c =
      (1 - 2 * ε) * ((j : ℝ) / m - (c - ε) / (1 - 2 * ε)) by rw [mul_sub, mul_div_cancel₀ _ h12ε.ne']; ring,
      abs_mul, aOn h12ε.le]; exact nLl (aNn _) (by linarith)
  have hbd1 : |∑ j ∈ Rn m, ∑ k ∈ Rn m, (Q (g j) (g k) - Q a b) * (β j s1 * β k s2)| ≤
      ∑ j ∈ Rn m, ∑ k ∈ Rn m, 2 * (|(j : ℝ) / m - s1| + |(k : ℝ) / m - s2|) * (β j s1 * β k s2) := by
    refine ((fAbS _ _).trans (sLe fun _ _ => fAbS _ _)).trans (sLe fun j hj => sLe fun k hk => ?_)
    have hjm := mRn hj; have hkm := mRn hk
    have hlip := gQLj hρ (hg01 j hjm).1 (hg01 j hjm).2 (by linarith [ha.1, hε0] : 0 ≤ a)
      (by linarith [ha.2, hε1] : a ≤ 1) (hg01 k hkm).1 (hg01 k hkm).2
      (by linarith [hb.1, hε0] : 0 ≤ b) (by linarith [hb.2, hε1] : b ≤ 1)
    rw [abs_mul, aOn (mNn (hβ_nn hs1.1 hs1.2 j) (hβ_nn hs2.1 hs2.2 k))]
    exact mlR (by linarith [hgap a s1 rfl j, hgap b s2 rfl k, aNn (g j - a), aNn (g k - b)])
      (mNn (hβ_nn hs1.1 hs1.2 j) (hβ_nn hs2.1 hs2.2 k))
  have hsp : ∑ j ∈ Rn m, ∑ k ∈ Rn m, 2 * (|(j : ℝ) / m - s1| + |(k : ℝ) / m - s2|) * (β j s1 * β k s2) =
      2 * ((∑ j ∈ Rn m, |(j : ℝ) / m - s1| * β j s1) * (∑ k ∈ Rn m, β k s2) +
        (∑ j ∈ Rn m, β j s1) * (∑ k ∈ Rn m, |(k : ℝ) / m - s2| * β k s2)) := by
    have hsp0 : ∑ j ∈ Rn m, ∑ k ∈ Rn m, 2 * (|(j : ℝ) / m - s1| + |(k : ℝ) / m - s2|) * (β j s1 * β k s2) =
        (∑ j ∈ Rn m, ∑ k ∈ Rn m, 2 * (|(j : ℝ) / m - s1| * β j s1 * β k s2)) +
        (∑ j ∈ Rn m, ∑ k ∈ Rn m, 2 * (β j s1 * (|(k : ℝ) / m - s2| * β k s2))) := by
      simp_rw [mul_add, add_mul, sAdd]; congr 1 <;> exact sCg fun _ _ => sCg fun _ _ => by ring
    rw [hsp0]; simp only [mul_add, mSum, sMul]; exact congrArg₂ (· + ·) sCm sCm
  rw [hdiff]; refine (hbd1.trans_eq hsp).trans ?_; rw [hs1_sum, hs2_sum]
  have hm_pos := Real.sqrt_pos.2 (Nat.cast_pos.2 hm)
  exact (mlL (aLA (mlR hcs1 zero_le_one) (mlL hcs2 zero_le_one)) (by norm_num : (0 : ℝ) ≤ 2)).trans
    ((show 2 * (1 / (2 * rSq m) * 1 + 1 * (1 / (2 * rSq m))) = 2 / rSq m by field_simp [hm_pos.ne']; ring) ▸
      dlR (by norm_num) hm_pos.le)
private lemma hAdHsb {V : Type*} (u v : MP V) : (1 / 2 : ℝ) • (u + v) + (1 / 2 : ℝ) • (u - v) = u := mpF fun _ => by mpR
private lemma hAdSb {V : Type*} (u v : MP V) : (1 / 2 : ℝ) • (u + v) - (1 / 2 : ℝ) • (u - v) = v := mpF fun _ => by mpR
private lemma oneSubHa {V : Type*} (u v : MP V) : 1 - (1 / 2 : ℝ) • (u + v) = (1 / 2 : ℝ) • ((1 - u) + (1 - v)) :=
  mpF fun _ => by mpR
private lemma bx1SubNN {n D : ℕ} {μ τ₀ : ℝ} {PE : PEp (BN n) D} (hPE : LIp n μ τ₀ D PE) :
    ∀ (L pref : List (MB n)) (Q : MB n), (∀ x ∈ pref, Bx x) → (∀ x ∈ L,
      Bx x ∧ Bx (1 - x)) → pref.length + L.length + 2 * Q.totalDegree ≤ D → 0 ≤
      PE.val (pref.prod * (1 - L.prod) * Q ^ 2)
  | [], _, _, _, _, _ => by simp [PE.map_zero]
  | x :: xs, pref, Q, hp, hL, hdeg => by
    have hx := hL x List.mem_cons_self
    rw [show pref.prod * (1 - (x :: xs).prod) * Q ^ 2 = (pref ++ [1 - x]).prod * Q ^ 2 + (pref ++ [x]).prod *
      (1 - xs.prod) * Q ^ 2 by simp; ring, PE.mAd]
    exact adNn (bxPrdSq hPE (pref ++ [1 - x]) (fun y hy => by
        simp only [List.mem_append, List.mem_singleton] at hy; rcases hy with hy | rfl; exact hp y hy;
        exact hx.2) (by simp at *; omega))
      (bx1SubNN hPE xs (pref ++ [x]) Q (fun y hy =>
        by simp only [List.mem_append, List.mem_singleton] at hy; rcases hy with hy | rfl; exact hp y hy; exact hx.1)
        (fun y hy => hL y (List.mem_cons_of_mem x hy)) (by simp at *; omega))
private lemma bxHd2NN {n D : ℕ} {μ τ₀ : ℝ} {PE : PEp (BN n) D} (hPE : LIp n μ τ₀ D PE) {d : MB n}
  (hdp : Bx (MC (1 / 2 : ℝ) + d)) (hdm : Bx (MC (1 / 2 : ℝ) - d))
    (pref : List (MB n)) (hp : ∀ x ∈ pref, Bx x) (Q : MB n) (hdeg : pref.length + 2 + 2 * Q.totalDegree ≤ D) : 0 ≤
      PE.val (pref.prod * (1 - d ^ 2) * Q ^ 2) := by
  have hc : MC (3 / 4 : ℝ) + (MC (1 / 2 : ℝ) : MB n) ^ 2 = 1 := by rw [← map_pow, ← map_add]; norm_num
  rw [show pref.prod * (1 - d ^ 2) * Q ^ 2 = (3 / 4 : ℝ) •
    (pref.prod * Q ^ 2) + (pref ++ [MC (1 / 2 : ℝ) + d, MC (1 / 2 : ℝ) - d]).prod * Q ^ 2 by
    simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one, smC];
    linear_combination -(Q ^ 2 * pref.prod) * hc, PE.mAd, PE.mSm]
  exact adNn (mNn (by norm_num) (bxPrdSq hPE pref hp (by omega)))
    (bxPrdSq hPE (pref ++ [MC (1 / 2 : ℝ) + d, MC (1 / 2 : ℝ) - d]) (fun y hy => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with hy | rfl | rfl;
        { exact hp y hy }; { exact hdp }; { exact hdm }) (by simp at *; omega))
private lemma bxEv4 {n D : ℕ} {μ τ₀ : ℝ} {PE : PEp (BN n) D} (hPE : LIp n μ τ₀ D PE)
    {d₁ d₂ : MB n} (hd₁p : Bx (MC (1 / 2 : ℝ) + d₁)) (hd₁m : Bx (MC (1 / 2 : ℝ) - d₁))
    (hd₂p : Bx (MC (1 / 2 : ℝ) + d₂)) (hd₂m : Bx (MC (1 / 2 : ℝ) - d₂)) (pref : List (MB n)) (hp : ∀ x ∈ pref, Bx x) :
    ∀ k a b : ℕ,
      a + b = k → 2 ≤ a + b → pref.length + 2 * a + 2 * b ≤ D → PE.val (pref.prod * d₁ ^ (2 * a) * d₂ ^ (2 * b)) ≤
      PE.val (pref.prod * (d₁ ^ 4 + d₂ ^ 4))
  | k, a, b, hsum, h2, hdeg => by
    have hd1_deg := d1Deg hd₁p; have hd2_deg := d1Deg hd₂p
    have hsq1 : (d₁ ^ 2).totalDegree ≤ 2 := (tdP d₁ 2).trans (by omega);
    have hsq2 : (d₂ ^ 2).totalDegree ≤ 2 := (tdP d₂ 2).trans (by omega); rcases Nat.eq_or_lt_of_le h2 with hab2 | hab3
    · rcases (by omega : (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 1) ∨ (a = 0 ∧ b = 2)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [← sub_nonneg, ← PE.mSb, show pref.prod * (d₁ ^ 4 + d₂ ^ 4) - pref.prod * d₁ ^ (2 * 2) * d₂ ^ (2 * 0) =
        pref.prod * (d₂ ^ 2) ^ 2 by ring]; exact bxPrdSq hPE pref hp (by omega)
      · have hdiff : pref.prod * (d₁ ^ 4 + d₂ ^ 4) - pref.prod * d₁ ^ (2 * 1) * d₂ ^ (2 * 1) =
            (1 / 2 : ℝ) • (pref.prod * (d₁ ^ 2 - d₂ ^ 2) ^ 2) + (1 / 2 : ℝ) • (pref.prod * (d₁ ^ 2) ^ 2) +
              (1 / 2 : ℝ) • (pref.prod * (d₂ ^ 2) ^ 2) :=
          mpF fun _ => by mpR
        rw [← sub_nonneg, ← PE.mSb, hdiff, PE.mAd, PE.mAd, PE.mSm, PE.mSm, PE.mSm]
        have h12 : (d₁ ^ 2 - d₂ ^ 2).totalDegree ≤ 2 := (tdS _ _).trans (max_le hsq1 hsq2)
        exact adNn (adNn (mNn (by norm_num) (bxPrdSq hPE pref hp (by omega)))
          (mNn (by norm_num) (bxPrdSq hPE pref hp (by omega)))) (mNn (by norm_num) (bxPrdSq hPE pref hp (by omega)))
      · rw [← sub_nonneg, ← PE.mSb, show pref.prod * (d₁ ^ 4 + d₂ ^ 4) - pref.prod * d₁ ^ (2 * 0) * d₂ ^ (2 * 2) =
        pref.prod * (d₁ ^ 2) ^ 2 by ring]; exact bxPrdSq hPE pref hp (by omega)
    · rcases Nat.eq_zero_or_pos b with rfl | hb_pos
      · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
        have hstep :=
          bxHd2NN hPE hd₁p hd₁m pref hp (d₁ ^ a') (by have := (tdP d₁ a').trans (by simpa using nmL a' hd1_deg); omega)
        rw [show pref.prod * (1 - d₁ ^ 2) * (d₁ ^ a') ^ 2 = pref.prod * d₁ ^ (2 * a') * d₂ ^ (2 * 0) - pref.prod * d₁ ^
          (2 * (a' + 1)) * d₂ ^ (2 * 0) by ring, PE.mSb, sub_nonneg] at hstep
        exact hstep.trans (bxEv4 hPE hd₁p hd₁m hd₂p hd₂m pref hp (a' + 0) a' 0 rfl (by omega) (by omega))
      · obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
        have hstep := bxHd2NN hPE hd₂p hd₂m pref hp (d₁ ^ a * d₂ ^ b') (by
          have := (tdM (d₁ ^ a) (d₂ ^ b')).trans (nAL ((tdP d₁ a).trans (by simpa using nmL a hd1_deg))
            ((tdP d₂ b').trans (by simpa using nmL b' hd2_deg))); omega)
        rw [show pref.prod * (1 - d₂ ^ 2) * (d₁ ^ a * d₂ ^ b') ^ 2 = pref.prod * d₁ ^ (2 * a) * d₂ ^
          (2 * b') - pref.prod * d₁ ^ (2 * a) * d₂ ^ (2 * (b' + 1)) by ring, PE.mSb, sub_nonneg] at hstep
        exact hstep.trans (bxEv4 hPE hd₁p hd₁m hd₂p hd₂m pref hp (a + b') a b' rfl (by omega) (by omega))
termination_by k => k
decreasing_by all_goals omega
private lemma bxMonoPw {n D m : ℕ} {μ τ₀ : ℝ} {PE : PEp (BN n) D} (hPE : LIp n μ τ₀ D PE) {w₁ w₂ d₁ d₂ : MB n}
    (hw₁ : Bx w₁) (h1w₁ : Bx (1 - w₁)) (hw₂ : Bx w₂) (h1w₂ : Bx (1 - w₂))
    (hd₁p : Bx (MC (1 / 2 : ℝ) + d₁)) (hd₁m : Bx (MC (1 / 2 : ℝ) - d₁)) (hd₂p : Bx (MC (1 / 2 : ℝ) + d₂))
      (hd₂m : Bx (MC (1 / 2 : ℝ) - d₂))
    (hm : 2 * m ≤ D) {α β γ δ r s : ℕ} (hdeg1 : α + β + r ≤ m) (hdeg2 : γ + δ + s ≤ m) (h4 : 4 ≤ r + s)
      (heven : Even (r + s)) :
    |PE.val (w₁ ^ α * (1 - w₁) ^ β * w₂ ^ γ * (1 - w₂) ^ δ * d₁ ^ r * d₂ ^ s)| ≤ PE.val (d₁ ^ 4 + d₂ ^ 4) := by
  let L := List.replicate α w₁ ++ List.replicate β (1 - w₁) ++ List.replicate γ w₂ ++ List.replicate δ (1 - w₂)
  have hlen : L.length = α + β + γ + δ := (by dsimp [L]; simp; omega);
  have hprod : L.prod = w₁ ^ α * (1 - w₁) ^ β * w₂ ^ γ * (1 - w₂) ^ δ := (by dsimp [L]; simp; ring)
  have hL_both : ∀ x ∈ L, Bx x ∧ Bx (1 - x) := fun x hx => by
    dsimp [L] at hx; simp only [List.mem_append, List.mem_replicate] at hx
    rcases hx with (((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩);
    exacts [⟨hw₁, h1w₁⟩, ⟨h1w₁, by simpa using hw₁⟩, ⟨hw₂, h1w₂⟩, ⟨h1w₂, by simpa using hw₂⟩]
  have hL_box : ∀ x ∈ L, Bx x := fun x hx => (hL_both x hx).1; have hd1_deg := d1Deg hd₁p; have hd2_deg := d1Deg hd₂p
  have htop : PE.val (L.prod * (d₁ ^ 4 + d₂ ^ 4)) ≤ PE.val (d₁ ^ 4 + d₂ ^ 4) := by
    have hsq1 : (d₁ ^ 2).totalDegree ≤ 2 := (tdP d₁ 2).trans (by omega);
    have hsq2 : (d₂ ^ 2).totalDegree ≤ 2 := (tdP d₂ 2).trans (by omega)
    rw [← sub_nonneg, ← PE.mSb, show (d₁ ^ 4 + d₂ ^ 4) - L.prod * (d₁ ^ 4 + d₂ ^ 4) =
        ([] : List (MB n)).prod * (1 - L.prod) * (d₁ ^ 2) ^ 2 + ([] : List (MB n)).prod * (1 - L.prod) * (d₂ ^ 2) ^ 2 by
          simp; ring, PE.mAd]
    exact adNn (bx1SubNN hPE L [] (d₁ ^ 2) (fun _ h => by
        simp at h) hL_both (by simp [hlen]; omega)) (bx1SubNN hPE L [] (d₂ ^ 2) (fun _ h =>
        by simp at h) hL_both (by simp [hlen]; omega))
  let ev := bxEv4 hPE hd₁p hd₁m hd₂p hd₂m L hL_box; rw [← hprod, mul_assoc (L.prod)]
  rcases Nat.even_or_odd r with ⟨a, rfl⟩ | ⟨u, rfl⟩
  · obtain ⟨b, rfl⟩ : Even s := by obtain ⟨k, hk⟩ := heven; exact ⟨k - a, by omega⟩
    have hnn := bxPrdSq hPE L hL_box (Q := d₁ ^ a * d₂ ^ b) (by
      have := (tdM (d₁ ^ a) (d₂ ^ b)).trans (nAL ((tdP d₁ a).trans (by simpa using nmL a hd1_deg))
      ((tdP d₂ b).trans (by simpa using nmL b hd2_deg))); omega)
    rw [show L.prod * (d₁ ^ a * d₂ ^ b) ^ 2 = L.prod * (d₁ ^ (a + a) * d₂ ^ (b + b)) by ring] at hnn
    have hup := ev (a + b) a b rfl (by omega) (by omega);
    rw [show L.prod * d₁ ^ (2 * a) * d₂ ^ (2 * b) = L.prod * (d₁ ^ (a + a) * d₂ ^ (b + b)) by ring] at hup
    exact abs_le.2 ⟨by linarith [hnn, hup, htop], hup.trans htop⟩
  · obtain ⟨v, rfl⟩ : Odd s := by obtain ⟨k, hk⟩ := heven; exact ⟨k - u - 1, by omega⟩
    have hpm : ∀ c : ℝ, c = -1 ∨ c = 1 → 0 ≤ PE.val (L.prod * d₁ ^ (2 * (u + 1)) * d₂ ^ (2 * v)) +
      PE.val (L.prod * d₁ ^ (2 * u) * d₂ ^ (2 * (v + 1))) + (2 * c) *
      PE.val (L.prod * (d₁ ^ (2 * u + 1) * d₂ ^ (2 * v + 1))) := fun c hc => by
      have hdeg : L.length + 2 * (d₁ ^ u * d₂ ^ v * (d₁ + c • d₂)).totalDegree ≤ D := by
        have := (tdM (d₁ ^ u * d₂ ^ v) _).trans (nAL ((tdM _ _).trans
          (nAL ((tdP d₁ u).trans (by simpa using nmL u hd1_deg)) ((tdP d₂ v).trans (by simpa using nmL v hd2_deg))))
          ((tdA d₁ (c • d₂)).trans (max_le hd1_deg ((tdSm c d₂).trans hd2_deg)))); omega
      have hsq := bxPrdSq hPE L hL_box hdeg
      rw [show L.prod * (d₁ ^ u * d₂ ^ v * (d₁ + c • d₂)) ^ 2 = L.prod * d₁ ^ (2 * (u + 1)) * d₂ ^
        (2 * v) + L.prod * d₁ ^ (2 * u) * d₂ ^ (2 * (v + 1)) +
        (2 * c) • (L.prod * (d₁ ^ (2 * u + 1) * d₂ ^ (2 * v + 1))) by
        rcases hc with rfl | rfl <;> mpR, PE.mAd, PE.mAd, PE.mSm] at hsq; exact hsq
    have hsq_m := hpm (-1) (Or.inl rfl); have hsq_p := hpm 1 (Or.inr rfl)
    have hu1 := (ev ((u + 1) + v) (u + 1) v rfl (by omega) (by omega)).trans htop;
    have hv1 := (ev (u + (v + 1)) u (v + 1) rfl (by omega) (by omega)).trans htop
    exact abs_le.2 ⟨by linarith, by linarith⟩
private lemma elB {V : Type*} (k : ℕ) (f : ℕ → ℝ) (w : MP V) : ∑ j ∈ Rn k, f j • bP k j w =
    ∑ p ∈ Rn (k + 1), ((if p = 0 then (0 : ℝ) else ((p : ℝ) / (k + 1 : ℝ)) * f (p - 1)) +
      (if p = k + 1 then (0 : ℝ) else (((k + 1 - p : ℕ) : ℝ) / (k + 1 : ℝ)) * f p)) • bP (k + 1) p w := by
  have hw1 : ∀ j ∈ Rn k, f j • (w * bP k j w) = (((j + 1 : ℕ) : ℝ) / (k + 1 : ℝ) * f j) • bP (k + 1) (j + 1) w :=
    fun j _ => by
    unfold bernsteinPoly; have hch : (nCh k j : ℝ) = (nCh (k + 1) (j + 1) : ℝ) * (((j + 1 : ℕ) : ℝ) / (k + 1 : ℝ)) := by
      have h1R : ((j + 1 : ℕ) : ℝ) * (nCh (k + 1) (j + 1) : ℝ) = ((k + 1 : ℕ) : ℝ) * (nCh k j : ℝ) := by
        exact_mod_cast sCh k j
      push_cast at h1R ⊢; rw [mul_div_assoc', eq_div_iff (by psv : (k : ℝ) + 1 ≠ 0)]; linarith
    rw [show k + 1 - (j + 1) = k - j by omega, hch]; simp only [smC, map_mul, pow_succ]; ring
  have hw0 : ∀ j ∈ Rn k, f j • ((1 - w) * bP k j w) = (((k + 1 - j : ℕ) : ℝ) / (k + 1 : ℝ) * f j) • bP (k + 1) j w :=
    fun j hj => by
    unfold bernsteinPoly; have hjm := mRn hj
    have hch : (nCh k j : ℝ) = (nCh (k + 1) j : ℝ) * (((k + 1 - j : ℕ) : ℝ) / (k + 1 : ℝ)) := by
      have h1R : ((k + 1 - j : ℕ) : ℝ) * (nCh (k + 1) j : ℝ) = ((k + 1 : ℕ) : ℝ) * (nCh k j : ℝ) := by
        exact_mod_cast ch1L k j hjm
      push_cast at h1R ⊢; rw [mul_div_assoc', eq_div_iff (by psv : (k : ℝ) + 1 ≠ 0)]; linarith
    rw [show (1 - w) ^ (k + 1 - j) = (1 - w) ^ (k - j) * (1 - w) by
      rw [show k + 1 - j = (k - j) + 1 by omega, pow_succ], hch]
    mpR
  have hs1 : (∑ j ∈ Rn k, (((j + 1 : ℕ) : ℝ) / (k + 1 : ℝ) * f j) • bP (k + 1) (j + 1) w) =
      ∑ p ∈ Rn (k + 1), (if p = 0 then (0 : ℝ) else ((p : ℝ) / (k + 1 : ℝ)) * f (p - 1)) • bP (k + 1) p w := by
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [↓reduceIte, zero_smul, add_zero]; exact sCg fun j _ => by simp
  have hs0 : (∑ j ∈ Rn k, (((k + 1 - j : ℕ) : ℝ) / (k + 1 : ℝ) * f j) • bP (k + 1) j w) =
      ∑ p ∈ Rn (k + 1),
        (if p = k + 1 then (0 : ℝ) else (((k + 1 - p : ℕ) : ℝ) / (k + 1 : ℝ)) * f p) • bP (k + 1) p w := by
    conv_rhs => rw [sRS (n := k + 1)]
    simp only [↓reduceIte, zero_smul, add_zero]; exact sCg fun j hj => by simp [(Finset.mem_range.1 hj).ne]
  rw [show ∑ j ∈ Rn k, f j • bP k j w = (∑ j ∈ Rn k, f j • (w * bP k j w)) + ∑ j ∈ Rn k,
    f j • ((1 - w) * bP k j w) by rw [← sAdd]; exact sCg fun _ _ => by mpR,
    sCg hw1, sCg hw0, hs1, hs0, ← sAdd]; exact sCg fun _ _ => by rw [add_smul]
private lemma bShExp {V : Type*} (m j : ℕ) (_hj : j ≤ m) (w d : MP V) : bP m j (w + d) = ∑ a ∈ Rn j, ∑ b ∈ Rn (m - j),
      ((-1 : ℝ) ^ b * (nCh m j : ℝ) * (nCh j a : ℝ) * (nCh (m - j) b : ℝ)) •
      (w ^ (j - a) * (1 - w) ^ (m - j - b) * d ^ (a + b)) := by
  unfold bernsteinPoly; have hw_pow : (w + d) ^ j = ∑ a ∈ Rn j, (nCh j a : ℝ) • (w ^ (j - a) * d ^ a) := by
    rw [add_comm w d, add_pow]; exact sCg fun _ _ => by simp only [smC, ← map_natCast (MC : ℝ →+* MP V)]; ring
  have h1w_pow : (1 - (w + d)) ^ (m - j) = ∑ b ∈ Rn (m - j),
    ((-1 : ℝ) ^ b * (nCh (m - j) b : ℝ)) • ((1 - w) ^ (m - j - b) * d ^ b) := by
    rw [show 1 - (w + d) = (-d) + (1 - w) by ring, add_pow]; exact sCg fun _ _ => by
      simp only [smC, ← map_natCast (MC : ℝ →+* MP V), neg_pow d, map_mul, map_pow, map_neg, map_one]; ring
  rw [hw_pow, h1w_pow, sMul, smSum]; refine sCg fun _ _ => ?_; rw [mSum, smSum]; exact sCg fun _ _ => by mpR
private lemma mvt2F {ρ ε : ℝ} (hρ : |ρ| < 1) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (m : ℕ) (hm : 4 ≤ m) (j k : ℕ) (hj : j + 2 ≤ m) (hk : k ≤ m) :
    let g : ℕ → ℝ := fun idx => ε + (1 - 2 * ε) * ((idx : ℝ) / m)
    let Δ := (m : ℝ) * ((m : ℝ) - 1) * (gQ ρ (g (j + 2)) (g k) - 2 * gQ ρ (g (j + 1)) (g k) + gQ ρ (g j) (g k))
    ∃ c ∈ Set.Icc ε (1 - ε),
      |c - g j| ≤ 2 / (m : ℝ) ∧ |Δ - (1 - 2 * ε) ^ 2 * (-ρ * bQ ρ c (g k) / gIP c ^ 2)| ≤ bHL ρ ε / (m : ℝ) := by
  intro g Δ; have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (by omega); have h12ε : 0 < 1 - 2 * ε := (by linarith)
  let h := (1 - 2 * ε) / m; have hh_pos : 0 < h := div_pos h12ε hm_pos;
  have hgI := fun idx hi => gIcc hε0 hε1 m idx (by omega) hi
  have hstep : ∀ idx, g (idx + 1) = g idx + h := fun idx => by dsimp [g, h]; push_cast; field_simp [hm_pos.ne']; ring
  have hg1 := hstep j; have hg2 := hstep (j + 1)
  let Φ (t : ℝ) := -ρ * bQ ρ t (g k) / gIP t ^ 2; let F₁ (t : ℝ) := gQ ρ (t + h) (g k) - gQ ρ t (g k)
  have hgk0 := ltL hε0 (hgI k hk).1; have hgk1 : g k < 1 := by linarith [(hgI k hk).2, hε1]
  have hgj2_lt : g (j + 2) < 1 := by linarith [(hgI (j + 2) hj).2, hε1]
  have hF₁_hd : ∀ t ∈ Set.Icc (g j) (g (j + 1)), HasDerivAt F₁ (qDeriv1 ρ (t + h) (g k) - qDeriv1 ρ t (g k)) t :=
    fun t ht =>
    (((hasDerivAt_gaussianQuadrant_fst (ρ := ρ) (by linarith [ltL hε0 ((hgI j (by omega)).1.trans ht.1)]) (by
      linarith [ht.2, hg2, hgj2_lt]) hgk0 hgk1).comp t
      ((hasDerivAt_id' t).add_const h)).sub (hasDerivAt_gaussianQuadrant_fst (ρ :=
        ρ) (ltL hε0 ((hgI j (by omega)).1.trans ht.1)) (by linarith [ht.2, hg2, hgj2_lt]) hgk0 hgk1)).congr_deriv
        (by dsimp [g]; simp)
  obtain ⟨c₁, hc₁, hs1⟩ := mvtAt (by linarith : g j < g (j + 1)) hF₁_hd
  have hc₁_mem : c₁ ∈ Set.Icc ε (1 - ε) := ⟨(hgI j (by omega)).1.trans hc₁.1.le,
    hc₁.2.le.trans (hgI (j + 1) (by omega)).2⟩
  have hc₁h_mem : c₁ + h ∈ Set.Icc ε (1 - ε) := ⟨by linarith [hc₁_mem.1],
    by linarith [hc₁.2.le, hg2, (hgI (j + 2) hj).2]⟩
  obtain ⟨c₂, hc₂, hs2⟩ := mvtAt (by linarith : c₁ < c₁ + h) fun t ht =>
    hasDerivAt_qDeriv1_fst hρ (ltL hε0 (hc₁_mem.1.trans ht.1)) (ltR (ht.2.trans hc₁h_mem.2) (by linarith))
  have hc₂_mem : c₂ ∈ Set.Icc ε (1 - ε) := ⟨hc₁_mem.1.trans hc₂.1.le, hc₂.2.le.trans hc₁h_mem.2⟩
  have hdiff2 : gQ ρ (g (j + 2)) (g k) - 2 * gQ ρ (g (j + 1)) (g k) + gQ ρ (g j) (g k) = h ^ 2 * Φ c₂ := by
    rw [show g (j + 1) - g j = h by linarith] at hs1; rw [show c₁ + h - c₁ = h by ring] at hs2
    rw [show gQ ρ (g (j + 2)) (g k) - 2 * gQ ρ (g (j + 1)) (g k) + gQ ρ (g j) (g k) = F₁ (g (j + 1)) - F₁
      (g j) by dsimp [F₁]; rw [← hg2, ← hg1]; ring,
      ((eq_div_iff hh_pos.ne').1 hs1).symm, ((eq_div_iff hh_pos.ne').1 hs2).symm]; ring
  have hΔ_eq : Δ = ((m - 1 : ℝ) / m) * (1 - 2 * ε) ^ 2 * Φ c₂ := by
    dsimp [Δ]; rw [hdiff2]; dsimp [h]; field_simp [hm_pos.ne']
  have hc₂_close : |c₂ - g j| ≤ 2 / (m : ℝ) := by
    rw [aOn (by linarith [hc₂.1, hc₁.1])]; exact (by linarith [hc₂.2, hc₁.2, hg1] : c₂ - g j ≤ 2 * h).trans
      (by dsimp [h]; rw [← mul_div_assoc]; exact dlR (by linarith) hm_pos.le)
  have hker_bd : |Φ c₂| ≤ bHL ρ ε := by
    let Bq := (2 * Real.pi * √(1 - ρ ^ 2))⁻¹; have hIm := gIP8 hε0 (by linarith) hc₂_mem.1 hc₂_mem.2
    have habs : |Φ c₂| ≤ Bq / (ε / 8) ^ 2 := by
      dsimp only [Φ];
      rw [show -ρ * bQ ρ c₂ (g k) / gIP c₂ ^ 2 = (-ρ) * (bQ ρ c₂ (g k) / gIP c₂ ^ 2) by ring, abs_mul, abs_neg,
        aOn (div_nonneg (bivQ_pos hρ _ _).le (sqNn _))]
      exact (nLl (div_nonneg (bivQ_pos hρ _ _).le (sqNn _)) hρ.le).trans
        (div_le_div₀ (by psv) (bqLeInv (hρ := hρ) (a := c₂) (b := g k)) (by psv) (pow_le_pow_left₀ (by psv) hIm 2))
    refine habs.trans ?_; unfold borellHessLipConst; dsimp only [Bq]; have h1ρ := pos1s hρ
    have hQm : (1 : ℝ) ≤ 2 * (1 / (2 * ε)) := by
      rw [show (2 : ℝ) * (1 / (2 * ε)) = 1 / ε by field_simp [hε0.ne'], one_le_div hε0]; linarith
    have hmQ := mlL hQm (by psv : 0 ≤ Bq); have h1 := mlL (by linarith : ε / 8 ≤ 1) (by psv : 0 ≤ Bq)
    rw [div_le_div_iff₀ (by psv) (by psv)]; nlinarith [pow_pos (by psv : 0 < ε / 8) 2,
      show (0 : ℝ) ≤ Bq * (2 * (1 / (2 * ε)) / ((1 - ρ ^ 2) * (ε / 8))) * (ε / 8) by dsimp [Bq]; psv]
  refine ⟨c₂, hc₂_mem, hc₂_close, ?_⟩
  rw [hΔ_eq, show ((m - 1 : ℝ) / m) * (1 - 2 * ε) ^ 2 * Φ c₂ - (1 - 2 * ε) ^ 2 * Φ c₂ = (-(1 / m : ℝ)) *
    ((1 - 2 * ε) ^ 2 * Φ c₂) by field_simp [hm_pos.ne']; ring,
    abs_mul, abs_neg, abs_of_pos (div_pos zero_lt_one hm_pos), abs_mul, aOn (sqNn _)]
  exact (mlL (mLM (by nlinarith : (1 - 2 * ε) ^ 2 ≤ 1) hker_bd (aNn _) (by psv)) (by psv)).trans_eq (by ring)
private lemma mvtMix {ρ ε : ℝ} (hρ : |ρ| < 1) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (m : ℕ) (hm : 1 ≤ m) (j k : ℕ) (hj : j + 1 ≤ m) (hk : k + 1 ≤ m) :
    let g : ℕ → ℝ := fun idx => ε + (1 - 2 * ε) * ((idx : ℝ) / m); let Δ := (m : ℝ) ^ 2 *
      (gQ ρ (g (j + 1)) (g (k + 1)) - gQ ρ (g j) (g (k + 1)) - gQ ρ (g (j + 1)) (g k) + gQ ρ (g j) (g k))
    ∃ c₁ ∈ Set.Icc ε (1 - ε), ∃ c₂ ∈ Set.Icc ε (1 - ε),
      |c₁ - g j| ≤ 1 / (m : ℝ) ∧ |c₂ - g k| ≤ 1 / (m : ℝ) ∧ Δ = (1 - 2 * ε) ^ 2 * (bQ ρ c₁ c₂ / (gIP c₁ * gIP c₂)) := by
  intro g Δ; have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm; have h12ε : 0 < 1 - 2 * ε := (by linarith)
  let h := (1 - 2 * ε) / m; have hh_pos : 0 < h := div_pos h12ε hm_pos;
  have hgI := fun idx hi => gIcc hε0 hε1 m idx hm hi
  have hstep : ∀ idx, g (idx + 1) = g idx + h := fun idx => by dsimp [g, h]; push_cast; field_simp [hm_pos.ne']; ring
  have hgj := hstep j; have hgk := hstep k; let F (t : ℝ) := gQ ρ t (g (k + 1)) - gQ ρ t (g k)
  obtain ⟨c₁, hc₁, hs1⟩ := mvtAt (by linarith : g j < g (j + 1)) fun t ht =>
    (hasDerivAt_gaussianQuadrant_fst (ρ :=
      ρ) (ltL hε0 ((hgI j (by omega)).1.trans ht.1)) (ltR (ht.2.trans (hgI (j + 1) hj).2) (by linarith))
      (ltL hε0 (hgI (k + 1) hk).1) (ltR (hgI (k + 1) hk).2 (by linarith))).sub
      (hasDerivAt_gaussianQuadrant_fst (ρ :=
        ρ) (ltL hε0 ((hgI j (by omega)).1.trans ht.1)) (ltR (ht.2.trans (hgI (j + 1) hj).2) (by linarith))
        (ltL hε0 (hgI k (by omega)).1) (ltR (hgI k (by omega)).2 (by linarith)))
  have hc₁_mem : c₁ ∈ Set.Icc ε (1 - ε) := ⟨(hgI j (by omega)).1.trans hc₁.1.le, hc₁.2.le.trans (hgI (j + 1) hj).2⟩
  obtain ⟨c₂, hc₂, hs2⟩ := mvtAt (by linarith : g k < g (k + 1)) fun s hs =>
    hasDerivAt_qDeriv1_snd hρ (ltL hε0 hc₁_mem.1) (ltR hc₁_mem.2 (by linarith))
      (ltL hε0 ((hgI k (by omega)).1.trans hs.1)) (ltR (hs.2.trans (hgI (k + 1) hk).2) (by linarith))
  refine ⟨c₁, hc₁_mem, c₂, ⟨(hgI k (by omega)).1.trans hc₂.1.le, hc₂.2.le.trans (hgI (k + 1) hk).2⟩, ?_, ?_, ?_⟩
  · rw [abs_of_pos (by linarith [hc₁.1])]; exact (by linarith [hc₁.2, hgj] : c₁ - g j ≤ h).trans (dlR (by linarith)
    hm_pos.le)
  · rw [abs_of_pos (by linarith [hc₂.1])]; exact (by linarith [hc₂.2, hgk] : c₂ - g k ≤ h).trans (dlR (by linarith)
    hm_pos.le)
  · rw [show g (j + 1) - g j = h by linarith] at hs1; rw [show g (k + 1) - g k = h by linarith] at hs2
    change qDeriv1 ρ c₁ (g (k + 1)) - qDeriv1 ρ c₁ (g k) = (F (g (j + 1)) - F (g j)) / h at hs1; dsimp [Δ];
    rw [show gQ ρ (g (j + 1)) (g (k + 1)) - gQ ρ (g j) (g (k + 1)) - gQ ρ (g (j + 1)) (g k) + gQ ρ (g j) (g k) = F
      (g (j + 1)) - F (g j) by dsimp [F]; ring,
      ((eq_div_iff hh_pos.ne').1 hs1).symm, ((eq_div_iff hh_pos.ne').1 hs2).symm]; dsimp [h]; field_simp [hm_pos.ne']
private noncomputable def elC (k : ℕ) (f : ℕ → ℝ) (p : ℕ) : ℝ :=
  (if p = 0 then 0 else ((p : ℝ) / (k + 1 : ℝ)) * f (p - 1)) +
    (if p = k + 1 then 0 else (((k + 1 - p : ℕ) : ℝ) / (k + 1 : ℝ)) * f p)
private lemma elCCls {k : ℕ} {f : ℕ → ℝ} {p : ℕ} (hp : p ≤ k + 1) {target E : ℝ} (h1 : p ≠ 0 → |f (p - 1) - target| ≤ E)
  (h0 : p ≠ k + 1 → |f p - target| ≤ E) : |elC k f p - target| ≤ E := by
  have hk0 : (0 : ℝ) < k + 1 := Nat.cast_add_one_pos k; let α : ℝ := if p = 0 then 0 else (p : ℝ) / (k + 1 : ℝ);
  let β : ℝ := if p = k + 1 then 0 else ((k + 1 - p : ℕ) : ℝ) / (k + 1 : ℝ); have hsum : α + β = 1 := by
    dsimp [α, β]; by_cases hp0 : p = 0 <;> by_cases hpk : p = k + 1; omega; rw [hp0]; simp [div_self hk0.ne']
    rw [hpk, Nat.sub_self]; simp [div_self hk0.ne']; simp only [hp0, hpk, ↓reduceIte];
    rw [← add_div, div_eq_one_iff_eq hk0.ne']; exact_mod_cast (Nat.add_sub_cancel' hp)
  have heq : elC k f p - target = (if p = 0 then 0 else ((p : ℝ) / (k + 1 : ℝ)) * (f (p - 1) - target)) +
    (if p = k + 1 then 0 else (((k + 1 - p : ℕ) : ℝ) / (k + 1 : ℝ)) * (f p - target)) := by
    unfold elC; conv_lhs => rw [(by rw [← add_mul, hsum, one_mul] : target = α * target + β * target)]; dsimp [α, β];
    split_ifs <;> ring
  rw [heq]; refine (abs_add_le _ _).trans ((aLA ?_ ?_).trans_eq (by rw [← add_mul, hsum, one_mul]))
  { dsimp [α]; split_ifs with h; simp; rw [abs_mul, aOn (by psv)]; exact mlL (h1 h) (by psv) }
  { dsimp [β]; split_ifs with h; simp; rw [abs_mul, aOn (by psv)]; exact mlL (h0 h) (by psv) }
private lemma bD1C {V : Type*} (m : ℕ) (hm : 1 ≤ m) (F : ℕ → ℝ) (w : MP V) :
    ∑ j ∈ Rn m, F j • (((nCh m j : ℝ) * (j : ℝ)) • (w ^ (j - 1) * (1 - w) ^ (m - j)) -
        ((nCh m j : ℝ) * ((m - j : ℕ) : ℝ)) • (w ^ j * (1 - w) ^ (m - j - 1))) =
      ∑ j ∈ fRg m, ((m : ℝ) * (F (j + 1) - F j)) • bP (m - 1) j w := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hterm : ∀ (j e1 e2 : ℕ) (cf Fv : ℝ), cf = (m' + 1 : ℝ) * (nCh m' j : ℝ) → e1 = j → e2 = m' - j →
      Fv • (cf • (w ^ e1 * (1 - w) ^ e2)) = ((m' + 1 : ℝ) * Fv) • bP m' j w := fun j _ _ cf Fv hc he1 he2 => by
    subst he1 he2; exact mpF fun _ => by unfold bernsteinPoly; mpS; rw [hc]; ring
  have ha : ∑ j ∈ fRg (m' + 2), F j • (((nCh (m' + 1) j : ℝ) * (j : ℝ)) • (w ^ (j - 1) * (1 - w) ^ (m' + 1 - j))) =
      ∑ j ∈ fRg (m' + 1), ((m' + 1 : ℝ) * F (j + 1)) • bP m' j w := by
    rw [Finset.sum_range_succ']; simp only [Nat.cast_zero, zero_smul, mul_zero, smul_zero, add_zero]
    exact sCg fun j _ => hterm j _ _ _ (F (j + 1)) (by
      have h := congrArg (Nat.cast (R :=
      ℝ)) (by linarith [sCh m' j] : nCh (m' + 1) (j + 1) * (j + 1) = (m' + 1) * nCh m' j); push_cast at h ⊢;
      linarith) (by omega) (by omega)
  have hb : ∑ j ∈ fRg (m' + 2),
    F j • (((nCh (m' + 1) j : ℝ) * ((m' + 1 - j : ℕ) : ℝ)) • (w ^ j * (1 - w) ^ (m' + 1 - j - 1))) =
      ∑ j ∈ fRg (m' + 1), ((m' + 1 : ℝ) * F j) • bP m' j w := by
    rw [sRS (n := m' + 1)]; simp only [Nat.sub_self, Nat.cast_zero, zero_smul, mul_zero, smul_zero, add_zero]
    exact sCg fun j hj => hterm j _ _ _ (F j) (by
      have h := congrArg (Nat.cast (R :=
      ℝ)) (by linarith [ch1L m' j (mRn hj)] : nCh (m' + 1) j * (m' + 1 - j) = (m' + 1) * nCh m' j); push_cast at h ⊢;
      linarith) rfl (by omega)
  simp_rw [smul_sub, sSub]; rw [show Rn (m' + 1) = fRg (m' + 2) from rfl, ha, hb, ← sSub, Nat.succ_sub_one]
  exact sCg fun _ _ => mpF fun _ => by simp only [smC, Nat.cast_succ, map_sub, map_mul, eC]; ring
private lemma bxMid {n : ℕ} {a b : MB n} (ha : Bx a) (hb : Bx b) : Bx ((1 / 2 : ℝ) • (a + b)) := by
  obtain ⟨c1a, c2a, hca, hae⟩ := ha; obtain ⟨c1b, c2b, hcb, hbe⟩ := hb
  refine ⟨fun x => (c1a x + c1b x) / 2, fun x => (c2a x + c2b x) / 2, fun x =>
    ⟨by linarith [(hca x).1, (hcb x).1], by linarith [(hca x).2, (hcb x).2]⟩, ?_⟩
  rw [hae, hbe]; simp only [div_eq_inv_mul, smul_add, smSum, ← sAdd, smC]; exact sCg fun _ _ => by mpR
private lemma bD2C {V : Type*} (m : ℕ) (hm : 2 ≤ m) (F : ℕ → ℝ) (w : MP V) :
    ∑ j ∈ Rn m, F j • (((nCh m j * nCh j 2 : ℕ) : ℝ) • (w ^ (j - 2) * (1 - w) ^ (m - j)) -
        ((nCh m j * j * (m - j) : ℕ) : ℝ) • (w ^ (j - 1) * (1 - w) ^ (m - j - 1)) +
          ((nCh m j * nCh (m - j) 2 : ℕ) : ℝ) • (w ^ j * (1 - w) ^ (m - j - 2))) =
      ((1 / 2 : ℝ) * (m : ℝ) * ((m : ℝ) - 1)) • ∑ j ∈ fRg (m - 1),
        (F (j + 2) - 2 * F (j + 1) + F j) • bP (m - 2) j w := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm; let C : ℝ := (m' + 2 : ℕ) * (m' + 1 : ℕ)
  have h2dvd : ∀ k : ℕ, 2 ∣ k * (k - 1) := fun k => by
    rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩; exact dvd_mul_of_dvd_left ⟨t, by omega⟩ _;
    exact dvd_mul_of_dvd_right ⟨t, by omega⟩ _
  have hmk : ∀ (j e1 e2 : ℕ) (c : ℝ) (N : ℕ), (N : ℝ) = c * (nCh m' j : ℝ) → e1 = j → e2 = m' - j →
      ∀ Fv : ℝ, Fv • ((N : ℝ) • (w ^ e1 * (1 - w) ^ e2)) = (c * Fv) • bP m' j w := fun j _ _ c N hc he1 he2 Fv => by
    subst he1 he2; exact mpF fun _ => by unfold bernsteinPoly; mpS; rw [hc]; ring
  have h2C : ∀ j K : ℕ, K * 2 = (m' + 2) * (m' + 1) * nCh m' j → (K : ℝ) = (1 / 2 : ℝ) * C * (nCh m' j : ℝ) :=
    fun j K hK => by
    have h1 : ((K * 2 : ℕ) : ℝ) = (((m' + 2) * (m' + 1) * nCh m' j : ℕ) : ℝ) := congrArg Nat.cast hK; dsimp [C];
    push_cast at h1 ⊢; linarith
  have hs0 : ∑ j ∈ fRg (m' + 3), F j • (((nCh (m' + 2) j * nCh j 2 : ℕ) : ℝ) • (w ^ (j - 2) * (1 - w) ^ (m' + 2 - j))) =
      ((1 / 2 : ℝ) * C) • ∑ j ∈ fRg (m' + 1), F (j + 2) • bP m' j w := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ', smSum];
    simp only [show Nat.choose 0 2 = 0 from rfl, show Nat.choose 1 2 = 0 from rfl, mul_zero, Nat.cast_zero, zero_smul,
      smul_zero, add_zero]
    exact sCg fun j _ => (hmk j (j + 2 - 2) (m' + 2 - (j + 2)) ((1 / 2 : ℝ) * C) (nCh (m' + 2) (j + 2) * nCh (j + 2) 2)
      (h2C j _ (by
        rw [Nat.choose_two_right (j + 2), mul_assoc, Nat.div_mul_cancel (h2dvd (j + 2)),
        show j + 2 - 1 = j + 1 by
          omega]; simpa [mul_comm, mul_assoc,
          mul_left_comm] using ch2L m' j)) (by omega) (by omega) _).trans (by rw [smul_smul])
  have hs1 : ∑ j ∈ fRg (m' + 3),
    F j • (((nCh (m' + 2) j * j * (m' + 2 - j) : ℕ) : ℝ) • (w ^ (j - 1) * (1 - w) ^ (m' + 2 - j - 1))) =
      C • ∑ j ∈ fRg (m' + 1), F (j + 1) • bP m' j w := by
    rw [Finset.sum_range_succ', sRS (n := m' + 1), smSum];
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_smul, smul_zero, Nat.sub_self, add_zero]
    refine sCg fun j hj => ?_; have hjm := mRn hj
    have hchR : ((nCh (m' + 2) (j + 1) * (j + 1) * (m' + 2 - (j + 1)) : ℕ) : ℝ) = C * (nCh m' j : ℝ) := by
      dsimp [C]; exact_mod_cast (by
        rw [show m' + 2 - (j + 1) = m' + 1 - j by omega,
        show nCh (m' + 2) (j + 1) * (j + 1) * (m' + 1 - j) = (m' + 1 - j) * ((j + 1) * nCh (m' + 2) (j + 1)) by
          ring, sCh (m' + 1) j,
          show (m' + 1 - j) * ((m' + 2) * nCh (m' + 1) j) = (m' + 2) * ((m' + 1 - j) * nCh (m' + 1) j) by
            ring, ch1L m' j hjm]; ring)
    exact (hmk j (j + 1 - 1) (m' + 2 - (j + 1) - 1) C _ hchR (by omega) (by omega) _).trans (by rw [smul_smul])
  have hs2 : ∑ j ∈ fRg (m' + 3),
    F j • (((nCh (m' + 2) j * nCh (m' + 2 - j) 2 : ℕ) : ℝ) • (w ^ j * (1 - w) ^ (m' + 2 - j - 2))) =
      ((1 / 2 : ℝ) * C) • ∑ j ∈ fRg (m' + 1), F j • bP m' j w := by
    rw [sRS (n := m' + 2), sRS (n := m' + 1), smSum]; have h1sub : m' + 2 - (m' + 1) = 1 := (by omega)
    simp only [Nat.sub_self, h1sub, show Nat.choose 1 2 = 0 from rfl, show Nat.choose 0 2 = 0 from rfl, mul_zero,
      Nat.cast_zero, zero_smul, smul_zero, add_zero]
    refine sCg fun j hj => ?_; have hjm := mRn hj
    have hK : nCh (m' + 2) j * nCh (m' + 2 - j) 2 * 2 = (m' + 2) * (m' + 1) * nCh m' j := by
      rw [← Nat.choose_symm (by omega : j ≤ m' + 2), ← Nat.choose_symm hjm, Nat.choose_two_right (m' + 2 - j),
        mul_assoc, Nat.div_mul_cancel (h2dvd (m' + 2 - j))]
      have hc := ch2L m' (m' - j);
      rw [show m' - j + 2 = m' + 2 - j by omega, show m' - j + 1 = m' + 2 - j - 1 by omega] at hc; linarith [hc]
    exact (hmk j j (m' + 2 - j - 2) ((1 / 2 : ℝ) * C) _ (h2C j _ hK) rfl (by omega) _).trans (by rw [smul_smul])
  simp_rw [smul_add, smul_sub, sAdd, sSub]; rw [show Rn (m' + 2) = fRg (m' + 3) from rfl, hs0, hs1, hs2]; dsimp [C]
  simp only [Nat.add_sub_cancel, ← sSub, ← sAdd, smSum]; exact sCg fun _ _ => mpF fun _ => by
    simp only [smC, Nat.cast_add, Nat.cast_ofNat, map_add, map_sub, map_mul, eC]; ring
private noncomputable def b2P {V : Type*} (ρ ε : ℝ) (m : ℕ) (w₁ w₂ : MP V) : MP V :=
  let g : ℕ → ℝ := fun idx => ε + (1 - 2 * ε) * ((idx : ℝ) / m)
  ∑ j ∈ Rn m, ∑ k ∈ Rn m, gQ ρ (g j) (g k) • (bP m j w₁ * bP m k w₂)
private noncomputable def bTm {V : Type*} (m j : ℕ) (w d : MP V) (r : ℕ) : MP V :=
  ∑ a ∈ fRg (j + 1), ∑ b ∈ fRg (m - j + 1),
    if a + b = r then ((-1 : ℝ) ^ b * (nCh m j : ℝ) * (nCh j a : ℝ) * (nCh (m - j) b : ℝ)) •
        (w ^ (j - a) * (1 - w) ^ (m - j - b) * d ^ r) else 0
private noncomputable def tNm (m j r : ℕ) : ℝ :=
  ∑ a ∈ fRg (j + 1), ∑ b ∈ fRg (m - j + 1), if a + b = r then (nCh m j : ℝ) * (nCh j a : ℝ) * (nCh (m - j) b : ℝ) else 0
private lemma tNmNN (m j r : ℕ) : 0 ≤ tNm m j r := sNn fun _ _ => sNn fun _ _ => by split_ifs <;> psv
private lemma bShSum {V : Type*} (m j : ℕ) (hj : j ≤ m) (w d : MP V) (s : ℝ) :
    bP m j (w + s • d) = ∑ r ∈ fRg (m + 1), (s ^ r) • bTm m j w d r := by
  rw [bShExp m j hj w (s • d)]; have h1 : ∑ a ∈ fRg (j + 1), ∑ b ∈ fRg (m - j + 1),
        ((-1 : ℝ) ^ b * (nCh m j : ℝ) * (nCh j a : ℝ) * (nCh (m - j) b : ℝ)) •
          (w ^ (j - a) * (1 - w) ^ (m - j - b) * (s • d) ^ (a + b)) =
      ∑ a ∈ fRg (j + 1), ∑ b ∈ fRg (m - j + 1),
        ∑ r ∈ Rn m,
          if a + b = r then (s ^ r) • (((-1 : ℝ) ^ b * (nCh m j : ℝ) * (nCh j a : ℝ) * (nCh (m - j) b : ℝ)) •
            (w ^ (j - a) * (1 - w) ^ (m - j - b) * d ^ r))
          else 0 := by
    refine sCg fun a ha => sCg fun b hb => ?_; have ha_le := mRn ha; have hb_le := mRn hb
    have hab : a + b ∈ Rn m := Finset.mem_range.2 (by omega); rw [Finset.sum_eq_single (a + b)]
    { simp only [↓reduceIte, smC, mul_pow, ← map_pow]; ring }
    { intro r _ hr; simp [hr.symm] }; { intro h; exact (h hab).elim }
  rw [h1]; simp_rw [Finset.sum_comm (s := Finset.range (m - j + 1)) (t := Rn m)]; rw [sCm]; refine sCg fun r _ => ?_
  unfold bTm; rw [smSum]; refine sCg fun a _ => ?_; rw [smSum]; refine sCg fun b _ => ?_; split_ifs with h <;> simp
private lemma bTm0 {V : Type*} (m j : ℕ) (_hj : j ≤ m) (w d : MP V) : bTm m j w d 0 = bP m j w := by
  unfold bTm bernsteinPoly; have h0eq : ∀ a b : ℕ, (a + b = 0) ↔ (a = 0 ∧ b = 0) := (by omega)
  simp_rw [h0eq]; rw [Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single 0]
    { simp [smC] }; { intro b _ hb; simp [hb] };
    { intro h; exact (h (Finset.mem_range.2 (by omega))).elim }
  { intro a _ ha; simp [ha] }; { intro h; exact (h (Finset.mem_range.2 (by omega))).elim }
private lemma sumPairEq {α : Type*} [AddCommMonoid α] (m n x y : ℕ) (hx : x ≤ m) (hy : y ≤ n) (c : α) :
    (∑ a ∈ Rn m, ∑ b ∈ Rn n, if a = x ∧ b = y then c else 0) = c := by
  rw [Finset.sum_eq_single x (fun _ _ h => Finset.sum_eq_zero fun _ _ => by simp [h]) (fun h =>
    (h (Finset.mem_range.2 (by omega))).elim),
    Finset.sum_eq_single y (fun _ _ h => by simp [h]) (fun h => (h (Finset.mem_range.2 (by omega))).elim)]; simp
private lemma bTm1Sum {V : Type*} (m : ℕ) (hm : 1 ≤ m) (F : ℕ → ℝ) (w d : MP V) :
    ∑ j ∈ Rn m, F j • bTm m j w d 1 = (∑ j ∈ fRg m, ((m : ℝ) * (F (j + 1) - F j)) • bP (m - 1) j w) * d := by
  have hterm : ∀ j ∈ Rn m, F j • bTm m j w d 1 = (F j • (((nCh m j : ℝ) * (j : ℝ)) • (w ^ (j - 1) * (1 - w) ^ (m - j)) -
      ((nCh m j : ℝ) * ((m - j : ℕ) : ℝ)) • (w ^ j * (1 - w) ^ (m - j - 1)))) * d := fun j hj => by
    have hj_le := mRn hj; unfold bTm
    have hadd : ∀ a b : ℕ, (if a + b = 1 then ((-1 : ℝ) ^ b * (nCh m j : ℝ) * (nCh j a : ℝ) * (nCh (m - j) b : ℝ)) •
      (w ^ (j - a) * (1 - w) ^ (m - j - b) * d ^ 1) else 0) =
        (if a = 1 ∧ b = 0 then (((nCh m j : ℝ) * (j : ℝ)) • (w ^ (j - 1) * (1 - w) ^ (m - j))) * d else 0) +
        (if a = 0 ∧ b = 1 then -(((nCh m j : ℝ) * ((m - j : ℕ) : ℝ)) • (w ^ j * (1 - w) ^ (m - j - 1))) * d else 0) :=
          fun a b => by
      by_cases h1 : a = 1 ∧ b = 0
      · rcases h1 with ⟨rfl, rfl⟩; simp [smC]; try ring
      · by_cases h2 : a = 0 ∧ b = 1
        { rcases h2 with ⟨rfl, rfl⟩; simp [smC]; try ring }
        { simp only [h1, h2, ↓reduceIte, add_zero]; split_ifs <;> first | omega | ring }
    simp_rw [hadd, sAdd]; have hs1 : (∑ a ∈ Rn j, ∑ b ∈ Rn (m - j),
      if a = 1 ∧ b = 0 then (((nCh m j : ℝ) * (j : ℝ)) • (w ^ (j - 1) * (1 - w) ^ (m - j))) * d else 0) =
      (((nCh m j : ℝ) * (j : ℝ)) • (w ^ (j - 1) * (1 - w) ^ (m - j))) * d := by
      by_cases hj1 : 1 ≤ j; exact sumPairEq j (m - j) 1 0 hj1 (by omega) _; rcases (by omega : j = 0) with rfl; simp
    have hs0 : (∑ a ∈ Rn j, ∑ b ∈ Rn (m - j),
      if a = 0 ∧ b = 1 then -(((nCh m j : ℝ) * ((m - j : ℕ) : ℝ)) • (w ^ j * (1 - w) ^ (m - j - 1))) * d else 0) =
      -(((nCh m j : ℝ) * ((m - j : ℕ) : ℝ)) • (w ^ j * (1 - w) ^ (m - j - 1))) * d := by
      by_cases hmj : 1 ≤ m - j; exact sumPairEq j (m - j) 0 1 (by omega) hmj _; simp [(by omega : m - j = 0)]
    rw [hs1, hs0]; mpR
  rw [sCg hterm, ← sMul, bD1C m hm F w]
private lemma bTm2Sum {V : Type*} (m : ℕ) (hm : 2 ≤ m) (F : ℕ → ℝ) (w d : MP V) :
    ∑ j ∈ Rn m, F j • bTm m j w d 2 = ((1 / 2 : ℝ) • ∑ j ∈ fRg (m - 1),
      ((m : ℝ) * ((m : ℝ) - 1) * (F (j + 2) - 2 * F (j + 1) + F j)) • bP (m - 2) j w) * d ^ 2 := by
  have hterm : ∀ j ∈ Rn m,
    F j • bTm m j w d 2 = (F j • (((nCh m j * nCh j 2 : ℕ) : ℝ) • (w ^ (j - 2) * (1 - w) ^ (m - j)) -
      ((nCh m j * j * (m - j) : ℕ) : ℝ) • (w ^ (j - 1) * (1 - w) ^ (m - j - 1)) +
        ((nCh m j * nCh (m - j) 2 : ℕ) : ℝ) • (w ^ j * (1 - w) ^ (m - j - 2)))) * d ^ 2 := fun j hj => by
    have hj_le := mRn hj; unfold bTm
    have hadd : ∀ a b : ℕ, (if a + b = 2 then ((-1 : ℝ) ^ b * (nCh m j : ℝ) * (nCh j a : ℝ) * (nCh (m - j) b : ℝ)) •
      (w ^ (j - a) * (1 - w) ^ (m - j - b) * d ^ 2) else 0) =
        (if a = 2 ∧ b = 0 then (((nCh m j * nCh j 2 : ℕ) : ℝ) • (w ^ (j - 2) * (1 - w) ^ (m - j))) * d ^ 2 else 0) +
        (if a = 1 ∧ b = 1 then -(((nCh m j * j * (m - j) : ℕ) : ℝ) •
          (w ^ (j - 1) * (1 - w) ^ (m - j - 1))) * d ^ 2 else 0) +
        (if a = 0 ∧ b = 2 then (((nCh m j * nCh (m - j) 2 : ℕ) : ℝ) •
          (w ^ j * (1 - w) ^ (m - j - 2))) * d ^ 2 else 0) := fun a b => by
      by_cases h1 : a = 2 ∧ b = 0
      · rcases h1 with ⟨rfl, rfl⟩; simp [smC]; try ring
      · by_cases h2 : a = 1 ∧ b = 1
        · rcases h2 with ⟨rfl, rfl⟩; simp [smC]; try ring
        · by_cases h3 : a = 0 ∧ b = 2
          { rcases h3 with ⟨rfl, rfl⟩; simp [smC]; try ring }
          { simp only [h1, h2, h3, ↓reduceIte, add_zero]; split_ifs <;> first | omega | ring }
    simp_rw [hadd, sAdd]; have hs20 : (∑ a ∈ Rn j, ∑ b ∈ Rn (m - j),
      if a = 2 ∧ b = 0 then (((nCh m j * nCh j 2 : ℕ) : ℝ) • (w ^ (j - 2) * (1 - w) ^ (m - j))) * d ^ 2 else 0) =
      (((nCh m j * nCh j 2 : ℕ) : ℝ) • (w ^ (j - 2) * (1 - w) ^ (m - j))) * d ^ 2 := by
      by_cases hj2 : 2 ≤ j; exact sumPairEq j (m - j) 2 0 hj2 (by omega) _;
      simp [Nat.choose_eq_zero_of_lt (by omega : j < 2)]
    have hs11 : (∑ a ∈ Rn j, ∑ b ∈ Rn (m - j),
      if a = 1 ∧ b = 1 then -(((nCh m j * j * (m - j) : ℕ) : ℝ) • (w ^ (j - 1) * (1 - w) ^ (m - j - 1))) *
      d ^ 2 else 0) = -(((nCh m j * j * (m - j) : ℕ) : ℝ) • (w ^ (j - 1) * (1 - w) ^ (m - j - 1))) * d ^ 2 := by
      by_cases h11 : 1 ≤ j ∧ 1 ≤ m - j; exact sumPairEq j (m - j) 1 1 h11.1 h11.2 _;
      rcases (by omega : j = 0 ∨ m - j = 0) with h0 | h0 <;> simp [h0]
    have hs02 : (∑ a ∈ Rn j, ∑ b ∈ Rn (m - j),
      if a = 0 ∧ b = 2 then (((nCh m j * nCh (m - j) 2 : ℕ) : ℝ) • (w ^ j * (1 - w) ^ (m - j - 2))) * d ^ 2 else 0) =
      (((nCh m j * nCh (m - j) 2 : ℕ) : ℝ) • (w ^ j * (1 - w) ^ (m - j - 2))) * d ^ 2 := by
      by_cases h02 : 2 ≤ m - j; exact sumPairEq j (m - j) 0 2 (by omega) h02 _;
      simp [Nat.choose_eq_zero_of_lt (by omega : m - j < 2)]
    rw [hs20, hs11, hs02]; mpR
  rw [sCg hterm, ← sMul, bD2C m hm F w]; congr 1; simp only [smSum, smC]; exact sCg fun _ _ => by mpR
private lemma bTmMulB {n D m : ℕ} {μ τ₀ : ℝ} {PE : PEp (BN n) D} (hPE : LIp n μ τ₀ D PE) {w₁ w₂ d₁ d₂ : MB n}
    (hw₁ : Bx w₁) (h1w₁ : Bx (1 - w₁)) (hw₂ : Bx w₂) (h1w₂ : Bx (1 - w₂)) (hd₁p : Bx (MC (1 / 2 : ℝ) + d₁))
      (hd₁m : Bx (MC (1 / 2 : ℝ) - d₁))
    (hd₂p : Bx (MC (1 / 2 : ℝ) + d₂)) (hd₂m : Bx (MC (1 / 2 : ℝ) - d₂)) (hm : 2 * m ≤ D) {j k r₁ r₂ : ℕ} (hj : j ≤ m)
      (hk : k ≤ m) (h4 : 4 ≤ r₁ + r₂) (hev : Even (r₁ + r₂)) :
    |PE.val (bTm m j w₁ d₁ r₁ * bTm m k w₂ d₂ r₂)| ≤ tNm m j r₁ * tNm m k r₂ * PE.val (d₁ ^ 4 + d₂ ^ 4) := by
  let c1 (a b : ℕ) : ℝ := (nCh m j : ℝ) * (nCh j a : ℝ) * (nCh (m - j) b : ℝ);
  let c2 (a b : ℕ) : ℝ := (nCh m k : ℝ) * (nCh k a : ℝ) * (nCh (m - k) b : ℝ)
  have h1 : ∀ a₁ ∈ Rn j, (∑ b₁ ∈ Rn (m - j),
    if a₁ + b₁ = r₁ then ((-1 : ℝ) ^ b₁ * c1 a₁ b₁) • (w₁ ^ (j - a₁) * (1 - w₁) ^ (m - j - b₁) * d₁ ^ r₁) else 0) *
        (∑ a₂ ∈ Rn k, ∑ b₂ ∈ Rn (m - k), if a₂ + b₂ =
          r₂ then ((-1 : ℝ) ^ b₂ * c2 a₂ b₂) • (w₂ ^ (k - a₂) * (1 - w₂) ^ (m - k - b₂) * d₂ ^ r₂) else 0) =
      ∑ b₁ ∈ Rn (m - j), ∑ a₂ ∈ Rn k, ∑ b₂ ∈ Rn (m - k),
        if a₁ + b₁ = r₁ ∧ a₂ + b₂ = r₂ then ((-1 : ℝ) ^ b₁ * (-1 : ℝ) ^ b₂ * (c1 a₁ b₁ * c2 a₂ b₂)) •
        (w₁ ^ (j - a₁) * (1 - w₁) ^ (m - j - b₁) * w₂ ^ (k - a₂) * (1 - w₂) ^
          (m - k - b₂) * d₁ ^ r₁ * d₂ ^ r₂) else 0 := fun a₁ _ => by
    rw [sMul]; refine sCg fun b₁ _ => ?_; rw [mSum]; refine sCg fun a₂ _ => ?_; rw [mSum]; refine sCg fun b₂ _ => ?_
    by_cases h1' : a₁ + b₁ = r₁ <;> by_cases h2' : a₂ + b₂ = r₂ <;> simp [h1', h2', smC]; ring
  have hsum_nn : (∑ a₁ ∈ Rn j, ∑ b₁ ∈ Rn (m - j), if a₁ + b₁ = r₁ then c1 a₁ b₁ else 0) * (∑ a₂ ∈ Rn k,
    ∑ b₂ ∈ Rn (m - k), if a₂ + b₂ = r₂ then c2 a₂ b₂ else 0) * PE.val (d₁ ^ 4 + d₂ ^ 4) =
      ∑ a₁ ∈ Rn j, ∑ b₁ ∈ Rn (m - j), ∑ a₂ ∈ Rn k, ∑ b₂ ∈ Rn (m - k),
        if a₁ + b₁ = r₁ ∧ a₂ + b₂ = r₂ then c1 a₁ b₁ * c2 a₂ b₂ * PE.val (d₁ ^ 4 + d₂ ^ 4) else 0 := by
    simp_rw [sMul, mSum, sMul]; exact sCg fun a₁ _ => sCg fun b₁ _ => sCg fun a₂ _ => sCg fun b₂ _ => by
      by_cases h1' : a₁ + b₁ = r₁ <;> by_cases h2' : a₂ + b₂ = r₂ <;> simp [h1', h2']
  dsimp only [c1, c2, Rn] at h1 hsum_nn; simp_rw [← mul_assoc] at h1 hsum_nn; unfold bTm tNm; rw [sMul, sCg h1, PE.mFS];
  refine (fAbS _ _).trans ?_; rw [hsum_nn]; simp_rw [PE.mFS]
  refine sLe fun a₁ ha1 => (fAbS _ _).trans (sLe fun b₁ hb1 =>
    (fAbS _ _).trans (sLe fun a₂ ha2 => (fAbS _ _).trans (sLe fun b₂ hb2 => ?_)))
  split_ifs with hc
  · rw [PE.mSm, abs_mul]; have ha1_le := mRn ha1; have hb1_le := mRn hb1; have ha2_le := mRn ha2; have hb2_le := mRn hb2
    have hbd := bxMonoPw hPE hw₁ h1w₁ hw₂ h1w₂ hd₁p hd₁m hd₂p hd₂m hm (α := j - a₁) (β := m - j - b₁) (γ :=
      k - a₂) (δ := m - k - b₂) (r := r₁) (s := r₂) (by omega) (by omega) h4 hev
    simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, mul_one, aOn (Nat.cast_nonneg _)]
    have hml := mlL hbd (show (0 : ℝ) ≤ (nCh m j : ℝ) * (nCh j a₁ : ℝ) * (nCh
      (m - j) b₁ : ℝ) * ((nCh m k : ℝ) * (nCh k a₂ : ℝ) * (nCh (m - k) b₂ : ℝ)) by psv)
    simpa only [mul_assoc] using hml
  { simp [PE.map_zero] }
private lemma schurQ {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {c11 c12 c22 Q11 Q12 Q22 Ip Iq biv Δ v11 v12 v22 : ℝ}
    (hIp : 0 < Ip) (hIq : 0 < Iq) (hbiv : 0 ≤ biv) (hQ11 : Q11 = -(ρ * biv) / Ip ^ 2) (hQ12 : Q12 = biv / (Ip * Iq))
      (hQ22 : Q22 = -(ρ * biv) / Iq ^ 2) (h11 : |c11 - Q11| ≤ Δ) (h12 : |c12 - Q12| ≤ Δ) (h22 : |c22 - Q22| ≤ Δ)
      (hr1 : 0 ≤ (Ip ^ 2)⁻¹ * v11 - 2 / (Ip * Iq) * v12 + (Iq ^ 2)⁻¹ * v22)
    (hv11 : 0 ≤ v11) (hv22 : 0 ≤ v22) (hp_sg : 0 ≤ v11 + 2 * (if 0 ≤ ρ * (c12 - Q12) then (-1 : ℝ) else 1) * v12 + v22)
      : (1 / 2 : ℝ) * c11 * v11 + ρ * c12 * v12 + (1 / 2 : ℝ) * c22 * v22 ≤ Δ * (v11 + v22) := by
  let e11 := c11 - Q11; let e12 := ρ * (c12 - Q12); let e22 := c22 - Q22; let sgn : ℝ := if 0 ≤ e12 then -1 else 1
  have he12 : |e12| ≤ Δ := (by dsimp [e12]; rw [abs_mul, aOn hρ0]; exact (nLl (aNn _) hρ1.le).trans h12)
  have he12_sg : |e12| * sgn = -e12 := by
    by_cases h : 0 ≤ e12; simp [sgn, h, aOn h]; simp [sgn, h, abs_of_neg (not_le.1 h)]
  have hsum : 0 ≤ (ρ * biv / 2) * ((Ip ^ 2)⁻¹ * v11 - 2 / (Ip * Iq) * v12 + (Iq ^ 2)⁻¹ * v22) + (Δ / 2 - e11 / 2) *
    v11 + (Δ / 2 - e22 / 2) * v22 +
      (|e12| / 2) * (v11 + 2 * sgn * v12 + v22) + (Δ / 2 - |e12| / 2) * v11 + (Δ / 2 - |e12| / 2) * v22 :=
    adNn (adNn (adNn (adNn (adNn (mNn (div_nonneg (mNn hρ0 hbiv) (by norm_num)) hr1)
      (mNn (by linarith [(abs_le.1 h11).2]) hv11)) (mNn (by linarith [(abs_le.1 h22).2]) hv22))
      (mNn (div_nonneg (aNn _) (by norm_num)) hp_sg)) (mNn (by linarith) hv11)) (mNn (by linarith) hv22)
  have heq : Δ * (v11 + v22) - ((1 / 2 : ℝ) * c11 * v11 + ρ * c12 * v12 + (1 / 2 : ℝ) * c22 * v22) =
      (ρ * biv / 2) * ((Ip ^ 2)⁻¹ * v11 - 2 / (Ip * Iq) * v12 + (Iq ^ 2)⁻¹ * v22) + (Δ / 2 - e11 / 2) * v11 +
        (Δ / 2 - e22 / 2) * v22 +
      (|e12| / 2) * (v11 + 2 * sgn * v12 + v22) + (Δ / 2 - |e12| / 2) * v11 + (Δ / 2 - |e12| / 2) * v22 := by
    rw [show c11 = Q11 + e11 by dsimp [e11]; ring, show c22 = Q22 + e22 by dsimp [e22]; ring,
      show ρ * c12 = ρ * Q12 + e12 by dsimp [e12]; ring, hQ11, hQ12, hQ22,
      show (|e12| / 2) * (v11 + 2 * sgn * v12 + v22) = (|e12| / 2) * v11 + (|e12| * sgn) * v12 + (|e12| / 2) * v22 by
        ring, he12_sg]; field_simp [hIp.ne', hIq.ne']; ring
  linarith
private lemma el1B {V : Type*} (m : ℕ) (hm : 1 ≤ m) (F : ℕ → ℝ) (w : MP V) : ∑ j ∈ fRg m,
  F j • bP (m - 1) j w = ∑ p ∈ Rn m, elC (m - 1) F p • bP m p w := by
  have h1 : ∀ p : ℕ, (if p = 0 then 0 else (p : ℝ) / ((m - 1 : ℕ) + 1) * F (p - 1)) +
    (if p = m - 1 + 1 then 0 else (((m - 1 + 1 - p : ℕ) : ℝ) / ((m - 1 : ℕ) + 1)) * F p) = elC (m - 1) F p := fun _ =>
    rfl
  have he := elB (m - 1) F w; simp_rw [h1] at he;
  simpa only [← (by congr 1; omega : Finset.range m = Finset.range (m - 1 + 1)), show m - 1 + 1 = m by omega,
    show m - 1 + 2 = m + 1 by omega] using he
private lemma el2B {V : Type*} (m : ℕ) (hm : 2 ≤ m) (F : ℕ → ℝ) (w : MP V) : ∑ j ∈ fRg (m - 1),
  F j • bP (m - 2) j w = ∑ p ∈ Rn m, elC (m - 1) (elC (m - 2) F) p • bP m p w := by
  have h1 : ∀ p : ℕ, (if p = 0 then 0 else (p : ℝ) / ((m - 2 : ℕ) + 1) * F (p - 1)) +
    (if p = m - 2 + 1 then 0 else (((m - 2 + 1 - p : ℕ) : ℝ) / ((m - 2 : ℕ) + 1)) * F p) = elC (m - 2) F p := fun _ =>
    rfl
  have he1 := elB (m - 2) F w; simp_rw [h1] at he1;
  have he2 : ∑ p ∈ fRg (m - 2 + 2), elC (m - 2) F p • bP (m - 1) p w = ∑ p ∈ fRg m, elC (m - 2) F p • bP (m - 1) p w :=
    by rw [show m - 2 + 2 = m by omega]
  rw [show fRg (m - 1) = fRg (m - 2 + 1) by congr 1; omega, he1, show bP (m - 2 + 1) = bP (m - 1) by congr 1; omega,
    he2, el1B m (by omega)]
private lemma b2Corn {V : Type*} (ρ : ℝ) (A₀ A₂ Aₑ A₁ Aₒ B₀ B₂ Bₑ B₁ Bₒ : MP V) :
    ((1 + ρ) / 4) • ((A₀ + A₂ + Aₑ + (1 : ℝ) • (A₁ + Aₒ)) * (B₀ + B₂ + Bₑ + (1 : ℝ) •
      (B₁ + Bₒ)) + (A₀ + A₂ + Aₑ + (-1 : ℝ) • (A₁ + Aₒ)) * (B₀ + B₂ + Bₑ + (-1 : ℝ) • (B₁ + Bₒ))) +
      ((1 - ρ) / 4) • ((A₀ + A₂ + Aₑ + (1 : ℝ) • (A₁ + Aₒ)) * (B₀ + B₂ + Bₑ + (-1 : ℝ) •
        (B₁ + Bₒ)) + (A₀ + A₂ + Aₑ + (-1 : ℝ) • (A₁ + Aₒ)) * (B₀ + B₂ + Bₑ + (1 : ℝ) • (B₁ + Bₒ))) - A₀ * B₀ =
      (A₂ * B₀ + A₀ * B₂ + ρ • (A₁ * B₁)) +
        (A₂ * B₂ + Aₑ * (B₀ + B₂ + Bₑ) + (A₀ + A₂) * Bₑ + ρ • (Aₒ * (B₁ + Bₒ) + A₁ * Bₒ)) := by
  simp only [smC, map_neg, map_one, one_smul]
  have h1 : (MC ((1 + ρ) / 4 : ℝ) : MP V) * 2 + MC ((1 - ρ) / 4 : ℝ) * 2 = 1 := by
    rw [← map_ofNat MC 2, ← map_mul, ← map_mul, ← map_add, show ((1 + ρ) / 4 : ℝ) * 2 + (1 - ρ) / 4 * 2 = 1 by ring,
    map_one]
  have h2 : (MC ((1 + ρ) / 4 : ℝ) : MP V) * 2 - MC ((1 - ρ) / 4 : ℝ) * 2 = MC ρ := by
    rw [← map_ofNat MC 2, ← map_mul, ← map_mul, ← map_sub]; congr 1; ring
  calc _ = (MC ((1 + ρ) / 4 : ℝ) * 2 + MC ((1 - ρ) / 4 : ℝ) * 2) * ((A₀ + A₂ + Aₑ) * (B₀ + B₂ + Bₑ)) +
          (MC ((1 + ρ) / 4 : ℝ) * 2 - MC ((1 - ρ) / 4 : ℝ) * 2) * ((A₁ + Aₒ) * (B₁ + Bₒ)) - A₀ * B₀ := by ring
    _ = _ := by rw [h1, h2]; ring
private lemma gPtCls {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (m idx p d : ℕ) (hm : 0 < m) (hp_l : idx ≤ p) (hp_u : p ≤ idx + d) :
    |(ε + (1 - 2 * ε) * ((idx : ℝ) / m)) - (ε + (1 - 2 * ε) * ((p : ℝ) / m))| ≤ (d : ℝ) / m := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm; have h12ε : 0 < 1 - 2 * ε := (by linarith)
  have hp_sub : (p : ℝ) - idx ≤ d := (by have hle : (p : ℝ) ≤ (idx : ℝ) + d := (by exact_mod_cast hp_u); linarith)
  have hp_nn : 0 ≤ ((p : ℝ) - idx) / m := div_nonneg (sub_nonneg.2 (by exact_mod_cast hp_l)) hm_pos.le
  rw [show (ε + (1 - 2 * ε) * ((idx : ℝ) / m)) - (ε + (1 - 2 * ε) * ((p : ℝ) / m)) =
      -((1 - 2 * ε) * (((p : ℝ) - idx) / m)) by ring, abs_neg, abs_mul, abs_of_pos h12ε, aOn hp_nn]
  exact ((mlR (by linarith : 1 - 2 * ε ≤ 1) hp_nn).trans_eq (one_mul _)).trans (dlR hp_sub hm_pos.le)
private lemma bDiag2E {ρ ε : ℝ} (hρ : |ρ| < 1) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (m : ℕ) (hm : 4 ≤ m) (p q : ℕ)
  (hp : p ≤ m) (hq : q ≤ m) : let g := fun idx : ℕ => ε + (1 - 2 * ε) * ((idx : ℝ) / m);
    let Q := (1 - 2 * ε) ^ 2 * (-ρ * bQ ρ (g p) (g q) / gIP (g p) ^ 2)
    |elC (m - 1) (elC (m - 2) fun j => (m : ℝ) * ((m : ℝ) - 1) * (gQ ρ (g (j + 2)) (g q) - 2 * gQ ρ (g (j + 1)) (g q) +
      gQ ρ (g j) (g q))) p - Q| ≤
      6 * bHL ρ ε / (m : ℝ) := by
  intro g Q; have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (by omega); have hL0 : 0 ≤ bHL ρ ε := bHLnn hρ hε0;
  have h12_sq : (1 - 2 * ε) ^ 2 ≤ 1 := (by nlinarith); have hg_Icc := fun idx hi => gIcc hε0 hε1 m idx (by omega) hi
  have hs : ∀ idx ≤ m - 2, p ≤ idx + 2 → idx ≤ p → |(m : ℝ) * ((m : ℝ) - 1) *
    (gQ ρ (g (idx + 2)) (g q) - 2 * gQ ρ (g (idx + 1)) (g q) + gQ ρ (g idx) (g q)) - Q| ≤
      6 * bHL ρ ε / (m : ℝ) := fun idx hidx hp_u hp_l => by
    obtain ⟨c, hc_mem, hc_close, hmvt⟩ := mvt2F hρ hε0 hε1 m hm idx q (by omega) hq
    have hlip := (hLip hρ hε0 hε1 hc_mem (hg_Icc p hp) (hg_Icc q hq) (hg_Icc q hq)).1
    have hcp : |c - g p| ≤ 4 / (m : ℝ) :=
      (abs_sub_le c (g idx) _).trans ((aLA hc_close ((gPtCls hε0 hε1 m idx p 2 (by omega) hp_l hp_u).trans_eq (by
        push_cast; rfl))).trans_eq (by ring))
    have hker : |(1 - 2 * ε) ^ 2 * (-ρ * bQ ρ c (g q) / gIP c ^ 2) - Q| ≤ bHL ρ ε * (4 / (m : ℝ)) := by
      dsimp [Q];
      rw [show (1 - 2 * ε) ^ 2 * (-ρ * bQ ρ c (g q) / gIP c ^ 2) - (1 - 2 * ε) ^ 2 * (-ρ * bQ ρ (g p) (g q) / gIP
        (g p) ^ 2) =
          (1 - 2 * ε) ^ 2 * (-ρ) * (bQ ρ c (g q) / gIP c ^ 2 - bQ ρ (g p) (g q) / gIP (g p) ^ 2) by
            ring, abs_mul, abs_mul, aOn (sqNn _), abs_neg]
      have hsc_le : (1 - 2 * ε) ^ 2 * |ρ| ≤ 1 := (mLM h12_sq hρ.le (aNn _) zero_le_one).trans_eq (one_mul _)
      refine (mlR hsc_le (aNn _)).trans ((one_mul _).le.trans (hlip.trans ?_)); rw [sub_self, abs_zero, add_zero];
      exact mlL hcp hL0
    exact ((abs_sub_le _ _ _).trans (aLA hmvt hker)).trans
      ((show bHL ρ ε / (m : ℝ) + bHL ρ ε * (4 / (m : ℝ)) = 5 * bHL ρ ε / (m : ℝ) by ring) ▸ dlR
      (by linarith [hL0]) hm_pos.le)
  exact elCCls (by omega) (fun _ => elCCls (by omega) (fun _ =>
    hs (p - 1 - 1) (by omega) (by omega) (by omega)) (fun _ => hs (p - 1) (by omega) (by omega) (by omega)))
    (fun _ => elCCls (by omega) (fun _ => hs (p - 1) (by omega) (by omega) (by omega)) (fun _ =>
      hs p (by omega) (by omega) (by omega)))
private lemma bxPmSpl {n : ℕ} {w d : MB n} (hp : Bx (w + d)) (h1p : Bx (1 - (w + d))) (hm : Bx (w - d))
  (h1m : Bx (1 - (w - d))) :
    Bx w ∧ Bx (1 - w) ∧ Bx (MC (1 / 2 : ℝ) + d) ∧ Bx (MC (1 / 2 : ℝ) - d) ∧ d.totalDegree ≤ 1 := by
  have hc2 : (MC (1 / 2 : ℝ) : MB n) * 2 = 1 := chMul2; have hd1p : Bx (MC (1 / 2 : ℝ) + d) := by
    rw [show MC (1 / 2 : ℝ) + d = (1 / 2 : ℝ) • ((w + d) + (1 - (w - d))) by
      simp only [smC]; linear_combination -d * hc2]; exact bxMid hp h1m
  refine ⟨?_, ?_, hd1p, ?_, ?_⟩
  · rw [show w = (1 / 2 : ℝ) • ((w + d) + (w - d)) by simp only [smC]; linear_combination -w * hc2]; exact bxMid hp hm
  · rw [show 1 - w = (1 / 2 : ℝ) • ((1 - (w + d)) + (1 - (w - d))) by
      simp only [smC]; linear_combination -(1 - w) * hc2]; exact bxMid h1p h1m
  · rw [show MC (1 / 2 : ℝ) - d = (1 / 2 : ℝ) • ((1 - (w + d)) + (w - d)) by
      simp only [smC]; linear_combination d * hc2]; exact bxMid h1p hm
  { rw [show d = (MC (1 / 2 : ℝ) + d) - MC (1 / 2 : ℝ) by ring]; exact (tdS _ _).trans (max_le (bxDeg hd1p) (by simp)) }
private lemma bShPar {n : ℕ} (m j : ℕ) (hm : 2 ≤ m) (hj : j ≤ m) (w d : MB n) {s : ℝ} (hs : s ^ 2 = 1) : bP m j
  (w + s • d) =
    (bTm m j w d 0 + bTm m j w d 2 + ∑ r ∈ Rn m,
      if 4 ≤ r ∧ Even r then bTm m j w d r else 0) + s • (bTm m j w d 1 + ∑ r ∈ Rn m,
      if 3 ≤ r ∧ Odd r then bTm m j w d r else 0) := by
  rw [bShSum m j hj w d s]; have hsplit : ∀ r ∈ Rn m, (s ^ r) • bTm m j w d r =
    ((if r = 0 then bTm m j w d 0 else 0) + (if r = 2 then bTm m j w d 2 else 0) +
    (if 4 ≤ r ∧ Even r then bTm m j w d r else 0)) +
      s • ((if r = 1 then bTm m j w d 1 else 0) + (if 3 ≤ r ∧ Odd r then bTm m j w d r else 0)) := fun r _ => by
    have hpow_ev : ∀ t, s ^ (2 * t) = 1 := fun t => by rw [pow_mul, hs, one_pow]
    have hpow_od : ∀ t, s ^ (2 * t + 1) = s := fun t => by rw [pow_succ, pow_mul, hs, one_pow, one_mul]
    rcases Nat.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · have hev : Even (t + t) := ⟨t, rfl⟩; have hpow : s ^ (t + t) = 1 := (by simpa [two_mul] using hpow_ev t)
      rcases le_or_gt 2 t with ht2 | ht1
      · simp [hpow, show t + t ≠ 2 by
          omega, show t + t ≠ 1 by omega, show t ≠ 0 by omega, Nat.not_odd_iff_even.2 hev, hev, show 4 ≤ t + t by omega]
      · rcases (show t = 0 ∨ t = 1 by
          omega) with rfl | rfl; simp [show ¬(4 ≤ 0 + 0) by omega, show ¬Odd (0 + 0) by decide]
        simp [hs, show ¬(4 ≤ 1 + 1) by omega, show ¬Odd (1 + 1) by decide, show 1 + 1 = 2 by omega,
          show 1 + 1 ≠ 0 by omega, show 1 + 1 ≠ 1 by omega]
    · have hodd : Odd (2 * t + 1) := ⟨t, rfl⟩; have hpow := hpow_od t; rcases Nat.eq_zero_or_pos t with rfl | ht1; simp
      simp [hpow, show 2 * t + 1 ≠ 2 by omega, show t ≠ 0 by omega, Nat.not_even_iff_odd.2 hodd, hodd,
        show 3 ≤ 2 * t + 1 by omega]
  rw [sCg hsplit]; simp_rw [smul_add, sAdd, ← smSum];
  rw [Finset.sum_ite_eq' _ 0, Finset.sum_ite_eq' _ 2, Finset.sum_ite_eq' _ 1]
  simp [(by omega : 0 < m + 1), (by omega : 1 < m + 1), (by omega : 2 < m + 1)]
private lemma peB2Tl {n D m j k : ℕ} {PE : PEp (BN n) D} {q : ℝ} (hq0 : 0 ≤ q) (t1 t2 : ℕ → ℕ → MB n)
    (hb : ∀ r₁ r₂, 4 ≤ r₁ + r₂ → Even (r₁ + r₂) → |PE.val (t1 j r₁ * t2 k r₂)| ≤ tNm m j r₁ * tNm m k r₂ * q)
    (P : ℕ → ℕ → Prop) [∀ r₁ r₂, Decidable (P r₁ r₂)] (hP : ∀ r₁ r₂, P r₁ r₂ → 4 ≤ r₁ + r₂ ∧ Even (r₁ + r₂)) :
    |PE.val (∑ r₁ ∈ Rn m, ∑ r₂ ∈ Rn m, if P r₁ r₂ then t1 j r₁ * t2 k r₂ else 0)| ≤ ∑ r₁ ∈ Rn m, ∑ r₂ ∈ Rn m,
      if 4 ≤ r₁ + r₂ ∧ Even (r₁ + r₂) then tNm m j r₁ * tNm m k r₂ * q else 0 := by
  rw [PE.mFS]; refine (fAbS _ _).trans (sLe fun r₁ _ => ?_); rw [PE.mFS]; refine (fAbS _ _).trans (sLe fun r₂ _ => ?_)
  split_ifs with ha h4; exact hb r₁ r₂ h4.1 h4.2; exact absurd (hP r₁ r₂ ha) h4; rw [PE.map_zero, abs_zero];
  exact mNn (mNn (tNmNN _ _ _) (tNmNN _ _ _)) hq0; rw [PE.map_zero, abs_zero]
private lemma b2SumBd {n D m j k : ℕ} {PE : PEp (BN n) D} {q : ℝ} (hq0 : 0 ≤ q) (t1 t2 : ℕ → ℕ → MB n) (hb : ∀ r₁ r₂,
      4 ≤ r₁ + r₂ → Even (r₁ + r₂) → |PE.val (t1 j r₁ * t2 k r₂)| ≤ tNm m j r₁ * tNm m k r₂ * q)
    (S₁ S₂ : Finset ℕ) (hS₁ : S₁ ⊆ Rn m) (hS₂ : S₂ ⊆ Rn m) (h4 : ∀ r₁ ∈ S₁, ∀ r₂ ∈ S₂, 4 ≤ r₁ + r₂ ∧ Even (r₁ + r₂)) :
    |PE.val ((∑ r₁ ∈ S₁, t1 j r₁) * (∑ r₂ ∈ S₂, t2 k r₂))| ≤ ∑ r₁ ∈ Rn m, ∑ r₂ ∈ Rn m,
      if 4 ≤ r₁ + r₂ ∧ Even (r₁ + r₂) then tNm m j r₁ * tNm m k r₂ * q else 0 := by
  have hmul : (∑ r₁ ∈ S₁, t1 j r₁) * (∑ r₂ ∈ S₂, t2 k r₂) = ∑ r₁ ∈ Rn m, ∑ r₂ ∈ Rn m,
    if r₁ ∈ S₁ ∧ r₂ ∈ S₂ then t1 j r₁ * t2 k r₂ else 0 := by
    rw [sMul, show ∑ r₁ ∈ S₁, t1 j r₁ * ∑ r₂ ∈ S₂, t2 k r₂ = ∑ r₁ ∈ Rn m, if r₁ ∈ S₁ then t1 j r₁ * ∑ r₂ ∈ S₂,
      t2 k r₂ else 0 by rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hS₁]]
    refine sCg fun r₁ _ => ?_; by_cases hr1 : r₁ ∈ S₁; simp only [hr1, true_and, ↓reduceIte, mSum];
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hS₂]; simp [hr1]
  rw [hmul]; exact peB2Tl hq0 t1 t2 hb _ fun r₁ r₂ ⟨hr1, hr2⟩ => h4 r₁ hr1 r₂ hr2
private lemma b2EvBd {n D m j k : ℕ} {PE : PEp (BN n) D} {q : ℝ} (hq0 : 0 ≤ q) (hm : 2 ≤ m)
    (t1 t2 : ℕ → ℕ → MB n) (hb : ∀ r₁ r₂,
      4 ≤ r₁ + r₂ → Even (r₁ + r₂) → |PE.val (t1 j r₁ * t2 k r₂)| ≤ tNm m j r₁ * tNm m k r₂ * q) :
    let R := Rn m; let tEv1 := ∑ r ∈ R, if 4 ≤ r ∧ Even r then t1 j r else 0;
    let tEv2 := ∑ r ∈ R, if 4 ≤ r ∧ Even r then t2 k r else 0
    |PE.val (tEv1 * (t2 k 0 + t2 k 2 + tEv2))| ≤ (∑ r₁ ∈ R, ∑ r₂ ∈ R,
      if 4 ≤ r₁ + r₂ ∧ Even (r₁ + r₂) then tNm m j r₁ * tNm m k r₂ * q else 0) ∧
    |PE.val ((t1 j 0 + t1 j 2) * tEv2)| ≤ (∑ r₁ ∈ R, ∑ r₂ ∈ R,
      if 4 ≤ r₁ + r₂ ∧ Even (r₁ + r₂) then tNm m j r₁ * tNm m k r₂ * q else 0) := by
  intro R tEv1 tEv2; let SE := R.filter fun r => 4 ≤ r ∧ Even r;
  have hSE : ∀ f : ℕ → MB n, (∑ r ∈ R, if 4 ≤ r ∧ Even r then f r else 0) = ∑ r ∈ SE, f r := fun _ =>
    (Finset.sum_filter _ _).symm
  have h02R : ({0, 2} : Finset ℕ) ⊆ R := fun r hr => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr;
    rcases hr with rfl | rfl <;> exact Finset.mem_range.2 (by omega)
  have h02_d : Disjoint ({0, 2} : Finset ℕ) SE := Finset.disjoint_left.2 fun r hr => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr; simp only [SE, Finset.mem_filter];
    rcases hr with rfl | rfl <;> omega
  refine ⟨?_, ?_⟩
  · rw [show tEv1 = ∑ r ∈ SE, t1 j r from hSE _, show t2 k 0 + t2 k 2 + tEv2 = ∑ r ∈ ({0, 2} ∪ SE), t2 k r by
      dsimp [tEv2]; rw [Finset.sum_union h02_d, Finset.sum_pair (by omega), hSE]]
    exact b2SumBd hq0 t1 t2 hb SE ({0,
      2} ∪ SE) (Finset.filter_subset _ _) (Finset.union_subset h02R (Finset.filter_subset _ _)) fun r₁ hr1 r₂ hr2 => by
      have h1 := (Finset.mem_filter.1 hr1).2;
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hr2; rcases hr2 with (rfl | rfl) | hr2;
      exacts [⟨by omega, h1.2⟩, ⟨by omega, h1.2.add ⟨1, rfl⟩⟩, ⟨by omega, h1.2.add (Finset.mem_filter.1 hr2).2.2⟩]
  · rw [show t1 j 0 + t1 j 2 = ∑ r ∈ ({0, 2} : Finset ℕ), t1 j r from (Finset.sum_pair (by omega)).symm, show tEv2 = ∑ r
    ∈ SE, t2 k r from hSE _]
    exact b2SumBd hq0 t1 t2 hb {0, 2} SE h02R (Finset.filter_subset _ _) fun r₁ hr1 r₂ hr2 => by
      have h2 := (Finset.mem_filter.1 hr2).2; simp only [Finset.mem_insert, Finset.mem_singleton] at hr1
      rcases hr1 with rfl | rfl;
      exacts [⟨by omega, by simpa using h2.2⟩, ⟨by omega, (show Even 2 from ⟨1, rfl⟩).add h2.2⟩]
private lemma b2OdBd {n D m j k : ℕ} {PE : PEp (BN n) D} {q : ℝ} (hq0 : 0 ≤ q) (hm : 1 ≤ m)
    (t1 t2 : ℕ → ℕ → MB n) (hb : ∀ r₁ r₂,
      4 ≤ r₁ + r₂ → Even (r₁ + r₂) → |PE.val (t1 j r₁ * t2 k r₂)| ≤ tNm m j r₁ * tNm m k r₂ * q) :
    let tO1 := ∑ r ∈ Rn m, if 3 ≤ r ∧ Odd r then t1 j r else 0;
    let tO2 := ∑ r ∈ Rn m, if 3 ≤ r ∧ Odd r then t2 k r else 0
    |PE.val (tO1 * (t2 k 1 + tO2) + t1 j 1 * tO2)| ≤ ∑ r₁ ∈ Rn m, ∑ r₂ ∈ Rn m,
      if 4 ≤ r₁ + r₂ ∧ Even (r₁ + r₂) then tNm m j r₁ * tNm m k r₂ * q else 0 := by
  intro tO1 tO2; have h1R : 1 ∈ Rn m := Finset.mem_range.2 (by omega)
  have h_ite : ∀ r ∈ Rn m, ∀ F : ℕ → MB n, F r = ∑ i ∈ Rn m, if i = r then F i else 0 := fun r hr F => by simp [hr]
  have hmO : ∀ u : MB n, u * tO2 = ∑ r₂ ∈ Rn m, if 3 ≤ r₂ ∧ Odd r₂ then u * t2 k r₂ else 0 := fun u => by
    dsimp [tO2]; rw [mSum]; exact sCg fun _ _ => by split_ifs <;> simp
  have hrw : tO1 * (t2 k 1 + tO2) + t1 j 1 * tO2 = ∑ r₁ ∈ Rn m, ∑ r₂ ∈ Rn m,
      if ((3 ≤ r₁ ∧ Odd r₁) ∧ (r₂ = 1 ∨ (3 ≤ r₂ ∧ Odd r₂))) ∨ (r₁ = 1 ∧ (3 ≤ r₂ ∧ Odd r₂)) then t1 j r₁ *
        t2 k r₂ else 0 := by
    rw [sMul, hmO, h_ite 1 h1R (fun r₁ => ∑ r₂ ∈ Rn m, if 3 ≤ r₂ ∧ Odd r₂ then t1 j r₁ * t2 k r₂ else 0), ← sAdd];
    refine sCg fun r₁ _ => ?_; by_cases h1 : r₁ = 1 <;> by_cases h3 : 3 ≤ r₁ ∧ Odd r₁; omega; subst h1; simp
    · simp only [h3, true_and, h1, false_and, or_false, ↓reduceIte, add_zero, mul_add, hmO]; rw [h_ite 1 h1R (fun r₂ =>
      t1 j r₁ * t2 k r₂), ← sAdd]
      exact sCg fun r₂ _ => by
        rcases eq_or_ne r₂ 1 with rfl | h2; simp; by_cases h32 : 3 ≤ r₂ ∧ Odd r₂ <;> simp [h2, h32]
    { simp [h1, h3] }
  rw [hrw]; exact peB2Tl hq0 t1 t2 hb _ fun r₁ r₂ ha => by
    rcases ha with ⟨⟨_, ho1⟩, rfl | ⟨_, ho2⟩⟩ | ⟨rfl, ⟨_, ho2⟩⟩;
    exacts [⟨by omega, ho1.add_odd odd_one⟩, ⟨by omega, ho1.add_odd ho2⟩, ⟨by omega, odd_one.add_odd ho2⟩]
private lemma b2RewDiag {n : ℕ} (m : ℕ) (hm : 2 ≤ m) (w₁ d₁ w₂ d₂ : MB n) (Φ : ℕ → ℕ → ℝ) :
    (∑ j ∈ Rn m, ∑ k ∈ Rn m, Φ j k • (bTm m j w₁ d₁ 2 * bTm m k w₂ d₂ 0)) = (1 / 2 : ℝ) • ∑ p ∈ Rn m, ∑ q ∈ Rn m,
        elC (m - 1) (elC (m - 2) fun j =>
          (m : ℝ) * ((m : ℝ) - 1) * (Φ (j + 2) q - 2 * Φ (j + 1) q + Φ j q)) p • (bP m p w₁ * bP m q w₂ * d₁ ^ 2) := by
  calc (∑ j ∈ Rn m, ∑ k ∈ Rn m, Φ j k • (bTm m j w₁ d₁ 2 * bTm m k w₂ d₂ 0))
      = ∑ q ∈ Rn m, (∑ j ∈ Rn m, Φ j q • bTm m j w₁ d₁ 2) * bP m q w₂ := by
        rw [sCm];
        exact sCg fun k hk => by rw [sMul]; exact sCg fun j _ => by rw [bTm0 m k (mRn hk) w₂ d₂]; simp [smC]; ring
    _ = (1 / 2 : ℝ) • ∑ q ∈ Rn m, ∑ p ∈ Rn m, elC (m - 1) (elC (m - 2) fun j =>
      (m : ℝ) * ((m : ℝ) - 1) * (Φ (j + 2) q - 2 * Φ (j + 1) q + Φ j q)) p • (bP m p w₁ * bP m q w₂ * d₁ ^ 2) := by
        rw [smSum]; exact sCg fun q _ => by
          rw [bTm2Sum m hm (fun j => Φ j q) w₁ d₁, el2B m hm _ w₁]; simp only [smSum, sMul, smC];
          exact sCg fun _ _ => by ring
    _ = _ := by rw [sCm]
private lemma elC2Cls {m p q : ℕ} (hm : 1 ≤ m) (hp : p ≤ m) (hq : q ≤ m) {F : ℕ → ℕ → ℝ} {T E : ℝ}
    (h : ∀ j k, j ≤ m - 1 → k ≤ m - 1 → p ≤ j + 1 → j ≤ p → q ≤ k + 1 → k ≤ q → |F j k - T| ≤ E) : |elC (m - 1)
      (fun j => elC (m - 1) (F j) q) p - T| ≤ E :=
  elCCls (by omega) (fun _ => elCCls (by omega) (fun _ =>
    h (p - 1) (q - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      (fun _ => h (p - 1) q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))
    (fun _ => elCCls (by omega) (fun _ => h p (q - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      (fun _ => h p q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))
private lemma b2Rew11 {n : ℕ} (ρ : ℝ) (m : ℕ) (hm : 1 ≤ m) (w₁ d₁ w₂ d₂ : MB n) (Λ : ℕ → ℕ → ℝ) :
    (∑ j ∈ Rn m, ∑ k ∈ Rn m, Λ j k • (ρ • (bTm m j w₁ d₁ 1 * bTm m k w₂ d₂ 1))) = ρ • ∑ p ∈ Rn m, ∑ q ∈ Rn m,
      elC (m - 1) (fun j => elC (m - 1) (fun k =>
        (m : ℝ) ^ 2 * (Λ (j + 1) (k + 1) - Λ j (k + 1) - Λ (j + 1) k + Λ j k)) q) p •
        (bP m p w₁ * bP m q w₂ * (d₁ * d₂)) := by
  let Dk (j q : ℕ) := elC (m - 1) (fun k => (m : ℝ) * (Λ j (k + 1) - Λ j k)) q
  rw [show (∑ j ∈ Rn m, ∑ k ∈ Rn m, Λ j k • (ρ • (bTm m j w₁ d₁ 1 * bTm m k w₂ d₂ 1))) = ρ • ∑ j ∈ Rn m,
    bTm m j w₁ d₁ 1 * ∑ k ∈ Rn m, Λ j k • bTm m k w₂ d₂ 1 by
    rw [smSum]; exact sCg fun _ _ => by rw [mSum, smSum]; exact sCg fun _ _ => by mpR]; refine congrArg (ρ • ·) ?_
  have hr : ∀ j : ℕ, bTm m j w₁ d₁ 1 * ∑ k ∈ Rn m, Λ j k • bTm m k w₂ d₂ 1 = ∑ q ∈ Rn m,
    bTm m j w₁ d₁ 1 * (Dk j q • bP m q w₂ * d₂) :=
    fun j => by rw [bTm1Sum m hm (fun k => Λ j k) w₂ d₂, el1B m hm, sMul, mSum]
  have h1 : (∑ q ∈ Rn m, ∑ j ∈ Rn m, bTm m j w₁ d₁ 1 * (Dk j q • bP m q w₂ * d₂)) =
      ∑ q ∈ Rn m, ∑ p ∈ Rn m, elC (m - 1) (fun j => elC (m - 1) (fun k =>
        (m : ℝ) ^ 2 * (Λ (j + 1) (k + 1) - Λ j (k + 1) - Λ (j + 1) k + Λ j k)) q) p •
        (bP m p w₁ * bP m q w₂ * (d₁ * d₂)) := sCg fun q hq => by
    rw [show ∑ j ∈ Rn m, bTm m j w₁ d₁ 1 * (Dk j q • bP m q w₂ * d₂) = (bP m q w₂ * d₂) * ∑ j ∈ Rn m,
      Dk j q • bTm m j w₁ d₁ 1 by rw [mSum]; exact sCg fun _ _ => by mpR,
      bTm1Sum m hm _ w₁ d₁, el1B m hm, sMul, mSum]
    have hc : ∀ j : ℕ, (m : ℝ) * (Dk (j + 1) q - Dk j q) = elC (m - 1) (fun k =>
      (m : ℝ) ^ 2 * (Λ (j + 1) (k + 1) - Λ j (k + 1) - Λ (j + 1) k + Λ j k)) q := fun j => by
      have hm_cast : ((m - 1 : ℕ) : ℝ) + 1 = m := by rw [Nat.cast_sub hm]; simp
      dsimp only [Dk, elC]; split_ifs with h1 h2
      · omega
      · simp only [h1, show m - 1 + 1 = m by
          omega, Nat.sub_zero]; rw [hm_cast]; field_simp [(Nat.cast_pos.2 hm).ne']; ring
      · rw [hm_cast, show q = m by omega]; field_simp [(Nat.cast_pos.2 hm).ne']; ring
      · rw [show m - 1 + 1 - q = m - q by
          omega, Nat.cast_sub (mRn hq), hm_cast]; field_simp [(Nat.cast_pos.2 hm).ne']; ring
    simp_rw [hc]; exact sCg fun p _ => by mpR
  exact (sCg fun j _ => hr j).trans (Finset.sum_comm.trans (h1.trans sCm))
private lemma b2DiagC {ρ ε : ℝ} (hρ : |ρ| < 1) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (m : ℕ) (hm : 4 ≤ m) (p q : ℕ)
  (hp : p ≤ m) (hq : q ≤ m) : let g := fun idx : ℕ => ε + (1 - 2 * ε) * ((idx : ℝ) / m);
    let c := elC (m - 1) (elC (m - 2) fun j =>
      (m : ℝ) * ((m : ℝ) - 1) * (gQ ρ (g (j + 2)) (g q) - 2 * gQ ρ (g (j + 1)) (g q) + gQ ρ (g j) (g q))) p
    |c / (1 - 2 * ε) ^ 2 - -(ρ * bQ ρ (g p) (g q)) / gIP (g p) ^ 2| ≤ (6 * bHL ρ ε / (m : ℝ)) / (1 - 2 * ε) ^ 2 := by
  intro g c; have hsc : 0 < (1 - 2 * ε) ^ 2 := sq_pos_of_pos (by linarith)
  rw [show c / (1 - 2 * ε) ^ 2 - -(ρ * bQ ρ (g p) (g q)) / gIP
    (g p) ^ 2 = (c - (1 - 2 * ε) ^ 2 * (-ρ * bQ ρ (g p) (g q) / gIP (g p) ^ 2)) / (1 - 2 * ε) ^ 2 by
      rw [sub_div, mul_div_cancel_left₀ _ hsc.ne']; ring, abs_div, abs_of_pos hsc]
  exact dlR (bDiag2E hρ hε0 hε1 m hm p q hp hq) hsc.le
private lemma b2PtDeg2 {n D m : ℕ} {ρ ε μ τ₀ : ℝ} {PE : PEp (BN n) D} (hPE : LIp n μ τ₀ D PE)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hm : 4 ≤ m) (hD : 2 * m + 2 ≤ D)
    {w₁ d₁ w₂ d₂ : MB n} (hw₁ : Bx w₁) (h1w₁ : Bx (1 - w₁)) (hd1_deg : d₁.totalDegree ≤ 1)
    (hw₂ : Bx w₂) (h1w₂ : Bx (1 - w₂)) (hd2_deg : d₂.totalDegree ≤ 1) :
    let R := Rn m; let g (idx : ℕ) := ε + (1 - 2 * ε) * ((idx : ℝ) / m); let Λ (j k : ℕ) := gQ ρ (g j) (g k)
    let t1 (j : ℕ) := bTm m j w₁ d₁; let t2 (k : ℕ) := bTm m k w₂ d₂
    PE.val (∑ j ∈ R, ∑ k ∈ R, Λ j k • (t1 j 2 * t2 k 0 + t1 j 0 * t2 k 2 + ρ • (t1 j 1 * t2 k 1))) ≤
      (36 * bHL ρ ε / (m : ℝ)) * PE.val (d₁ ^ 2 + d₂ ^ 2) := by
  intro R g Λ t1 t2; have hρ : |ρ| < 1 := abs_lt.2 ⟨by linarith, hρ1⟩; let D2 := d₁ ^ 2 + d₂ ^ 2
  let Qd := ∑ j ∈ R, ∑ k ∈ R, Λ j k • (t1 j 2 * t2 k 0 + t1 j 0 * t2 k 2 + ρ • (t1 j 1 * t2 k 1))
  let B (p q : ℕ) := bP m p w₁ * bP m q w₂; let d2 (a b c : ℝ) := (m : ℝ) * ((m : ℝ) - 1) * (a - 2 * b + c)
  let c11 (p q : ℕ) := elC (m - 1) (elC (m - 2) fun j => d2 (Λ (j + 2) q) (Λ (j + 1) q) (Λ j q)) p
  let c22 (p q : ℕ) := elC (m - 1) (elC (m - 2) fun k => d2 (Λ p (k + 2)) (Λ p (k + 1)) (Λ p k)) q
  let c12 (p q : ℕ) := elC (m - 1) (fun j => elC (m - 1) (fun k =>
    (m : ℝ) ^ 2 * (Λ (j + 1) (k + 1) - Λ j (k + 1) - Λ (j + 1) k + Λ j k)) q) p
  let S1 := ∑ p ∈ R, ∑ q ∈ R, c11 p q • (B p q * d₁ ^ 2); let S2 := ∑ p ∈ R, ∑ q ∈ R, c22 p q • (B p q * d₂ ^ 2);
  let S3 := ∑ p ∈ R, ∑ q ∈ R, c12 p q • (B p q * (d₁ * d₂))
  have hrew02 : (∑ j ∈ R, ∑ k ∈ R, Λ j k • (t1 j 0 * t2 k 2)) = (1 / 2 : ℝ) • S2 := by
    rw [show (∑ j ∈ R, ∑ k ∈ R, Λ j k • (t1 j 0 * t2 k 2)) = ∑ k ∈ R, ∑ j ∈ R,
      Λ j k • (t2 k 2 * t1 j 0) by rw [sCm]; exact sCg fun _ _ => sCg fun _ _ => by rw [mul_comm],
      b2RewDiag m (by omega) w₂ d₂ w₁ d₁ (fun a b => Λ b a), sCm];
      exact congrArg _ (sCg fun _ _ => sCg fun _ _ => congrArg _ (by dsimp [B]; rw [mul_comm (bP m _ w₂)]))
  change PE.val Qd ≤ (36 * bHL ρ ε / (m : ℝ)) * PE.val D2
  rw [show Qd = (1 / 2 : ℝ) • S1 + (1 / 2 : ℝ) • S2 + ρ • S3 by
    dsimp only [Qd, S1, S2, S3]; simp_rw [smul_add, sAdd];
    rw [b2RewDiag m (by omega) w₁ d₁ w₂ d₂ Λ, hrew02, b2Rew11 ρ m (by omega) w₁ d₁ w₂ d₂ Λ],
    PE.mAd, PE.mAd, PE.mSm, PE.mSm, PE.mSm]
  let L := bHL ρ ε; let δ := 36 * L / (m : ℝ); let err := 6 * L / (m : ℝ); have hL0 : 0 ≤ L := bHLnn hρ hε0;
  have h12ε : 0 < 1 - 2 * ε := (by linarith)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (by omega); have h12_sq : (1 - 2 * ε) ^ 2 ≤ 1 := (by nlinarith);
  have hgI := fun idx hi => gIcc hε0 hε1 m idx (by omega) hi; have hsc_pos : 0 < (1 - 2 * ε) ^ 2 := sq_pos_of_pos h12ε
  have hcl : ∀ c j p', |c - g j| ≤ 1 / (m : ℝ) → j ≤ p' → p' ≤ j + 1 → |c - g p'| ≤ 2 / (m : ℝ) :=
    fun c j p' hc hj0 hj1 =>
    (abs_sub_le c (g j) (g p')).trans ((aLA hc ((gPtCls hε0 hε1 m j p' 1 (by omega) hj0 hj1).trans_eq (by
      rw [Nat.cast_one]))).trans_eq (by ring))
  have hpt_pq : ∀ p ∈ R, ∀ q ∈ R,
    (1 / 2 : ℝ) * c11 p q * PE.val (B p q * d₁ ^ 2) + ρ * c12 p q * PE.val (B p q * (d₁ * d₂)) + (1 / 2 : ℝ) * c22 p q *
    PE.val (B p q * d₂ ^ 2) ≤ δ * PE.val (B p q * D2) := by
    intro p hp q hq; have hp_m := mRn hp; have hq_m := mRn hq; have hgp := hgI p hp_m; have hgq := hgI q hq_m
    let Ip := gIP (g p); let Iq := gIP (g q); let bq := bQ ρ (g p) (g q); let s2 := (1 - 2 * ε) ^ 2
    let w11 := B p q * d₁ ^ 2; let w12 := B p q * (d₁ * d₂); let w22 := B p q * d₂ ^ 2; let c1 := c11 p q;
    let c2 := c22 p q; let c3 := c12 p q; have hIp : 0 < Ip := ltL (by psv) (gIP8 hε0 (by linarith) hgp.1 hgp.2);
    have hIq : 0 < Iq := ltL (by psv) (gIP8 hε0 (by linarith) hgq.1 hgq.2)
    let Q11_u := -(ρ * bq) / Ip ^ 2; let Q12_u := bq / (Ip * Iq); let Q22_u := -(ρ * bq) / Iq ^ 2
    have hc11_u : |c1 / s2 - Q11_u| ≤ err / s2 := b2DiagC hρ hε0 hε1 m hm p q hp_m hq_m
    have hc22_u : |c2 / s2 - Q22_u| ≤ err / s2 := by
      dsimp only [c2, c22, d2, Λ, Q22_u, bq, Iq]; simp_rw [gaussianQuadrant_symm hρ (g p), bivQ_symm ρ (g p) (g q)];
      exact b2DiagC hρ hε0 hε1 m hm q p hq_m hp_m
    have hc12_u : |c3 / s2 - Q12_u| ≤ err / s2 := by
      rw [show c3 / s2 - Q12_u = (c3 - s2 * Q12_u) / s2 by rw [sub_div, mul_div_cancel_left₀ _ hsc_pos.ne'], abs_div,
        abs_of_pos hsc_pos]
      refine dlR (elC2Cls (by omega) hp_m hq_m fun j k _ _ hp1 hp0 hq1 hq0 => ?_) hsc_pos.le
      obtain ⟨c₁, hc1_m, c₂, hc2_m, hc1c, hc2c, heq⟩ := mvtMix hρ hε0 hε1 m (by omega) j k (by omega) (by omega)
      dsimp [Λ] at heq; rw [heq]; dsimp [Q12_u, bq, Ip, Iq]; rw [← mul_sub, abs_mul, aOn (sqNn _)]
      exact (mlR h12_sq (aNn _)).trans ((one_mul _).le.trans
        ((hLip hρ hε0 hε1 hc1_m hgp hc2_m hgq).2.trans ((mlL (aLA (hcl c₁ j p hc1c hp0 hp1) (hcl c₂ k q hc2c hq0 hq1))
          hL0).trans (by
            dsimp [err];
            rw [show 2 / (m : ℝ) + 2 / (m : ℝ) = 4 / (m : ℝ) by
              ring, ← mul_div_assoc]; exact dlR (by linarith [hL0]) hm_pos.le))))
    let sgn : ℝ := if 0 ≤ ρ * (c3 / s2 - Q12_u) then -1 else 1; let Qrank1 := Ip⁻¹ • d₁ - Iq⁻¹ • d₂;
    let Qsign := d₁ + sgn • d₂; have hnnB : ∀ Q : MB n, Q.totalDegree ≤ 1 → 0 ≤ PE.val (B p q * Q ^ 2) := fun _ hQ =>
      bPolyBxNN hPE hw₁ h1w₁ hw₂ h1w₂ hp_m hq_m (by omega)
    have hval_r1 := hnnB Qrank1 ((tdS _ _).trans (max_le ((tdSm _ _).trans hd1_deg) ((tdSm _ _).trans hd2_deg)));
    have hval_sg := hnnB Qsign ((tdA _ _).trans (max_le hd1_deg ((tdSm _ _).trans hd2_deg)))
    rw [show B p q * Qrank1 ^ 2 = (Ip ^ 2)⁻¹ • w11 - (2 / (Ip * Iq)) • w12 + (Iq ^ 2)⁻¹ • w22 from mpF fun _ => by
        dsimp [Qrank1, w11, w12, w22]; simp only [div_eq_mul_inv];
        mpR, PE.mAd, PE.mSb, PE.mSm, PE.mSm, PE.mSm] at hval_r1
    rw [show B p q * Qsign ^ 2 = w11 + (2 * sgn) • w12 + w22 from mpF fun v => by
        have hs2 : sgn ^ 2 = 1 := (by dsimp [sgn]; split_ifs <;> norm_num); dsimp [Qsign, w11, w12, w22]; mpS;
        linear_combination ME v (B p q) * ME v d₂ ^ 2 * hs2, PE.mAd, PE.mAd, PE.mSm] at hval_sg
    have hsc_quad :=
      schurQ hρ0 hρ1 hIp hIq (bivQ_pos hρ _ _).le rfl rfl rfl hc11_u hc12_u hc22_u hval_r1 (hnnB d₁ hd1_deg)
      (hnnB d₂ hd2_deg) hval_sg
    rw [mul_add, PE.mAd]
    have h_lhs : (1 / 2 : ℝ) * c1 * PE.val w11 + ρ * c3 * PE.val w12 + (1 / 2 : ℝ) * c2 * PE.val w22 = s2 *
      ((1 / 2 : ℝ) * (c1 / s2) * PE.val w11 + ρ * (c3 / s2) * PE.val w12 + (1 / 2 : ℝ) * (c2 / s2) * PE.val w22) := by
      dsimp only [s2]; field_simp [hsc_pos.ne']
    have hs2_mul : s2 * (err / s2) = err := mul_div_cancel₀ err hsc_pos.ne'
    have h_mul := (mlL hsc_quad hsc_pos.le).trans_eq (by rw [← mul_assoc, hs2_mul])
    exact (h_lhs.symm ▸ h_mul).trans (mlR (by dsimp [err, δ, L]; exact dlR (by linarith [hL0]) hm_pos.le)
      (adNn (hnnB d₁ hd1_deg) (hnnB d₂ hd2_deg)))
  have hsum1 : ∑ p ∈ R, ∑ q ∈ R, B p q * D2 = D2 := by
    simp_rw [fun p : ℕ => show ∑ q ∈ R,
    B p q * D2 = bP m p w₁ * D2 by
      dsimp [R, B]; rw [← sMul, ← mSum, sumB1, mul_one]]; dsimp [R]; rw [← sMul, sumB1, one_mul]
  rw [show (1 / 2 : ℝ) * PE.val S1 + (1 / 2 : ℝ) * PE.val S2 + ρ * PE.val S3 = ∑ p ∈ R, ∑ q ∈ R,
    ((1 / 2 : ℝ) * c11 p q * PE.val (B p q * d₁ ^ 2) + ρ * c12 p q * PE.val
    (B p q * (d₁ * d₂)) + (1 / 2 : ℝ) * c22 p q * PE.val (B p q * d₂ ^ 2)) by
    dsimp only [S1, S2, S3]; simp only [PE.mFS, PE.mSm, mSum]; rw [← sAdd, ← sAdd];
    exact sCg fun _ _ => by rw [← sAdd, ← sAdd]; exact sCg fun _ _ => by ring]
  exact (sLe fun p hp => sLe fun q hq => hpt_pq p hp q hq).trans_eq (by simp_rw [← mSum, ← PE.mFS, hsum1]; rfl)
private lemma b2PtSoS {ρ ε : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (m : ℕ) (hm : 4 ≤ m) :
    ∃ K4 : ℝ, 0 ≤ K4 ∧ ∀ (n D : ℕ) (μ τ₀ : ℝ) (PE : PEp (BN n) D), LIp n μ τ₀ D PE → ∀ (w₁ d₁ w₂ d₂ : MB n),
          Bx (w₁ + d₁) → Bx (1 - (w₁ + d₁)) → Bx (w₁ - d₁) → Bx (1 - (w₁ - d₁)) → Bx (w₂ + d₂) → Bx (1 - (w₂ + d₂)) →
            Bx (w₂ - d₂) → Bx (1 - (w₂ - d₂)) → 2 * m + 2 ≤ D →
          ((1 + ρ) / 4) * (PE.val (b2P ρ ε m (w₁ + d₁) (w₂ + d₂)) + PE.val (b2P ρ ε m (w₁ - d₁) (w₂ - d₂))) +
            ((1 - ρ) / 4) * (PE.val (b2P ρ ε m (w₁ + d₁) (w₂ - d₂)) + PE.val (b2P ρ ε m (w₁ - d₁) (w₂ + d₂))) ≤
          PE.val (b2P ρ ε m w₁ w₂) + (36 * bHL ρ ε / (m : ℝ)) * PE.val (d₁ ^ 2 + d₂ ^ 2) + K4 *
            PE.val (d₁ ^ 4 + d₂ ^ 4) := by
  have hρ : |ρ| < 1 := abs_lt.2 ⟨by linarith, hρ1⟩; let R := Rn m; let g (idx : ℕ) := ε + (1 - 2 * ε) * ((idx : ℝ) / m);
  let Λ (j k : ℕ) := gQ ρ (g j) (g k); let T4 (j k : ℕ) := tNm m j 2 * tNm m k 2 + (∑ r₁ ∈ R, ∑ r₂ ∈ R,
    if 4 ≤ r₁ + r₂ ∧ Even (r₁ + r₂) then tNm m j r₁ * tNm m k r₂ else 0) * 3;
    let K4 : ℝ := ∑ j ∈ R, ∑ k ∈ R, |Λ j k| * T4 j k
  have hK4nn : 0 ≤ K4 := sNn fun _ _ => sNn fun _ _ => mNn (aNn _) (adNn (mNn (tNmNN _ _ _) (tNmNN _ _ _)) (mNn
    (sNn fun _ _ => sNn fun _ _ => by split_ifs; exact mNn (tNmNN _ _ _) (tNmNN _ _ _); exact le_rfl) (by norm_num)))
  refine ⟨K4, hK4nn, fun n D μ τ₀ PE hPE w₁ d₁ w₂ d₂ hw1p h1w1p hw1m h1w1m hw2p h1w2p hw2m h1w2m hD => ?_⟩
  obtain ⟨hw₁, h1w₁, hd1p, hd1m, hd1_deg⟩ := bxPmSpl hw1p h1w1p hw1m h1w1m;
  obtain ⟨hw₂, h1w₂, hd2p, hd2m, hd2_deg⟩ := bxPmSpl hw2p h1w2p hw2m h1w2m
  let t1 (j : ℕ) := bTm m j w₁ d₁; let t2 (k : ℕ) := bTm m k w₂ d₂; let P := @b2P (BN n) ρ ε m;
  let D2 := d₁ ^ 2 + d₂ ^ 2; let V4 := PE.val (d₁ ^ 4 + d₂ ^ 4)
  let tEv1 (j : ℕ) := ∑ r ∈ R, if 4 ≤ r ∧ Even r then t1 j r else 0;
  let tOd1 (j : ℕ) := ∑ r ∈ R, if 3 ≤ r ∧ Odd r then t1 j r else 0
  let tEv2 (k : ℕ) := ∑ r ∈ R, if 4 ≤ r ∧ Even r then t2 k r else 0;
  let tOd2 (k : ℕ) := ∑ r ∈ R, if 3 ≤ r ∧ Odd r then t2 k r else 0
  let Qd := ∑ j ∈ R, ∑ k ∈ R, Λ j k • (t1 j 2 * t2 k 0 + t1 j 0 * t2 k 2 + ρ • (t1 j 1 * t2 k 1))
  let Qt := ∑ j ∈ R, ∑ k ∈ R,
    Λ j k • (t1 j 2 * t2 k 2 + tEv1 j * (t2 k 0 + t2 k 2 + tEv2 k) + (t1 j 0 + t1 j 2) * tEv2 k + ρ •
    (tOd1 j * (t2 k 1 + tOd2 k) + t1 j 1 * tOd2 k))
  have h4_eq : ((1 + ρ) / 4) * (PE.val (P (w₁ + d₁) (w₂ + d₂)) + PE.val (P (w₁ - d₁) (w₂ - d₂))) +
      ((1 - ρ) / 4) * (PE.val (P (w₁ + d₁) (w₂ - d₂)) + PE.val (P (w₁ - d₁) (w₂ + d₂))) - PE.val (P w₁ w₂) = PE.val Qd +
        PE.val Qt := by
    have hpoly : ((1 + ρ) / 4) • (P (w₁ + (1 : ℝ) • d₁) (w₂ + (1 : ℝ) • d₂) + P (w₁ + (-1 : ℝ) • d₁)
      (w₂ + (-1 : ℝ) • d₂)) +
        ((1 - ρ) / 4) • (P (w₁ + (1 : ℝ) • d₁) (w₂ + (-1 : ℝ) • d₂) + P (w₁ + (-1 : ℝ) • d₁) (w₂ + (1 : ℝ) • d₂)) -
          P w₁ w₂ = Qd + Qt := by
      dsimp only [P, Qd, Qt]; unfold b2P; simp only [smul_add, smSum, smul_smul, ← sAdd, ← sSub];
      refine sCg fun j hj => sCg fun k hk => ?_; have hj_le := mRn hj; have hk_le := mRn hk
      rw [bShPar m j (by omega) hj_le w₁ d₁ (by norm_num), bShPar m j (by omega) hj_le w₁ d₁ (by norm_num),
        bShPar m k (by omega) hk_le w₂ d₂ (by norm_num), bShPar m k (by omega) hk_le w₂ d₂ (by norm_num),
        ← bTm0 m j hj_le w₁ d₁, ← bTm0 m k hk_le w₂ d₂]
      simpa only [smul_add, smul_sub, smul_smul,
        mul_comm (Λ j k)] using congrArg (Λ j k • ·) (b2Corn ρ (t1 j 0) (t1 j 2) (tEv1 j) (t1 j 1) (tOd1 j) (t2 k 0)
        (t2 k 2) (tEv2 k) (t2 k 1) (tOd2 k))
    have hpe := congrArg PE.val hpoly; simp only [PE.mAd, PE.mSb, PE.mSm, one_smul, neg_smul] at hpe;
    simpa only [sub_eq_add_neg] using hpe
  have htail_bd : PE.val Qt ≤ K4 * V4 := by
    have hq0 : 0 ≤ V4 := by
      dsimp [V4]; rw [PE.mAd, show d₁ ^ 4 = (d₁ ^ 2) ^ 2 by ring, show d₂ ^ 4 = (d₂ ^ 2) ^ 2 by ring];
      exact adNn (PE.nonneg_sq _ (by have := tdP d₁ 2; omega)) (PE.nonneg_sq _ (by have := tdP d₂ 2; omega))
    have hb_pair : ∀ j k r₁ r₂,
      j ≤ m → k ≤ m → 4 ≤ r₁ + r₂ → Even (r₁ + r₂) → |PE.val (t1 j r₁ * t2 k r₂)| ≤ tNm m j r₁ * tNm m k r₂ * V4 :=
      fun j k r₁ r₂ hj hk h4 hev => bTmMulB hPE hw₁ h1w₁ hw₂ h1w₂ hd1p hd1m hd2p hd2m (by omega) hj hk h4 hev
    rw [PE.mFS, sMul]; refine sLe fun j hj => ?_; rw [PE.mFS, sMul]; refine sLe fun k hk => ?_
    have hj_le := mRn hj; have hk_le := mRn hk; rw [PE.mSm]; refine (le_abs_self _).trans ?_; rw [abs_mul]
    let S := ∑ r₁ ∈ R, ∑ r₂ ∈ R, if 4 ≤ r₁ + r₂ ∧ Even (r₁ + r₂) then tNm m j r₁ * tNm m k r₂ * V4 else 0
    rw [show |Λ j k| * T4 j k * V4 = |Λ j k| * (tNm m j 2 * tNm m k 2 * V4 + 3 * S) by
      dsimp only [T4, S]; rw [mul_assoc |Λ j k|, add_mul]; simp_rw [sMul, mSum, ite_mul, mul_ite, zero_mul, mul_zero];
      exact congrArg (|Λ j k| * ·) (congrArg₂ (· + ·) (by ring) (sCg fun _ _ => sCg fun _ _ => by split_ifs <;> ring))]
    refine mlL ?_ (aNn _);
    obtain ⟨h_ev1, h_ev2⟩ := b2EvBd hq0 (by omega) t1 t2 (fun r₁ r₂ => hb_pair j k r₁ r₂ hj_le hk_le)
    have h_od : |PE.val (ρ • (tOd1 j * (t2 k 1 + tOd2 k) + t1 j 1 * tOd2 k))| ≤ S := by
      rw [PE.mSm, abs_mul];
      exact (nLl (aNn _) hρ.le).trans (b2OdBd hq0 (by omega) t1 t2 (fun r₁ r₂ => hb_pair j k r₁ r₂ hj_le hk_le))
    rw [PE.mAd, PE.mAd, PE.mAd];
    exact ((abs_add_le _ _).trans (aLA ((abs_add_le _ _).trans (aLA ((abs_add_le _ _).trans (aLA (hb_pair j k 2 2 hj_le
      hk_le (by omega) ⟨2, rfl⟩) h_ev1)) h_ev2)) h_od)).trans_eq (by ring)
  have hdeg2_bd : PE.val Qd ≤ (36 * bHL ρ ε / (m : ℝ)) * PE.val D2 :=
    b2PtDeg2 hPE hρ0 hρ1 hε0 hε1 hm hD hw₁ h1w₁ hd1_deg hw₂ h1w₂ hd2_deg
  dsimp only [P, D2, V4] at h4_eq hdeg2_bd htail_bd; linarith only [h4_eq, hdeg2_bd, htail_bd]
private noncomputable def ebP {V : Type*} {k' : ℕ} (f : (BN k') → MP V) : MP V := ((2 : ℝ) ^ k')⁻¹ • ∑ x : BN k', f x
private noncomputable def ecP {V : Type*} {k' : ℕ} (ρ : ℝ) (F : (BN k') → (BN k') → MP V) : MP V :=
  ((2 : ℝ) ^ k')⁻¹ • ∑ x : BN k', ∑ y : BN k', nK ρ x y • F x y
private noncomputable def cdP {V : Type*} {k' : ℕ} (i : Fin k') (f : (BN k') → MP V) (y : BN k') : MP V :=
  (1 / 2 : ℝ) • (f (fUp y i false) - f (fUp y i true))
private noncomputable def eCd {n D k' : ℕ} (PE : PEp (BN n) D) (i : Fin k') (f : (BN k') → MB n) (p : ℕ) : ℝ :=
  PE.val (ebP (fun y => cdP i f y ^ p))
private lemma sumNKSym {k' : ℕ} (ρ : ℝ) (y₂ : BN k') : ∑ y₁ : BN k', nK ρ y₁ y₂ = 1 := by
  simp_rw [fun y₁ =>
    show nK ρ y₁ y₂ = nK ρ y₂ y₁ by
      unfold noiseKernel; exact Finset.prod_congr rfl fun _ _ => by simp only [eq_comm]]; exact nK1 ρ y₂
private lemma bxJen24 {n D : ℕ} (hD : 4 ≤ D) (PE : PEp (BN n) D) {x₀ x₁ : MB n} (hx₀ : x₀.totalDegree ≤ 1)
  (hx₁ : x₁.totalDegree ≤ 1) :
    0 ≤ PE.val ((2 : ℝ)⁻¹ • (x₀ ^ 2 + x₁ ^ 2) - ((1 / 2 : ℝ) • (x₀ + x₁)) ^ 2) ∧ 0 ≤
      PE.val ((2 : ℝ)⁻¹ • (x₀ ^ 4 + x₁ ^ 4) - ((1 / 2 : ℝ) • (x₀ + x₁)) ^ 4) := by
  have hd := (tdS x₀ x₁).trans (max_le hx₀ hx₁); have ha := (tdA x₀ x₁).trans (max_le hx₀ hx₁)
  have hsq : ∀ {z : MB n}, z.totalDegree ≤ 1 → IsSoS (BN n) D (((x₀ - x₁) * z) ^ 2) := fun hz =>
    isSoS_sq (Nat.le_trans (nmL 2 ((tdM _ _).trans (nAL hd hz))) (by omega))
  refine ⟨(mpF fun _ => by
      mpR : (2 : ℝ)⁻¹ • (x₀ ^ 2 + x₁ ^ 2) - ((1 / 2 : ℝ) • (x₀ + x₁)) ^ 2 = (1 / 4 : ℝ) • (x₀ - x₁) ^ 2) ▸
      PE.nSoS (isSoS_mono hD (isSoS_smul (by norm_num) (isSoS_sq (by omega)))), ?_⟩
  rw [(mpF fun _ => by
      mpR : (2 : ℝ)⁻¹ • (x₀ ^ 4 + x₁ ^ 4) - ((1 / 2 : ℝ) • (x₀ + x₁)) ^ 4 =
      (1 / 16 : ℝ) • ((5 : ℝ) • ((x₀ - x₁) * (x₀ + x₁)) ^ 2 + (2 : ℝ) • ((x₀ - x₁) * x₀) ^ 2 + (2 : ℝ) •
      ((x₀ - x₁) * x₁) ^ 2))]
  exact PE.nSoS (isSoS_smul (by norm_num) (isSoS_add (isSoS_add (isSoS_smul (by norm_num) (hsq ha)) (isSoS_smul (by
    norm_num) (hsq hx₀))) (isSoS_smul (by norm_num) (hsq hx₁))))
private lemma nkCons {k' : ℕ} (ρ : ℝ) (b₁ b₂ : Bool) (y₁ y₂ : BN k') :
    nK ρ (fCn b₁ y₁) (fCn b₂ y₂) = ((if b₁ = b₂ then 1 + ρ else 1 - ρ) / 2) * nK ρ y₁ y₂ := by
  unfold noiseKernel; rw [pUS]; cases b₁ <;> cases b₂ <;> simp
private lemma dBorSoS {ρ ε : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (m : ℕ) (hm : 4 ≤ m) :
    ∃ K4 : ℝ, 0 ≤ K4 ∧ ∀ (n D : ℕ) (μ τ₀ : ℝ) (PE : PEp (BN n) D), LIp n μ τ₀ D PE → 2 * m + 4 ≤ D →
      ∀ (k' : ℕ) (f g : (BN k') → MB n), (∀ x, Bx (f x) ∧ Bx (1 - f x)) → (∀ y, Bx (g y) ∧ Bx (1 - g y)) →
      PE.val (ecP ρ (fun x y => b2P ρ ε m (f x) (g y))) ≤ PE.val (b2P ρ ε m (ebP f) (ebP g)) +
        (36 * bHL ρ ε / (m : ℝ)) * ∑ i : Fin k', (eCd PE i f 2 + eCd PE i g 2) + K4 * ∑ i : Fin k',
          (eCd PE i f 4 + eCd PE i g 4) := by
  obtain ⟨K4, hK4, h2pt⟩ := b2PtSoS hρ0 hρ1 hε0 hε1 m hm; refine ⟨K4, hK4, fun n D μ τ₀ PE hPE hD k' => ?_⟩
  induction k' with
  | zero =>
    intro f g _ _; let z0 : BN 0 := Fin.elim0
    have hs : ∀ h : (BN 0) → MB n, ebP h = h z0 := fun h => by unfold ebP; rw [sumSub z0]; simp
    rw [(by unfold ecP; rw [sumSub z0, sumSub z0]; simp [noiseKernel] : ecP ρ (fun x y => b2P ρ ε m (f x) (g y)) = b2P ρ
      ε m (f z0) (g z0)), hs f, hs g]; simp
  | succ k' ih =>
    intro f g hf hg; let Q := @b2P (BN n) ρ ε m; let fc (b0 : Bool) (y : BN k') : BN (k' + 1) := fCn b0 y
    let a (y : BN k') := (1 / 2 : ℝ) • (f (fc false y) + f (fc true y));
    let da (y : BN k') := (1 / 2 : ℝ) • (f (fc false y) - f (fc true y))
    let b (y : BN k') := (1 / 2 : ℝ) • (g (fc false y) + g (fc true y));
    let db (y : BN k') := (1 / 2 : ℝ) • (g (fc false y) - g (fc true y))
    have hmid : ∀ h : (BN (k' + 1)) → MB n, (∀ x, Bx (h x) ∧ Bx (1 - h x)) → ∀ y,
      Bx ((1 / 2 : ℝ) • (h (fc false y) + h (fc true y))) ∧ Bx (1 - (1 / 2 : ℝ) • (h (fc false y) + h (fc true y))) :=
      fun h hh y => ⟨bxMid (hh _).1 (hh _).1, by rw [oneSubHa]; exact bxMid (hh _).2 (hh _).2⟩
    let δ := 36 * bHL ρ ε / (m : ℝ);
    have hδ0 : 0 ≤ δ := div_nonneg (mNn (by norm_num) (bHLnn (abs_lt.2 ⟨by linarith, hρ1⟩) hε0)) (Nat.cast_nonneg _)
    let Qp (y₁ y₂ : BN k') :=
      ((1 + ρ) / 4) • (Q (f (fc false y₁)) (g (fc false y₂)) + Q (f (fc true y₁)) (g (fc true y₂))) +
      ((1 - ρ) / 4) • (Q (f (fc false y₁)) (g (fc true y₂)) + Q (f (fc true y₁)) (g (fc false y₂)))
    have hpt : ∀ y₁ y₂ : BN k',
      PE.val (Qp y₁ y₂) ≤ PE.val (Q (a y₁) (b y₂)) + δ * (PE.val (da y₁ ^ 2) + PE.val (db y₂ ^ 2)) + K4 *
      (PE.val (da y₁ ^ 4) + PE.val (db y₂ ^ 4)) := fun y₁ y₂ => by
      have hf0 : a y₁ + da y₁ = f (fc false y₁) := hAdHsb _ _; have hf1 : a y₁ - da y₁ = f (fc true y₁) := hAdSb _ _
      have hg0 : b y₂ + db y₂ = g (fc false y₂) := hAdHsb _ _; have hg1 : b y₂ - db y₂ = g (fc true y₂) := hAdSb _ _
      have hs := h2pt n D μ τ₀ PE hPE (a y₁) (da y₁) (b y₂) (db y₂) (hf0 ▸ (hf _).1) (hf0 ▸ (hf _).2) (hf1 ▸ (hf _).1)
        (hf1 ▸ (hf _).2) (hg0 ▸ (hg _).1) (hg0 ▸ (hg _).2) (hg1 ▸ (hg _).1) (hg1 ▸ (hg _).2) (by omega)
      rw [hf0, hf1, hg0, hg1, PE.mAd, PE.mAd] at hs; simpa only [Qp, Q, PE.mAd, PE.mSm] using hs
    have hsplit : ecP ρ (fun x y => Q (f x) (g y)) = ((2 : ℝ) ^ k')⁻¹ • ∑ y₁, ∑ y₂, nK ρ y₁ y₂ • Qp y₁ y₂ := by
      unfold ecP; rw [sum_boolCons_poly];
      simp_rw [fun x₀ => (sum_boolCons_poly (fun y => nK ρ x₀ y • Q (f x₀) (g y))).trans sAdd.symm, ← sAdd]
      rw [show ((2 : ℝ) ^ (k' + 1))⁻¹ = ((2 : ℝ) ^ k')⁻¹ * (1 / 2 : ℝ) by rw [pow_succ]; ring, ← smul_smul, smSum]
      refine congrArg _ (sCg fun y₁ _ => ?_); rw [smSum]; refine sCg fun y₂ _ => ?_;
      rw [nkCons ρ false false, nkCons ρ false true, nkCons ρ true false, nkCons ρ true true]; exact mpF fun _ => by
        dsimp only [Qp, fc]; simp only [ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false]; mpR
    have hla : ∀ C (u : (BN k') → ℝ), ((2 : ℝ) ^ k')⁻¹ * ∑ y₁, ∑ y₂,
      nK ρ y₁ y₂ * (C * u y₁) = C * (((2 : ℝ) ^ k')⁻¹ * ∑ y₁, u y₁) := fun C u => by
        simp_rw [← sMul, nK1, one_mul, ← mSum]; ring
    have hlb : ∀ C (u : (BN k') → ℝ), ((2 : ℝ) ^ k')⁻¹ * ∑ y₁, ∑ y₂,
      nK ρ y₁ y₂ * (C * u y₂) = C * (((2 : ℝ) ^ k')⁻¹ * ∑ y₂, u y₂) := fun C u => by
        rw [sCm]; simp_rw [← sMul, sumNKSym, one_mul, ← mSum]; ring
    have hstep_corr : PE.val (ecP ρ (fun x y => Q (f x) (g y))) ≤ PE.val (ecP ρ (fun y₁ y₂ => Q (a y₁) (b y₂))) +
        δ * (PE.val (ebP (fun y₁ => da y₁ ^ 2)) + PE.val (ebP (fun y₂ => db y₂ ^ 2))) + K4 *
          (PE.val (ebP (fun y₁ => da y₁ ^ 4)) + PE.val (ebP (fun y₂ => db y₂ ^ 4))) := by
      rw [hsplit, PE.mSm, PE.mFS]; simp_rw [PE.mFS, PE.mSm]; refine (mlL (sLe fun y₁ _ => sLe fun y₂ _ =>
        mlL (hpt y₁ y₂) (nKnn (by linarith) hρ1.le y₁ y₂)) (by psv)).trans_eq ?_
      unfold ecP ebP; simp only [PE.mSm, PE.mFS, mul_add, sAdd]; rw [hla δ _, hlb δ _, hla K4 _, hlb K4 _]
    have hih := ih a b (hmid f hf) (hmid g hg)
    have hmean_c : ∀ h : (BN (k' + 1)) → MB n, ebP (fun y => (1 / 2 : ℝ) • (h (fc false y) + h (fc true y))) = ebP h :=
      fun h => by
      unfold ebP; rw [sum_boolCons_poly h, ← sAdd, ← smSum, smul_smul,
        show ((2 : ℝ) ^ k')⁻¹ * (1 / 2 : ℝ) = ((2 : ℝ) ^ (k' + 1))⁻¹ by rw [pow_succ]; ring]
    have hcd0_c : ∀ (h : (BN (k' + 1)) → MB n) (p : ℕ),
      ebP (fun y => ((1 / 2 : ℝ) • (h (fc false y) - h (fc true y))) ^ p) = ebP (fun y => cdP 0 h y ^ p) :=
      fun h p => by
      have hc : ∀ b0 y, cdP 0 h (fCn b0 y) = (1 / 2 : ℝ) • (h (fc false y) - h (fc true y)) := fun b0 y => by
        unfold cdP;
        have h0 : ∀ b : Bool, fUp (fCn b0 y) 0 b = fc b y := fun b => by ext i; cases i using Fin.cases <;> simp [fc]
        rw [h0 false, h0 true]
      unfold ebP; rw [sum_boolCons_poly (fun y => cdP 0 h y ^ p)]; simp_rw [hc, ← two_smul ℝ];
      rw [smul_smul, show ((2 : ℝ) ^ (k' + 1))⁻¹ * (2 : ℝ) = ((2 : ℝ) ^ k')⁻¹ by rw [pow_succ]; ring]
    have hjensen : ∀ (h : (BN (k' + 1)) → MB n), (∀ x, (h x).totalDegree ≤ 1) → ∀ p ∈ ({2, 4} : Finset ℕ), ∀ j : Fin k',
      eCd PE j (fun y => (1 / 2 : ℝ) • (h (fc false y) + h (fc true y))) p ≤ eCd PE j.succ h p := by
      intro h hh_deg p hp j; have hcd_eq : ∀ y, cdP j (fun y => (1 / 2 : ℝ) • (h (fc false y) + h (fc true y))) y =
        (1 / 2 : ℝ) • (cdP j.succ h (fc false y) + cdP j.succ h (fc true y)) := fun y => by
        unfold cdP; have hu : ∀ b0 b1 : Bool, fUp (fc b0 y) j.succ b1 = fc b0 (fUp y j b1) := fun b0 b1 => by
          ext i; cases i using Fin.cases with | zero => rfl | succ l => simp [fc, Function.update]
        rw [hu false false, hu false true, hu true false, hu true true]; mpR
      have hdeg_cd : ∀ y, (cdP j.succ h y).totalDegree ≤ 1 := fun y =>
        (tdSm _ _).trans ((tdS _ _).trans (max_le (hh_deg _) (hh_deg _)))
      dsimp only [eCd]; unfold ebP;
      rw [sum_boolCons_poly (fun y => cdP j.succ h y ^ p), pow_succ, mul_inv, ← smul_smul, ← sub_nonneg, ← PE.mSb,
        ← smul_sub, ← sAdd, smSum, ← sSub, PE.mSm, PE.mFS]
      refine mNn (by psv) (sNn fun y _ => ?_); rw [PE.mSb, ← PE.mSb]; simp_rw [hcd_eq y]
      have hjen := bxJen24 (by omega) PE (hdeg_cd (fc false y)) (hdeg_cd (fc true y));
      rcases by simpa using hp with rfl | rfl <;> [exact hjen.1; exact hjen.2]
    have hsum_le : ∀ p ∈ ({2, 4} : Finset ℕ), ∑ i : Fin k',
      (eCd PE i a p + eCd PE i b p) + (PE.val (ebP (fun y => da y ^ p)) + PE.val (ebP (fun y => db y ^ p))) ≤
      ∑ i : Fin (k' + 1), (eCd PE i f p + eCd PE i g p) := fun p hp => by
      have hs := sLe fun j (_ : j ∈ (fUn : Finset (Fin k'))) =>
        aLA (hjensen f (fun x => bxDeg (hf x).1) p hp j) (hjensen g (fun y => bxDeg (hg y).1) p hp j)
      rw [Fin.sum_univ_succ]; dsimp only [eCd] at hs ⊢; rw [← hcd0_c f p, ← hcd0_c g p]; linarith [hs]
    rw [hmean_c f, hmean_c g] at hih; linarith [mlL (hsum_le 2 (by simp)) hδ0, mlL (hsum_le 4 (by simp)) hK4]
private lemma pePowD {V : Type*} {D a b : ℕ} {P w : MP V} (hw : w.totalDegree ≤ 1)
  (hd : P.totalDegree + (a + 1) + b ≤ D) : (P * w ^ a * (1 - w) ^ b).totalDegree + 1 ≤ D := by
  have hm1 := (tdM P (w ^ a)).trans (nAL le_rfl ((tdP w a).trans (by simpa using nmL a hw)))
  have hm2 := (tdM (P * w ^ a) ((1 - w) ^ b)).trans (nAL hm1
    ((tdP (1 - w) b).trans (by simpa using nmL b ((tdS _ _).trans (max_le (by simp) hw))))); omega
private lemma pePowBx {n D : ℕ} {μ : ℝ} {PE : PEp (BN n) D} {w : MB n} (hw : w.totalDegree ≤ 1)
    (hmean : ∀ P : MB n, P.totalDegree + 1 ≤ D → PE.val (P * (w - MC μ)) = 0) : ∀ k a b : ℕ, a + b = k → ∀ P : MB n,
      P.totalDegree + a + b ≤ D → PE.val (P * w ^ a * (1 - w) ^ b) = μ ^ a * (1 - μ) ^ b * PE.val P
  | _, 0, 0, _, P, _ => by simp
  | _, a + 1, b, rfl, P, hdeg => by
    rw [show P * w ^ (a + 1) * (1 - w) ^ b = (P * w ^ a * (1 - w) ^ b) * (w - MC μ) + μ •
      (P * w ^ a * (1 - w) ^ b) by mpR,
      PE.mAd, hmean _ (pePowD hw hdeg), zero_add, PE.mSm, pePowBx hw hmean (a + b) a b rfl P (by omega)]; ring
  | _, a, b + 1, rfl, P, hdeg => by
    rw [show P * w ^ a * (1 - w) ^ (b + 1) = -((P * w ^ a * (1 - w) ^ b) * (w - MC μ)) + (1 - μ) •
      (P * w ^ a * (1 - w) ^ b) by mpR,
      PE.mAd, PE.map_neg, hmean _ (pePowD hw (by omega)), neg_zero, zero_add, PE.mSm,
        pePowBx hw hmean (a + b) a b rfl P (by omega)]; ring
private lemma dmnDLe {η L C_γ : ℝ} (N : ℕ) (hN2 : 2 ≤ N) (hη : 0 < η) (_hL0 : 0 ≤ L) (hC_γ0 : 0 < C_γ)
  (hη_N : 1 / η ≤ (N : ℝ)) (hL_ub : L ≤ (2 : ℝ) ^ 30 * (N : ℝ) ^ 6) (hCγ_ub : C_γ ≤ 16 * (N : ℝ) ^ 2) :
    2 * max 4 (Nat.ceil (36 * L * (8 * C_γ) * (12 / η) + (256 / η ^ 2) + 4)) + 4 ≤ 2 ^ 48 * N ^ 9 := by
  have hNR : (2 : ℝ) ≤ (N : ℝ) := (by exact_mod_cast hN2)
  have hinside : 36 * L * (8 * C_γ) * (12 / η) + (256 / η ^ 2) + 4 ≤ (2 : ℝ) ^ 46 * (N : ℝ) ^ 9 := by
    have hterm1 : 36 * L * (8 * C_γ) * (12 / η) ≤ 36 * ((2 : ℝ) ^ 30 * (N : ℝ) ^ 6) * (8 * (16 * (N : ℝ) ^ 2)) *
      (12 * (N : ℝ)) :=
      mLM (mLM (mlL hL_ub (by norm_num)) (mlL hCγ_ub (by norm_num)) (by psv) (by psv))
        (by rw [show 12 / η = 12 * (1 / η) by ring]; exact mlL hη_N (by norm_num)) (by psv) (by psv)
    have hterm2 : 256 / η ^ 2 ≤ 256 * (N : ℝ) ^ 2 := by
      rw [show 256 / η ^ 2 = 256 * (1 / η) ^ 2 by ring]; exact mlL (pow_le_pow_left₀ (by psv) hη_N 2) (by norm_num)
    have hpow : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 9 := pow_le_pow_right₀ (by linarith) (by omega)
    have h1N : (1 : ℝ) ≤ (N : ℝ) ^ 9 := one_le_pow₀ (by linarith); nlinarith
  have hm_le : max 4 (Nat.ceil (36 * L * (8 * C_γ) * (12 / η) + (256 / η ^ 2) + 4)) ≤ 2 ^ 46 * N ^ 9 :=
    max_le (by have : 1 ≤ N ^ 9 := Nat.one_le_pow 9 N (by omega); omega) (Nat.ceil_le.2 (by exact_mod_cast hinside))
  have h1 : 1 ≤ N ^ 9 := Nat.one_le_pow 9 N (by omega); exact (Nat.add_le_add_right (nmL 2 hm_le) 4).trans (by omega)
private lemma dmnCgUb {ρ η α γ C_γ : ℝ} (hρ1 : ρ < 1) (hη : 0 < η) (hγ1 : γ < 1) (hγsq : γ ^ 2 = 1 - α)
    (hα : α = min (1 / 2) ((η / 4) * (1 - ρ) / (ρ + 1))) (hC : C_γ = 1 / (1 - γ)) (N : ℕ) (hN2 : 2 ≤ N)
      (hη_N : 1 / η ≤ (N : ℝ)) (hρ_N : 1 / (1 - ρ) ≤ (N : ℝ)) (hρ0 : 0 ≤ ρ) : C_γ ≤ 16 * (N : ℝ) ^ 2 := by
  have hNR : (2 : ℝ) ≤ (N : ℝ) := (by exact_mod_cast hN2); have hα_lb : 1 / (8 * (N : ℝ) ^ 2) ≤ α := by
    rw [hα]; refine le_min (by rw [div_le_iff₀ (by psv)]; nlinarith) ?_; have ha : 1 / (N : ℝ) ≤ η :=
      (div_le_iff₀ (by psv)).2 (by have := mlL hη_N hη.le; rwa [mul_one_div_cancel hη.ne'] at this)
    have hb : 1 / (N : ℝ) ≤ 1 - ρ := (div_le_iff₀ (by psv)).2 (by
      have := mlL hρ_N (by linarith : 0 ≤ 1 - ρ); rwa [mul_one_div_cancel (sub_pos.2 hρ1).ne'] at this)
    have h1 := mLM ha hb (by psv) (by psv);
    rw [div_le_div_iff₀ (by psv : (0 : ℝ) < 8 * (N : ℝ) ^ 2) (by linarith : (0 : ℝ) < ρ + 1)]
    rw [show (1 / (N : ℝ)) * (1 / (N : ℝ)) = 1 / ((N : ℝ) ^ 2) by ring, div_le_iff₀ (by psv)] at h1;
    nlinarith [show ρ + 1 ≤ 2 by linarith, h1]
  have h1γ_lb : α / 2 ≤ 1 - γ := (by have hmul : (1 - γ) * (1 + γ) = α := (by nlinarith [hγsq]); nlinarith [hγ1])
  rw [hC, div_le_iff₀ (sub_pos.2 hγ1)]; have hmul := mlL hα_lb (by psv : 0 ≤ 8 * (N : ℝ) ^ 2);
  rw [mul_one_div_cancel (by psv)] at hmul; nlinarith
private lemma ebNP1Sq {V : Type*} (n : ℕ) (A : (BN n) → MP V) : ebP (fun y => nPV n 1 A y ^ 2) = ∑ s : BN n, A s ^ 2 :=
  mpF fun f => by
  simp only [ebP, smC, map_mul, eC, map_sum, map_pow];
  let cf : Finset (Fin n) → ℝ := fun T => ME f (A (boolToFinset.symm T))
  have hev : ∀ y, ME f (nPV n 1 A y) = evalPoly cf (bVS y) := fun y => by
    unfold noisePolyV evalPoly; rw [map_sum]; simp only [smC, map_mul, eC, one_pow, one_mul]; rw [sCg fun s _ =>
      (by
        dsimp [cf]; simp only [Equiv.symm_apply_apply, boolChi_eq_monomial];
        ring : boolChi s y * ME f (A s) = cf (bTF s) * monomial (bTF s) (bVS y))];
        exact Fintype.sum_equiv bTF _ _ fun _ => rfl
  simp_rw [hev]; have heq_p := expectProd_evalPoly_sq (E := rademacherEnsemble n) (fun _ => rRVS) cf
  rw [ePRad] at heq_p; unfold expectBool l2Sq at heq_p; rw [heq_p];
  exact (Fintype.sum_equiv bTF _ _ fun s => by dsimp [cf]; simp).symm
private lemma peBxSqU {n D : ℕ} {μ τ₀ : ℝ} {PE : PEp (BN n) D} (hPE : LIp n μ τ₀ D PE) (hD : 2 ≤ D)
    (u U : (BN n) → MB n) (hU : ebP (fun x => u x ^ 2) = ∑ s : BN n, U s ^ 2)
    (h1m : ∀ x, Bx (1 - u x)) (h1p : ∀ x, Bx (1 + u x)) : PE.val (∑ s : BN n, U s ^ 2) ≤ 1 := by
  rw [← hU]; unfold ebP; rw [PE.mSm, PE.mFS];
  exact (mlL (sLe fun x _ => bxSqLe1 hPE (h1m x) (h1p x) hD) (by psv)).trans_eq (by simp [cardB n])
private lemma peFSq1 {n D : ℕ} {μ τ₀ : ℝ} {PE : PEp (BN n) D} (hPE : LIp n μ τ₀ D PE) (hD : 2 ≤ D) : PE.val (∑ s : BN n,
  χP s ^ 2) ≤ 1 :=
  peBxSqU hPE hD fP χP (mpF fun f => by
    simp only [map_sum, map_pow, eval_fourierIndPoly, ebP, smC, map_mul, eC]
    rw [show ∑ s : BN n, fC f (bTF s) ^ 2 = l2Sq (fC f) from Fintype.sum_equiv bTF _ _ fun _ => rfl,
      ← expectProd_evalPoly_sq (E := rademacherEnsemble n) (fun _ => rRVS), ePRad]
    unfold expectBool fIndPoly;
    exact congrArg _ (sCg fun x _ => congrArg (· ^ 2) (by rw [MvPolynomial.eval_X, fourier_expansion]))).symm
    bx1F1 fun x => ⟨fun z => if z = x then 2 else 0, fun z => if z = x then 1 else 0, fun z =>
      ⟨by dsimp; split_ifs <;> norm_num, by dsimp; split_ifs <;> norm_num⟩,
      by
        dsimp [fIndPoly]; rw [sumEqU x _ (fun _ hy => by simp [hy]), sumEqU x _ (fun _ hy => by simp [hy])];
        simp only [↓reduceIte, smC, map_one, map_ofNat]; ring⟩
private lemma sumUpdF2 (n : ℕ) (i : Fin n) (w : ℕ → ℝ) (P : ℕ → Prop) [DecidablePred P] :
    ∑ s : BN n, (if P (bW s) ∧ s i = false then w (bW s + 1) else 0) • χP (fUp s i true) ^ 2 =
      ∑ t : BN n, (if t i = true ∧ P (bW t - 1) then w (bW t) else 0) • χP t ^ 2 := by
  let tog : BN n ≃ BN n := Equiv.piCongrRight fun j => if j = i then bNotEq else Equiv.refl Bool
  have htog_i : ∀ s : BN n, (tog s) i = !(s i) := fun s => by simp [tog, bNotEq]
  refine Fintype.sum_equiv tog _ _ fun s => ?_; by_cases hsi : s i
  · simp [hsi, show (tog s) i = false by rw [htog_i, hsi]; rfl]
  · have hsif : s i = false := Bool.eq_false_iff.2 hsi
    have hupd : tog s = fUp s i true := by
      ext j; by_cases hji : j = i; { subst hji; rw [htog_i, hsif]; simp }; { simp [tog, hji] }
    have hwt : bW (fUp s i true) = bW s + 1 := by
      unfold boolWt; have hsplit := Finset.add_sum_erase fUn (fun j => if fUp s i true j then 1 else 0) (mUn i)
      have hsplit2 := Finset.add_sum_erase fUn (fun j => if s j then 1 else 0) (mUn i)
      have heq_er : ∑ j ∈ Finset.univ.erase i, (if fUp s i true j then 1 else 0) = ∑ j ∈ Finset.univ.erase i,
        (if s j then 1 else 0) :=
        sCg fun j hj => by simp [(Finset.mem_erase.1 hj).1]
      simp only [Function.update_self, ↓reduceIte, hsif, Bool.false_eq_true] at hsplit hsplit2; omega
    rw [hupd, hwt]; simp [hsif]
private lemma dmnDegB {ρ η : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hη : 0 < η) : let ε := min (1 / 4 : ℝ) (η / 32)
    let α := min (1 / 2 : ℝ) ((η / 4) * (1 - ρ) / (ρ + 1)); let γ := rSq (1 - α); let C_γ := 1 / (1 - γ)
    let L := bHL ρ ε; let m := max 4 (Nat.ceil (36 * L * (8 * C_γ) * (12 / η) + (256 / η ^ 2) + 4))
    2 * m + 4 ≤ 2 ^ 48 * (Nat.ceil (1 / η) + Nat.ceil (1 / (1 - ρ)) + 2) ^ 9 := by
  intro ε α γ C_γ L m; have hρ : |ρ| < 1 := abs_lt.2 ⟨by linarith, hρ1⟩
  have hε0 : 0 < ε := lt_min (by norm_num) (by linarith);
  have h1α : 0 < 1 - α := by have := min_le_left (1 / 2 : ℝ) ((η / 4) * (1 - ρ) / (ρ + 1)); linarith
  have hγsq : γ ^ 2 = 1 - α := rSq2 h1α.le; have hγ1 : γ < 1 := by
    have : 0 < α := lt_min (by norm_num) (div_pos (mul_pos (by linarith) (by linarith)) (by linarith));
    nlinarith [Real.sqrt_pos.2 h1α, hγsq]
  have hC_γ0 : 0 < C_γ := div_pos zero_lt_one (by linarith); have hL0 : 0 ≤ L := bHLnn hρ hε0
  let N : ℕ := Nat.ceil (1 / η) + Nat.ceil (1 / (1 - ρ)) + 2; have hN2 : 2 ≤ N := (by omega)
  have hη_N : 1 / η ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (1 / η) ≤ N))
  have hρ_N : 1 / (1 - ρ) ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (1 / (1 - ρ)) ≤ N))
  have hε_lb : 1 / (32 * (N : ℝ)) ≤ ε :=
    le_min (by rw [div_le_iff₀ (by psv)]; nlinarith [show (2 : ℝ) ≤ N from by exact_mod_cast hN2])
    (by
      rw [div_le_div_iff₀ (by psv) (by norm_num)]; have h1 := mlL hη_N hη.le; rw [mul_one_div_cancel hη.ne'] at h1;
      linarith)
  have hQm_ub : 1 / (2 * ε) ≤ 16 * (N : ℝ) := by
    rw [div_le_iff₀ (by psv)]; have := mlR hε_lb (by psv : 0 ≤ 32 * (N : ℝ)); rw [one_div_mul_cancel (by psv)] at this;
    nlinarith
  have h1ρ_inv : (1 - ρ ^ 2)⁻¹ ≤ (N : ℝ) :=
    (inv_anti₀ (by linarith) (by nlinarith : 1 - ρ ≤ 1 - ρ ^ 2)).trans (by simpa [one_div] using hρ_N)
  have hBq_ub : (2 * Real.pi * √(1 - ρ ^ 2))⁻¹ ≤ (N : ℝ) :=
    (inv_anti₀ (pos1s hρ) (by
      nlinarith [Real.two_le_pi, Real.le_sqrt_of_sq_le (by nlinarith [pos1s hρ, sqNn ρ] : (1 - ρ ^ 2) ^ 2 ≤ 1 - ρ ^ 2),
      Real.sqrt_nonneg (1 - ρ ^ 2)])).trans h1ρ_inv
  have hL_ub : L ≤ (2 : ℝ) ^ 30 * (N : ℝ) ^ 6 := by
    unfold L borellHessLipConst; dsimp; have h1ρ := pos1s hρ
    rw [div_eq_mul_inv, show (2 * Real.pi * √(1 - ρ ^ 2))⁻¹ * (2 * (1 / (2 * ε)) / ((1 - ρ ^ 2) * (ε / 8))) * (ε / 8) =
      (2 * Real.pi * √(1 - ρ ^ 2))⁻¹ * (2 * (1 / (2 * ε)) * (1 - ρ ^ 2)⁻¹) by field_simp [hε0.ne', h1ρ.ne']]
    have h1 := mLM hBq_ub (mLM (mlL hQm_ub (by norm_num : (0 : ℝ) ≤ 2)) h1ρ_inv (inv_nonneg.2 h1ρ.le) (by psv)) (by psv)
      (by psv)
    have h2 := mLM (mlL hBq_ub (by norm_num : (0 : ℝ) ≤ 2)) hQm_ub (by psv) (by psv)
    have hIm_inv : (ε / 8)⁻¹ ≤ 256 * (N : ℝ) := (show (ε / 8)⁻¹ = 8 * ε⁻¹ by ring) ▸
      ((mlL ((inv_le_inv₀ hε0 (by psv)).2 hε_lb) (by norm_num)).trans_eq (by rw [one_div, inv_inv]; ring))
    have hN2R : (2 : ℝ) ≤ N := (by exact_mod_cast hN2)
    exact (mLM (by nlinarith [show (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 3 by nlinarith] : _ ≤ 64 * (N : ℝ) ^ 3)
      (by rw [← inv_pow]; exact pow_le_pow_left₀ (by psv) hIm_inv 3 : ((ε / 8) ^ 3)⁻¹ ≤ (256 * (N : ℝ)) ^ 3) (by psv)
        (by psv)).trans_eq (by ring)
  exact dmnDLe N hN2 hη hL0 hC_γ0 hη_N hL_ub (dmnCgUb hρ1 hη hγ1 hγsq rfl rfl N hN2 hη_N hρ_N hρ0)
private lemma dmnF1Bx {n : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε12 : ε < 1 / 2) (x : BN n) :
    let f₁ := (1 - 2 * ε) • fP x + MC ε; Bx f₁ ∧ Bx (1 - f₁) := by
  intro f₁; refine ⟨⟨fun y => if y = x then 1 - ε else 0, fun y => if y = x then ε else 0, fun y =>
    ⟨by dsimp; split_ifs <;> linarith, by dsimp; split_ifs <;> linarith⟩, ?_⟩,
    ⟨fun y => if y = x then ε else 0, fun y => if y = x then 1 - ε else 0, fun y =>
      ⟨by dsimp; split_ifs <;> linarith, by dsimp; split_ifs <;> linarith⟩, ?_⟩⟩ <;>
    · dsimp [f₁]; rw [sumEqU x _ (fun _ hy => by
        simp [hy]), sumEqU x _ (fun _ hy => by
          simp [hy])]; simp only [↓reduceIte, smC, map_sub, map_mul, map_one, map_ofNat]; ring
private lemma dmnHBx {n : ℕ} {ε γ : ℝ} (hε0 : 0 < ε) (hε12 : ε < 1 / 2) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    let f₁ : (BN n) → MB n := fun x => (1 - 2 * ε) • fP x + MC ε;
    let H : (BN n) → MB n := fun x => ∑ y : BN n, nK γ x y • f₁ y
    let wH : (BN n) → MB n := fun x => (1 - 2 * ε)⁻¹ • (H x - MC ε);
    (∀ x, Bx (wH x) ∧ Bx (1 - wH x)) ∧ (∀ x, Bx (H x) ∧ Bx (1 - H x)) := by
  intro f₁ H wH; have h12ε : 0 < 1 - 2 * ε := (by linarith); have hwH_box : ∀ x, Bx (wH x) ∧ Bx (1 - wH x) := fun x =>
    bxCvSh hε0 hε12 (fun y => nKnn (by linarith) hγ1 x y) (nK1 γ x)
  refine ⟨hwH_box, fun x => ?_⟩;
  have hw_sm : (1 - 2 * ε) • wH x = H x - MC ε := (by dsimp [wH]; rw [smul_smul, mul_inv_cancel₀ h12ε.ne', one_smul])
  have he1 : H x = (1 - ε) • wH x + ε • (1 - wH x) := by
    rw [show (1 - ε) • wH x + ε • (1 - wH x) = (1 - 2 * ε) • wH x + MC ε from by mpR, hw_sm]; ring
  have he2 : 1 - H x = ε • wH x + (1 - ε) • (1 - wH x) := by
    rw [show ε • wH x + (1 - ε) • (1 - wH x) = 1 - ((1 - 2 * ε) • wH x + MC ε) from by mpR, hw_sm]; ring
  obtain ⟨c1w, c2w, hcw, hw⟩ := (hwH_box x).1; obtain ⟨c1o, c2o, hco, ho⟩ := (hwH_box x).2
  have hcomb : ∀ a b : ℝ, a • wH x + b • (1 - wH x) = ∑ y, (a * c1w y + b * c1o y) • fP y + ∑ y,
    (a * c2w y + b * c2o y) • (1 - fP y) := fun a b => by
    rw [ho, hw, smul_add, smul_add, smSum, smSum, smSum, smSum]; simp only [smul_smul];
    rw [add_add_add_comm, ← sAdd, ← sAdd]; simp only [← add_smul]
  exact ⟨⟨_, _, fun y => ⟨by nlinarith [(hcw y).1, (hco y).1], by nlinarith [(hcw y).2, (hco y).2]⟩,
    he1.trans (hcomb (1 - ε) ε)⟩,
    ⟨_, _, fun y => ⟨by nlinarith [(hcw y).1, (hco y).1], by nlinarith [(hcw y).2, (hco y).2]⟩,
      he2.trans (hcomb ε (1 - ε))⟩⟩
private lemma fcNoise {n : ℕ} (γ : ℝ) (f : (BN n) → ℝ) (S : Finset (Fin n)) : fC (noiseOp γ f) S = γ ^ S.card *
  fC f S := by
  unfold fourierCoeff; rw [show (fun x => noiseOp γ f x * monomial S (bVS x)) = fun x =>
    evalPoly (noisePoly γ (fC f)) (bVS x) * evalPoly (fun T => if T = S then 1 else 0) (bVS x) by
      ext x; simp [noiseOp, evalPoly],
    ← ePRad (fun v => evalPoly (noisePoly γ (fC f)) v * evalPoly (fun T => if T = S then 1 else 0) v),
      expectProd_evalPoly_mul (E := rademacherEnsemble n) (fun _ => rRVS), sumEqU S _ (fun _ hT => by simp [hT])];
      simp [noisePoly, fourierCoeff]
private lemma fcAff {n : ℕ} (a b : ℝ) (f : (BN n) → ℝ) (S : Finset (Fin n)) : fC (fun x =>
  a * f x + b) S = a * fC f S + (if S = ∅ then b else 0) := by
  unfold fourierCoeff expectBool
  have horth : ((2 : ℝ) ^ n)⁻¹ * ∑ x : BN n, monomial S (bVS x) = if S = ∅ then 1 else 0 := by
    have h1 := ePRad (fun v => monomial S v);
    have h2 := expectProd_monomial (E := rademacherEnsemble n) (fun _ => rRVS) S; unfold expectBool at h1; rwa [← h1]
  rw [show ∑ x : BN n, (a * f x + b) * monomial S (bVS x) = a * ∑ x, f x * monomial S (bVS x) + b * ∑ x,
    monomial S (bVS x) by rw [mSum, mSum, ← sAdd]; exact sCg fun _ _ => by ring,
    mul_add, show ((2 : ℝ) ^ n)⁻¹ * (b * ∑ x, monomial S (bVS x)) = b * (((2 : ℝ) ^ n)⁻¹ * ∑ x, monomial S (bVS x)) by
      ring, horth]; split_ifs <;> ring
private lemma evDmnH {n : ℕ} (ε γ : ℝ) (f : (BN n) → ℝ) (z : BN n) :
    ME f (∑ y : BN n, nK γ z y • ((1 - 2 * ε) • fP y + MC ε)) = noiseOp γ (fun x => (1 - 2 * ε) * f x + ε) z := by
  rw [map_sum, noiseOp_eq_kernel_sum]; exact sCg fun _ _ => by dsimp [fIndPoly]; simp [smC]; ring
private lemma btfEmp {n : ℕ} (s : BN n) : bTF s = ∅ ↔ s = (fun _ => false) := by
  rw [Finset.eq_empty_iff_forall_notMem, funext_iff];
  exact ⟨fun h i => Bool.eq_false_iff.2 (by simpa [boolToFinset] using h i), fun h i =>
    by simpa [boolToFinset] using h i⟩
private lemma dmnDamp {ρ γ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) : ∀ k : ℕ,
  ρ ^ k - ρ ^ k * (γ ^ 2) ^ k ≤ (ρ / (1 - ρ)) * (1 - γ ^ 2)
  | 0 => by simp; exact mNn (div_nonneg hρ0 (by linarith)) (by nlinarith)
  | d + 1 => by
    have hg2 : 0 ≤ γ ^ 2 ∧ γ ^ 2 ≤ 1 := ⟨sqNn _, by nlinarith⟩
    have h1g : 1 - (γ ^ 2) ^ (d + 1) ≤ ((d + 1 : ℕ) : ℝ) * (1 - γ ^ 2) := by
      clear * - hg2; induction d with | zero => simp | succ d ih =>
        exact (by rw [pow_succ']; ring : 1 - (γ ^ 2) ^ (d + 2) = (1 - γ ^ 2) + γ ^ 2 * (1 - (γ ^ 2) ^ (d + 1))).le.trans
          ((aLA le_rfl (mLM hg2.2 ih (sub_nonneg.2 (pow_le_one₀ hg2.1 hg2.2)) zero_le_one)).trans_eq (by
            push_cast; ring))
    have hsum_r : ((d + 1 : ℕ) : ℝ) * ρ ^ (d + 1) ≤ ∑ j ∈ fRg (d + 1), ρ ^ (j + 1) := by
      simpa using Finset.card_nsmul_le_sum (fRg (d + 1)) (fun j => ρ ^ (j + 1)) (ρ ^ (d + 1)) fun j hj =>
      pow_le_pow_of_le_one hρ0 hρ1.le (Nat.succ_le_succ (mRn hj))
    have hgeom : ∑ j ∈ fRg (d + 1), ρ ^ (j + 1) ≤ ρ / (1 - ρ) := by
      have hmul : (1 - ρ) * ∑ j ∈ fRg (d + 1), ρ ^ (j + 1) = ρ * (1 - ρ ^ (d + 1)) := by
        rw [mSum]; clear h1g hsum_r; induction d with | zero => simp; ring | succ d ih => rw [sRS, ih]; ring
      rw [le_div_iff₀ (sub_pos.2 hρ1), mul_comm _ (1 - ρ), hmul];
      exact (mlL (sub_le_self (1 : ℝ) (pow_nonneg hρ0 _)) hρ0).trans_eq (mul_one _)
    exact (show ρ ^ (d + 1) - ρ ^ (d + 1) * (γ ^ 2) ^ (d + 1) = ρ ^ (d + 1) * (1 - (γ ^ 2) ^ (d + 1)) by ring).trans_le
      (((mlL h1g (pow_nonneg hρ0 _)).trans_eq (by ring)).trans (mlR (hsum_r.trans hgeom) (by nlinarith)))
private lemma dmnStabEq {n : ℕ} (ρ : ℝ) (f G : (BN n) → ℝ) (g : (BN n) → MB n) (Gc : (BN n) → ℝ) (Cg : (BN n) → MB n)
    (hf : ∀ x, ME f (g x) = G x) (hC : ∀ s, ME f (Cg s) = Gc s) (hG : eBC ρ (fun x y => G x * G y) = ∑ s : BN n,
      ρ ^ (bTF s).card * Gc s ^ 2) :
    ME f (ecP ρ (fun x y => g x * g y)) = ME f (∑ s : BN n, (ρ ^ bW s) • Cg s ^ 2) := by
  simp only [ecP, smC, map_mul, map_sum, eC, map_pow]
  rw [show ((2 : ℝ) ^ n)⁻¹ * ∑ x, ∑ y, nK ρ x y * (ME f (g x) * ME f (g y)) = eBC ρ (fun x y =>
    G x * G y) by unfold expectBoolCorr; exact congrArg _ (sCg fun x _ => sCg fun y _ => by rw [hf, hf]),
    hG, show ∑ s, ρ ^ bW s * ME f (Cg s) ^ 2 = ∑ s, ρ ^ (bTF s).card * Gc s ^ 2 from sCg fun s _ => by
      rw [hC, boolToFinset_card]]
private lemma dmnStabHB {n D m : ℕ} {ρ ε γ μ τ₀ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hε0 : 0 < ε) (hε12 : ε < 1 / 2)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hm1 : 1 ≤ m) (hmD : 2 * m + 2 ≤ D) {PE : PEp (BN n) D} (hPE : LIp n μ τ₀ D PE) :
    let f₁ : (BN n) → MB n := fun x => (1 - 2 * ε) • fP x + MC ε;
    let H : (BN n) → MB n := fun x => ∑ y : BN n, nK γ x y • f₁ y
    let wH : (BN n) → MB n := fun x => (1 - 2 * ε)⁻¹ • (H x - MC ε);
    PE.val (noiseStabIndPoly ρ) ≤ PE.val (ecP ρ (fun x y =>
      b2P ρ ε m (wH x) (wH y))) + 2 * ε + (ρ / (1 - ρ)) * (1 - γ ^ 2) := by
  intro f₁ H wH; have hf1_box := fun x => dmnF1Bx (n := n) hε0 hε12 x;
  have hwH_box := (dmnHBx (n := n) hε0 hε12 hγ0 hγ1).1
  let F1_c (s : BN n) : MB n := if s = (fun _ => false) then (1 - 2 * ε) • χP s + MC ε else (1 - 2 * ε) • χP s
  have hF1_deg : ∀ s, (F1_c s).totalDegree ≤ 1 := fun s => by
    dsimp [F1_c]; split_ifs; exact (tdA _ _).trans (max_le ((tdSm _ _).trans (tdFI s)) (by simp));
    exact (tdSm _ _).trans (tdFI s)
  have heval_F1 : ∀ (f : BN n → ℝ) s, ME f (F1_c s) = fC (fun x => (1 - 2 * ε) * f x + ε) (bTF s) := fun f s => by
    dsimp [F1_c]; rw [fcAff]; by_cases hs : s = (fun _ => false)
    { have hb0 : bTF s = ∅ := (btfEmp s).2 hs; rw [hs] at hb0; simp [hs, hb0, smC, eval_fourierIndPoly] }
    { have hbne : bTF s ≠ ∅ := mt (btfEmp s).1 hs; simp [hs, hbne, smC, eval_fourierIndPoly]; try ring }
  have hfl : ∀ (f : BN n → ℝ) x, ME f (f₁ x) = (1 - 2 * ε) * f x + ε := fun f x => by dsimp [f₁, fIndPoly]; simp [smC]
  have hstab_f1_eq : ecP ρ (fun x y => f₁ x * f₁ y) = ∑ s : BN n, (ρ ^ bW s) • F1_c s ^ 2 := mpF fun f =>
    dmnStabEq ρ f _ f₁ (fun s => fC _ (bTF s)) F1_c (hfl f) (heval_F1 f)
      (by rw [← nsEbc]; unfold noiseStab; exact (Fintype.sum_equiv bTF _ _ fun _ => rfl).symm)
  have hstab_diff1 : PE.val (noiseStabIndPoly ρ) - PE.val (ecP ρ (fun x y => f₁ x * f₁ y)) ≤ 2 * ε := by
    rw [show (noiseStabIndPoly (n := n) ρ : MB n) = ecP ρ (fun x y => fP x * fP y) from mpF fun f => by
      rw [eval_noiseStabIndPoly, nsEbc]; unfold ecP expectBoolCorr fIndPoly; simp [smC]]
    have hsub_pt : ∀ x y : BN n, PE.val (fP x * fP y - f₁ x * f₁ y) ≤ 2 * ε := fun x y => by
      have hp : 0 ≤ PE.val (MC (2 * ε) - (fP x * fP y - f₁ x * f₁ y)) := by
        rw [show MC (2 * ε) - (fP x * fP y - f₁ x * f₁ y) =
            (2 * ε) • ((1 - fP x) * fP y) + ε • (1 - fP y) + (2 * ε) • ((1 - fP y) * f₁ x) + ε • (1 - f₁ x) by
            dsimp [f₁]; mpR,
          PE.mAd, PE.mAd, PE.mAd, PE.mSm, PE.mSm, PE.mSm, PE.mSm]
        nlinarith [bxNN2 hPE (bx1F1 x) (bxF1 y) (by omega), bxNN1 hPE (bx1F1 y) (by omega),
          bxNN2 hPE (bx1F1 y) (hf1_box x).1 (by omega), bxNN1 hPE (hf1_box x).2 (by omega)]
      rwa [PE.mSb, PE.map_C, sub_nonneg] at hp
    have hrow : ∀ x : BN n,
        ∑ y : BN n, (PE.val (nK ρ x y • (fP x * fP y)) - PE.val (nK ρ x y • (f₁ x * f₁ y))) ≤ 2 * ε := fun x =>
      calc ∑ y, (PE.val (nK ρ x y • (fP x * fP y)) - PE.val (nK ρ x y • (f₁ x * f₁ y)))
          = ∑ y, nK ρ x y * PE.val (fP x * fP y - f₁ x * f₁ y) := sCg fun y _ => by rw [PE.mSm, PE.mSm, PE.mSb]; ring
        _ ≤ ∑ y, nK ρ x y * (2 * ε) := sLe fun y _ => mlL (hsub_pt x y) (nKnn (by linarith) hρ1.le x y)
        _ = 2 * ε := by rw [← sMul, nK1, one_mul]
    have hsum_rows : (∑ x : BN n,
        (PE.val (∑ y : BN n, nK ρ x y • (fP x * fP y)) - PE.val (∑ y : BN n, nK ρ x y • (f₁ x * f₁ y)))) ≤
        ∑ _ : BN n, (2 * ε) :=
      sLe fun x _ => by rw [PE.mFS, PE.mFS, ← sSub]; exact hrow x
    have hsum_rows' : (∑ x : BN n,
        (PE.val (∑ y : BN n, nK ρ x y • (fP x * fP y)) - PE.val (∑ y : BN n, nK ρ x y • (f₁ x * f₁ y)))) ≤
        (2 : ℝ) ^ n * (2 * ε) := hsum_rows.trans_eq (by simp [cardB n])
    unfold ecP; rw [PE.mSm, PE.mSm, PE.mFS, PE.mFS, ← mul_sub, ← sSub]
    exact (mlL hsum_rows' (by psv)).trans_eq (by field_simp [(by psv : (2 : ℝ) ^ n ≠ 0)])
  have hl2_f1_le_one : PE.val (∑ s : BN n, F1_c s ^ 2) ≤ 1 := by
    refine peBxSqU hPE (by omega) f₁ F1_c (mpF fun f => ?_) (fun x => (hf1_box x).2) fun x =>
      ⟨fun y => if y = x then 2 - ε else 0, fun y => if y = x then 1 + ε else 0,
      fun y => ⟨by dsimp; split_ifs <;> linarith, by dsimp; split_ifs <;> linarith⟩,
      by dsimp [f₁]; rw [sumEqU x _ (fun _ hy => by simp [hy]), sumEqU x _ (fun _ hy => by simp [hy])]
         simp only [↓reduceIte]; mpR⟩
    let g := fun x => (1 - 2 * ε) * f x + ε; simp only [map_sum, map_pow, ebP, smC, map_mul, eC]
    rw [show ∑ s, ME f (F1_c s) ^ 2 = l2Sq (fC g) from
        (sCg fun s _ => by rw [heval_F1]).trans (Fintype.sum_equiv bTF _ _ fun _ => rfl),
      show ((2 : ℝ) ^ n)⁻¹ * ∑ x, ME f (f₁ x) ^ 2 = eB (fun x => evalPoly (fC g) (bVS x) ^ 2) from by
        unfold expectBool
        exact congrArg _ (sCg fun x _ => by rw [hfl]; exact congrArg (· ^ 2) (fourier_expansion g x).symm),
      ← ePRad (fun v => evalPoly (fC g) v ^ 2), expectProd_evalPoly_sq (E := rademacherEnsemble n) (fun _ => rRVS)]
  have hstab_H_eq : ecP ρ (fun x y => H x * H y) = ∑ s : BN n, (ρ ^ bW s * (γ ^ 2) ^ bW s) • F1_c s ^ 2 :=
    mpF fun f => by
    let g := fun z => (1 - 2 * ε) * f z + ε
    refine (dmnStabEq ρ f (noiseOp γ g) H (fun s => fC (noiseOp γ g) (bTF s)) (fun s => (γ ^ bW s) • F1_c s)
      (fun x => by dsimp [H]; rw [evDmnH])
      (fun s => by dsimp only [g]; simp only [smC, map_mul, eC, heval_F1, fcNoise, boolToFinset_card])
      (by rw [← nsEbc]; unfold noiseStab; exact (Fintype.sum_equiv bTF _ _ fun _ => rfl).symm)).trans ?_
    simp only [map_sum, smC, map_mul, eC, map_pow]
    exact sCg fun s _ => by simp only [mul_pow, ← pow_mul, mul_comm 2]; ring
  have hstab_diff2 : PE.val (ecP ρ (fun x y => f₁ x * f₁ y)) - PE.val (ecP ρ (fun x y => H x * H y)) ≤
      (ρ / (1 - ρ)) * (1 - γ ^ 2) := by
    let R := (ρ / (1 - ρ)) * (1 - γ ^ 2); rw [hstab_f1_eq, hstab_H_eq, ← PE.mSb]
    have hdiff : R • (∑ s : BN n, F1_c s ^ 2) -
        (∑ s, (ρ ^ bW s) • F1_c s ^ 2 - ∑ s, (ρ ^ bW s * (γ ^ 2) ^ bW s) • F1_c s ^ 2) =
        ∑ s : BN n, (R - (ρ ^ bW s - ρ ^ bW s * (γ ^ 2) ^ bW s)) • F1_c s ^ 2 := by
      rw [smSum, ← sSub, ← sSub]; exact sCg fun _ _ => by mpR
    have hnn := PE.nSoS (hdiff ▸ sFS fUn fun s _ =>
      isSoS_smul (sub_nonneg.2 (dmnDamp hρ0 hρ1 hγ0 hγ1 (bW s))) (isSoS_sq (by have := hF1_deg s; omega)))
    rw [PE.mSb, PE.mSm, sub_nonneg] at hnn
    exact hnn.trans (nLr (mNn (div_nonneg hρ0 (by linarith)) (by nlinarith)) hl2_f1_le_one)
  have hH_le_B : PE.val (ecP ρ (fun x y => H x * H y)) ≤ PE.val (ecP ρ (fun x y => b2P ρ ε m (wH x) (wH y))) := by
    let g (idx : ℕ) := ε + (1 - 2 * ε) * ((idx : ℝ) / m); have h12ε : 0 < 1 - 2 * ε := (by linarith)
    have hH_lin : ∀ z, H z = ∑ j ∈ Rn m, g j • bP m j (wH z) := fun z => by
      have hwz : H z = (1 - 2 * ε) • wH z + MC ε := by
        dsimp [wH]; rw [smul_smul, mul_inv_cancel₀ h12ε.ne', one_smul, sub_add_cancel]
      rw [hwz]; dsimp [g]; simp_rw [add_smul, sAdd, ← smSum, sumB1]
      rw [show ∑ j ∈ Rn m, ((1 - 2 * ε) * ((j : ℝ) / m)) • bP m j (wH z) = (1 - 2 * ε) • wH z by
        have hsum := congrArg (((1 - 2 * ε) / m) • ·) (sumBMn m hm1 (wH z))
        rw [smSum] at hsum; simp_rw [smul_smul] at hsum ⊢
        rw [show ∑ j ∈ Rn m, ((1 - 2 * ε) * ((j : ℝ) / m)) • bP m j (wH z) =
            ∑ j ∈ Rn m, ((1 - 2 * ε) / m * (j : ℝ)) • bP m j (wH z) from sCg fun _ _ => by congr 1; ring,
          hsum, show (1 - 2 * ε) / m * (m : ℝ) = 1 - 2 * ε by
            field_simp [Nat.cast_ne_zero.2 (by omega : m ≠ 0)]]]; simp only [smC, mul_one]; ring
    have hpt_le : ∀ x y : BN n, PE.val (H x * H y) ≤ PE.val (b2P ρ ε m (wH x) (wH y)) := fun x y => by
      let B (j k : ℕ) := bP m j (wH x) * bP m k (wH y)
      rw [← sub_nonneg, ← PE.mSb, show H x * H y = ∑ j ∈ Rn m, ∑ k ∈ Rn m, (g j * g k) • B j k by
        rw [hH_lin x, hH_lin y, sMul]; exact sCg fun _ _ => by rw [mSum]; exact sCg fun _ _ => by dsimp [B]; mpR]
      dsimp [b2P]; rw [← sSub, PE.mFS]; refine sNn fun j hj => ?_; rw [← sSub, PE.mFS]; refine sNn fun k hk => ?_
      rw [show gQ ρ (g j) (g k) • B j k - (g j * g k) • B j k =
        (gQ ρ (g j) (g k) - g j * g k) • (B j k * 1 ^ 2) by simp only [one_pow, mul_one]; mpR, PE.mSm]
      have hj_le := mRn hj; have hk_le := mRn hk; have hg_bd := fun idx hi => gI01 hε0 hε12 m idx hm1 hi
      exact mNn (sub_nonneg.2 (gaussianQuadrant_ge_mul_of_nonneg hρ0 hρ1 (hg_bd j hj_le).1 (hg_bd j hj_le).2
        (hg_bd k hk_le).1 (hg_bd k hk_le).2))
        (bPolyBxNN hPE (hwH_box x).1 (hwH_box x).2 (hwH_box y).1 (hwH_box y).2 hj_le hk_le (by simp; omega))
    unfold ecP; rw [PE.mSm, PE.mSm, PE.mFS, PE.mFS]; refine mlL (sLe fun x _ => ?_) (by psv); rw [PE.mFS, PE.mFS]
    exact sLe fun y _ => by rw [PE.mSm, PE.mSm]; exact mlL (hpt_le x y) (nKnn (by linarith) hρ1.le x y)
  linarith only [hstab_diff1, hstab_diff2, hH_le_B]
private lemma dmnReidxP {n : ℕ} (ε γ : ℝ) (P : ℕ → Prop) [DecidablePred P] (i : Fin n) : (∑ s : BN n,
      (if P (bW s) then (if s i then (0 : MB n) else (γ ^ (bW s + 1) * (1 - 2 * ε)) • χP (fUp s i true)) else 0) ^ 2) =
      ∑ t : BN n, (if t i ∧ P (bW t - 1) then (γ ^ 2) ^ bW t * (1 - 2 * ε) ^ 2 else 0) • χP t ^ 2 := by
  have h1 : (∑ s : BN n,
    (if P (bW s) then (if s i then (0 : MB n) else (γ ^ (bW s + 1) * (1 - 2 * ε)) • χP (fUp s i true)) else 0) ^ 2) =
    ∑ s : BN n, (if P (bW s) ∧ s i = false then (γ ^ 2) ^ (bW s + 1) * (1 - 2 * ε) ^ 2 else 0) • χP
    (fUp s i true) ^ 2 := by
    refine sCg fun s _ => ?_; by_cases hp : P (bW s) <;> by_cases hsi : s i; simp [hp, hsi]
    simp only [hp, hsi, ↓reduceIte, Bool.false_eq_true, and_self, smC, mul_pow, ← map_pow];
    rw [← pow_mul, mul_comm (bW s + 1) 2, pow_mul]; all_goals simp [hp]
  rw [h1, sumUpdF2 n i (fun k => (γ ^ 2) ^ k * (1 - 2 * ε) ^ 2) P]
private lemma dmnSumWt {n : ℕ} (f : (BN n) → ℝ) :
    (∑ i : Fin n, ∑ t : BN n, (if t i then f t else 0) • χP t ^ 2) = ∑ t : BN n, ((bW t : ℝ) * f t) • χP t ^ 2 := by
  rw [sCm]; refine sCg fun t _ => ?_; rw [← Finset.sum_smul]; congr 1; unfold boolWt; rw [Nat.cast_sum, sMul];
  exact sCg fun _ _ => by split_ifs <;> simp
private lemma dmnCdPar {n D : ℕ} {ε γ μ τ₀ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hε0 : 0 < ε) (hε12 : ε < 1 / 2)
  (hD : 2 ≤ D)
    {PE : PEp (BN n) D} (hPE : LIp n μ τ₀ D PE) :
    let f₁ : (BN n) → MB n := fun x => (1 - 2 * ε) • fP x + MC ε;
    let H : (BN n) → MB n := fun x => ∑ y : BN n, nK γ x y • f₁ y
    let C_coeff (i : Fin n) (s : BN n) : MB n := if s i then 0 else (γ ^ (bW s + 1) * (1 - 2 * ε)) • χP (fUp s i true)
    (∀ i y, cdP i H y = nPV n 1 (C_coeff i) y) ∧ (∀ i s, (C_coeff i s).totalDegree ≤ 1) ∧ (∀ i,
      ebP (fun y => cdP i H y ^ 2) = ∑ s : BN n, C_coeff i s ^ 2) ∧ (∑ i : Fin n, eCd PE i H 2 ≤ 1 / (1 - γ)) := by
  intro f₁ H C_coeff; have hcd_fourier : ∀ i y, cdP i H y = nPV n 1 (C_coeff i) y := fun i y => mpF fun f => by
    simp only [cdP, smC, map_mul, map_sub, eC]
    rw [show (1 / 2 : ℝ) * (ME f (H (fUp y i false)) - ME f (H (fUp y i true))) = cD i
      (noiseOp γ (fun x => (1 - 2 * ε) * f x + ε)) y by unfold cubeDeriv; dsimp [H]; rw [evDmnH, evDmnH]; ring, cdFcEq]
    unfold noisePolyV evalPoly; rw [map_sum]; have hr : ∀ s : BN n, ME f ((1 ^ bW s * boolChi s y) • C_coeff i s) =
      (if i ∈ bTF s then 0 else fC (noiseOp γ (fun x => (1 - 2 * ε) * f x + ε)) (insert i (bTF s))) *
      monomial (bTF s) (bVS y) := fun s => by
      mpS; rw [one_pow, one_mul, boolChi_eq_monomial]; dsimp [C_coeff]
      by_cases hsi : s i = true; simp [hsi, show i ∈ bTF s by simp [boolToFinset, hsi]]
      have hni : i ∉ bTF s := fun h => hsi (by simp [boolToFinset] at h; exact h)
      have hupd : bTF (fUp s i true) = insert i (bTF s) := by
        ext j; simp only [boolToFinset, Finset.mem_insert]; by_cases hji : j = i <;> simp [hji]
      rw [Bool.eq_false_iff.2 hsi, fcNoise, fcAff];
      simp only [Finset.insert_ne_empty, ↓reduceIte, add_zero, hni, Bool.false_eq_true, smC, map_mul, eC,
        eval_fourierIndPoly, hupd, Finset.card_insert_of_notMem hni, boolToFinset_card]; ring
    rw [sCg fun s _ => hr s]; exact (Fintype.sum_equiv bTF _ _ fun _ => rfl).symm
  have hC_deg : ∀ i s, (C_coeff i s).totalDegree ≤ 1 := fun i s => by
    dsimp [C_coeff]; by_cases hsi : s i <;> simp [hsi]; exact (tdSm _ _).trans (tdFI _)
  have hparseval_cd : ∀ i, ebP (fun y => cdP i H y ^ 2) = ∑ s, C_coeff i s ^ 2 := fun i => by
    simp_rw [hcd_fourier i]; exact ebNP1Sq n (C_coeff i)
  have hreidx_C : ∀ i : Fin n, ∑ s : BN n, C_coeff i s ^ 2 = ∑ t : BN n,
    (if t i then (γ ^ 2) ^ bW t * (1 - 2 * ε) ^ 2 else 0) • χP t ^ 2 := fun i => by
    rw [show (∑ s, C_coeff i s ^ 2) = ∑ s, (if True then C_coeff i s else 0) ^ 2 from sCg fun _ _ => by simp,
      dmnReidxP ε γ (fun _ => True) i]; exact sCg fun t _ => by simp
  have hsum_cd2 : ∑ i : Fin n, eCd PE i H 2 ≤ 1 / (1 - γ) := by
    dsimp only [eCd]; rw [← PE.mFS, show ∑ i : Fin n, ebP (fun y => cdP i H y ^ 2) = ∑ t : BN n,
      ((bW t : ℝ) * ((γ ^ 2) ^ bW t * (1 - 2 * ε) ^ 2)) • χP t ^ 2 by
        simp_rw [hparseval_cd, hreidx_C]; exact dmnSumWt _, PE.mFS]
    have h1 : ∑ t : BN n, PE.val (((bW t : ℝ) * ((γ ^ 2) ^ bW t * (1 - 2 * ε) ^ 2)) • χP t ^ 2) ≤ ∑ t : BN n,
      (1 / (1 - γ)) * PE.val (χP t ^ 2) := sLe fun t _ => by
      rw [PE.mSm]; refine mlR ?_ (PE.nSoS (isSoS_sq (by have := tdFI t; omega))); rw [← mul_assoc];
      exact (nLr (by psv) (by nlinarith : (1 - 2 * ε) ^ 2 ≤ 1)).trans
        ((mlL (pow_le_pow_left₀ (sqNn γ) (by nlinarith) (bW t)) (Nat.cast_nonneg _)).trans (mpwInv1 hγ0 hγ1 _))
    rw [← mSum] at h1;
    exact h1.trans ((mlL (by rw [← PE.mFS]; exact peFSq1 hPE hD) (div_nonneg zero_le_one (sub_pos.2 hγ1).le)).trans_eq
      (mul_one _))
  exact ⟨hcd_fourier, hC_deg, hparseval_cd, hsum_cd2⟩
private lemma dmnCd4 {n D k : ℕ} {ε γ μ τ₀ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hε0 : 0 < ε) (hε12 : ε < 1 / 2)
    (hD : 4 ≤ D) (hτ0 : 0 ≤ τ₀) {PE : PEp (BN n) D} (hPE : LIp n μ τ₀ D PE) :
    let f₁ : (BN n) → MB n := fun x => (1 - 2 * ε) • fP x + MC ε;
    let H : (BN n) → MB n := fun x => ∑ y : BN n, nK γ x y • f₁ y
    ∑ i : Fin n, eCd PE i H 4 ≤ 4 * (3 : ℝ) ^ (2 * k) * τ₀ * (1 / (1 - γ)) + 4 * γ ^ k * (1 / (1 - γ)) := by
  intro f₁ H; let C_c (i : Fin n) (s : BN n) := if s i then 0 else (γ ^ (bW s + 1) * (1 - 2 * ε)) • χP (fUp s i true)
  let W (s : BN n) : ℝ := (γ ^ 2) ^ bW s * (1 - 2 * ε) ^ 2;
  obtain ⟨hcd_fourier, hC_deg, hparseval_cd, hsum_cd2⟩ := dmnCdPar hγ0 hγ1 hε0 hε12 (by omega) hPE
  have hH_box := (dmnHBx (n := n) hε0 hε12 hγ0 hγ1.le).2; have hparseval_F := peFSq1 hPE (by omega)
  let L_c (i : Fin n) (s : BN n) := if bW s < k then C_c i s else 0;
  let Hi_c (i : Fin n) (s : BN n) := if bW s < k then 0 else C_c i s
  have hL_deg : ∀ i s, (L_c i s).totalDegree ≤ 1 := fun i s => by dsimp [L_c]; split_ifs; exact hC_deg i s; simp
  have hHi_deg : ∀ i s, (Hi_c i s).totalDegree ≤ 1 := fun i s => by dsimp [Hi_c]; split_ifs; simp; exact hC_deg i s
  let Lp (i : Fin n) := nPV n 1 (L_c i); let Hp (i : Fin n) := nPV n 1 (Hi_c i);
  let EL (i : Fin n) := PE.val (ebP (fun y => Lp i y ^ 4)); let EH (i : Fin n) := PE.val (ebP (fun y => Hp i y ^ 2))
  have hpow4_pt : ∀ i y, PE.val (cdP i H y ^ 4) ≤ 4 * PE.val (Lp i y ^ 4) + 4 * PE.val (Hp i y ^ 2) := fun i y => by
    let u := Lp i y; let v := Hp i y; have hv_deg : v.totalDegree ≤ 1 := totalDegree_noisePolyV_le n 1 (hHi_deg i) y
    have hcd_split : cdP i H y = u + v := by
      rw [hcd_fourier i y]; dsimp [u, v, Lp, Hp]; unfold noisePolyV; rw [← sAdd];
      exact sCg fun s _ => by rw [← smul_add]; congr 1; dsimp [L_c, Hi_c, C_c]; by_cases h : bW s < k <;> simp [h]
    have hcube_val :=
      PE.nSoS (isSoS_mono hD (dmn16_sos_cube_degree_le_bound u v 1 (totalDegree_noisePolyV_le n 1 (hL_deg i) y) hv_deg))
    have hcd_half : Bx (MC (1 / 2 : ℝ) + cdP i H y) ∧ Bx (MC (1 / 2 : ℝ) - cdP i H y) :=
      ⟨(show MC (1 / 2 : ℝ) + cdP i H y = (1 / 2 : ℝ) • (H (fUp y i false) + (1 - H (fUp y i true))) by
        unfold cdP; mpR) ▸ bxMid (hH_box _).1 (hH_box _).2,
       (show MC (1 / 2 : ℝ) - cdP i H y = (1 / 2 : ℝ) • ((1 - H (fUp y i false)) + H
         (fUp y i true)) by unfold cdP; mpR) ▸ bxMid (hH_box _).2 (hH_box _).1⟩
    have hsq_bd := bxHd2NN hPE hcd_half.1 hcd_half.2 [] (fun _ h => by simp at h) v (by simp; omega)
    simp only [List.prod_nil, one_mul] at hsq_bd;
    simp_rw [← hcd_split, ← Nat.cast_smul_eq_nsmul ℝ, PE.mSb, PE.mAd, PE.mSm, Nat.cast_ofNat] at hcube_val; linarith
  have hL4_sum : ∀ i : Fin n, EL i ≤ (3 : ℝ) ^ (2 * k) * τ₀ * eCd PE i H 2 := fun i => by
    have hbb := dmn16_sos_bonami_beckner_deg_le n k 1 (L_c i) (hL_deg i)
    rw [show (fun s : BN n => if bW s ≤ k then L_c i s else 0) = L_c i from funext fun s =>
      by dsimp [L_c]; split_ifs <;> first | rfl | omega,
      show (∑ s : BN n, if bW s ≤ k then L_c i s ^ 2 else 0) = ∑ s, L_c i s ^ 2 from sCg fun s _ => by
        dsimp [L_c]; split_ifs <;> first | rfl | simp | omega] at hbb
    have hbb_val := PE.nSoS (isSoS_mono hD hbb); rw [PE.mSb, PE.mSm, sub_nonneg] at hbb_val
    let T := ∑ s : BN n, L_c i s ^ 2; let w_t (t : BN n) : ℝ := if t i ∧ bW t - 1 < k then W t else 0
    have hT_rew : T = ∑ t : BN n, w_t t • χP t ^ 2 := by
      rw [show T = ∑ s, (if bW s < k then C_c i s else 0) ^ 2 from rfl, dmnReidxP ε γ (· < k) i]
    have hw_01 : ∀ t, 0 ≤ w_t t ∧ w_t t ≤ 1 := fun t => by
      dsimp [w_t, W]; split_ifs;
      exact ⟨by psv, (nLl (sqNn _) (pow_le_one₀ (sqNn γ) (by nlinarith))).trans (by nlinarith)⟩;
      exact ⟨le_rfl, zero_le_one⟩
    have hT_tau : 0 ≤ PE.val (T * (MC τ₀ - iIP i)) := by
      rw [hT_rew, sMul, PE.mFS]; exact sNn fun t _ => by
        rw [smul_mul_assoc, PE.mSm]; exact mNn (hw_01 t).1 (hPE.low_inf_sos i _ (by have := tdFI t; omega))
    have hT_inf : 0 ≤ PE.val (T * (iIP i - T)) := by
      let u_t (t : BN n) : ℝ := if t i then (if bW t - 1 < k then 1 - W t else 1) else 0
      rw [show iIP i - T = ∑ t : BN n, u_t t • χP t ^ 2 from by
          unfold infIndPoly; rw [hT_rew, ← sSub]; exact sCg fun t _ => by
            dsimp [u_t, w_t]; by_cases hti : t i <;> by_cases hkt : bW t - 1 < k <;> simp [hti, hkt, smC];
            ring, hT_rew, sMul]
      refine PE.nSoS (sFS fUn fun s _ => ?_); rw [mSum]; refine sFS fUn fun t _ => ?_
      rw [show w_t s • χP s ^ 2 * (u_t t • χP t ^ 2) = (w_t s * u_t t) • (χP s * χP t) ^ 2 by mpR]
      have hu0 : 0 ≤ u_t t := by
        dsimp [u_t, W]; split_ifs
        { exact sub_nonneg.2 ((nLl (sqNn _) (pow_le_one₀ (sqNn γ) (by nlinarith))).trans (by nlinarith)) }
        { exact zero_le_one }; { exact le_rfl }
      exact isSoS_smul (mNn (hw_01 s).1 hu0) (isSoS_sq (by
        have := (tdM (χP s) (χP t)).trans (nAL (tdFI s) (tdFI t)); omega))
    have hT_le_cd2 : PE.val T ≤ eCd PE i H 2 := by
      dsimp only [eCd]; rw [hparseval_cd i, ← sub_nonneg, ← PE.mSb, show ∑ s, C_c i s ^ 2 - T = ∑ s,
        Hi_c i s ^ 2 from by dsimp [T, L_c, Hi_c]; rw [← sSub]; exact sCg fun _ _ => by split_ifs <;> ring]
      exact PE.nSoS (sFS fUn fun s _ => isSoS_sq (by have := hHi_deg i s; omega))
    have hsum := adNn hT_tau hT_inf;
    rw [← PE.mAd, show T * (MC τ₀ - iIP i) + T * (iIP i - T) = τ₀ • T - T ^ 2 by mpR, PE.mSb, PE.mSm,
      sub_nonneg] at hsum
    dsimp [EL, Lp];
    rw [show ebP (fun y => nPV n 1 (L_c i) y ^ 4) = (2⁻¹ ^ n : ℝ) • ∑ x, nPV n 1 (L_c i) x ^ 4 by
        unfold ebP; rw [inv_pow]];
        exact hbb_val.trans ((mlL (hsum.trans (mlL hT_le_cd2 hτ0)) (by psv)).trans_eq (by ring))
  have hHigh2_sum : ∑ i : Fin n, EH i ≤ γ ^ k * (1 / (1 - γ)) := by
    let hiW (t : BN n) : ℝ := if k < bW t then W t else 0
    have heq_Hi : ∑ i : Fin n, ebP (fun y => Hp i y ^ 2) = ∑ t : BN n, ((bW t : ℝ) * hiW t) • χP t ^ 2 := by
      dsimp only [Hp]; simp_rw [fun i => ebNP1Sq n (Hi_c i), show ∀ i : Fin n, ∑ s, Hi_c i s ^ 2 = ∑ t : BN n,
        (if t i then hiW t else 0) • χP t ^ 2 from fun i => by
        rw [show (∑ s, Hi_c i s ^ 2) = ∑ s, (if ¬(bW s < k) then C_c i s else 0) ^ 2 from sCg fun s _ =>
          by dsimp [Hi_c]; by_cases h : bW s < k <;> simp [h], dmnReidxP ε γ (fun d => ¬ d < k) i]
        refine sCg fun t _ => ?_; by_cases hti : t i
        · have hw1 : 0 < bW t := Nat.lt_of_lt_of_le (by simp [hti]) (Finset.single_le_sum (f := fun j => if t j then 1
          else 0) (fun _ _ => Nat.zero_le _) (mUn i))
          dsimp [hiW, W]; simp [hti, show bW t - 1 < k ↔ ¬(k < bW t) by omega]
        · simp [hti]]; exact dmnSumWt _
    have hF1 : ∑ t : BN n, PE.val (((bW t : ℝ) * hiW t) • χP t ^ 2) ≤ ∑ t : BN n,
      (γ ^ k * (1 / (1 - γ))) * PE.val (χP t ^ 2) := sLe fun t _ => by
      rw [PE.mSm]; refine mlR ?_ (PE.nSoS (isSoS_sq (by have := tdFI t; omega))); dsimp [hiW, W]; split_ifs with hkt
      · calc (bW t : ℝ) * ((γ ^ 2) ^ bW t * (1 - 2 * ε) ^ 2) ≤ (bW t : ℝ) * (γ ^ 2) ^ bW t := mlL (nLr (by psv) (by
          nlinarith)) (Nat.cast_nonneg _)
          _ = γ ^ bW t * ((bW t : ℝ) * γ ^ bW t) := by rw [← pow_mul, mul_comm 2, pow_mul, sq]; ring
          _ ≤ γ ^ k * (1 / (1 - γ)) :=
            mLM (pow_le_pow_of_le_one hγ0 hγ1.le hkt.le) (mpwInv1 hγ0 hγ1 _) (by psv) (by psv)
      { simp; psv }
    rw [← PE.mFS, ← mSum] at hF1; dsimp [EH]; rw [← PE.mFS, heq_Hi];
    exact hF1.trans ((mlL (by rw [← PE.mFS]; exact hparseval_F) (by psv)).trans_eq (mul_one _))
  have hs1_i : ∀ i : Fin n, eCd PE i H 4 ≤ 4 * EL i + 4 * EH i := fun i => by
    dsimp only [eCd]; unfold ebP; rw [PE.mSm, PE.mFS]; exact (mlL (sLe fun y _ => hpow4_pt i y) (by psv)).trans_eq (by
      dsimp [EL, EH]; unfold ebP; simp only [sAdd, ← mSum, PE.mSm, PE.mFS]; ring)
  have hs1 : ∑ i : Fin n, eCd PE i H 4 ≤ 4 * ∑ i, EL i + 4 * ∑ i, EH i :=
    (sLe fun i _ => hs1_i i).trans_eq (by simp only [sAdd, ← mSum])
  have hsL := ((sLe fun i _ => hL4_sum i).trans_eq (by rw [← mSum])).trans (mlL hsum_cd2 (by psv));
  rw [mul_assoc] at hsL; nlinarith
private lemma dmnWhCd {n D m : ℕ} {ρ ε γ μ τ₀ : ℝ} (hρ : |ρ| < 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hε12 : ε < 1 / 2)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hm1 : 1 ≤ m) (hD4 : 4 ≤ D) (hmD : 2 * m ≤ D)
    {PE : PEp (BN n) D} (hPE : LIp n μ τ₀ D PE) :
    let f₁ : (BN n) → MB n := fun x => (1 - 2 * ε) • fP x + MC ε
    let H : (BN n) → MB n := fun x => ∑ y : BN n, nK γ x y • f₁ y
    let wH : (BN n) → MB n := fun x => (1 - 2 * ε)⁻¹ • (H x - MC ε)
    PE.val (b2P ρ ε m (ebP wH) (ebP wH)) ≤ gQ ρ μ μ + 4 / rSq m + 4 * ε ∧
      (∀ i, eCd PE i wH 2 ≤ 4 * eCd PE i H 2) ∧ (∀ i, eCd PE i wH 4 ≤ 16 * eCd PE i H 4) := by
  intro f₁ H wH; have h12ε : 0 < 1 - 2 * ε := (by linarith); have hH_box := (dmnHBx (n := n) hε0 hε12 hγ0 hγ1).2
  have hwH_avg : ebP wH = eIP n := by
    have hH_avg : ebP H = ebP f₁ := mpF fun f => by
      dsimp [ebP, H]; simp only [smC, map_mul, map_sum, eC]; rw [sCm]
      exact congrArg _ (sCg fun _ _ => by rw [← sMul, sumNKSym, one_mul])
    have hf1_avg : ebP f₁ = (1 - 2 * ε) • eIP n + MC ε := mpF fun f => by
      unfold ebP expectIndPoly f₁; simp only [smC, map_add, map_mul, map_sum, map_pow, map_ofNat, eC, sAdd, ← mSum,
        Finset.sum_const, Finset.card_univ, cardB n, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      field_simp [(by psv : (2 : ℝ) ^ n ≠ 0)]
    refine mpF fun f => ?_; have hh := (congrArg (ME f) hH_avg).trans (congrArg (ME f) hf1_avg)
    have h2n : (2 : ℝ) ^ n ≠ 0 := (by psv)
    dsimp [wH, ebP] at hh ⊢; simp only [smC, map_mul, map_sub, map_add, map_sum, eC] at hh ⊢
    rw [← mSum, sSub, Finset.sum_const, Finset.card_univ, cardB n, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
      show ∑ x : BN n, ME f (H x) = (2 : ℝ) ^ n * ((1 - 2 * ε) * ME f (eIP n) + ε) by rw [← hh]; field_simp [h2n]]
    field_simp [h2n, h12ε.ne']; ring
  have hmean_val : PE.val (b2P ρ ε m (ebP wH) (ebP wH)) ≤ gQ ρ μ μ + 4 / rSq m + 4 * ε := by
    rw [hwH_avg]; let E := eIP n; have hdeg_ex : E.totalDegree ≤ 1 := by
      dsimp [E]; unfold expectIndPoly fIndPoly; exact (tdSm _ _).trans (tdFS fun x _ => tdX1 x)
    let g (i : ℕ) := ε + (1 - 2 * ε) * ((i : ℝ) / m); let b (i : ℕ) (t : ℝ) := (nCh m i : ℝ) * t ^ i * (1 - t) ^ (m - i)
    have hconst_b : PE.val (b2P ρ ε m E E) = ∑ j ∈ Rn m, ∑ k ∈ Rn m, gQ ρ (g j) (g k) * b j μ * b k μ := by
      unfold b2P bernsteinPoly; rw [PE.mFS]; refine sCg fun j hj => ?_
      rw [PE.mFS]; refine sCg fun k hk => ?_; rw [PE.mSm]; have hj_le := mRn hj; have hk_le := mRn hk
      rw [show ((nCh m j : ℝ) • (E ^ j * (1 - E) ^ (m - j))) * ((nCh m k : ℝ) • (E ^ k * (1 - E) ^ (m - k))) =
          ((nCh m j : ℝ) * (nCh m k : ℝ)) • (1 * E ^ (j + k) * (1 - E) ^ (m - j + (m - k))) by mpR,
        PE.mSm, pePowBx hdeg_ex hPE.mean_eq ((j + k) + (m - j + (m - k))) (j + k) (m - j + (m - k)) rfl 1
          (by simp; omega), PE.map_one, mul_one, pow_add μ j k, pow_add (1 - μ) (m - j) (m - k)]
      dsimp [g, b]; ring
    rw [hconst_b]; let μ₁ : ℝ := ε + (1 - 2 * ε) * μ
    have hμ1' : ε ≤ μ₁ ∧ μ₁ ≤ 1 - ε := ⟨by dsimp [μ₁]; nlinarith, by dsimp [μ₁]; nlinarith⟩
    have hbern := bApp2d hρ hε0 hε12 m hm1 μ₁ μ₁ hμ1' hμ1'
    rw [show (μ₁ - ε) / (1 - 2 * ε) = μ by
      dsimp [μ₁]; rw [add_sub_cancel_left, mul_div_cancel_left₀ _ h12ε.ne']] at hbern
    have hlip := gQLj hρ (by linarith : 0 ≤ μ₁) (by linarith : μ₁ ≤ 1) hμ0 hμ1
      (by linarith : 0 ≤ μ₁) (by linarith : μ₁ ≤ 1) hμ0 hμ1
    have hμ_gap : |μ₁ - μ| ≤ 2 * ε := ((show |μ₁ - μ| = ε * |1 - 2 * μ| by
        rw [show μ₁ - μ = ε * (1 - 2 * μ) by dsimp [μ₁]; ring, abs_mul, aOn hε0.le]).trans_le
      (mlL (abs_le.2 ⟨by linarith, by linarith⟩ : |1 - 2 * μ| ≤ 1) hε0.le)).trans (by linarith)
    linarith [(abs_le.1 hbern).2, (abs_le.1 hlip).2, hμ_gap]
  have hcd_wH : ∀ i y, cdP i wH y = (1 - 2 * ε)⁻¹ • cdP i H y := fun i y => by unfold cdP wH; mpR
  have hcd_deg : ∀ i y, (cdP i H y).totalDegree ≤ 1 := fun i y => by
    unfold cdP; exact (tdSm _ _).trans ((tdS _ _).trans (max_le (bxDeg (hH_box _).1) (bxDeg (hH_box _).1)))
  have hsc : ∀ (i : Fin n) (p : ℕ), ebP (fun y => cdP i wH y ^ p) = ((1 - 2 * ε)⁻¹ ^ p) • ebP (fun y =>
    cdP i H y ^ p) :=
    fun i p => by
    unfold ebP; rw [smul_comm ((1 - 2 * ε)⁻¹ ^ p) ((2 : ℝ) ^ n)⁻¹]; congr 1; rw [smSum]
    exact sCg fun y _ => by dsimp only; rw [hcd_wH]; simp only [smC, mul_pow, ← map_pow]
  have hi : (1 - 2 * ε)⁻¹ ≤ 2 := (inv_le_comm₀ h12ε (by norm_num)).2 (by linarith)
  have hsc_le : ∀ (i : Fin n) (p : ℕ) (B : ℝ), (1 - 2 * ε)⁻¹ ^ p ≤ B →
      (∀ y, 2 * (cdP i H y ^ (p / 2)).totalDegree ≤ D) → (∀ y, cdP i H y ^ p = (cdP i H y ^ (p / 2)) ^ 2) →
      eCd PE i wH p ≤ B * eCd PE i H p := fun i p B hB hd hp2 => by
    have hnn : 0 ≤ eCd PE i H p := by
      dsimp only [eCd]; unfold ebP; rw [PE.mSm, PE.mFS]
      exact mNn (by psv) (sNn fun y _ => by rw [hp2 y]; exact PE.nSoS (isSoS_sq (hd y)))
    dsimp only [eCd]; rw [hsc i p, PE.mSm]; exact mlR hB hnn
  refine ⟨hmean_val, fun i => hsc_le i 2 4 (by nlinarith [inv_nonneg.2 h12ε.le])
    (fun y => by dsimp; have := (tdP (cdP i H y) 1).trans (by simpa using hcd_deg i y); omega) (fun _ => by ring),
    fun i => hsc_le i 4 16 ((pow_le_pow_left₀ (inv_nonneg.2 h12ε.le) hi 4).trans_eq (by norm_num))
      (fun y => by dsimp; have := (tdP (cdP i H y) 2).trans (nmL 2 (hcd_deg i y)); omega) (fun _ => by ring)⟩
private theorem dmnCert {ρ η : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hη : 0 < η) :
    ∃ (D : ℕ) (τ₀ : ℝ), 0 < τ₀ ∧ D ≤ 2 ^ 48 * (Nat.ceil (1 / η) + Nat.ceil (1 / (1 - ρ)) + 2) ^ 9 ∧
      ∀ (n : ℕ) (μ : ℝ), 0 ≤ μ → μ ≤ 1 → ∀ (PE : PEp (BN n) D),
        LIp n μ τ₀ D PE → PE.val (noiseStabIndPoly ρ) ≤ gQ ρ μ μ + η := by
  have hρ : |ρ| < 1 := abs_lt.2 ⟨by linarith, hρ1⟩; let ε : ℝ := min (1 / 4) (η / 32)
  have hε0 : 0 < ε := lt_min (by norm_num) (by linarith); have hε1 : ε ≤ 1 / 4 := min_le_left _ _
  have hε12 : ε < 1 / 2 := (by linarith);
  have hεη : 6 * ε ≤ η / 4 := (by have := min_le_right (1 / 4 : ℝ) (η / 32); linarith)
  let α : ℝ := min (1 / 2) ((η / 4) * (1 - ρ) / (ρ + 1))
  have h1α : 0 < 1 - α := (by have : α ≤ 1 / 2 := min_le_left _ _; linarith)
  let γ := rSq (1 - α); have hγ0 : 0 < γ := Real.sqrt_pos.2 h1α; have hγsq : γ ^ 2 = 1 - α := rSq2 h1α.le
  have hγ1 : γ < 1 := by
    have : 0 < α := lt_min (by norm_num) (div_pos (mul_pos (by linarith) (by linarith)) (by linarith))
    nlinarith [hγ0, hγsq]
  let C_γ := 1 / (1 - γ); have hC_γ0 : 0 < C_γ := div_pos zero_lt_one (by linarith)
  have hρ_stab : (ρ / (1 - ρ)) * (1 - γ ^ 2) ≤ η / 4 := by
    rw [hγsq, show 1 - (1 - α) = α by ring]
    refine (mlL (min_le_right _ _) (div_nonneg hρ0 (sub_pos.2 hρ1).le)).trans ?_
    rw [show (ρ / (1 - ρ)) * ((η / 4) * (1 - ρ) / (ρ + 1)) = (η / 4) * (ρ / (ρ + 1)) by
      field_simp [(sub_pos.2 hρ1).ne', (show 0 < ρ + 1 by linarith).ne']]
    exact nLr (by linarith) ((div_le_one (by linarith)).2 (by linarith))
  let L := bHL ρ ε; have hL0 : 0 ≤ L := bHLnn hρ hε0
  let m : ℕ := max 4 (Nat.ceil (36 * L * (8 * C_γ) * (12 / η) + (256 / η ^ 2) + 4))
  have hm4 : 4 ≤ m := le_max_left _ _; have hm1 : 1 ≤ m := (by omega); let D : ℕ := 2 * m + 4
  obtain ⟨K4, hK4, hind_sos⟩ := dBorSoS hρ0 hρ1 hε0 hε12 m hm4
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos (by linarith : 0 < η / 12) (by psv : 0 < 128 * (K4 + 1) * C_γ)) hγ1
  let τ₀ := (η / 12) / (128 * (K4 + 1) * (3 : ℝ) ^ (2 * k) * C_γ)
  refine ⟨D, τ₀, by psv, dmnDegB hρ0 hρ1 hη, fun n μ hμ0 hμ1 PE hPE => ?_⟩
  let f₁ := fun x : BN n => (1 - 2 * ε) • fP x + MC ε
  let H := fun x : BN n => ∑ y : BN n, nK γ x y • f₁ y; let wH := fun x : BN n => (1 - 2 * ε)⁻¹ • (H x - MC ε)
  have hstab := dmnStabHB hρ0 hρ1 hε0 hε12 hγ0.le hγ1.le hm1 (by omega) hPE
  have hborell := hind_sos n D μ τ₀ PE hPE (by omega) n wH wH
    (dmnHBx (n := n) hε0 hε12 hγ0.le hγ1.le).1 (dmnHBx (n := n) hε0 hε12 hγ0.le hγ1.le).1
  obtain ⟨_, _, _, hsum_cd2⟩ := dmnCdPar hγ0.le hγ1 hε0 hε12 (by omega) hPE
  have hsum_cd4 := dmnCd4 (k := k) hγ0.le hγ1 hε0 hε12 (by omega) (by psv : 0 ≤ τ₀) hPE
  obtain ⟨hmean_val, hw_cd2, hw_cd4⟩ := dmnWhCd hρ hε0 hε1 hε12 hγ0.le hγ1.le hμ0 hμ1 hm1 (by omega) (by omega) hPE
  have hm_ceil : 36 * L * (8 * C_γ) * (12 / η) + (256 / η ^ 2) + 4 ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 4 _)
  have hδ_term : (36 * L / (m : ℝ)) * ∑ i : Fin n, (eCd PE i wH 2 + eCd PE i wH 2) ≤ η / 12 := by
    have h1 : (36 * L / (m : ℝ)) * (8 * C_γ) ≤ η / 12 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (Nat.cast_pos.2 hm1)]
      have hmul := mlR (by linarith [show (0 : ℝ) ≤ 256 / η ^ 2 by psv] : 36 * L * (8 * C_γ) * (12 / η) ≤ m)
        (by psv : 0 ≤ η / 12)
      rw [show 36 * L * (8 * C_γ) * (12 / η) * (η / 12) = 36 * L * (8 * C_γ) by field_simp [hη.ne']] at hmul; linarith
    have hcd2 : ∑ i : Fin n, (eCd PE i wH 2 + eCd PE i wH 2) ≤ 8 * C_γ :=
      ((sLe fun i _ => aLA (hw_cd2 i) (hw_cd2 i)).trans_eq
        (by simp_rw [← two_mul, ← mul_assoc, ← mSum]; norm_num)).trans (mlL hsum_cd2 (by norm_num : (0 : ℝ) ≤ 8))
    exact (mlL hcd2 (div_nonneg (mNn (by norm_num) hL0) (Nat.cast_nonneg _))).trans h1
  have hK4_term : K4 * ∑ i : Fin n, (eCd PE i wH 4 + eCd PE i wH 4) ≤ η / 6 := by
    have hsum : ∑ i : Fin n, (eCd PE i wH 4 + eCd PE i wH 4) ≤ 128 * (3 : ℝ) ^ (2 * k) * τ₀ * C_γ + 128 * γ ^ k * C_γ :=
      (((sLe fun i _ => aLA (hw_cd4 i) (hw_cd4 i)).trans_eq
        (by simp_rw [← two_mul, ← mul_assoc, ← mSum]; norm_num)).trans
        (mlL hsum_cd4 (by norm_num : (0 : ℝ) ≤ 32))).trans_eq (by dsimp [C_γ]; ring)
    have hτ_bd : K4 * (128 * (3 : ℝ) ^ (2 * k) * τ₀ * C_γ) ≤ η / 12 := by
      dsimp [τ₀]; refine (mlR (by linarith : K4 ≤ K4 + 1) (by psv)).trans_eq ?_
      field_simp [(by psv : 0 < K4 + 1).ne', hC_γ0.ne']
    have hk_bd : K4 * (128 * γ ^ k * C_γ) ≤ η / 12 := by
      have hlt := mul_lt_mul_of_pos_left hk (by psv : 0 < 128 * (K4 + 1) * C_γ); rw [mul_div_cancel₀ _ (by psv)] at hlt
      linarith [show K4 * (128 * γ ^ k * C_γ) ≤ 128 * (K4 + 1) * C_γ * γ ^ k by
        nlinarith [hK4, hC_γ0, pow_nonneg hγ0.le k]]
    have h1 := mlL hsum hK4; rw [mul_add] at h1; linarith [h1, hτ_bd, hk_bd]
  have h4m : 4 / rSq m ≤ η / 4 := by
    have hsq : 16 / η ≤ rSq m := (Real.sqrt_sq (by psv : 0 ≤ 16 / η)).symm ▸
      Real.sqrt_le_sqrt (by rw [div_pow]; norm_num; linarith [show (0 : ℝ) ≤ 36 * L * (8 * C_γ) * (12 / η) by psv])
    rw [div_le_div_iff₀ (Real.sqrt_pos.2 (Nat.cast_pos.2 hm1)) (by norm_num)]
    linarith [mlL hsq hη.le, show η * (16 / η) = 16 by field_simp [hη.ne']]
  rw [show bHL ρ ε = L from rfl] at hborell
  linarith only [hstab, hρ_stab, hborell, hmean_val, hδ_term, hK4_term, h4m, hεη]
/-- **`DMN '16` `O(poly(1/η, 1/(1-ρ)))`-Degree SoS MIS Certificate** for every `IsBoolCubeLowInfPE`. -/
theorem dmn16_sos_majority_is_stablest_certificate {ρ μ η : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hη : 0 < η) : ∃ (D : ℕ) (τ₀ : ℝ), 0 < τ₀ ∧
      D ≤ 2 ^ 48 * (Nat.ceil (1 / η) + Nat.ceil (1 / (1 - ρ)) + 2) ^ 9 ∧
      ∀ (n : ℕ) (PE : PseudoExpectation (Fin n → Bool) D), IsBoolCubeLowInfPE n μ τ₀ D PE →
        PE.val (noiseStabIndPoly ρ) ≤ gaussianQuadrant ρ μ μ + η := by
  obtain ⟨D, τ₀, hτ0, hD, h⟩ := dmnCert hρ0 hρ1 hη; exact ⟨D, τ₀, hτ0, hD, fun n PE => h n μ hμ0 hμ1 PE⟩
/-- **`DMN '16` Inductive Discrete MIS** (`0` continuous invariance) via `evalPE D f`. -/
theorem dmn16_discrete_majority_is_stablest {ρ η : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hη : 0 < η) :
    ∃ τ₀ > 0, ∀ (n : ℕ) (f : (Fin n → Bool) → ℝ), (∀ x, 0 ≤ f x ∧ f x ≤ 1) → (∀ i : Fin n,
        infCoord (fourierCoeff f) i ≤ τ₀) → noiseStab ρ f ≤ gaussianQuadrant ρ (expectBool f) (expectBool f) + η := by
  obtain ⟨D, τ₀, hτ0, _, h⟩ := dmnCert hρ0 hρ1 hη; refine ⟨τ₀, hτ0, fun n f hf hinf => ?_⟩
  have hμ0 : 0 ≤ eB f := mNn (by psv) (sNn fun x _ => (hf x).1); have hμ1 : eB f ≤ 1 := by
    unfold expectBool; exact (mlL (sLe fun x _ => (hf x).2 : ∑ x : BN n, f x ≤ ∑ _x : BN n,
      (1 : ℝ)) (by psv)).trans_eq (by simp [Fintype.card_bool, Fintype.card_fin])
  simpa [PseudoExpectation.evalPE, eval_noiseStabIndPoly] using h n (eB f) hμ0 hμ1 (PseudoExpectation.evalPE D f)
    (evalPE_isBoolCubeLowInfPE D hf rfl hinf)
end DMN16DiscreteSoS
section MN15Eldan15Stability
local notation "Msr" => Measurable
/-! ## Section 3: `MN '15` Robust Halfspace Stability, `Eldan '15` Centroid Deficit `ε(A)`, & Föllmer Interface -/
/-- Centroid vector `q(f) = (𝔼[f(X) X_i])_{i < n} ∈ ℝ^n` under the standard Gaussian measure. -/
noncomputable def gaussianCentroid (n : ℕ) (f : (Fin n → ℝ) → ℝ) (i : Fin n) : ℝ := ∫ x, f x * x i ∂(sGP n)
/-- Squared Euclidean norm `|q|² = ∑_i q_i²` in `ℝ^n`. -/
def centroidSqNorm (n : ℕ) (q : Fin n → ℝ) : ℝ := ∑ i : Fin n, q i ^ 2
/-- **Unnormalized Eldan–Mossel–Neeman Centroid Deficit:** `ε(f) := I(𝔼 f)² - |q(f)|²`. -/
noncomputable def centroidDeficit (n : ℕ) (f : (Fin n → ℝ) → ℝ) : ℝ :=
  gIP (gaussianExpect n f) ^ 2 - centroidSqNorm n (gaussianCentroid n f)
/-- Noise-stability deficit `Δ_ρ(f) := Λ_ρ(𝔼 f, 𝔼 f) - 𝔼[f(X) f(Y)]` (`|ρ| < 1`). -/
noncomputable def stabDeficit (ρ : ℝ) (n : ℕ) (f : (Fin n → ℝ) → ℝ) : ℝ :=
  gQ ρ (gaussianExpect n f) (gaussianExpect n f) - ∫ p, f p.1 * f p.2 ∂(correlatedGaussianPi n ρ)
/-- Halfspace indicator `H(x) = 1_{⟨u, x⟩ ≥ t}` along unit vector `u` and threshold `t`. -/
noncomputable def gaussianHalfspace (n : ℕ) (u : Fin n → ℝ) (t : ℝ) (x : Fin n → ℝ) : ℝ :=
  if t ≤ ∑ i : Fin n, u i * x i then 1 else 0
/-- Symmetric Gaussian slab `{x ∈ ℝ¹ : |x₀| ≤ Φ⁻¹(3/4)}` with `q = 0` and `ε(slab) = 1 / (2 π)`. -/
noncomputable def eldanSlab (x : Fin 1 → ℝ) : ℝ := if |x 0| ≤ sGQ (3 / 4) then 1 else 0
private lemma mIteGe (a : ℝ) : Msr (fun z : ℝ => if a ≤ z then (1 : ℝ) else 0) :=
  (show (fun z : ℝ => if a ≤ z then (1 : ℝ) else 0) = (Set.Ici a).indicator 1 from funext fun z =>
    by by_cases h : a ≤ z <;> simp [Set.indicator, h]) ▸ measurable_const.indicator measurableSet_Ici
private lemma mIteAS (t δ : ℝ) : Msr (fun z : ℝ => if |z - t| ≤ δ then (1 : ℝ) else 0) :=
  (show (fun z : ℝ =>
    if |z - t| ≤ δ then (1 : ℝ) else 0) = (Set.Icc (t - δ) (t + δ)).indicator 1 from funext fun z => by
    by_cases h1 : |z - t| ≤ δ
    · simp [Set.indicator_of_mem (by rw [abs_le] at h1; exact ⟨by linarith, by linarith⟩ : z ∈ Set.Icc (t - δ) (t + δ)),
      h1]
    · simp [Set.indicator_of_notMem (fun ⟨a, b⟩ => h1 (abs_le.2 ⟨by linarith, by
        linarith⟩) : z ∉ Set.Icc (t - δ) (t + δ)), h1]) ▸ measurable_const.indicator measurableSet_Icc
private lemma mIteAbs (q : ℝ) : Msr (fun z : ℝ => if |z| ≤ q then (1 : ℝ) else 0) := by
  simpa only [sub_zero] using mIteAS 0 q
private lemma sgTlId (t : ℝ) : ∫ z, (if t ≤ z then 1 else 0) * z ∂sG = sGD t := by
  rw [integral_stdGaussian_eq,
    show (fun z : ℝ => (if t ≤ z then 1 else 0) * z * sGD z) = (Set.Ici t).indicator (fun z => z * sGD z) by
      ext; simp [Set.indicator], iInd measurableSet_Ici, MeasureTheory.integral_Ici_eq_integral_Ioi]
  have hi : Integrable (fun z : ℝ => z * sGD z) :=
    (i_ap_pdf 1).mono' (measurable_id.mul continuous_stdGaussianPDF.measurable).aestronglyMeasurable
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs, abs_mul, pow_one, aOn (stdGaussianPDF_nonneg z)])
  have hd : ∀ z ∈ Set.Ici t, HasDerivAt (fun w => -sGD w) (z * sGD z) z := fun z _ =>
    (hasDerivAt_stdGaussianPDF z).neg.congr_deriv (by ring)
  exact (MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hd hi.integrableOn tendsto_stdGaussianPDF_atTop.neg).trans
    (by ring)
private lemma sgTlPr (t : ℝ) : ∫ z, (if t ≤ z then (1 : ℝ) else 0) ∂sG = 1 - stdGaussianCDF t := by
  have hi : Integrable (fun z : ℝ => if z < t then (1 : ℝ) else 0) sG :=
    Integrable.of_mem_Icc 0 1 (measurable_const.indicator measurableSet_Iio).aemeasurable (ae_of_all _ fun z =>
    by split_ifs <;> norm_num)
  rw [show (fun z : ℝ => if t ≤ z then (1 : ℝ) else 0) = fun z => (1 : ℝ) - if z < t then 1 else 0 from funext fun z =>
    by
      by_cases h : t ≤ z; simp [h, not_lt.2 h];
      simp [h, not_le.1 h], integral_sub (integrable_const 1) hi, integral_const]
  rw [show ∫ z, (if z < t then (1 : ℝ) else 0) ∂sG = stdGaussianCDF t by
      rw [integral_stdGaussian_eq, stdGaussianCDF_eq_integral_Iic,
      show (fun z => (if z < t then (1 : ℝ) else 0) * sGD z) = (Set.Iio t).indicator sGD by
        ext; simp [Set.indicator], iInd measurableSet_Iio,
        MeasureTheory.setIntegral_congr_set MeasureTheory.Iio_ae_eq_Iic]]; simp
private lemma intSGProd {n : ℕ} (g : Fin n → ℝ → ℂ) (hm : ∀ i, Msr (g i)) (hg : ∀ i, Integrable (g i) sG) :
    ∫ x : RN n, (∏ i, g i (x i)) ∂(sGP n) = ∏ i, ∫ t : ℝ, g i t ∂sG := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [stdGaussianPi_succ n]; let fc : ℝ × (RN n) → RN (n + 1) := fun q => fCn q.1 q.2
    have hcomp : (fun q : ℝ × (RN n) => ∏ i, g i (fc q i)) =
        fun q => g 0 q.1 * ∏ j : Fin n, g j.succ (q.2 j) := funext fun q => by
      rw [pUS]; rfl
    have hm_fc : Msr fc := (by fun_prop)
    have hm_g : AEStronglyMeasurable (fun x : Fin (n + 1) → ℝ => ∏ i, g i (x i)) ((stdGaussian.prod (sGP n)).map fc) :=
      (Finset.measurable_fun_prod _ fun i _ => (hm i).comp (measurable_pi_apply i)).aestronglyMeasurable
    rw [integral_map hm_fc.aemeasurable hm_g, hcomp, integral_prod_mul (f := fun t => g 0 t)
      (g := fun y : Fin n → ℝ => ∏ j, g j.succ (y j)),
      ih (fun j => g j.succ) (fun j => hm j.succ) (fun j => hg j.succ), pUS]
private lemma intCex {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] {f : α → ℝ} (hf : Msr f)
  : Integrable (fun x => cexI (f x)) μ :=
  (integrable_const (1 : ℝ)).mono' (by dsimp [cexI]; fun_prop) (ae_of_all _ fun _ =>
    by dsimp [cexI]; rw [Complex.norm_exp_ofReal_mul_I])
private lemma cfCex (μ : Measure ℝ) (c : ℝ) : (∫ z : ℝ, cexI (c * z) ∂μ) = charFun μ c := by
  rw [charFun_apply_real]; congr 1; ext z; dsimp [cexI]; push_cast; ring
/-- 1D Gaussian projection: pushforward of `stdGaussianPi n` along `u · x` for unit `u` is `stdGaussian`. -/
lemma stdGaussianPi_proj_map_eq {n : ℕ} (u : Fin n → ℝ) (hu : ∑ i : Fin n, u i ^ 2 = 1) :
    (stdGaussianPi n).map (fun x : Fin n → ℝ => ∑ i, u i * x i) = stdGaussian := by
  let proj : RN n → ℝ := fun x => ∑ i, u i * x i; have hpm : Msr proj := (by unfold proj; fun_prop)
  have : IsProbabilityMeasure ((sGP n).map proj) :=
    (Measure.isProbabilityMeasure_map_iff hpm.aemeasurable).2 inferInstance
  refine Measure.ext_of_charFun (funext fun t => ?_);
  rw [charFun_apply_real, integral_map hpm.aemeasurable (by fun_prop)]
  rw [show (fun x : RN n => Complex.exp ((t : ℂ) * (proj x : ℂ) * Complex.I)) = fun x => ∏ i : Fin n,
    cexI ((u i * t) * x i) by
      ext x; dsimp only [cexI];
      rw [← Complex.ofReal_mul, show t * proj x = ∑ i, (u i * t) * x i from by
          dsimp [proj]; rw [mSum]; exact sCg fun _ _ => by ring, Complex.ofReal_sum, sMul, Complex.exp_sum],
    intSGProd _ (fun _ => by unfold cexI; fun_prop) (fun _ => intCex sG (by fun_prop))];
    simp_rw [cfCex, stdGaussian, charFun_gaussianReal, ← Complex.exp_sum]; congr 1
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_one, Complex.ofReal_one, one_mul,
    Complex.ofReal_mul]
  simpa [neg_div] using (by
    simp_rw [fun i : Fin n => show -(((u i : ℂ) * (t : ℂ)) ^ 2 / 2) = (-((t : ℂ) ^ 2 / 2)) * (u i : ℂ) ^ 2 by ring,
      ← mSum]
    rw [(by exact_mod_cast hu : (∑ i : Fin n, (u i : ℂ) ^ 2) = 1), mul_one] : (∑ i : Fin n,
      -(((u i : ℂ) * (t : ℂ)) ^ 2 / 2)) = -((t : ℂ) ^ 2 / 2))
private lemma intCGProd {n : ℕ} {ρ : ℝ} (g : Fin n → ℝ × ℝ → ℂ) (hm : ∀ i, Msr (g i)) (hg : ∀ i,
  Integrable (g i) (cG ρ)) :
    ∫ p : RN n × RN n, (∏ i, g i (p.1 i, p.2 i)) ∂(correlatedGaussianPi n ρ) = ∏ i, ∫ q : ℝ × ℝ, g i q ∂(cG ρ) := by
  induction n with
  | zero => simp [correlatedGaussianPi]
  | succ n ih =>
    rw [correlatedGaussianPi_succ n ρ];
    let ψ : (ℝ × ℝ) × (RN n × RN n) → RN (n + 1) × RN (n + 1) := fun q => (fCn q.1.1 q.2.1, fCn q.1.2 q.2.2)
    have hψm : Msr ψ := (by unfold ψ; fun_prop)
    have hm_g : AEStronglyMeasurable (fun p : RN (n + 1) × RN (n + 1) => ∏ i,
      g i (p.1 i, p.2 i)) (((cG ρ).prod (correlatedGaussianPi n ρ)).map ψ) :=
      (Finset.measurable_fun_prod _ fun i _ => (hm i).comp (((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd))).aestronglyMeasurable
    rw [integral_map hψm.aemeasurable hm_g, (funext fun q => by
        rw [pUS];
        rfl : (fun q => ∏ i, g i ((ψ q).1 i, (ψ q).2 i)) = fun q => g 0 q.1 * ∏ j : Fin n, g j.succ (q.2.1 j, q.2.2 j)),
      integral_prod_mul (f := fun z : ℝ × ℝ => g 0 z) (g := fun y : RN n × RN n => ∏ j : Fin n,
        g j.succ (y.1 j, y.2 j)), ih (fun j => g j.succ) (fun j => hm j.succ) (fun j => hg j.succ), pUS]
private lemma cfCGAp {ρ : ℝ} (hρ : |ρ| < 1) (a b : ℝ) :
    ∫ q : ℝ × ℝ, cexI (a * q.1 + b * q.2) ∂(cG ρ) = Complex.exp (-((a ^ 2 + 2 * ρ * a * b + b ^ 2 : ℝ) : ℂ) / 2) := by
  have h1ρ : 0 < 1 - ρ ^ 2 := pos1s hρ; let T : ℝ × ℝ → ℝ × ℝ := fun z => (z.1, ρ * z.1 + √(1 - ρ ^ 2) * z.2);
  have hTm : Msr T := (by fun_prop)
  unfold correlatedGaussian; rw [integral_map hTm.aemeasurable (by unfold cexI; fun_prop)]
  rw [show (fun z : ℝ × ℝ => cexI (a * (T z).1 + b * (T z).2)) = fun z =>
    cexI ((a + ρ * b) * z.1) * cexI ((b * √(1 - ρ ^ 2)) * z.2) by
      ext z; simp only [cexI]; rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
        show a * (T z).1 + b * (T z).2 = (a + ρ * b) * z.1 + (b * √(1 - ρ ^ 2)) * z.2 by dsimp [T]; ring],
    integral_prod_mul (f := fun x : ℝ => cexI ((a + ρ * b) * x)) (g := fun y : ℝ => cexI ((b * √(1 - ρ ^ 2)) * y)),
      cfCex, cfCex, stdGaussian, charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_add]; congr 1
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_one, Complex.ofReal_one, one_mul]
  simpa [Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_mul,
    neg_div] using congrArg (Complex.ofReal : ℝ → ℂ)
    (by
      rw [mul_pow, rSq2 h1ρ.le];
      ring : -((a + ρ * b) ^ 2 / 2) + -((b * √(1 - ρ ^ 2)) ^ 2 / 2) = -(a ^ 2 + 2 * ρ * a * b + b ^ 2) / 2)
private lemma eqProdOfChar {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {ν : Measure (ℝ × ℝ)} [IsProbabilityMeasure ν]
    {M : α → ℝ × ℝ} (hMm : Msr M) (h : ∀ t₁ t₂ : ℝ, ∫ a, cexI (t₁ * (M a).1 + t₂ * (M a).2) ∂μ = ∫ q : ℝ × ℝ,
      cexI (t₁ * q.1 + t₂ * q.2) ∂ν) : μ.map M = ν := by
  let toLp := (WithLp.toLp 2 : ℝ × ℝ → WithLp 2 (ℝ × ℝ));
  have htoLp : Msr toLp := (MeasurableEquiv.toLp 2 (ℝ × ℝ)).measurable
  have : IsProbabilityMeasure (μ.map M) := (Measure.isProbabilityMeasure_map_iff hMm.aemeasurable).2 inferInstance
  have hm : (μ.map M).map toLp = ν.map toLp := by
    refine Measure.ext_of_charFun (funext fun t => ?_); let t₁ := (WithLp.ofLp t).1; let t₂ := (WithLp.ofLp t).2
    rw [Measure.map_map htoLp hMm, charFun_apply, charFun_apply,
      integral_map (htoLp.comp hMm).aemeasurable (by fun_prop), integral_map htoLp.aemeasurable (by fun_prop)]
    simp_rw [Function.comp_apply, (fun q : ℝ × ℝ => by
        change Complex.exp (inner ℝ (WithLp.toLp 2 q) t * Complex.I) = _; rw [WithLp.prod_inner_apply];
        simp only [Real.inner_apply, cexI]; congr 1; dsimp [t₁, t₂]; push_cast;
        ring : ∀ q : ℝ × ℝ, Complex.exp (inner ℝ (toLp q) t * Complex.I) = cexI (t₁ * q.1 + t₂ * q.2))]; exact h t₁ t₂
  have hm1 := (MeasurableEquiv.toLp 2 (ℝ × ℝ)).symm.measurable;
  have hinv := congrArg (Measure.map (MeasurableEquiv.toLp 2 (ℝ × ℝ)).symm) hm
  rw [Measure.map_map hm1 htoLp, Measure.map_map hm1 htoLp] at hinv; simpa [Function.comp_def, toLp] using hinv
/-- Correlated Gaussian projection along a unit vector `u` preserves `correlatedGaussian ρ`. -/
lemma correlatedGaussianPi_proj_map_eq {n : ℕ} {ρ : ℝ} (hρ : |ρ| < 1) (u : Fin n → ℝ) (hu : ∑ i : Fin n, u i ^ 2 = 1) :
    (correlatedGaussianPi n ρ).map (fun p => (∑ i, u i * p.1 i, ∑ i, u i * p.2 i)) = correlatedGaussian ρ := by
  let P : RN n × RN n → ℝ × ℝ := fun p => (∑ i, u i * p.1 i, ∑ i, u i * p.2 i);
  have hPm : Msr P := (by unfold P; fun_prop); have : IsProbabilityMeasure (cG ρ) := (by
    unfold correlatedGaussian; exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance)
  refine eqProdOfChar hPm fun t1 t2 => ?_;
  let φ : Fin n → ℝ × ℝ → ℂ := fun i q => cexI ((u i * t1) * q.1 + (u i * t2) * q.2)
  have hL : (fun p : RN n × RN n => cexI (t1 * (P p).1 + t2 * (P p).2)) = fun p => ∏ i, φ i (p.1 i, p.2 i) := by
    ext p; dsimp only [P, φ, cexI]; rw [← Complex.exp_sum, ← sMul, ← Complex.ofReal_sum]; congr 2
    rw [show t1 * ∑ i, u i * p.1 i + t2 * ∑ i, u i * p.2 i = ∑ i, (u i * t1 * p.1 i + u i * t2 * p.2 i) by
        rw [sAdd, mSum, mSum]; exact congrArg₂ (· + ·) (sCg fun _ _ => by ring) (sCg fun _ _ => by ring)]
  rw [hL, intCGProd φ (fun _ => by unfold φ cexI; fun_prop) (fun _ => intCex (cG ρ) (by fun_prop))];
  simp_rw [φ, cfCGAp hρ, ← Complex.exp_sum]; congr 1
  simp_rw [fun i : Fin n => show -(((u i * t1) ^ 2 + 2 * ρ * (u i * t1) * (u i * t2) + (u i * t2) ^ 2 : ℝ) : ℂ) / 2 =
    (-((t1 ^ 2 + 2 * ρ * t1 * t2 + t2 ^ 2 : ℝ) : ℂ) / 2) * (u i : ℂ) ^ 2 by
      push_cast; ring, ← mSum]; rw [(by exact_mod_cast hu : (∑ i : Fin n, (u i : ℂ) ^ 2) = 1), mul_one]
private lemma sgPiPerp0 {n : ℕ} (u : RN n) (hu : ∑ i : Fin n, u i ^ 2 = 1) (t : ℝ) (k : Fin n) :
    ∫ x : RN n, (if t ≤ ∑ i, u i * x i then (1 : ℝ) else 0) * (x k - u k * ∑ i, u i * x i) ∂(sGP n) = 0 := by
  let proj : RN n → ℝ := fun x => ∑ i, u i * x i; let perp : RN n → ℝ := fun x => x k - u k * proj x
  let M : RN n → ℝ × ℝ := fun x => (proj x, perp x); have hMm : Msr M := (by unfold M perp proj; fun_prop)
  have hu2 : 0 ≤ 1 - u k ^ 2 :=
    (by linarith [Finset.single_le_sum (f := fun i => u i ^ 2) (fun _ _ => sqNn _) (mUn k), hu])
  let vvar : NNReal := ⟨1 - u k ^ 2, hu2⟩; let ν := stdGaussian.prod (gaussianReal 0 vvar)
  have : IsProbabilityMeasure ν := (by unfold ν; infer_instance); have hM_eq : (sGP n).map M = ν := by
    refine eqProdOfChar hMm fun s1 s2 => ?_; let α : RN n := fun i => (s1 - u k * s2) * u i + (if i = k then s2 else 0)
    rw [show (fun x : RN n => cexI (s1 * (M x).1 + s2 * (M x).2)) = fun x => ∏ i, cexI (α i * x i) by
        ext x; dsimp only [M, perp, proj, α, cexI]; rw [← Complex.exp_sum, ← sMul, ← Complex.ofReal_sum]
        refine congrArg cexI ?_; rw [show s1 * (∑ i, u i * x i) + s2 * (x k - u k * ∑ i, u i * x i) =
          ∑ i, ((s1 - u k * s2) * (u i * x i) + (if i = k then s2 else 0) * x i) by
            rw [sAdd, ← mSum]; simp [Finset.sum_ite_eq']; ring]
        exact sCg fun _ _ => by ring,
      intSGProd _ (fun _ => by unfold cexI; fun_prop) (fun _ => intCex sG (by fun_prop)),
      show (fun q : ℝ × ℝ => cexI (s1 * q.1 + s2 * q.2)) = fun q => cexI (s1 * q.1) * cexI (s2 * q.2) by
        ext q; simp only [cexI]; rw [← Complex.exp_add]; congr 1; push_cast; ring,
      integral_prod_mul (f := fun x : ℝ => cexI (s1 * x)) (g := fun y : ℝ => cexI (s2 * y))]
    simp_rw [cfCex, stdGaussian, charFun_gaussianReal]; rw [← Complex.exp_sum, ← Complex.exp_add]; congr 1
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_one, Complex.ofReal_one, one_mul]
    have hα2 : ∑ i : Fin n, (α i) ^ 2 = s1 ^ 2 + (1 - u k ^ 2) * s2 ^ 2 := by
      simp_rw [fun i : Fin n =>
        show α i ^ 2 = (s1 - u k * s2) ^ 2 * u i ^ 2 + 2 * (s1 - u k * s2) * (if i = k then s2 * u i else 0) +
        (if i = k then s2 ^ 2 else 0) by
          dsimp [α]; by_cases hi : i = k <;> simp [hi] <;> ring, sAdd, ← mSum, hu, Finset.sum_ite_eq']; simp; ring
    have hvvar : (vvar : ℝ) = 1 - u k ^ 2 := rfl
    simpa [← Finset.sum_div, neg_div] using (by rw [hvvar, ← Finset.sum_div,
      show (∑ i : Fin n, (α i : ℂ) ^ 2) = ↑(∑ i : Fin n, (α i) ^ 2) by push_cast; rfl, hα2]; push_cast; ring :
      -(∑ i : Fin n, (α i : ℂ) ^ 2 / 2) = -(↑s1 ^ 2 / 2 : ℂ) + -(↑(vvar : ℝ) * ↑s2 ^ 2 / 2 : ℂ))
  have hF_m : AEStronglyMeasurable (fun q : ℝ × ℝ => (if t ≤ q.1 then (1 : ℝ) else 0) * q.2) ((sGP n).map M) :=
    (((mIteGe t).comp measurable_fst).mul measurable_snd).aestronglyMeasurable
  exact (integral_map hMm.aemeasurable hF_m).symm.trans (by
    rw [hM_eq, integral_prod_mul (f := fun z : ℝ => if t ≤ z then (1 : ℝ) else 0) (g := fun w => w),
    integral_id_gaussianReal, mul_zero])
private lemma sgPiCrd {n : ℕ} (i : Fin n) : (sGP n).map (fun x : RN n => x i) = sG := by
  let ei : RN n := Pi.single i 1;
  have hei : ∑ j : Fin n, ei j ^ 2 = 1 := by rw [sumEqU i _ fun _ hj => by simp [ei, hj]]; simp [ei]
  simpa [show (fun x : RN n => ∑ j, ei j * x j) = fun x => x i from funext fun x =>
    by rw [sumEqU i _ fun _ hj => by simp [ei, hj]]; simp [ei]]
    using stdGaussianPi_proj_map_eq ei hei
private lemma intCrdPi {n : ℕ} (i : Fin n) : Integrable (fun x : RN n => x i) (sGP n) ∧ Integrable (fun x : RN n =>
  |x i|) (sGP n) :=
  ⟨(integrable_map_measure measurable_id.aestronglyMeasurable (measurable_pi_apply i).aemeasurable).1 (by
      rw [sgPiCrd i];
      exact (integrable_abs_pow_stdGaussian 1).mono' measurable_id.aestronglyMeasurable (ae_of_all _ fun _ =>
        by rw [Real.norm_eq_abs, id_eq, pow_one])),
   (integrable_map_measure continuous_abs.aestronglyMeasurable (measurable_pi_apply i).aemeasurable).1 (by
      rw [sgPiCrd i]; simpa only [pow_one] using integrable_abs_pow_stdGaussian 1)⟩
private lemma sgMapNeg : stdGaussian.map Neg.neg = sG := by
  rw [show (Neg.neg : ℝ → ℝ) = ((-1 : ℝ) * ·) from funext fun _ => by ring, stdGaussian, gaussianReal_map_const_mul];
  simp
private lemma sgProjMap {n : ℕ} {φ : RN n → ℝ} (hφ : Msr φ) (hmap : (sGP n).map φ = sG) {ψ : ℝ → ℝ} (hψ : Msr ψ) : ∫ x,
  ψ (φ x) ∂(sGP n) = ∫ z : ℝ, ψ z ∂sG :=
  (integral_map hφ.aemeasurable (hmap ▸ (hψ.aestronglyMeasurable : AEStronglyMeasurable _ sG))).symm.trans
    (by rw [hmap])
private lemma mnProjInt {n : ℕ} (u : RN n) {g : RN n → ℝ} (hgm : Msr g) (hg01 : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    (∀ i : Fin n, Integrable (fun x => g x * x i) (sGP n)) ∧ Integrable (fun x => g x * ∑ i, u i * x i) (sGP n) ∧ ∫ x,
      g x * ∑ i, u i * x i ∂(sGP n) = ∑ i, u i * ∫ x, g x * x i ∂(sGP n) := by
  have hxi : ∀ i : Fin n, Integrable (fun x => g x * x i) (sGP n) := fun i =>
    (intCrdPi i).1.norm.mono' (hgm.mul (measurable_pi_apply i)).aestronglyMeasurable (ae_of_all _ fun x =>
      by rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]; exact nLl (aNn _) (by rw [aOn (hg01 x).1]; exact (hg01 x).2))
  have hrew : (fun x : RN n => g x * ∑ i, u i * x i) = fun x => ∑ i, u i * (g x * x i) := funext fun _ => by
    rw [mSum]; exact sCg fun _ _ => by ring
  refine ⟨hxi, hrew ▸ MeasureTheory.integrable_finsetSum _ fun i _ => (hxi i).const_mul _, ?_⟩;
  rw [hrew, MeasureTheory.integral_finsetSum _ fun i _ => (hxi i).const_mul _]; simp_rw [integral_const_mul]
/-- **Gaussian Halfspace Saturation:** halfspace `H` of mean `μ` has centroid `I(μ) u` and zero deficits. -/
theorem gaussian_halfspace_saturates_borell {n : ℕ} {ρ μ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (u : Fin n → ℝ) (hu : ∑ i : Fin n, u i ^ 2 = 1) :
    let H := gaussianHalfspace n u (stdGaussianQuantile (1 - μ))
    gaussianExpect n H = μ ∧ (∀ i : Fin n, gaussianCentroid n H i = gaussianIsoProfile μ * u i) ∧
      centroidDeficit n H = 0 ∧ stabDeficit ρ n H = 0 := by
  intro H; let t := sGQ (1 - μ); let proj : RN n → ℝ := fun x => ∑ i, u i * x i;
  have hpm : Msr proj := (by unfold proj; fun_prop)
  have hmap := stdGaussianPi_proj_map_eq u hu; have hHm : Msr H := (mIteGe t).comp hpm
  have hH01 : ∀ x, 0 ≤ H x ∧ H x ≤ 1 := fun x => by unfold H gaussianHalfspace; split_ifs <;> norm_num
  have hmean : gaussianExpect n H = μ := by
    unfold gaussianExpect H gaussianHalfspace;
    rw [sgProjMap hpm hmap (mIteGe t), sgTlPr, stdGaussianCDF_stdGaussianQuantile (by linarith) (by linarith)]; ring
  have hI_eq : sGD t = gIP μ := by
    rw [← gaussianIsoProfile_one_sub μ];
    simp [gaussianIsoProfile, show (0 : ℝ) < 1 - μ by linarith, show 1 - μ < 1 by linarith, t]
  have hcent : ∀ i : Fin n, gaussianCentroid n H i = gIP μ * u i := fun i => by
    have hψm : Msr (fun z : ℝ => (if t ≤ z then (1 : ℝ) else 0) * (u i * z)) :=
      (mIteGe t).mul (measurable_const.mul measurable_id)
    have h1 : ∫ x, H x * (u i * proj x) ∂(sGP n) = u i * gIP μ := by
      rw [show (fun x => H x * (u i * proj x)) = fun x =>
        ((fun z => (if t ≤ z then (1 : ℝ) else 0) * (u i * z)) (proj x)) from rfl,
        sgProjMap hpm hmap hψm, show (fun z : ℝ => (if t ≤ z then (1 : ℝ) else 0) * (u i * z)) =
          fun z => u i * ((if t ≤ z then (1 : ℝ) else 0) * z) by ext; ring, integral_const_mul, sgTlId, hI_eq]
    obtain ⟨hHxi, hHp_int, _⟩ := mnProjInt u hHm hH01;
    have h0' : ∫ x, H x * (x i - u i * proj x) ∂(sGP n) = 0 := sgPiPerp0 u hu t i
    rw [show (fun x : RN n => H x * (x i - u i * proj x)) = fun x =>
      H x * x i - H x * (u i * proj x) from funext fun _ => by ring,
      integral_sub (hHxi i) ((show (fun x => H x * (u i * proj x)) = fun x => u i * (H x * proj x) from funext fun _ =>
        by ring) ▸ hHp_int.const_mul (u i))] at h0'
    unfold gaussianCentroid; linarith [h0', h1]
  have hdef : centroidDeficit n H = 0 := by
    unfold centroidDeficit centroidSqNorm; simp_rw [hmean, hcent, mul_pow, ← mSum, hu, mul_one]; ring
  have hstab : stabDeficit ρ n H = 0 := by
    have hρ := abs_lt.2 ⟨by linarith, hρ1⟩; unfold stabDeficit; rw [hmean]
    let P : RN n × RN n → ℝ × ℝ := fun p => (proj p.1, proj p.2);
    have hPm : Msr P := (hpm.comp measurable_fst).prodMk (hpm.comp measurable_snd)
    let indT (u v : ℝ) : ℝ := (if u ≤ v then (1 : ℝ) else 0)
    have hmF : Msr (fun q : ℝ × ℝ => indT t q.1 * indT t q.2) :=
      ((mIteGe t).comp measurable_fst).mul ((mIteGe t).comp measurable_snd)
    have hint_eq : ∫ p, H p.1 * H p.2 ∂(correlatedGaussianPi n ρ) = ∫ q : ℝ × ℝ, indT t q.1 * indT t q.2 ∂(cG ρ) := by
      rw [← correlatedGaussianPi_proj_map_eq hρ u hu, integral_map hPm.aemeasurable hmF.aestronglyMeasurable]; rfl
    have hneg_map : (cG ρ).map (fun q : ℝ × ℝ => (-q.1, -q.2)) = cG ρ := by
      let T : ℝ × ℝ → ℝ × ℝ := fun z => (z.1, ρ * z.1 + √(1 - ρ ^ 2) * z.2); have hTm : Msr T := (by fun_prop)
      unfold correlatedGaussian; rw [Measure.map_map (by fun_prop) hTm,
        show (fun q : ℝ × ℝ => (-q.1, -q.2)) ∘ T = T ∘ Prod.map Neg.neg Neg.neg by ext z <;> simp [T]; ring,
        ← Measure.map_map hTm (by fun_prop), ← Measure.map_prod_map _ _ measurable_neg measurable_neg, sgMapNeg]
    have hcorr_orth : ∫ q : ℝ × ℝ, indT q.1 (-t) * indT q.2 (-t) ∂(cG ρ) = corrOrthant ρ (-t) (-t) := by
      have hind : (fun q : ℝ × ℝ => indT q.1 (-t) * indT q.2 (-t)) = (Set.Iic (-t) ×ˢ Set.Iic (-t)).indicator (fun _ =>
        (1 : ℝ)) :=
        funext fun q => by
          dsimp [indT]; by_cases h1 : q.1 ≤ -t <;> by_cases h2 : q.2 ≤ -t <;> simp [Set.indicator, Prod.le_def, h1, h2]
      rw [corrOrthant_eq_correlatedGaussian hρ (-t) (-t), Measure.real_def, hind,
        iInd (measurableSet_Iic.prod measurableSet_Iic), setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
    have hswap : ∫ q : ℝ × ℝ, indT t (-q.1) * indT t (-q.2) ∂(cG ρ) = ∫ q : ℝ × ℝ,
      indT q.1 (-t) * indT q.2 (-t) ∂(cG ρ) :=
      integral_congr_ae (ae_of_all _ fun q => by dsimp only [indT]; simp_rw [le_neg])
    rw [hint_eq, ← hneg_map, integral_map (by fun_prop) hmF.aestronglyMeasurable]; dsimp only
    rw [hswap, hcorr_orth, show -t = sGQ μ by dsimp only [t]; rw [stdGaussianQuantile_one_sub hμ0 hμ1]; ring,
      ← gaussianQuadrant_eq_corrOrthant hμ0 hμ1 hμ0 hμ1, sub_self]
  exact ⟨hmean, hcent, hdef, hstab⟩
/-- **Eldan (`'15`) Symmetric Slab Witness:** `eldanSlab` has mean `1/2`, centroid `0`, and `ε = 1/(2π)`. -/
theorem eldan15_symmetric_slab_witness : gaussianExpect 1 eldanSlab = 1 / 2 ∧
    (∀ i : Fin 1, gaussianCentroid 1 eldanSlab i = 0) ∧ centroidDeficit 1 eldanSlab = 1 / (2 * Real.pi) ∧
    |centroidDeficit 1 eldanSlab - 0.159155| < 1e-6 := by
  have hmap1 : (sGP 1).map (fun x : RN 1 => x 0) = sG := sgPiCrd 0
  have hmean : gaussianExpect 1 eldanSlab = 1 / 2 := by
    let q := sGQ (3 / 4); have hq0 : 0 ≤ q := by
      rw [← stdGaussianQuantile_half];
      exact (strictMonoOn_stdGaussianQuantile.le_iff_le ⟨by norm_num, by norm_num⟩ ⟨by norm_num,
      by norm_num⟩).2 (by norm_num)
    let f1 (z : ℝ) : ℝ := if z ≤ q then 1 else 0; let f2 (z : ℝ) : ℝ := if z < -q then 1 else 0
    have hsp : (fun z : ℝ => if |z| ≤ q then (1 : ℝ) else 0) = fun z => f1 z - f2 z := funext fun z => by
      dsimp [f1, f2]; by_cases h1 : z ≤ q <;> by_cases h2 : -q ≤ z; { simp [abs_le, h1, h2, not_lt.2 h2] }
      { simp [abs_le, h1, h2, not_le.1 h2] }
      { simp [abs_le, h1, h2, not_lt.2 h2] }; { exact absurd (by linarith : z < -q) (not_lt.2 (by linarith)) }
    unfold gaussianExpect eldanSlab; rw [sgProjMap (measurable_pi_apply 0) hmap1 (mIteAbs q), hsp, integral_sub
      (Integrable.of_mem_Icc 0 1 (Measurable.ite measurableSet_Iic measurable_const measurable_const).aemeasurable
        (ae_of_all _ fun _ => by split_ifs <;> norm_num))
      (Integrable.of_mem_Icc 0 1 (Measurable.ite measurableSet_Iio measurable_const measurable_const).aemeasurable
        (ae_of_all _ fun _ => by split_ifs <;> norm_num))]
    rw [show ∫ z : ℝ, f1 z ∂sG = stdGaussianCDF q by rw [integral_stdGaussian_eq, stdGaussianCDF_eq_integral_Iic,
        show (fun z => f1 z * sGD z) = (Set.Iic q).indicator sGD by
          ext z; simp [f1, Set.indicator], iInd measurableSet_Iic],
      show ∫ z : ℝ, f2 z ∂sG = stdGaussianCDF (-q) by rw [integral_stdGaussian_eq, stdGaussianCDF_eq_integral_Iic,
        show (fun z => f2 z * sGD z) = (Set.Iio (-q)).indicator sGD by
          ext z; simp [f2, Set.indicator], iInd measurableSet_Iio,
          MeasureTheory.setIntegral_congr_set MeasureTheory.Iio_ae_eq_Iic],
      stdGaussianCDF_neg q, stdGaussianCDF_stdGaussianQuantile (by norm_num) (by norm_num)]; norm_num
  have hcent : ∀ i : Fin 1, gaussianCentroid 1 eldanSlab i = 0 := fun i => by
    obtain rfl : i = 0 := Subsingleton.elim i 0;
    have hm1 : Msr (fun z : ℝ => (if |z| ≤ sGQ (3 / 4) then (1 : ℝ) else 0) * z) := (mIteAbs _).mul measurable_id
    have hodd : ∫ z : ℝ, (if |z| ≤ sGQ (3 / 4) then (1 : ℝ) else 0) * z ∂sG = -∫ z : ℝ,
      (if |z| ≤ sGQ (3 / 4) then (1 : ℝ) else 0) * z ∂sG := by
      conv_lhs => rw [← sgMapNeg, integral_map measurable_neg.aemeasurable hm1.aestronglyMeasurable];
      simp_rw [abs_neg, mul_neg, integral_neg]
    unfold gaussianCentroid eldanSlab; rw [sgProjMap (measurable_pi_apply 0) hmap1 hm1]; linarith
  have hdef : centroidDeficit 1 eldanSlab = 1 / (2 * Real.pi) := by
    unfold centroidDeficit centroidSqNorm;
    simp_rw [hmean, hcent, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero, sub_zero, gaussianIsoProfile_half,
      inv_pow]; rw [rSq2 (by psv)]; ring
  refine ⟨hmean, hcent, hdef, ?_⟩; rw [hdef]; exact inv_two_mul_pi_approx
/-- **Unconditional `MN '15` `L¹` Halfspace Proximity:** `‖f - H‖₁ ≤ 2 √(ε(f) / I(μ))` for `n ≥ 1`. -/
theorem mn15_l1_halfspace_of_centroidDeficit {n : ℕ} (hn : 1 ≤ n) {f : (Fin n → ℝ) → ℝ}
    (hm : Measurable f) (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hμ0 : 0 < gaussianExpect n f) (hμ1 : gaussianExpect n f < 1) :
    0 ≤ centroidDeficit n f ∧ ∃ (u : Fin n → ℝ), (∑ i : Fin n, u i ^ 2 = 1) ∧
      let H := gaussianHalfspace n u (stdGaussianQuantile (1 - gaussianExpect n f))
      gaussianExpect n H = gaussianExpect n f ∧ ∫ x, |f x - H x| ∂(stdGaussianPi n) ≤ 2 *
        Real.sqrt (centroidDeficit n f / gaussianIsoProfile (gaussianExpect n f)) := by
  let μ := gaussianExpect n f; let q := gaussianCentroid n f; let qn := centroidSqNorm n q; let nq := rSq qn;
  let u : RN n := if qn = 0 then Pi.single ⟨0, hn⟩ 1 else nq⁻¹ • q; have hu : ∑ i : Fin n, u i ^ 2 = 1 := by
    dsimp only [u]; split_ifs with hq0; rw [sumEqU ⟨0, hn⟩ _ (fun _ hj => by simp [hj])]; simp
    have hq_pos : 0 < qn := lt_of_le_of_ne (sNn fun _ _ => sqNn _) (Ne.symm hq0);
    simp_rw [Pi.smul_apply, smul_eq_mul, mul_pow, ← mSum]; change nq⁻¹ ^ 2 * qn = 1;
    rw [inv_pow, show nq ^ 2 = qn from rSq2 hq_pos.le]; field_simp [hq_pos.ne']
  have huq : ∑ i : Fin n, u i * q i = nq := by
    dsimp only [u]; split_ifs with hq0
    · have hq0' : q ⟨0, hn⟩ = 0 := (by
        have hle := Finset.single_le_sum (f := fun i => q i ^ 2) (fun _ _ => sqNn _) (mUn (⟨0, hn⟩ : Fin n));
        rw [show ∑ i, q i ^ 2 = qn from rfl, hq0] at hle; nlinarith)
      rw [show nq = 0 by simp [nq, hq0], sumEqU ⟨0, hn⟩ _ (fun _ hj => by simp [hj])]; simp [hq0']
    · have hq_pos : 0 < qn := lt_of_le_of_ne (show 0 ≤ qn from sNn fun _ _ => sqNn _) (Ne.symm hq0);
      simp_rw [Pi.smul_apply, smul_eq_mul, mul_assoc, ← mSum]; change nq⁻¹ * (∑ i, q i * q i) = nq
      rw [show ∑ i, q i * q i = qn from sCg fun i _ => (sq (q i)).symm, inv_mul_eq_div,
        div_eq_iff (Real.sqrt_pos.2 hq_pos).ne', ← sq, show nq ^ 2 = qn from rSq2 hq_pos.le]
  let t := sGQ (1 - μ); let proj : RN n → ℝ := fun x => ∑ i, u i * x i;
  have hpm : Msr proj := (by unfold proj; fun_prop); let H := gaussianHalfspace n u t;
  have hsat := gaussian_halfspace_saturates_borell (n := n) (ρ := 0) le_rfl zero_lt_one hμ0 hμ1 u hu
  have hH_cent : ∑ i : Fin n, u i * gaussianCentroid n H i = gIP μ := by
    rw [sCg fun i _ => by rw [hsat.2.1 i], show (∑ i, u i * (gIP μ * u i)) = gIP μ * ∑ i,
      u i ^ 2 from by rw [mSum]; exact sCg fun _ _ => by ring, hu, mul_one]
  have hf_int : Integrable f (sGP n) := Integrable.of_mem_Icc 0 1 hm.aemeasurable (ae_of_all _ hf01);
  obtain ⟨_, hnp_int_f, hf_proj_eq⟩ := mnProjInt u hm hf01; have hH_m : Msr H := (mIteGe t).comp hpm;
  have hH_01 : ∀ x, 0 ≤ H x ∧ H x ≤ 1 := fun x => by unfold H gaussianHalfspace; split_ifs <;> norm_num
  have hH_int : Integrable H (sGP n) := Integrable.of_mem_Icc 0 1 hH_m.aemeasurable (ae_of_all _ hH_01);
  obtain ⟨_, hnp_int_H, hH_proj_eq⟩ := mnProjInt u hH_m hH_01; let D (x : RN n) := (H x - f x) * (proj x - t)
  have hnp_pt : ∀ x : RN n, 0 ≤ D x := fun x => by
    dsimp only [D, H, gaussianHalfspace, proj]; by_cases hp : t ≤ ∑ i, u i * x i; simp only [hp, ↓reduceIte];
    exact mNn (by linarith [(hf01 x).2]) (by linarith); simp only [hp, ↓reduceIte];
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith [(hf01 x).1]) (by linarith [not_le.1 hp])
  have hnp_int_t : Integrable (fun x => (H x - f x) * t) (sGP n) := (hH_int.sub hf_int).mul_const t
  have hD_eq : D = fun x => (H x * proj x - f x * proj x) - (H x - f x) * t := funext fun _ => by dsimp [D]; ring
  have hnp_int_all : Integrable D (sGP n) := hD_eq ▸ (hnp_int_H.sub hnp_int_f).sub hnp_int_t
  have hnp_val : ∫ x, D x ∂(sGP n) = gIP μ - nq := by
    have ht0 : ∫ x, (H x - f x) * t ∂(sGP n) = 0 := by
      rw [integral_mul_const, integral_sub hH_int hf_int, show (∫ x, H x ∂(sGP n)) - ∫ x,
      f x ∂(sGP n) = 0 by change gaussianExpect n H - μ = 0; rw [hsat.1, sub_self], zero_mul]
    have hsub1 : Integrable (fun x => H x * ∑ i, u i * x i - f x * ∑ i, u i * x i) (sGP n) := hnp_int_H.sub hnp_int_f
    change ∑ i : Fin n, u i * ∫ x, H x * x i ∂(sGP n) = gIP μ at hH_cent;
    change ∑ i : Fin n, u i * ∫ x, f x * x i ∂(sGP n) = nq at huq
    rw [show D = fun x => (H x * ∑ i, u i * x i - f x * ∑ i,
      u i * x i) - (H x - f x) * t from by funext x; dsimp [D, proj]; ring,
      integral_sub hsub1 hnp_int_t, integral_sub hnp_int_H hnp_int_f, hH_proj_eq, hf_proj_eq, hH_cent, huq, ht0,
        sub_zero]
  have hI_pos := gaussianIsoProfile_pos hμ0 hμ1; have hgap_nn : 0 ≤ gIP μ - nq := hnp_val ▸ integral_nonneg hnp_pt;
  have hqnorm_nn : 0 ≤ qn := sNn fun i _ => sqNn (q i); have hdef_nn : 0 ≤ centroidDeficit n f :=
    (show centroidDeficit n f = (gIP μ - nq) * (gIP μ + nq) by
      unfold centroidDeficit; change gIP μ ^ 2 - qn = _;
      nlinarith [rSq2 hqnorm_nn]) ▸ mNn hgap_nn (by linarith [Real.sqrt_nonneg qn])
  have hgap_le : gIP μ - nq ≤ centroidDeficit n f / gIP μ := (le_div_iff₀ hI_pos).2 (by
    unfold centroidDeficit; change (gIP μ - nq) * gIP μ ≤ gIP μ ^ 2 - qn;
    nlinarith [rSq2 hqnorm_nn, Real.sqrt_nonneg qn, hgap_nn])
  refine ⟨hdef_nn, u, hu, hsat.1, le_of_forall_pos_lt_add fun ε hε => ?_⟩
  let err := centroidDeficit n f / gIP μ; let δ := rSq (err + (ε / 3) ^ 2);
  have herr_nn : 0 ≤ err := div_nonneg hdef_nn hI_pos.le; have hδ_pos : 0 < δ := Real.sqrt_pos.2 (by psv)
  let B (z : ℝ) : ℝ := if |z - t| ≤ δ then 1 else 0
  have hpt : ∀ x : RN n, |f x - H x| ≤ B (proj x) + D x / δ := fun x => by
    rw [abs_sub_comm]; dsimp only [B, D]; by_cases hb : |proj x - t| ≤ δ
    · simp only [hb, ↓reduceIte]; exact by
        linarith [(abs_le.2 ⟨by linarith [(hH_01 x).1, (hf01 x).2], by linarith [(hH_01 x).2, (hf01 x).1]⟩ : |H x -
        f x| ≤ 1), div_nonneg (hnp_pt x) hδ_pos.le]
    · simp only [hb, ↓reduceIte, zero_add]; exact (le_div_iff₀ hδ_pos).2 ((mlL (not_le.1 hb).le (aNn _)).trans_eq (by
        rw [← abs_mul, aOn (hnp_pt x)]))
  have hband : ∫ x, B (proj x) ∂(sGP n) ≤ δ := by
    rw [sgProjMap hpm (stdGaussianPi_proj_map_eq u hu) (mIteAS t δ), integral_stdGaussian_eq]
    have hpdf_le : ∀ z : ℝ, sGD z ≤ 1 / 2 := fun z => by
      have h2 : 2 ≤ √(2 * Real.pi) := (by
        nlinarith [rSq2 (by psv : 0 ≤ 2 * Real.pi), Real.pi_gt_three, Real.sqrt_nonneg (2 * Real.pi)])
      simp only [stdGaussianPDF, gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one];
      exact (mLM (inv_anti₀ (by norm_num) h2) (Real.exp_le_one_iff.2
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sqNn _)) (by norm_num))) (by psv) (by norm_num)).trans_eq
        (by ring)
    have hiff : ∀ z, |z - t| ≤ δ ↔ z ∈ Set.Icc (t - δ) (t + δ) := fun z => by
      rw [abs_le, Set.mem_Icc];
      exact ⟨fun ⟨a, b⟩ => ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ => ⟨by linarith, by linarith⟩⟩
    have hind : (fun z : ℝ => B z * sGD z) = (Set.Icc (t - δ) (t + δ)).indicator sGD := funext fun z => by
      dsimp [B]; by_cases h1 : |z - t| ≤ δ; simp [Set.indicator, h1, (hiff z).1 h1];
      simp [Set.indicator, h1, mt (hiff z).2 h1]
    rw [hind, iInd measurableSet_Icc]; exact (integral_mono_of_nonneg (ae_of_all _ fun _ =>
      stdGaussianPDF_nonneg _) ((continuous_const : Continuous fun _ : ℝ =>
      (1 / 2 : ℝ)).continuousOn.integrableOn_compact isCompact_Icc) (ae_of_all _ hpdf_le)).trans_eq
      (by rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]; ring)
  have hbi : Integrable (fun x => B (proj x)) (sGP n) :=
    Integrable.of_mem_Icc 0 1 (((mIteAS t δ).comp hpm : Msr (fun x => B (proj x))).aemeasurable) (ae_of_all _ fun _ =>
    by dsimp [B]; split_ifs <;> norm_num)
  have hmono := integral_mono (hf_int.sub hH_int).norm (hbi.add (hnp_int_all.div_const δ)) hpt
  simp only [Pi.add_apply, Pi.sub_apply, Real.norm_eq_abs] at hmono;
  rw [integral_add hbi (hnp_int_all.div_const δ), integral_div, hnp_val] at hmono
  have hdiv_err : err / δ ≤ δ := (div_le_iff₀ hδ_pos).2 (by rw [← sq, rSq2 (by psv)]; linarith [sqNn (ε / 3)])
  have hlt_eps : 2 * δ < 2 * rSq err + ε := by
    have hsq : (2 * δ) ^ 2 < (2 * rSq err + ε) ^ 2 :=
      (by rw [mul_pow, rSq2 (by psv)]; nlinarith [rSq2 herr_nn, Real.sqrt_nonneg err, sqNn ε])
    nlinarith [hsq, Real.sqrt_nonneg (err + (ε / 3) ^ 2), Real.sqrt_nonneg err]
  dsimp [err, μ] at hlt_eps; linarith [dlR hgap_le hδ_pos.le]
/-- **Modular Föllmer Interface (`MN '15` & `Eldan '15`):** abstracts Itô localization deficit bounds. -/
structure FollmerStochasticCalculusInterface (n : ℕ) (ρ : ℝ) where
  -- Eldan `'15` two-sided noise-stability deficit bound in terms of `ε(f)` and `√(1 - ρ) / |log(ε(f))|`.
  two_sided_deficit_bound :
    ∀ {f : (Fin n → ℝ) → ℝ}, Measurable f → (∀ x, 0 ≤ f x ∧ f x ≤ 1) → let ε := centroidDeficit n f
      0 < ε → ε < 1 / 2 → ∃ c_lo C_hi : ℝ, 0 < c_lo ∧ 0 < C_hi ∧
        c_lo * (ε * Real.sqrt (1 - ρ) / |Real.log ε|) ≤ stabDeficit ρ n f ∧ stabDeficit ρ n f ≤ C_hi * ε
/-- **Eldan (`'15`) Two-Sided Deficit Theorem** from `FollmerStochasticCalculusInterface`. -/
theorem eldan15_two_sided_deficit_of_follmer {n : ℕ} {ρ : ℝ}
    (F : FollmerStochasticCalculusInterface n ρ) {f : (Fin n → ℝ) → ℝ}
    (hm : Measurable f) (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hε0 : 0 < centroidDeficit n f) (hε1 : centroidDeficit n f < 1 / 2) : ∃ c_lo C_hi : ℝ, 0 < c_lo ∧ 0 < C_hi ∧
      c_lo * (centroidDeficit n f * Real.sqrt (1 - ρ) / |Real.log (centroidDeficit n f)|) ≤ stabDeficit ρ n f ∧
      stabDeficit ρ n f ≤ C_hi * centroidDeficit n f := F.two_sided_deficit_bound hm hf01 hε0 hε1
/-- **`MN '15` Robust Halfspace Stability** from `FollmerStochasticCalculusInterface`. -/
theorem mn15_robust_halfspace_stability_of_follmer {n : ℕ} {ρ : ℝ} (hn : 1 ≤ n)
    (F : FollmerStochasticCalculusInterface n ρ) {f : (Fin n → ℝ) → ℝ}
    (hm : Measurable f) (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hμ0 : 0 < gaussianExpect n f) (hμ1 : gaussianExpect n f < 1)
    (hε0 : 0 < centroidDeficit n f) (hε1 : centroidDeficit n f < 1 / 2) :
    ∃ (c_lo : ℝ) (u : Fin n → ℝ), 0 < c_lo ∧ (∑ i : Fin n, u i ^ 2 = 1) ∧
      c_lo * (centroidDeficit n f * Real.sqrt (1 - ρ) / |Real.log (centroidDeficit n f)|) ≤ stabDeficit ρ n f ∧
      let H := gaussianHalfspace n u (stdGaussianQuantile (1 - gaussianExpect n f))
      gaussianExpect n H = gaussianExpect n f ∧ ∫ x, |f x - H x| ∂(stdGaussianPi n) ≤
        2 * Real.sqrt (centroidDeficit n f / gaussianIsoProfile (gaussianExpect n f)) := by
  obtain ⟨c_lo, _, hc_lo, _, hlow, _⟩ := F.two_sided_deficit_bound hm hf01 hε0 hε1
  obtain ⟨_, u, hu, hHm, hl1⟩ := mn15_l1_halfspace_of_centroidDeficit hn hm hf01 hμ0 hμ1
  exact ⟨c_lo, u, hc_lo, hu, hlow, hHm, hl1⟩
end MN15Eldan15Stability
end PNP.DiscreteSoS
