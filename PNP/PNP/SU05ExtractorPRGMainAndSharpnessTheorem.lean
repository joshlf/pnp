/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.SU05ReedMullerCurvePRGCore
import PNP.SU05ReconstructionAndExtractorCore

/-!
# Shaltiel–Umans (`2005`) Unified PRG–Extractor Theorem, Sharpness, & `𝔽_5` Witnesses

This module packages the main unified theorem, sharpness lower bounds, and executable
kernel-checked witnesses for Ronen Shaltiel and Christopher Umans, *Simple extractors for all
min-entropies and a new pseudorandom generator* (*Journal of the ACM* 52(2):172–216, 2005,
`doi:10.1145/1059513.1059516`; FOCS '01, `doi:10.1109/sfcs.2001.959941`):

1. **Flagship Theorem 4 (`su05_prg_and_extractor_unified_theorem`):**
   Combines all five core ingredients into one unified statement over any prime field `𝔽_p`:
   - Existence of a full-period `p^d - 1` cyclic linear generator `A ∈ GL_d(𝔽_p)` (`d ≥ 1`);
   - Exact Schwartz–Zippel zero-counting (`≤ r · p^{d-1}`) and curve-restriction degree bound
     (`≤ r · t`);
   - Exact Yao hybrid next-element predictor extraction (`adv ≥ ε / (p · m)`) and contrapositive
     hardness-to-PRG security;
   - Exact noiseless iterative orbit reconstruction (from `i` anchor symbols) and error-correcting
     Reed–Solomon unique curve decoding (under `2 * (r * t) + 2 * e < p`);
   - Unconditional min-entropy seeded extractor guarantee for every `b`-bit reconstructible
     Shaltiel–Umans construction whenever `k ≥ b` and `2 / ε ≤ 2 ^ (k - b)`.
2. **Flagship Theorem 5 — Sharpness Bounds (`no_seedless_extractor_min_entropy_n_sub_one`,
   `deg_lt_p_sharpness_fermat`):**
   - **Min-Entropy Seed Necessity (`no_seedless_extractor_min_entropy_n_sub_one`):** Proves
     unconditionally that for every `N ≥ 1` and every deterministic seedless function
     `E : (Fin N → Bool) → Bool`, there exists a valid `(N - 1)`-min-entropy source `X` on
     `{0, 1}^N` on which `E(X)` is constant (statistical distance `1 / 2` from uniform `U_1`)!
     Thus a fresh random seed is strictly necessary even at min-entropy `N - 1`.
   - **Low-Degree Threshold Sharpness (`deg_lt_p_sharpness_fermat`):** Proves that for every
     prime `p`, the two distinct univariate polynomials `X ^ p` and `X` over `𝔽_p` agree at
     every point `a ∈ 𝔽_p` (`a ^ p = a` by Fermat's Little Theorem), proving `deg < p` is
     strictly necessary for unique polynomial determination and curve interpolation over `𝔽_p`.
3. **Kernel-Checked Concrete Witnesses over `𝔽_5` (`p = 5`, `d = 2`):**
   - Explicit companion matrix `A5 : Matrix (Fin 2) (Fin 2) (ZMod 5)` of the primitive
     polynomial `T^2 + T + 2 ∈ 𝔽_5[T]`, namely `[[0, 3], [1, 4]]` with inverse `[[3, 1], [2, 0]]`,
     verified by `decide` to satisfy `A5 * A5⁻¹ = 1`, `A5⁻¹ * A5 = 1`, `A5 ^ 24 = 1`, and
     exact transitivity over all `24` nonzero vectors of `𝔽_5^2 \ {0}` (`cyclicGenF5`)!
   - Concrete degree-2 bivariate polynomial `f5(x₀, x₁) = x₀² + 2 x₀ x₁ + 1` over `𝔽_5`,
     exact orbit evaluation (`suPRG f5Eval cyclicGenF5 6`), exact 4-step iterative orbit
     reconstruction witness, exact 1-error Reed–Solomon curve recovery witness
     (`p = 5 > 2 · 1 + 2 · 1 = 4`) correcting a corrupted coordinate on a line in `𝔽_5^2`,
     and exact rational min-entropy counting threshold verified by `decide`/`norm_num`!
-/

set_option autoImplicit false

namespace PNP.SU05ExtractorPRGMainAndSharpnessTheorem

open scoped BigOperators Polynomial
open Finset Matrix
open PNP.SU05ReedMullerCurvePRGCore
open PNP.SU05ReconstructionAndExtractorCore

/-! ## Section 1: Flagship Theorem 4 — Unified Shaltiel–Umans PRG & Extractor Theorem -/

/-- **Flagship Theorem 4 (`su05_prg_and_extractor_unified_theorem`):**
Unified Shaltiel–Umans (2005) hardness-to-PRG and reconstruction-to-extractor package over any
prime field `𝔽_p` (`Fact p.Prime`) and dimension `d ≥ 1`:
1. There exists a full-period cyclic linear generator `A ∈ GL_d(𝔽_p)` of order `p^d - 1`.
2. Every nonzero `P : MvPolyDeg p d r` has at most `r * p ^ (d - 1)` roots in `𝔽_p^d`, and
   its restriction along any degree-`≤ t` curve `C` has univariate degree at most `r * t`.
3. Any `D` distinguishing `suPRG f A m` (`m ≥ 1`) from uniform by `≥ ε` yields a single-oracle
   next-element predictor with success probability `≥ 1 / p + ε / (p * m)` (and contrapositively,
   prediction hardness implies `|Pr[D(suPRG)] - Pr[D(U_m)]| < ε`).
4. Any `≤ e`-error oracle along a degree-`≤ t` curve `C` with `2 * (r * t) + 2 * e < p`
   uniquely determines `restrictCurve P C` and recovers `evalPoly P (evalCurve C a)` at all `a`.
5. Any `b`-bit reconstructible Shaltiel–Umans construction `su05Extractor encode A` is a
   `(k, ε)`-seeded extractor for every `k ≥ b` with `(2 : ℚ) / ε ≤ 2 ^ (k - b)` (`0 < ε`). -/
theorem su05_prg_and_extractor_unified_theorem (p d : ℕ) [Fact p.Prime] (hd : 1 ≤ d) :
    Nonempty (CyclicLinearGen p d) ∧
    (∀ (r : ℕ) (P : MvPolyDeg p d r), P.poly ≠ 0 →
      (rootFinset P).card ≤ r * p ^ (d - 1)) ∧
    (∀ (r t : ℕ) (P : MvPolyDeg p d r) (C : PolyCurve p d t),
      (restrictCurve P C).natDegree ≤ r * t ∧
      ∀ a : ZMod p, (restrictCurve P C).eval a = evalPoly P (evalCurve C a)) ∧
    (∀ (m : ℕ) (_hm : 0 < m) (f : (Fin d → ZMod p) → ZMod p) (A : CyclicLinearGen p d)
      (D : (Fin m → ZMod p) → Bool) (ε : ℚ),
      (∀ (flip : Bool) (i : Fin m) (u : Fin m → ZMod p) (y z : ZMod p),
        unifExpect (fun x : Fin d → ZMod p =>
          boolToRat (decide (yaoNextPredictor (fun v => xor flip (D v)) i u y z
            (prgPrefix f A i x) = f (orbitPoint A x i.val)))) <
          (1 : ℚ) / p + ε / ((p : ℚ) * (m : ℚ))) →
      |prgAcceptProb f A D - unifAcceptProb D| < ε) ∧
    (∀ (r t e : ℕ), 2 * (r * t) + 2 * e < p →
      ∀ (P : MvPolyDeg p d r) (C : PolyCurve p d t) (y : ZMod p → ZMod p),
        hammingDistField (fun a => evalPoly P (evalCurve C a)) y ≤ e →
        ∃! g : Polynomial (ZMod p),
          g.natDegree ≤ r * t ∧
          hammingDistField (fun a => g.eval a) y ≤ e ∧
          ∀ a : ZMod p, g.eval a = evalPoly P (evalCurve C a)) ∧
    (∀ {Src : Type} [Fintype Src] [DecidableEq Src] {r m b k : ℕ} {ε : ℚ},
      0 < ε → b ≤ k → (2 : ℚ) / ε ≤ (2 ^ (k - b) : ℚ) →
      ∀ (encode : Src → MvPolyDeg p d r) (A : CyclicLinearGen p d),
        HasShortAdviceReconstruction (su05Extractor (m := m) encode A) b (ε / 2) →
        IsSeededExtractor (su05Extractor (m := m) encode A) k ε) := by
  refine ⟨exists_cyclicLinearGen p d hd,
    fun r P hne => card_roots_le hd P hne,
    fun r t P C => ⟨restrictCurve_natDegree_le P C, eval_restrictCurve P C⟩,
    fun m hm f A D ε hhard => su05_hardness_implies_prg hm f A D hhard,
    fun r t e hdist P C y herr => su05_predictor_to_small_advice_reconstruction hdist P C y herr,
    fun hε hbk hgap encode A hrecon =>
      su05_min_entropy_extractor_bridge encode A hrecon
        (min_entropy_threshold_sufficient hε hbk hgap)⟩

/-! ## Section 2: Sharpness Lower Bounds (Seed Necessity & Low-Degree Threshold) -/

/-- Flat uniform distribution supported on a nonempty finite subset `S : Finset α`: assigns
probability `1 / |S|` to each `a ∈ S` and `0` outside `S`. -/
def flatDist {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) (hS : S.Nonempty) :
    FinDist α where
  prob a := if a ∈ S then (1 : ℚ) / (S.card : ℚ) else 0
  nonneg a := by
    by_cases ha : a ∈ S
    · simp only [ha, ↓reduceIte]
      positivity
    · simp [ha]
  sum_eq_one := by
    have hcard : (S.card : ℚ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hS).ne'
    calc (∑ a : α, if a ∈ S then (1 : ℚ) / (S.card : ℚ) else 0)
        = ∑ _a ∈ S, ((1 : ℚ) / (S.card : ℚ)) := by
          rw [← Finset.sum_filter]
          congr 1
          ext a
          simp
      _ = (S.card : ℚ) * ((1 : ℚ) / (S.card : ℚ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = 1 := by field_simp [hcard]

/-- A flat distribution on `S` with `2 ^ k ≤ S.card` is a valid min-entropy-`k` source. -/
theorem flatDist_minEntropy {α : Type*} [Fintype α] [DecidableEq α]
    {S : Finset α} (hS : S.Nonempty) {k : ℕ} (hcard : 2 ^ k ≤ S.card) :
    MinEntropySource (flatDist S hS) k := by
  intro a
  unfold flatDist
  by_cases ha : a ∈ S
  · simp only [ha, ↓reduceIte]
    have h2k_pos : (0 : ℚ) < (2 ^ k : ℚ) := by positivity
    have hle : (2 ^ k : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hcard
    exact one_div_le_one_div_of_le h2k_pos hle
  · simp only [ha, ↓reduceIte]
    positivity

/-- Pushing a flat distribution on `S` through a function `E : α → Bool` that is constant with
value `c` on `S` yields a point mass at `c` whose statistical distance from `unifDist Bool` is
**exact `1 / 2`**! -/
theorem statDist_pushforward_flat_const {α : Type*} [Fintype α] [DecidableEq α]
    {S : Finset α} (hS : S.Nonempty) (E : α → Bool) (c : Bool)
    (hconst : ∀ a ∈ S, E a = c) :
    statDist (pushforwardDist (flatDist S hS) E) (unifDist Bool) = 1 / 2 := by
  have hprob_c : (pushforwardDist (flatDist S hS) E).prob c = 1 := by
    change ∑ a ∈ Finset.univ.filter (fun a : α => E a = c), (flatDist S hS).prob a = 1
    have hsub : S ⊆ Finset.univ.filter (fun a : α => E a = c) := by
      intro a ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, hconst a ha⟩
    have hzero : ∀ a ∈ Finset.univ.filter (fun a : α => E a = c), a ∉ S →
        (flatDist S hS).prob a = 0 := by
      intro a _ hna
      simp [flatDist, hna]
    rw [← Finset.sum_subset hsub hzero]
    have hcard : (S.card : ℚ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hS).ne'
    have hsum : (∑ a ∈ S, (flatDist S hS).prob a) = ∑ _a ∈ S, ((1 : ℚ) / (S.card : ℚ)) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      simp [flatDist, ha]
    rw [hsum, Finset.sum_const, nsmul_eq_mul]
    field_simp [hcard]
  have hprob_notc : (pushforwardDist (flatDist S hS) E).prob (!c) = 0 := by
    change ∑ a ∈ Finset.univ.filter (fun a : α => E a = !c), (flatDist S hS).prob a = 0
    refine Finset.sum_eq_zero fun a ha => ?_
    have hEa : E a = !c := (Finset.mem_filter.mp ha).2
    have hna : a ∉ S := by
      intro hmem
      have h1 := hconst a hmem
      rw [h1] at hEa
      cases c <;> simp at hEa
    simp [flatDist, hna]
  have hunif : ∀ b : Bool, (unifDist Bool).prob b = 1 / 2 := by
    intro b
    change (1 : ℚ) / (Fintype.card Bool : ℚ) = 1 / 2
    norm_num
  unfold statDist
  cases c
  · -- `c = false`, `!c = true`
    have hF : (pushforwardDist (flatDist S hS) E).prob false = 1 := hprob_c
    have hT : (pushforwardDist (flatDist S hS) E).prob true = 0 := hprob_notc
    rw [Fintype.sum_bool, hT, hF, hunif true, hunif false]
    norm_num
  · -- `c = true`, `!c = false`
    have hT : (pushforwardDist (flatDist S hS) E).prob true = 1 := hprob_c
    have hF : (pushforwardDist (flatDist S hS) E).prob false = 0 := hprob_notc
    rw [Fintype.sum_bool, hT, hF, hunif true, hunif false]
    norm_num

/-- **Flagship Theorem 5a (Min-Entropy Seed Necessity Sharpness):**
For every input length `N ≥ 1` and every deterministic seedless extractor
`E : (Fin N → Bool) → Bool`, there exists a valid `(N - 1)`-min-entropy source `X` on
`{0, 1}^N` such that `statDist (pushforwardDist X E) (unifDist Bool) = 1 / 2`!
Consequently, NO seedless function can extract even 1 bit at error `< 1 / 2` from all
`(N - 1)`-min-entropy sources — proving the random seed `s` in Shaltiel–Umans is strictly
necessary! -/
theorem no_seedless_extractor_min_entropy_n_sub_one {N : ℕ} (hN : 1 ≤ N)
    (E : (Fin N → Bool) → Bool) :
    ∃ X : FinDist (Fin N → Bool),
      MinEntropySource X (N - 1) ∧
      statDist (pushforwardDist X E) (unifDist Bool) = 1 / 2 := by
  let S0 := Finset.univ.filter fun x : Fin N → Bool => E x = false
  let S1 := Finset.univ.filter fun x : Fin N → Bool => E x = true
  have hsum_card : S0.card + S1.card = 2 ^ N := by
    have hdisj : Disjoint S0 S1 := by
      rw [Finset.disjoint_filter]
      intro x _ h0 h1
      rw [h0] at h1
      exact Bool.false_ne_true h1
    have hunion : S0 ∪ S1 = Finset.univ := by
      ext x
      simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases E x <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool]
  have hpow_split : 2 ^ N = 2 ^ (N - 1) + 2 ^ (N - 1) := by
    have hN_eq : N = (N - 1) + 1 := (Nat.sub_add_cancel hN).symm
    conv_lhs => rw [hN_eq, pow_succ]
    ring
  have hpos : 0 < 2 ^ (N - 1) := pow_pos (by norm_num) (N - 1)
  by_cases h0 : 2 ^ (N - 1) ≤ S0.card
  · have hne : S0.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le hpos h0)
    refine ⟨flatDist S0 hne, flatDist_minEntropy hne h0, ?_⟩
    exact statDist_pushforward_flat_const hne E false fun x hx => (Finset.mem_filter.mp hx).2
  · have h1 : 2 ^ (N - 1) ≤ S1.card := by omega
    have hne : S1.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le hpos h1)
    refine ⟨flatDist S1 hne, flatDist_minEntropy hne h1, ?_⟩
    exact statDist_pushforward_flat_const hne E true fun x hx => (Finset.mem_filter.mp hx).2

/-- **Flagship Theorem 5b (Low-Degree Threshold Sharpness — Fermat's Little Theorem):**
Over every prime field `𝔽_p`, the two formal polynomials `X ^ p` and `X` in `(ZMod p)[X]`
are **distinct** (`X ^ p ≠ X`), yet evaluate identically at **every** point `a ∈ 𝔽_p`
(`(X ^ p).eval a = X.eval a`)! Thus the degree bound `deg < p` is strictly sharp for unique
Reed–Solomon curve interpolation and Reed–Muller determination over `𝔽_p`. -/
theorem deg_lt_p_sharpness_fermat (p : ℕ) [hp : Fact p.Prime] :
    (Polynomial.X ^ p : Polynomial (ZMod p)) ≠ Polynomial.X ∧
    (Polynomial.X ^ p : Polynomial (ZMod p)).natDegree = p ∧
    (Polynomial.X : Polynomial (ZMod p)).natDegree = 1 ∧
    ∀ a : ZMod p, (Polynomial.X ^ p : Polynomial (ZMod p)).eval a =
      (Polynomial.X : Polynomial (ZMod p)).eval a := by
  have hp_gt1 : 1 < p := hp.out.one_lt
  refine ⟨?_, Polynomial.natDegree_X_pow p, Polynomial.natDegree_X, ?_⟩
  · intro heq
    have hdeg := congrArg Polynomial.natDegree heq
    rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X] at hdeg
    omega
  · intro a
    rw [Polynomial.eval_pow, Polynomial.eval_X]
    exact ZMod.pow_card a

/-! ## Section 3: Kernel-Checked Concrete Witnesses over `𝔽_5` (`p = 5`, `d = 2`) -/

/-- Prime instance `Fact (Nat.Prime 5)` for concrete `𝔽_5` witnesses. -/
instance factPrime5 : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Explicit companion matrix `A5 ∈ GL_2(𝔽_5)` of the primitive polynomial `T^2 + T + 2 ∈ 𝔽_5[T]`:
`A5 = [[0, 3], [1, 4]]` (since `-2 ≡ 3 (mod 5)` and `-1 ≡ 4 (mod 5)`), generating all `24`
nonzero vectors of `𝔽_5^2 \ {0}` in a single cycle! -/
def matA5 : Matrix (Fin 2) (Fin 2) (ZMod 5) :=
  !![0, 3; 1, 4]

/-- Explicit inverse matrix `A5⁻¹ = [[2, 1], [2, 0]] ∈ GL_2(𝔽_5)` of `matA5` (since
`A5 = [[0, 3], [1, 4]]` has `det(A5) = -3 ≡ 2 (mod 5)` and `2⁻¹ ≡ 3 (mod 5)`). -/
def matA5Inv : Matrix (Fin 2) (Fin 2) (ZMod 5) :=
  !![2, 1; 2, 0]

/-- Kernel-checked left-inverse identity `matA5Inv * matA5 = 1`. -/
theorem matA5Inv_mul : matA5Inv * matA5 = 1 := by decide

/-- Kernel-checked right-inverse identity `matA5 * matA5Inv = 1`. -/
theorem matA5_mul_inv : matA5 * matA5Inv = 1 := by decide

/-- Helper square `matA5 ^ 2 = !![3, 2; 4, 4]`, speeding up power verification by repeated squaring. -/
theorem matA5_pow_2 : matA5 ^ 2 = !![3, 2; 4, 4] := by decide

/-- Helper fourth power `matA5 ^ 4 = !![2, 4; 3, 4]`. -/
theorem matA5_pow_4 : matA5 ^ 4 = !![2, 4; 3, 4] := by
  have h : matA5 ^ 4 = matA5 ^ 2 * matA5 ^ 2 := by rw [← pow_add]
  rw [h, matA5_pow_2]
  decide

/-- Helper eighth power `matA5 ^ 8 = !![1, 4; 3, 3]`. -/
theorem matA5_pow_8 : matA5 ^ 8 = !![1, 4; 3, 3] := by
  have h : matA5 ^ 8 = matA5 ^ 4 * matA5 ^ 4 := by rw [← pow_add]
  rw [h, matA5_pow_4]
  decide

/-- Helper twelfth power `matA5 ^ 12 = !![4, 0; 0, 4]` (`-I`). -/
theorem matA5_pow_12 : matA5 ^ 12 = !![4, 0; 0, 4] := by
  have h : matA5 ^ 12 = matA5 ^ 8 * matA5 ^ 4 := by rw [← pow_add]
  rw [h, matA5_pow_8, matA5_pow_4]
  decide

/-- Kernel-checked full-period identity `matA5 ^ 24 = 1`. -/
theorem matA5_pow_24 : matA5 ^ 24 = 1 := by
  have h : matA5 ^ 24 = matA5 ^ 12 * matA5 ^ 12 := by rw [← pow_add]
  rw [h, matA5_pow_12]
  decide

/-- Kernel-checked proper-divisor non-triviality: `matA5 ^ 12 ≠ 1` and `matA5 ^ 8 ≠ 1`
(confirming exact multiplicative order `24`). -/
theorem matA5_order_exact : matA5 ^ 12 ≠ 1 ∧ matA5 ^ 8 ≠ 1 ∧ matA5 ^ 24 = 1 := by
  refine ⟨?_, ?_, matA5_pow_24⟩
  · rw [matA5_pow_12]; decide
  · rw [matA5_pow_8]; decide

/-- Iterated step `stepA5 k v = (matA5 ^ k) *ᵥ v` computed linearly in `k` for fast kernel checks. -/
def stepA5 : ℕ → (Fin 2 → ZMod 5) → (Fin 2 → ZMod 5)
  | 0, v => v
  | k + 1, v => matA5 *ᵥ stepA5 k v

/-- `stepA5 k v` equals `(matA5 ^ k) *ᵥ v` for all `k : ℕ` and `v : Fin 2 → ZMod 5`. -/
theorem stepA5_eq_pow_mulVec (k : ℕ) (v : Fin 2 → ZMod 5) :
    stepA5 k v = (matA5 ^ k) *ᵥ v := by
  induction k with
  | zero => simp [stepA5]
  | succ k ih =>
    simp only [stepA5, ih, Matrix.mulVec_mulVec, pow_succ']

/-- Kernel-checked transitivity of `matA5` on all `24` nonzero vectors of `𝔽_5^2 \ {0}`! -/
theorem matA5_transitive_nonzero :
    ∀ x y : Fin 2 → ZMod 5, x ≠ 0 → y ≠ 0 →
      ∃ k : ℕ, k < 24 ∧ (matA5 ^ k) *ᵥ x = y := by
  have hdec : ∀ x y : Fin 2 → ZMod 5, x ≠ 0 → y ≠ 0 →
      ∃ k : Fin 24, stepA5 k.val x = y := by decide
  intro x y hx hy
  obtain ⟨k, hk⟩ := hdec x y hx hy
  exact ⟨k.val, k.isLt, (stepA5_eq_pow_mulVec k.val x).symm.trans hk⟩

/-- Concrete `CyclicLinearGen 5 2` witness realized by `matA5` over `𝔽_5^2`. -/
def cyclicGenF5 : CyclicLinearGen 5 2 where
  mat := matA5
  inv := matA5Inv
  inv_mul := matA5Inv_mul
  mul_inv := matA5_mul_inv
  pow_order_eq_one := matA5_pow_24
  transitive_nonzero := matA5_transitive_nonzero

/-- Concrete degree-`2` bivariate polynomial evaluation `f5(x₀, x₁) = x₀² + 2 x₀ x₁ + 1` over `𝔽_5`. -/
def f5Eval (x : Fin 2 → ZMod 5) : ZMod 5 :=
  x 0 * x 0 + 2 * x 0 * x 1 + 1

/-- Formal `MvPolyDeg 5 2 2` representation of `f5(X₀, X₁) = X₀² + 2 X₀ X₁ + 1`. -/
noncomputable def f5Poly : MvPolyDeg 5 2 2 where
  poly := MvPolynomial.X 0 ^ 2 + MvPolynomial.C 2 * MvPolynomial.X 0 * MvPolynomial.X 1 + 1
  deg_le := by
    have hX0 : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod 5)).totalDegree ≤ 1 := by
      rw [MvPolynomial.totalDegree_X]
    have hX1 : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) (ZMod 5)).totalDegree ≤ 1 := by
      rw [MvPolynomial.totalDegree_X]
    have h1 : (MvPolynomial.X (0 : Fin 2) ^ 2 : MvPolynomial (Fin 2) (ZMod 5)).totalDegree ≤ 2 := by
      calc (MvPolynomial.X (0 : Fin 2) ^ 2 : MvPolynomial (Fin 2) (ZMod 5)).totalDegree
          ≤ 2 * (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod 5)).totalDegree :=
            MvPolynomial.totalDegree_pow _ _
        _ ≤ 2 * 1 := Nat.mul_le_mul_left 2 hX0
        _ = 2 := by norm_num
    have h2 : (MvPolynomial.C (2 : ZMod 5) * MvPolynomial.X 0 * MvPolynomial.X 1 :
        MvPolynomial (Fin 2) (ZMod 5)).totalDegree ≤ 2 := by
      calc (MvPolynomial.C (2 : ZMod 5) * MvPolynomial.X 0 * MvPolynomial.X 1 :
              MvPolynomial (Fin 2) (ZMod 5)).totalDegree
          ≤ (MvPolynomial.C (2 : ZMod 5) * MvPolynomial.X 0 :
              MvPolynomial (Fin 2) (ZMod 5)).totalDegree +
            (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) (ZMod 5)).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
        _ ≤ ((MvPolynomial.C (2 : ZMod 5) : MvPolynomial (Fin 2) (ZMod 5)).totalDegree +
              (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod 5)).totalDegree) + 1 := by
            gcongr
            exact MvPolynomial.totalDegree_mul _ _
        _ ≤ (0 + 1) + 1 := by
            gcongr
            simp
        _ = 2 := by norm_num
    have h12 : (MvPolynomial.X (0 : Fin 2) ^ 2 +
        MvPolynomial.C (2 : ZMod 5) * MvPolynomial.X 0 * MvPolynomial.X 1 :
        MvPolynomial (Fin 2) (ZMod 5)).totalDegree ≤ 2 :=
      (MvPolynomial.totalDegree_add _ _).trans (max_le h1 h2)
    have h3 : (1 : MvPolynomial (Fin 2) (ZMod 5)).totalDegree ≤ 2 := by simp
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le h12 h3)

/-- `f5Poly` evaluates identically to `f5Eval` at every point of `𝔽_5^2`. -/
theorem evalPoly_f5Poly (x : Fin 2 → ZMod 5) : evalPoly f5Poly x = f5Eval x := by
  simp [evalPoly, f5Poly, f5Eval, pow_two]

/-- Seed vector `e₀ = (1, 0) ∈ 𝔽_5^2 \ {0}`. -/
def seedE0 : Fin 2 → ZMod 5 := ![1, 0]

/-- Kernel-checked 6-symbol Shaltiel–Umans PRG trajectory on `f5Eval` from `seedE0 = (1, 0)`:
computes `(f5(A^0 e₀), f5(A^1 e₀), ..., f5(A^5 e₀)) = (2, 1, 4, 1, 2, 4)`. -/
theorem suPRG_f5_witness :
    suPRG f5Eval cyclicGenF5 6 seedE0 = ![2, 1, 4, 1, 2, 4] := by
  decide

/-- Concrete linear polynomial `l5(x₀, x₁) = 2 x₀ + x₁ + 1` over `𝔽_5` (degree `≤ 1`), used to
witness exact 1-error Reed–Solomon curve recovery with `p = 5 > 2 · 1 + 2 · 1 = 4`. -/
def l5Eval (x : Fin 2 → ZMod 5) : ZMod 5 :=
  2 * x 0 + x 1 + 1

/-- Formal `MvPolyDeg 5 2 1` representation of `l5(X₀, X₁) = 2 X₀ + X₁ + 1`. -/
noncomputable def l5Poly : MvPolyDeg 5 2 1 where
  poly := MvPolynomial.C 2 * MvPolynomial.X 0 + MvPolynomial.X 1 + 1
  deg_le := by
    have hX0 : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod 5)).totalDegree ≤ 1 := by
      rw [MvPolynomial.totalDegree_X]
    have hX1 : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) (ZMod 5)).totalDegree ≤ 1 := by
      rw [MvPolynomial.totalDegree_X]
    have h0 : (MvPolynomial.C (2 : ZMod 5) * MvPolynomial.X 0 :
        MvPolynomial (Fin 2) (ZMod 5)).totalDegree ≤ 1 := by
      calc (MvPolynomial.C (2 : ZMod 5) * MvPolynomial.X 0 :
              MvPolynomial (Fin 2) (ZMod 5)).totalDegree
          ≤ (MvPolynomial.C (2 : ZMod 5) : MvPolynomial (Fin 2) (ZMod 5)).totalDegree +
            (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod 5)).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
        _ ≤ 0 + 1 := by
            gcongr
            simp
        _ = 1 := by norm_num
    have h01 : (MvPolynomial.C (2 : ZMod 5) * MvPolynomial.X 0 + MvPolynomial.X 1 :
        MvPolynomial (Fin 2) (ZMod 5)).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_add _ _).trans (max_le h0 hX1)
    have h2 : (1 : MvPolynomial (Fin 2) (ZMod 5)).totalDegree ≤ 1 := by simp
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le h01 h2)

/-- `l5Poly` evaluates identically to `l5Eval` at every point of `𝔽_5^2`. -/
theorem evalPoly_l5Poly (x : Fin 2 → ZMod 5) : evalPoly l5Poly x = l5Eval x := by
  simp [evalPoly, l5Poly, l5Eval]

/-- Corrupted received word along the affine line `a ↦ (1, 0) + a • (1, 1)` in `𝔽_5^2`:
the true restriction is `g(a) = 2(1 + a) + a + 1 = 3a + 3`, and we corrupt `a = 2` from
`3·2 + 3 = 4` to `0` (exact Hamming distance `1`). -/
def corruptedLineWordF5 (a : ZMod 5) : ZMod 5 :=
  if a = 2 then 0 else 3 * a + 3

/-- Kernel-checked Hamming distance `1` between `l5Eval` on the affine line `(1,0) + a•(1,1)`
and `corruptedLineWordF5`. -/
theorem corruptedLineWordF5_hamming_eq_one :
    hammingDistField (fun a : ZMod 5 => l5Eval (fun i => seedE0 i + (1 : ZMod 5) * a))
      corruptedLineWordF5 = 1 := by
  decide

/-- **Kernel-checked 1-error Reed–Solomon unique curve-recovery witness over `𝔽_5`:**
with `p = 5`, degree `r = 1`, line degree `t = 1`, and `e = 1` error (`2*1 + 2*1 = 4 < 5`),
`corruptedLineWordF5` uniquely decodes to `restrictCurve l5Poly (affineLineCurve seedE0 (fun _ => 1))`,
recovering the corrupted value `4` at `a = 2`! -/
theorem su05_f5_one_error_curve_recovery_witness :
    ∃! g : Polynomial (ZMod 5),
      g.natDegree ≤ 1 ∧
      hammingDistField (fun a => g.eval a) corruptedLineWordF5 ≤ 1 ∧
      (∀ a : ZMod 5, g.eval a = evalPoly l5Poly (evalCurve (affineLineCurve seedE0 (fun _ => 1)) a)) ∧
      g.eval 2 = 4 := by
  have herr : hammingDistField
      (fun a : ZMod 5 => evalPoly l5Poly (evalCurve (affineLineCurve seedE0 (fun _ => 1)) a))
      corruptedLineWordF5 ≤ 1 := by
    have hfun :
        (fun a : ZMod 5 => evalPoly l5Poly (evalCurve (affineLineCurve seedE0 (fun _ => 1)) a)) =
        (fun a : ZMod 5 => l5Eval (fun i => seedE0 i + (1 : ZMod 5) * a)) := by
      funext a
      rw [evalPoly_l5Poly, evalCurve_affineLineCurve]
    rw [hfun, corruptedLineWordF5_hamming_eq_one]
  obtain ⟨g, ⟨hg_deg, hg_err, hg_eval⟩, hg_uniq⟩ :=
    su05_predictor_to_small_advice_reconstruction (p := 5) (r := 1) (t := 1) (e := 1)
      (by decide) l5Poly (affineLineCurve seedE0 (fun _ => 1)) corruptedLineWordF5 herr
  refine ⟨g, ⟨hg_deg, hg_err, hg_eval, ?_⟩, ?_⟩
  · rw [hg_eval 2, evalPoly_l5Poly, evalCurve_affineLineCurve]
    decide
  · intro h ⟨hh_deg, hh_err, hh_eval, _⟩
    exact hg_uniq h ⟨hh_deg, hh_err, hh_eval⟩

/-- Concrete exact-orbit predictor for a constant-step linear recurrence on `𝔽_5`:
predicts `2 * v 0 + 3 * v 1` from a 2-symbol window `(v 0, v 1)`. -/
def toyLinearPredictorF5 (v : Fin 2 → ZMod 5) : ZMod 5 :=
  2 * v 0 + 3 * v 1

/-- Kernel-checked iterative orbit reconstruction witness: from just `2` anchor symbols
`(1, 2)`, `iterOrbitReconstruct toyLinearPredictorF5` deterministically generates the exact
6-symbol sequence `[1, 2, 3, 3, 0, 1]`. -/
theorem iterOrbitReconstruct_f5_witness :
    (fun k : Fin 6 => iterOrbitReconstruct toyLinearPredictorF5 ![1, 2] k.val) =
      ![1, 2, 3, 3, 0, 1] := by
  have h0 : iterOrbitReconstruct toyLinearPredictorF5 ![1, 2] 0 = 1 := by
    rw [iterOrbitReconstruct]; simp
  have h1 : iterOrbitReconstruct toyLinearPredictorF5 ![1, 2] 1 = 2 := by
    rw [iterOrbitReconstruct]; simp
  have h2 : iterOrbitReconstruct toyLinearPredictorF5 ![1, 2] 2 = 3 := by
    rw [iterOrbitReconstruct]; simp [toyLinearPredictorF5, h0, h1]; decide
  have h3 : iterOrbitReconstruct toyLinearPredictorF5 ![1, 2] 3 = 3 := by
    rw [iterOrbitReconstruct]; simp [toyLinearPredictorF5, h1, h2]; decide
  have h4 : iterOrbitReconstruct toyLinearPredictorF5 ![1, 2] 4 = 0 := by
    rw [iterOrbitReconstruct]; simp [toyLinearPredictorF5, h2, h3]; decide
  have h5 : iterOrbitReconstruct toyLinearPredictorF5 ![1, 2] 5 = 1 := by
    rw [iterOrbitReconstruct]; simp [toyLinearPredictorF5, h3, h4]; decide
  funext k
  fin_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

/-- Concrete kernel-checked min-entropy counting witness: with `b = 4` advice bits,
`ε = 1 / 8`, and min-entropy `k = 8` (`k - b = 4`, `2 ^ 4 = 16 ≥ 2 / (1 / 8) = 16`),
the extractor counting bound `(2 ^ 4 : ℚ) / (2 ^ 8 : ℚ) ≤ (1 / 8) / 2` holds with exact
equality `1 / 16 ≤ 1 / 16`! -/
theorem su05_min_entropy_counting_witness :
    (2 ^ 4 : ℚ) / (2 ^ 8 : ℚ) ≤ ((1 : ℚ) / 8) / 2 ∧
    (2 : ℚ) / ((1 : ℚ) / 8) ≤ (2 ^ (8 - 4) : ℚ) := by
  norm_num

/-- **Flagship Theorem 5 (`su05_sharpness_and_f5_witness_package`):**
Packages both sharpness theorems (seedless min-entropy impossibility at `N - 1` and Fermat
`deg < p` threshold sharpness) alongside all concrete `𝔽_5` kernel-checked witnesses. -/
theorem su05_sharpness_and_f5_witness_package :
    (∀ {N : ℕ}, 1 ≤ N → ∀ E : (Fin N → Bool) → Bool,
      ∃ X : FinDist (Fin N → Bool),
        MinEntropySource X (N - 1) ∧
        statDist (pushforwardDist X E) (unifDist Bool) = 1 / 2) ∧
    (∀ (p : ℕ) [Fact p.Prime],
      (Polynomial.X ^ p : Polynomial (ZMod p)) ≠ Polynomial.X ∧
      ∀ a : ZMod p, (Polynomial.X ^ p : Polynomial (ZMod p)).eval a =
        (Polynomial.X : Polynomial (ZMod p)).eval a) ∧
    (matA5 ^ 12 ≠ 1 ∧ matA5 ^ 8 ≠ 1 ∧ matA5 ^ 24 = 1) ∧
    (suPRG f5Eval cyclicGenF5 6 seedE0 = ![2, 1, 4, 1, 2, 4]) ∧
    (∃! g : Polynomial (ZMod 5),
      g.natDegree ≤ 1 ∧
      hammingDistField (fun a => g.eval a) corruptedLineWordF5 ≤ 1 ∧
      (∀ a : ZMod 5, g.eval a = evalPoly l5Poly (evalCurve (affineLineCurve seedE0 (fun _ => 1)) a)) ∧
      g.eval 2 = 4) ∧
    ((2 ^ 4 : ℚ) / (2 ^ 8 : ℚ) ≤ ((1 : ℚ) / 8) / 2) :=
  ⟨fun hN E => no_seedless_extractor_min_entropy_n_sub_one hN E,
   fun p _ => ⟨(deg_lt_p_sharpness_fermat p).1, (deg_lt_p_sharpness_fermat p).2.2.2⟩,
   matA5_order_exact,
   suPRG_f5_witness,
   su05_f5_one_error_curve_recovery_witness,
   su05_min_entropy_counting_witness.1⟩

end PNP.SU05ExtractorPRGMainAndSharpnessTheorem
