/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.GKV12SpectralCorrelationCore
import PNP.GKV12BlockVsSymmetricTheorem

/-!
# Switch-Symmetric Step-Wise Optimality, Table 1 Search, & `p = 3` Optimality (GKV12)

Zero-black-box Lean 4 mechanization of Sections 5, 6 (Table 1), and 7 of Frederic Green, Daniel
Kreymer, and Emanuele Viola, *"Block-Symmetric Polynomials Correlate with Parity Better Than
Symmetric"*, *ECCC TR12-160* (2012) and *Computational Complexity* 26 (2017)
(`doi:10.1007/s00037-017-0153-3`):

1. **Section 1 — Multilinear `{-1, 1}^n` Polynomials & Step-Wise Optimality (`§5.1`, Thm 5.2):**
   - Exact multilinear representation `MultilinearPoly n p`, parity correlation `pmCorr` (`S(t, n)`),
     and exact bridge `pmCorr_eq_corrComplex` to `corrComplex n p 2`.
   - **Lemma 5.3 (`gkv12_lem5_3_even_wlog`):** even-degree reduction for even `n`.
   - **Lemma 5.4 (`gkv12_lem5_4_step_equality`):** `S(e + x_1 k, n) = S(e + k, n - 1)`.
   - **Theorem 5.2 (`gkv12_thm5_2_step_invariance`):** for every even `n`, even `d`, and odd `p`,
     `max_{deg ≤ d} |S(t, n - 1)| = max_{deg ≤ d} |S(t, n)|`.
   - Exact affine `{0, 1}^n ↔ {-1, 1}^n` symmetric polynomial conversion `symToPM` and explicit
     Definition 5.5 switch-symmetric lift `switchSymFromSym`.
2. **Section 2 — `p = 3` Spectral Decomposition (`ω² A_2` Repair), Taylor Interval Arithmetic,
   Table 1 `(4, 3)` Exhaustive Kernel `decide` Certificate, & Theorem 1.5 (`§5.2`, `§6`):**
   - Exact repaired `p = 3` decomposition `gkv12_p3_omega_decomp` (fixing TR12-160 L2367/2377's
     typo `ω A_2` to `ω² A_2`) and `norm_betaSpec_p3_sq`.
   - Elementary MVT Taylor bounds `cos_taylor6_bounds` and `sin_taylor7_bounds` certifying the
     scale-`10^5` cosine table `cosTab18Lo`/`cosTab18Hi` for `cos(j π / 18)` (`j = 0..9`).
   - Pure kernel `decide` (zero `native_decide`) exhaustive interval verification over all `81`
     normalized degree-`≤ 4` `ZMod 3` symmetric tuples × `18` residues (`gkv12_table1_4_3_cert`),
     proving `57.701 ≤ max_c |β(c, n)|^2 ≤ 57.707` independently of `n` (`|β| ≈ 7.5963`).
   - General meta-theorem `gkv12_thm1_5_general_from_beta_gap` and unconditional **Theorem 1.5**
     (`gkv12_thm1_5_switch_beats_sym_4_3`): for all sufficiently large even `n`, an explicit
     degree-`≤ 4` switch-symmetric polynomial mod `3` beats every degree-`≤ 4` symmetric
     polynomial by constant factor `> 1.015` (reflecting `1 / cos(π / 18) ≈ 1.01543`).
3. **Section 3 — Theorem 7.1 (`p = 3` Optimality of `β*`) & Concrete Table 1 `(2, 3)` Witness:**
   - **Theorem 7.1 (`gkv12_thm7_1_p3_beta_optimal`):** for every odd `D ≥ 3`, every `n : ℕ`, and
     every arbitrary function `r : ℕ → ℤ`, `‖betaSpec 3 D n 1 r‖ ≤ ‖betaStar n 3 1 D‖`.
-/

set_option autoImplicit false

namespace PNP.GKV12SwitchSymmetricAndSearch

open scoped BigOperators
open Complex Real Finset
open PNP.GKV12SpectralCorrelationCore
open PNP.GKV12BlockVsSymmetricTheorem

/-! ## Section 1: Multilinear `{-1, 1}^n` Polynomials & Theorem 5.2 (`§5.1`) -/

/-- Signed Boolean value mapping `false ↦ 1` and `true ↦ -1`. -/
def pmBit (b : Bool) : ℤ := if b then -1 else 1

/-- Monomial product `∏_{i ∈ S} pmBit (x i)` in `{-1, 1}^n`. -/
def pmMonom {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : ℤ :=
  ∏ i ∈ S, pmBit (x i)

/-- Multilinear polynomial in `n` variables over `ZMod p`, represented by its coefficient on each
subset `S : Finset (Fin n)`. -/
abbrev MultilinearPoly (n p : ℕ) := Finset (Fin n) → ZMod p

/-- Evaluation of a `MultilinearPoly n p` on `x : Fin n → Bool` (interpreted in `{-1, 1}^n`). -/
def evalPM {n p : ℕ} (t : MultilinearPoly n p) (x : Fin n → Bool) : ZMod p :=
  ∑ S : Finset (Fin n), t S * (pmMonom S x : ZMod p)

/-- Parity correlation `S(t, n) = 2^{-n} ∑_{x ∈ {-1, 1}^n} (∏ x_i) ζ_p^{t(x)}`. -/
noncomputable def pmCorr {n p : ℕ} [NeZero p] (t : MultilinearPoly n p) : ℂ :=
  ((2 : ℂ) ^ n)⁻¹ * ∑ x : Fin n → Bool,
    (∏ i : Fin n, (pmBit (x i) : ℂ)) * zetaPow p ((evalPM t x).val : ℤ)

/-- Degree upper bound: every nonzero monomial of `t` has cardinality `≤ d`. -/
def HasDegLe {n p : ℕ} (d : ℕ) (t : MultilinearPoly n p) : Prop :=
  ∀ S : Finset (Fin n), t S ≠ 0 → S.card ≤ d

/-- Even polynomial (Definition 5.1): every nonzero monomial has even degree. -/
def IsEvenPoly {n p : ℕ} (t : MultilinearPoly n p) : Prop :=
  ∀ S : Finset (Fin n), t S ≠ 0 → S.card % 2 = 0

/-- Odd polynomial (Definition 5.1): every nonzero monomial has odd degree. -/
def IsOddPoly {n p : ℕ} (t : MultilinearPoly n p) : Prop :=
  ∀ S : Finset (Fin n), t S ≠ 0 → S.card % 2 = 1

/-- Symmetric multilinear polynomial in `{-1, 1}^n`: coefficient depends only on monomial size. -/
def IsSymPM {n p : ℕ} (t : MultilinearPoly n p) : Prop :=
  ∀ S T : Finset (Fin n), S.card = T.card → t S = t T

/-- Even-degree part of a multilinear polynomial. -/
def evenPart {n p : ℕ} (t : MultilinearPoly n p) : MultilinearPoly n p :=
  fun S => if S.card % 2 = 0 then t S else 0

/-- Odd-degree part of a multilinear polynomial. -/
def oddPart {n p : ℕ} (t : MultilinearPoly n p) : MultilinearPoly n p :=
  fun S => if S.card % 2 = 1 then t S else 0

/-- Multiplication by the first variable `x_0 ∈ {-1, 1}` (since `x_0^2 = 1`, this acts by
symmetric difference with `{0}`). -/
def mulVar0 {n p : ℕ} (hn : 0 < n) (t : MultilinearPoly n p) : MultilinearPoly n p :=
  fun S => t (symmDiff S {⟨0, hn⟩})

-- Embedding `Fin n ↪ Fin (n + 1)` via `Fin.succ`.
private def succEmb (n : ℕ) : Fin n ↪ Fin (n + 1) :=
  ⟨Fin.succ, Fin.succ_injective n⟩

/-- Monomials of `t : MultilinearPoly (n + 1) p` not containing `x_0`, viewed in `n` variables. -/
def noVar0Part {n p : ℕ} (t : MultilinearPoly (n + 1) p) : MultilinearPoly n p :=
  fun T => t (T.map (succEmb n))

/-- Monomials of `t : MultilinearPoly (n + 1) p` containing `x_0`, with `x_0` factored out. -/
def withVar0Part {n p : ℕ} (t : MultilinearPoly (n + 1) p) : MultilinearPoly n p :=
  fun T => t (insert 0 (T.map (succEmb n)))

-- Computable preimage of a `Fin (n + 1)` subset under `Fin.succ`.
private def unsuccSet {n : ℕ} (S : Finset (Fin (n + 1))) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => i.succ ∈ S)

/-- Switch-lift `e(x_1, ..., x_n) + x_0 * k(x_1, ..., x_n)` in `n + 1` variables. -/
def switchLift {n p : ℕ} (e k : MultilinearPoly n p) : MultilinearPoly (n + 1) p :=
  fun S => if (0 : Fin (n + 1)) ∈ S then k (unsuccSet S) else e (unsuccSet S)

/-- Switch-symmetric polynomial (Definition 5.5): `t = s'(x_1..x_n) + x_0 * s(x_1..x_n)` where
both `s'` (`noVar0Part t`) and `s` (`withVar0Part t`) are symmetric in the remaining variables. -/
def IsSwitchSym {n p : ℕ} (t : MultilinearPoly (n + 1) p) : Prop :=
  IsSymPM (noVar0Part t) ∧ IsSymPM (withVar0Part t)

-- Helper: `∏ i, pmBit (x i) = (-1)^(hammingWeight x)`.
private theorem prod_pmBit_eq_neg_one_pow {n : ℕ} (x : Fin n → Bool) :
    (∏ i : Fin n, (pmBit (x i) : ℂ)) = (-1 : ℂ) ^ hammingWeight x := by
  unfold hammingWeight
  have hsplit : (Finset.univ : Finset (Fin n)) =
      Finset.univ.filter (fun i => x i = true) ∪ Finset.univ.filter (fun i => x i ≠ true) := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  have hdisj : Disjoint (Finset.univ.filter (fun i => x i = true))
      (Finset.univ.filter (fun i => x i ≠ true)) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  conv_lhs => rw [hsplit, Finset.prod_union hdisj]
  have htrue : ∏ i ∈ Finset.univ.filter (fun i => x i = true), (pmBit (x i) : ℂ) =
      (-1 : ℂ) ^ (Finset.univ.filter (fun i => x i = true)).card := by
    calc _ = ∏ _i ∈ Finset.univ.filter (fun i => x i = true), (-1 : ℂ) :=
          Finset.prod_congr rfl fun i hi => by
            simp [pmBit, (Finset.mem_filter.mp hi).2]
      _ = _ := Finset.prod_const _
  have hfalse : ∏ i ∈ Finset.univ.filter (fun i => x i ≠ true), (pmBit (x i) : ℂ) = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    have hne : x i ≠ true := (Finset.mem_filter.mp hi).2
    have hf : x i = false := Bool.eq_false_iff.mpr hne
    rw [hf]; simp [pmBit]
  rw [htrue, hfalse, mul_one]

/-- Exact equality between `{-1, 1}^n` parity correlation `pmCorr` and `{0, 1}^n` correlation
`corrComplex n p 2`. -/
theorem pmCorr_eq_corrComplex {n p : ℕ} [NeZero p] (t : MultilinearPoly n p) :
    pmCorr t = corrComplex n p 2 (fun x => ((evalPM t x).val : ℤ)) := by
  unfold pmCorr corrComplex
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [prod_pmBit_eq_neg_one_pow, zetaPow_two_nat, mul_comm]

-- Helper: `pmBit (!b) = -pmBit b`.
private theorem pmBit_not (b : Bool) : pmBit (!b) = -pmBit b := by
  cases b <;> rfl

-- Helper: `pmBit b * pmBit b = 1`.
private theorem pmBit_mul_self (b : Bool) : pmBit b * pmBit b = 1 := by
  cases b <;> rfl

-- Helper: `pmMonom S (!x) = (-1)^S.card * pmMonom S x`.
private theorem pmMonom_not {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    pmMonom S (fun i => !(x i)) = (-1 : ℤ) ^ S.card * pmMonom S x := by
  unfold pmMonom
  calc ∏ i ∈ S, pmBit (!(x i))
      = ∏ i ∈ S, ((-1 : ℤ) * pmBit (x i)) :=
        Finset.prod_congr rfl fun i _ => by rw [pmBit_not]; ring
    _ = (∏ _i ∈ S, (-1 : ℤ)) * ∏ i ∈ S, pmBit (x i) := Finset.prod_mul_distrib
    _ = (-1 : ℤ) ^ S.card * ∏ i ∈ S, pmBit (x i) := by rw [Finset.prod_const]

-- Helper: `pmMonom (symmDiff S {i0}) x = pmBit (x i0) * pmMonom S x`.
private theorem pmMonom_symmDiff_singleton {n : ℕ} (i0 : Fin n) (S : Finset (Fin n))
    (x : Fin n → Bool) :
    pmMonom (symmDiff S {i0}) x = pmBit (x i0) * pmMonom S x := by
  unfold pmMonom
  by_cases h : i0 ∈ S
  · have hsd : symmDiff S {i0} = S.erase i0 := by
      ext a; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
      constructor
      · rintro (⟨ha, hne⟩ | ⟨rfl, hnot⟩)
        · exact ⟨hne, ha⟩
        · exact absurd h hnot
      · rintro ⟨hne, ha⟩; exact Or.inl ⟨ha, hne⟩
    rw [hsd, ← Finset.mul_prod_erase S _ h]
    calc ∏ i ∈ S.erase i0, pmBit (x i)
        = (pmBit (x i0) * pmBit (x i0)) * ∏ i ∈ S.erase i0, pmBit (x i) := by
          rw [pmBit_mul_self, one_mul]
      _ = pmBit (x i0) * (pmBit (x i0) * ∏ i ∈ S.erase i0, pmBit (x i)) := by ring
  · have hsd : symmDiff S {i0} = insert i0 S := by
      ext a; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
      constructor
      · rintro (⟨ha, _⟩ | ⟨rfl, _⟩); exact Or.inr ha; exact Or.inl rfl
      · rintro (rfl | ha); exact Or.inr ⟨rfl, h⟩; exact Or.inl ⟨ha, fun he => h (he ▸ ha)⟩
    rw [hsd, Finset.prod_insert h]

-- Helper: `symmDiff (symmDiff S {i0}) {i0} = S`.
private theorem symmDiff_singleton_invol {n : ℕ} (i0 : Fin n) (S : Finset (Fin n)) :
    symmDiff (symmDiff S {i0}) {i0} = S := by
  ext a
  simp only [Finset.mem_symmDiff, Finset.mem_singleton]
  tauto

-- Helper: `evalPM t x = evalPM (evenPart t) x + evalPM (oddPart t) x`.
private theorem evalPM_even_add_odd {n p : ℕ} (t : MultilinearPoly n p) (x : Fin n → Bool) :
    evalPM t x = evalPM (evenPart t) x + evalPM (oddPart t) x := by
  unfold evalPM evenPart oddPart
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases h : S.card % 2 = 0
  · simp [h]
  · have h1 : S.card % 2 = 1 := by omega
    simp [h1]

-- Helper: `evalPM e (!x) = evalPM e x` when `IsEvenPoly e`.
private theorem evalPM_not_of_even {n p : ℕ} {e : MultilinearPoly n p} (he : IsEvenPoly e)
    (x : Fin n → Bool) : evalPM e (fun i => !(x i)) = evalPM e x := by
  unfold evalPM
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases h0 : e S = 0
  · simp [h0]
  · have hev : S.card % 2 = 0 := he S h0
    have hpow : (-1 : ℤ) ^ S.card = 1 := by
      rw [show S.card = 2 * (S.card / 2) by omega, pow_mul]; norm_num
    rw [pmMonom_not, hpow, one_mul]

-- Helper: `evalPM k (!x) = -evalPM k x` when `IsOddPoly k`.
private theorem evalPM_not_of_odd {n p : ℕ} {k : MultilinearPoly n p} (hk : IsOddPoly k)
    (x : Fin n → Bool) : evalPM k (fun i => !(x i)) = -evalPM k x := by
  unfold evalPM
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases h0 : k S = 0
  · simp [h0]
  · have hodd : S.card % 2 = 1 := hk S h0
    have hpow : (-1 : ℤ) ^ S.card = -1 := by
      rw [show S.card = 2 * (S.card / 2) + 1 by omega, pow_succ, pow_mul]; norm_num
    rw [pmMonom_not, hpow]
    simp [mul_neg]

-- Helper: `evalPM (mulVar0 hn k) x = pmBit (x ⟨0, hn⟩) * evalPM k x`.
private theorem evalPM_mulVar0 {n p : ℕ} (hn : 0 < n) (k : MultilinearPoly n p)
    (x : Fin n → Bool) :
    evalPM (mulVar0 hn k) x = (pmBit (x ⟨0, hn⟩) : ZMod p) * evalPM k x := by
  unfold evalPM mulVar0
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun S _ => symmDiff S {⟨0, hn⟩}) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro S₁ _ S₂ _ h
    have := congrArg (fun T => symmDiff T {⟨0, hn⟩}) h
    simpa [symmDiff_singleton_invol] using this
  · intro T _
    exact ⟨symmDiff T {⟨0, hn⟩}, Finset.mem_univ _, symmDiff_singleton_invol _ T⟩
  · intro S _
    have hinv := symmDiff_singleton_invol ⟨0, hn⟩ S
    have hmon := pmMonom_symmDiff_singleton ⟨0, hn⟩ (symmDiff S {⟨0, hn⟩}) x
    rw [hinv] at hmon
    rw [hmon, Int.cast_mul]
    ring

-- Helper: `evalPM (f + g) x = evalPM f x + evalPM g x`.
private theorem evalPM_add {n p : ℕ} (f g : MultilinearPoly n p) (x : Fin n → Bool) :
    evalPM (fun S => f S + g S) x = evalPM f x + evalPM g x := by
  unfold evalPM
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => by ring

-- Helper: `evalPM (f - g) x = evalPM f x - evalPM g x`.
private theorem evalPM_sub {n p : ℕ} (f g : MultilinearPoly n p) (x : Fin n → Bool) :
    evalPM (fun S => f S - g S) x = evalPM f x - evalPM g x := by
  unfold evalPM
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S _ => by ring

-- Helper: `zetaPow p ((a : ZMod p).val)` agrees with `zetaPow p` on sums/negations in `ZMod p`.
private theorem zetaPow_zmod_add {p : ℕ} [NeZero p] (a b : ZMod p) :
    zetaPow p (((a + b).val : ℤ)) = zetaPow p ((a.val : ℤ)) * zetaPow p ((b.val : ℤ)) := by
  rw [← zetaPow_add]
  apply zetaPow_eq_of_modEq (NeZero.ne p)
  exact (ZMod.intCast_eq_intCast_iff _ _ p).mp (by simp)

private theorem zetaPow_zmod_sub {p : ℕ} [NeZero p] (a b : ZMod p) :
    zetaPow p (((a - b).val : ℤ)) = zetaPow p ((a.val : ℤ)) * zetaPow p (-(b.val : ℤ)) := by
  rw [← zetaPow_add]
  apply zetaPow_eq_of_modEq (NeZero.ne p)
  exact (ZMod.intCast_eq_intCast_iff _ _ p).mp (by simp [sub_eq_add_neg])

private theorem zetaPow_zmod_neg {p : ℕ} [NeZero p] (a : ZMod p) :
    zetaPow p (((-a).val : ℤ)) = zetaPow p (-(a.val : ℤ)) := by
  apply zetaPow_eq_of_modEq (NeZero.ne p)
  exact (ZMod.intCast_eq_intCast_iff _ _ p).mp (by simp)

/-- **Lemma 5.3 (`gkv12_lem5_3_even_wlog`):** Let `n ≥ 1` be even and `p ≥ 1`. For every
polynomial `t : MultilinearPoly n p`, writing `e = evenPart t` and `k = oddPart t`:
1. `e + x_0 k` and `e - x_0 k` are both even polynomials;
2. if `d` is even and `HasDegLe d t`, then both `e + x_0 k` and `e - x_0 k` have `HasDegLe d`;
3. `‖pmCorr t‖ ≤ max ‖pmCorr (e + x_0 k)‖ ‖pmCorr (e - x_0 k)‖`. -/
theorem gkv12_lem5_3_even_wlog {n p : ℕ} [NeZero p] (hn : 0 < n) (hn_even : n % 2 = 0)
    (t : MultilinearPoly n p) :
    let e := evenPart t
    let k := oddPart t
    let tPlus : MultilinearPoly n p := fun S => e S + mulVar0 hn k S
    let tMinus : MultilinearPoly n p := fun S => e S - mulVar0 hn k S
    IsEvenPoly tPlus ∧ IsEvenPoly tMinus ∧
    (∀ d, d % 2 = 0 → HasDegLe d t → HasDegLe d tPlus ∧ HasDegLe d tMinus) ∧
    ‖pmCorr t‖ ≤ max ‖pmCorr tPlus‖ ‖pmCorr tMinus‖ := by
  intro e k tPlus tMinus
  have he_even : IsEvenPoly e := by
    intro S hS
    dsimp only [e, evenPart] at hS
    by_cases h : S.card % 2 = 0
    · exact h
    · simp [h] at hS
  have hk_odd : IsOddPoly k := by
    intro S hS
    dsimp only [k, oddPart] at hS
    by_cases h : S.card % 2 = 1
    · exact h
    · simp [h] at hS
  have hsd_card : ∀ S : Finset (Fin n),
      (symmDiff S {⟨0, hn⟩}).card = if ⟨0, hn⟩ ∈ S then S.card - 1 else S.card + 1 := by
    intro S
    by_cases h : ⟨0, hn⟩ ∈ S
    · have hsd : symmDiff S {⟨0, hn⟩} = S.erase ⟨0, hn⟩ := by
        ext a; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
        constructor
        · rintro (⟨ha, hne⟩ | ⟨rfl, hnot⟩); exact ⟨hne, ha⟩; exact absurd h hnot
        · rintro ⟨hne, ha⟩; exact Or.inl ⟨ha, hne⟩
      simp only [h, ↓reduceIte, hsd, Finset.card_erase_of_mem h]
    · have hsd : symmDiff S {⟨0, hn⟩} = insert ⟨0, hn⟩ S := by
        ext a; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
        constructor
        · rintro (⟨ha, _⟩ | ⟨rfl, _⟩); exact Or.inr ha; exact Or.inl rfl
        · rintro (rfl | ha); exact Or.inr ⟨rfl, h⟩; exact Or.inl ⟨ha, fun he => h (he ▸ ha)⟩
      simp only [h, ↓reduceIte, hsd, Finset.card_insert_of_notMem h]
  have hmk_even : IsEvenPoly (mulVar0 hn k) := by
    intro S hS
    have hodd := hk_odd _ hS
    have hc := hsd_card S
    split_ifs at hc with h
    · have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨⟨0, hn⟩, h⟩
      omega
    · omega
  have htPlus_even : IsEvenPoly tPlus := by
    intro S hS
    by_cases h1 : e S = 0
    · apply hmk_even S; intro h2; apply hS; dsimp [tPlus]; simp [h1, h2]
    · exact he_even S h1
  have htMinus_even : IsEvenPoly tMinus := by
    intro S hS
    by_cases h1 : e S = 0
    · apply hmk_even S; intro h2; apply hS; dsimp [tMinus]; simp [h1, h2]
    · exact he_even S h1
  have hdeg : ∀ d, d % 2 = 0 → HasDegLe d t → HasDegLe d tPlus ∧ HasDegLe d tMinus := by
    intro d hd_even hdt
    have hle_k : ∀ S, mulVar0 hn k S ≠ 0 → S.card ≤ d := by
      intro S hS
      have hodd := hk_odd _ hS
      have ht_ne : t (symmDiff S {⟨0, hn⟩}) ≠ 0 := by
        dsimp only [mulVar0, k, oddPart] at hS
        split_ifs at hS; exact hS
      have hle := hdt _ ht_ne
      have hc := hsd_card S
      split_ifs at hc with h
      · have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨⟨0, hn⟩, h⟩
        omega
      · omega
    have hle_e : ∀ S, e S ≠ 0 → S.card ≤ d := by
      intro S hS
      dsimp only [e, evenPart] at hS
      split_ifs at hS
      · exact hdt S hS
      · exact absurd rfl hS
    constructor
    · intro S hS
      by_cases h1 : e S = 0
      · exact hle_k S (fun h2 => hS (by dsimp [tPlus]; simp [h1, h2]))
      · exact hle_e S h1
    · intro S hS
      by_cases h1 : e S = 0
      · exact hle_k S (fun h2 => hS (by dsimp [tMinus]; simp [h1, h2]))
      · exact hle_e S h1
  refine ⟨htPlus_even, htMinus_even, hdeg, ?_⟩
  -- Core Luks–Green–Kreymer–Viola averaging identity: `pmCorr t = (pmCorr tPlus + pmCorr tMinus) / 2`!
  have havg : pmCorr t = (pmCorr tPlus + pmCorr tMinus) / 2 := by
    -- First show `pmCorr t = pmCorr (e - k)` by reindexing `x ↦ !x`.
    have hneg_copy : pmCorr t = ((2 : ℂ) ^ n)⁻¹ * ∑ x : Fin n → Bool,
        (∏ i : Fin n, (pmBit (x i) : ℂ)) *
          zetaPow p (((evalPM e x - evalPM k x).val : ℤ)) := by
      unfold pmCorr
      congr 1
      refine Finset.sum_bij (fun (x : Fin n → Bool) _ => fun i => !(x i)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro x₁ _ x₂ _ h
        funext i
        have hi := congrFun h i
        simpa using congrArg Bool.not hi
      · intro y _
        exact ⟨fun i => !(y i), Finset.mem_univ _, funext fun i => Bool.not_not (y i)⟩
      · intro x _
        have hprod_not : ∏ i : Fin n, (pmBit (!(x i)) : ℂ) = ∏ i : Fin n, (pmBit (x i) : ℂ) := by
          have h1 : ∏ i : Fin n, (pmBit (!(x i)) : ℂ) =
              ∏ i : Fin n, ((-1 : ℂ) * (pmBit (x i) : ℂ)) :=
            Finset.prod_congr rfl fun i _ => by rw [pmBit_not, Int.cast_neg]; ring
          rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          have hpow : (-1 : ℂ) ^ n = 1 := by
            rw [show n = 2 * (n / 2) by omega, pow_mul]; norm_num
          rw [hpow, one_mul]
        have heval_not : evalPM e (fun i => !(x i)) - evalPM k (fun i => !(x i)) = evalPM t x := by
          rw [evalPM_not_of_even he_even, evalPM_not_of_odd hk_odd, sub_neg_eq_add,
            ← evalPM_even_add_odd]
        rw [hprod_not, heval_not]
    -- Average `pmCorr t` with `hneg_copy` and use `ζ^k + ζ^{-k} = ζ^{x_0 k} + ζ^{-x_0 k}`!
    have htwice : (2 : ℂ) * pmCorr t = pmCorr tPlus + pmCorr tMinus := by
      rw [two_mul]
      conv_lhs => rhs; rw [hneg_copy]
      unfold pmCorr
      rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← mul_add, ← mul_add]
      congr 1
      dsimp only [tPlus, tMinus]
      rw [evalPM_even_add_odd, evalPM_add, evalPM_sub, evalPM_mulVar0]
      dsimp only [e, k]
      rw [zetaPow_zmod_add, zetaPow_zmod_sub, zetaPow_zmod_add, zetaPow_zmod_sub]
      rw [← mul_add, ← mul_add]
      congr 1
      cases hx : x ⟨0, hn⟩
      · simp [pmBit]
      · simp only [pmBit, ↓reduceIte, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
          zetaPow_zmod_neg]
        have hneg_neg : zetaPow p (-((-evalPM (oddPart t) x).val : ℤ)) =
            zetaPow p ((evalPM (oddPart t) x).val : ℤ) := by
          apply zetaPow_eq_of_modEq (NeZero.ne p)
          exact (ZMod.intCast_eq_intCast_iff _ _ p).mp (by simp)
        rw [hneg_neg, add_comm]
    calc pmCorr t = (2 : ℂ) * pmCorr t / 2 := by ring
      _ = (pmCorr tPlus + pmCorr tMinus) / 2 := by rw [htwice]
  rw [havg, norm_div, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
  have htri := norm_add_le (pmCorr tPlus) (pmCorr tMinus)
  have h1 : ‖pmCorr tPlus‖ ≤ max ‖pmCorr tPlus‖ ‖pmCorr tMinus‖ := le_max_left _ _
  have h2 : ‖pmCorr tMinus‖ ≤ max ‖pmCorr tPlus‖ ‖pmCorr tMinus‖ := le_max_right _ _
  linarith

-- Helper: `noVar0Part (switchLift e k) = e`.
private theorem noVar0Part_switchLift {n p : ℕ} (e k : MultilinearPoly n p) :
    noVar0Part (switchLift e k) = e := by
  funext T
  unfold noVar0Part switchLift
  have h0 : (0 : Fin (n + 1)) ∉ T.map (succEmb n) := by simp [succEmb]
  simp only [h0, ↓reduceIte]
  congr 1
  ext i
  simp [unsuccSet, succEmb]

-- Helper: `withVar0Part (switchLift e k) = k`.
private theorem withVar0Part_switchLift {n p : ℕ} (e k : MultilinearPoly n p) :
    withVar0Part (switchLift e k) = k := by
  funext T
  unfold withVar0Part switchLift
  have h0 : (0 : Fin (n + 1)) ∈ insert 0 (T.map (succEmb n)) := Finset.mem_insert_self _ _
  simp only [h0, ↓reduceIte]
  congr 1
  ext i
  simp [unsuccSet, succEmb, Fin.succ_ne_zero]

-- Helper: `evalPM t x = evalPM (noVar0Part t) tail + pmBit (x 0) * evalPM (withVar0Part t) tail`.
private theorem evalPM_split_var0 {n p : ℕ} (t : MultilinearPoly (n + 1) p)
    (x : Fin (n + 1) → Bool) :
    evalPM t x =
      evalPM (noVar0Part t) (fun i => x i.succ) +
      (pmBit (x 0) : ZMod p) * evalPM (withVar0Part t) (fun i => x i.succ) := by
  unfold evalPM noVar0Part withVar0Part
  have hsplit : (Finset.univ : Finset (Finset (Fin (n + 1)))) =
      Finset.univ.filter (fun S => (0 : Fin (n + 1)) ∉ S) ∪
      Finset.univ.filter (fun S => (0 : Fin (n + 1)) ∈ S) := by
    ext S; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  have hdisj : Disjoint (Finset.univ.filter (fun S : Finset (Fin (n + 1)) => 0 ∉ S))
      (Finset.univ.filter (fun S : Finset (Fin (n + 1)) => 0 ∈ S)) := by
    rw [Finset.disjoint_left]; intro S h1 h2
    exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  conv_lhs => rw [hsplit, Finset.sum_union hdisj]
  congr 1
  · refine Finset.sum_bij (fun S _ => unsuccSet S) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro S₁ h₁ S₂ h₂ heq
      have h10 : (0 : Fin (n + 1)) ∉ S₁ := (Finset.mem_filter.mp h₁).2
      have h20 : (0 : Fin (n + 1)) ∉ S₂ := (Finset.mem_filter.mp h₂).2
      ext a
      cases a using Fin.cases with
      | zero => simp [h10, h20]
      | succ i =>
          have hi := Finset.ext_iff.mp heq i
          simpa [unsuccSet] using hi
    · intro T _
      refine ⟨T.map (succEmb n), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [succEmb]⟩, ?_⟩
      ext i; simp [unsuccSet, succEmb]
    · intro S hS
      have h0 : (0 : Fin (n + 1)) ∉ S := (Finset.mem_filter.mp hS).2
      have hmap : (unsuccSet S).map (succEmb n) = S := by
        ext a; cases a using Fin.cases with
        | zero => simp [succEmb, h0]
        | succ i => simp [unsuccSet, succEmb]
      rw [hmap]
      congr 1
      unfold pmMonom
      conv_lhs => rw [← hmap, Finset.prod_map]
      rfl
  · rw [Finset.mul_sum]
    refine Finset.sum_bij (fun S _ => unsuccSet S) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro S₁ h₁ S₂ h₂ heq
      have h10 : (0 : Fin (n + 1)) ∈ S₁ := (Finset.mem_filter.mp h₁).2
      have h20 : (0 : Fin (n + 1)) ∈ S₂ := (Finset.mem_filter.mp h₂).2
      ext a
      cases a using Fin.cases with
      | zero => simp [h10, h20]
      | succ i =>
          have hi := Finset.ext_iff.mp heq i
          simpa [unsuccSet] using hi
    · intro T _
      refine ⟨insert 0 (T.map (succEmb n)),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩, ?_⟩
      ext i; simp [unsuccSet, succEmb, Fin.succ_ne_zero]
    · intro S hS
      have h0 : (0 : Fin (n + 1)) ∈ S := (Finset.mem_filter.mp hS).2
      have hmap : insert 0 ((unsuccSet S).map (succEmb n)) = S := by
        ext a; cases a using Fin.cases with
        | zero => simp [h0]
        | succ i => simp [unsuccSet, succEmb, Fin.succ_ne_zero]
      rw [hmap]
      have h0not : (0 : Fin (n + 1)) ∉ (unsuccSet S).map (succEmb n) := by simp [succEmb]
      have hmon : pmMonom S x = pmBit (x 0) * pmMonom (unsuccSet S) (fun i => x i.succ) := by
        unfold pmMonom
        conv_lhs => rw [← hmap, Finset.prod_insert h0not, Finset.prod_map]
        rfl
      rw [hmon, Int.cast_mul]
      ring

-- Helper: splitting a sum over `Fin (n + 1) → Bool` by `x 0 = false` vs `x 0 = true`.
private theorem sum_fin_succ_bool {n : ℕ} (f : (Fin (n + 1) → Bool) → ℂ) :
    ∑ x : Fin (n + 1) → Bool, f x =
      ∑ y : Fin n → Bool, f (Fin.cons false y) + ∑ y : Fin n → Bool, f (Fin.cons true y) := by
  have hsplit : (Finset.univ : Finset (Fin (n + 1) → Bool)) =
      Finset.univ.filter (fun x => x 0 = false) ∪ Finset.univ.filter (fun x => x 0 = true) := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases x 0 <;> simp
  have hdisj : Disjoint (Finset.univ.filter (fun x : Fin (n + 1) → Bool => x 0 = false))
      (Finset.univ.filter (fun x : Fin (n + 1) → Bool => x 0 = true)) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    have a := (Finset.mem_filter.mp h1).2
    have b := (Finset.mem_filter.mp h2).2
    rw [a] at b; exact Bool.noConfusion b
  conv_lhs => rw [hsplit, Finset.sum_union hdisj]
  congr 1
  · refine Finset.sum_bij (fun x _ => fun i => x i.succ) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x₁ h₁ x₂ h₂ heq
      funext a; cases a using Fin.cases with
      | zero => rw [(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2]
      | succ i => exact congrFun heq i
    · intro y _
      exact ⟨Fin.cons false y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
        funext fun i => by simp⟩
    · intro x hx
      have h0 := (Finset.mem_filter.mp hx).2
      congr 1
      funext a; cases a using Fin.cases with
      | zero => simpa using h0
      | succ i => simp
  · refine Finset.sum_bij (fun x _ => fun i => x i.succ) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x₁ h₁ x₂ h₂ heq
      funext a; cases a using Fin.cases with
      | zero => rw [(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2]
      | succ i => exact congrFun heq i
    · intro y _
      exact ⟨Fin.cons true y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
        funext fun i => by simp⟩
    · intro x hx
      have h0 := (Finset.mem_filter.mp hx).2
      congr 1
      funext a; cases a using Fin.cases with
      | zero => simpa using h0
      | succ i => simp

-- Core identity shared by both directions of Lemma 5.4:
-- for even `n + 1` and any `t` with even `noVar0Part t` and odd `withVar0Part t`,
-- `pmCorr t = pmCorr (noVar0Part t + withVar0Part t)`.
private theorem pmCorr_eq_collapse_var0 {n p : ℕ} [NeZero p] (hn1_even : (n + 1) % 2 = 0)
    (t : MultilinearPoly (n + 1) p) (he : IsEvenPoly (noVar0Part t))
    (hk : IsOddPoly (withVar0Part t)) :
    pmCorr t = pmCorr (fun T => noVar0Part t T + withVar0Part t T) := by
  unfold pmCorr
  rw [sum_fin_succ_bool]
  have hfalse : ∑ y : Fin n → Bool,
      (∏ i : Fin (n + 1), (pmBit (Fin.cons (α := fun _ => Bool) false y i) : ℂ)) *
        zetaPow p ((evalPM t (Fin.cons (α := fun _ => Bool) false y)).val : ℤ) =
      ∑ y : Fin n → Bool,
        (∏ i : Fin n, (pmBit (y i) : ℂ)) *
          zetaPow p ((evalPM (fun T => noVar0Part t T + withVar0Part t T) y).val : ℤ) := by
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Fin.prod_univ_succ, Fin.cons_zero]
    simp only [pmBit, Bool.false_eq_true, ↓reduceIte, Int.cast_one, one_mul, Fin.cons_succ]
    congr 1
    rw [evalPM_split_var0, evalPM_add]
    simp [pmBit]
  have htrue : ∑ y : Fin n → Bool,
      (∏ i : Fin (n + 1), (pmBit (Fin.cons (α := fun _ => Bool) true y i) : ℂ)) *
        zetaPow p ((evalPM t (Fin.cons (α := fun _ => Bool) true y)).val : ℤ) =
      ∑ y : Fin n → Bool,
        (∏ i : Fin n, (pmBit (y i) : ℂ)) *
          zetaPow p ((evalPM (fun T => noVar0Part t T + withVar0Part t T) y).val : ℤ) := by
    refine Finset.sum_bij (fun (y : Fin n → Bool) _ => fun i => !(y i)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro y₁ _ y₂ _ h
      funext i; have hi := congrFun h i; simpa using congrArg Bool.not hi
    · intro y _
      exact ⟨fun i => !(y i), Finset.mem_univ _, funext fun i => Bool.not_not (y i)⟩
    · intro y _
      rw [Fin.prod_univ_succ, Fin.cons_zero]
      have hpmt : (pmBit true : ℂ) = -1 := by simp [pmBit]
      rw [hpmt]
      simp only [Fin.cons_succ]
      -- Since `n` is odd, `(-1) * ∏ pmBit(y i) = ∏ pmBit(!(y i))`!
      have hprod_not : (-1 : ℂ) * ∏ i : Fin n, (pmBit (y i) : ℂ) =
          ∏ i : Fin n, (pmBit (!(y i)) : ℂ) := by
        have h1 : ∏ i : Fin n, (pmBit (!(y i)) : ℂ) =
            ∏ i : Fin n, ((-1 : ℂ) * (pmBit (y i) : ℂ)) :=
          Finset.prod_congr rfl fun i _ => by rw [pmBit_not, Int.cast_neg]; ring
        rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have hpow : (-1 : ℂ) ^ n = -1 := by
          rw [show n = 2 * (n / 2) + 1 by omega, pow_succ, pow_mul]; norm_num
        rw [hpow]
      rw [hprod_not]
      congr 1
      have heval : evalPM t (Fin.cons true y) =
          evalPM (fun T => noVar0Part t T + withVar0Part t T) (fun i => !(y i)) := by
        rw [evalPM_split_var0, evalPM_add, evalPM_not_of_even he, evalPM_not_of_odd hk]
        simp only [Fin.cons_zero, Fin.cons_succ, pmBit, ↓reduceIte, Int.cast_neg, Int.cast_one]
        ring
      rw [heval]
  rw [hfalse, htrue, ← two_mul, pow_succ', mul_inv]
  ring

/-- **Lemma 5.4 (`gkv12_lem5_4_step_equality`):** For every even `n + 1` and `[NeZero p]`:
1. Given even `e` and odd `k` in `n` variables, `switchLift e k` is even in `n + 1` variables and
   satisfies `pmCorr (switchLift e k) = pmCorr (e + k)`; if `d` is even and `e, k` have degree
   `≤ d`, then `switchLift e k` has degree `≤ d`.
2. Conversely, every even `t` in `n + 1` variables satisfies
   `pmCorr t = pmCorr (noVar0Part t + withVar0Part t)`, preserving `HasDegLe d`. -/
theorem gkv12_lem5_4_step_equality {n p : ℕ} [NeZero p] (hn1_even : (n + 1) % 2 = 0) :
    (∀ e k : MultilinearPoly n p, IsEvenPoly e → IsOddPoly k →
      IsEvenPoly (switchLift e k) ∧
      (∀ d, d % 2 = 0 → HasDegLe d e → HasDegLe d k → HasDegLe d (switchLift e k)) ∧
      pmCorr (switchLift e k) = pmCorr (fun T => e T + k T)) ∧
    (∀ t : MultilinearPoly (n + 1) p, IsEvenPoly t →
      IsEvenPoly (noVar0Part t) ∧ IsOddPoly (withVar0Part t) ∧
      (∀ d, HasDegLe d t → HasDegLe d (fun T => noVar0Part t T + withVar0Part t T)) ∧
      pmCorr t = pmCorr (fun T => noVar0Part t T + withVar0Part t T)) := by
  constructor
  · intro e k he hk
    have hcard_pre_not0 : ∀ S : Finset (Fin (n + 1)), (0 : Fin (n + 1)) ∉ S →
        (unsuccSet S).card = S.card := by
      intro S h0
      have hmap : (unsuccSet S).map (succEmb n) = S := by
        ext a; cases a using Fin.cases with
        | zero => simp [succEmb, h0]
        | succ i => simp [unsuccSet, succEmb]
      have hcard := congrArg Finset.card hmap
      rw [Finset.card_map] at hcard
      exact hcard
    have hcard_pre_0 : ∀ S : Finset (Fin (n + 1)), (0 : Fin (n + 1)) ∈ S →
        (unsuccSet S).card + 1 = S.card := by
      intro S h0
      have hmap : insert 0 ((unsuccSet S).map (succEmb n)) = S := by
        ext a; cases a using Fin.cases with
        | zero => simp [h0]
        | succ i => simp [unsuccSet, succEmb, Fin.succ_ne_zero]
      have h0not : (0 : Fin (n + 1)) ∉ (unsuccSet S).map (succEmb n) := by simp [succEmb]
      have hcard := congrArg Finset.card hmap
      rw [Finset.card_insert_of_notMem h0not, Finset.card_map] at hcard
      exact hcard
    have hev : IsEvenPoly (switchLift e k) := by
      intro S hS
      unfold switchLift at hS
      split_ifs at hS with h0
      · have hodd := hk _ hS
        have hc := hcard_pre_0 S h0
        omega
      · have heven := he _ hS
        have hc := hcard_pre_not0 S h0
        omega
    have hdeg : ∀ d, d % 2 = 0 → HasDegLe d e → HasDegLe d k → HasDegLe d (switchLift e k) := by
      intro d hd_ev hde hdk S hS
      unfold switchLift at hS
      split_ifs at hS with h0
      · have hodd := hk _ hS
        have hle := hdk _ hS
        have hc := hcard_pre_0 S h0
        omega
      · have hle := hde _ hS
        have hc := hcard_pre_not0 S h0
        omega
    have hcorr : pmCorr (switchLift e k) = pmCorr (fun T => e T + k T) := by
      have h1 := pmCorr_eq_collapse_var0 hn1_even (switchLift e k)
        (by rwa [noVar0Part_switchLift]) (by rwa [withVar0Part_switchLift])
      simpa [noVar0Part_switchLift, withVar0Part_switchLift] using h1
    exact ⟨hev, hdeg, hcorr⟩
  · intro t ht
    have hno : IsEvenPoly (noVar0Part t) := by
      intro T hT
      have h1 := ht _ hT
      simpa [Finset.card_map] using h1
    have hwith : IsOddPoly (withVar0Part t) := by
      intro T hT
      have h1 := ht _ hT
      have hnot : (0 : Fin (n + 1)) ∉ T.map (succEmb n) := by simp [succEmb]
      rw [Finset.card_insert_of_notMem hnot, Finset.card_map] at h1
      omega
    have hdeg : ∀ d, HasDegLe d t → HasDegLe d (fun T => noVar0Part t T + withVar0Part t T) := by
      intro d hdt T hT
      by_cases h1 : noVar0Part t T = 0
      · have h2 : withVar0Part t T ≠ 0 := by intro h; apply hT; simp [h1, h]
        have hle := hdt _ h2
        have hnot : (0 : Fin (n + 1)) ∉ T.map (succEmb n) := by simp [succEmb]
        rw [Finset.card_insert_of_notMem hnot, Finset.card_map] at hle
        omega
      · have hle := hdt _ h1
        simpa [Finset.card_map] using hle
    exact ⟨hno, hwith, hdeg, pmCorr_eq_collapse_var0 hn1_even t hno hwith⟩

/-- Maximum parity correlation `max_{deg(t) ≤ d} ‖S(t, n)‖` over all degree-`≤ d` polynomials in
`n` variables mod `p` (computed over the finite subtype of degree-`≤ d` polynomials). -/
noncomputable def maxDegCorr (n d p : ℕ) [NeZero p] : ℝ :=
  Finset.sup'
    (Finset.univ.filter (fun t : MultilinearPoly n p => ∀ S : Finset (Fin n), t S ≠ 0 → S.card ≤ d))
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ h => absurd rfl h⟩⟩
    (fun t => ‖pmCorr t‖)

/-- **Theorem 5.2 (`gkv12_thm5_2_step_invariance`):** For every even `n + 1`, even `d`, and
`[NeZero p]`:
1. Every degree-`≤ d` `t : MultilinearPoly n p` lifts to the even degree-`≤ d` polynomial
   `t' = switchLift (evenPart t) (oddPart t)` in `n + 1` variables with `pmCorr t' = pmCorr t`
   (and if `t` is symmetric, then `t'` is switch-symmetric).
2. Every degree-`≤ d` `t' : MultilinearPoly (n + 1) p` has a degree-`≤ d` `t : MultilinearPoly n p`
   with `‖pmCorr t'‖ ≤ ‖pmCorr t‖`.
3. Exact equality of optimal correlations: `maxDegCorr n d p = maxDegCorr (n + 1) d p`. -/
theorem gkv12_thm5_2_step_invariance {n d p : ℕ} [NeZero p]
    (hn1_even : (n + 1) % 2 = 0) (hd_even : d % 2 = 0) :
    (∀ t : MultilinearPoly n p, HasDegLe d t →
      let t' := switchLift (evenPart t) (oddPart t)
      HasDegLe d t' ∧ IsEvenPoly t' ∧ pmCorr t' = pmCorr t ∧ (IsSymPM t → IsSwitchSym t')) ∧
    (∀ t' : MultilinearPoly (n + 1) p, HasDegLe d t' →
      ∃ t : MultilinearPoly n p, HasDegLe d t ∧ ‖pmCorr t'‖ ≤ ‖pmCorr t‖) ∧
    maxDegCorr n d p = maxDegCorr (n + 1) d p := by
  have h1 : ∀ t : MultilinearPoly n p, HasDegLe d t →
      let t' := switchLift (evenPart t) (oddPart t)
      HasDegLe d t' ∧ IsEvenPoly t' ∧ pmCorr t' = pmCorr t ∧ (IsSymPM t → IsSwitchSym t') := by
    intro t hdt t'
    have he_ev : IsEvenPoly (evenPart t) := fun S hS => by
      dsimp only [evenPart] at hS; split_ifs at hS with h; exact h; exact absurd rfl hS
    have hk_odd : IsOddPoly (oddPart t) := fun S hS => by
      dsimp only [oddPart] at hS; split_ifs at hS with h; exact h; exact absurd rfl hS
    have he_deg : HasDegLe d (evenPart t) := fun S hS => by
      dsimp only [evenPart] at hS; split_ifs at hS with h; exact hdt S hS; exact absurd rfl hS
    have hk_deg : HasDegLe d (oddPart t) := fun S hS => by
      dsimp only [oddPart] at hS; split_ifs at hS with h; exact hdt S hS; exact absurd rfl hS
    obtain ⟨hev', hdeg', hcorr'⟩ := (gkv12_lem5_4_step_equality hn1_even).1 _ _ he_ev hk_odd
    have hsum_eq : (fun T => evenPart t T + oddPart t T) = t := by
      funext T; unfold evenPart oddPart
      by_cases h : T.card % 2 = 0
      · simp [h]
      · have h1 : T.card % 2 = 1 := by omega
        simp [h1]
    have hsw : IsSymPM t → IsSwitchSym t' := by
      intro hsym
      constructor
      · rw [noVar0Part_switchLift]
        intro S T hcard
        unfold evenPart
        rw [hcard, hsym S T hcard]
      · rw [withVar0Part_switchLift]
        intro S T hcard
        unfold oddPart
        rw [hcard, hsym S T hcard]
    exact ⟨hdeg' d hd_even he_deg hk_deg, hev', by rwa [hsum_eq] at hcorr', hsw⟩
  have h2 : ∀ t' : MultilinearPoly (n + 1) p, HasDegLe d t' →
      ∃ t : MultilinearPoly n p, HasDegLe d t ∧ ‖pmCorr t'‖ ≤ ‖pmCorr t‖ := by
    intro t' hdt'
    obtain ⟨hP_ev, hM_ev, hdegPM, hmax⟩ := gkv12_lem5_3_even_wlog (Nat.succ_pos n) hn1_even t'
    obtain ⟨hP_deg, hM_deg⟩ := hdegPM d hd_even hdt'
    let tP : MultilinearPoly (n + 1) p := fun S => evenPart t' S + mulVar0 (Nat.succ_pos n) (oddPart t') S
    let tM : MultilinearPoly (n + 1) p := fun S => evenPart t' S - mulVar0 (Nat.succ_pos n) (oddPart t') S
    by_cases hge : ‖pmCorr tM‖ ≤ ‖pmCorr tP‖
    · obtain ⟨_, _, hcol_deg, hcol_eq⟩ := (gkv12_lem5_4_step_equality hn1_even).2 tP hP_ev
      refine ⟨fun T => noVar0Part tP T + withVar0Part tP T, hcol_deg d hP_deg, ?_⟩
      rw [← hcol_eq]
      exact le_trans hmax (max_le le_rfl hge)
    · obtain ⟨_, _, hcol_deg, hcol_eq⟩ := (gkv12_lem5_4_step_equality hn1_even).2 tM hM_ev
      refine ⟨fun T => noVar0Part tM T + withVar0Part tM T, hcol_deg d hM_deg, ?_⟩
      rw [← hcol_eq]
      exact le_trans hmax (max_le (le_of_not_ge hge) le_rfl)
  refine ⟨h1, h2, le_antisymm ?_ ?_⟩
  · unfold maxDegCorr
    refine Finset.sup'_le _ _ fun t ht => ?_
    have hdt : HasDegLe d t := (Finset.mem_filter.mp ht).2
    obtain ⟨hdt', _, hcorr', _⟩ := h1 t hdt
    rw [← hcorr']
    exact Finset.le_sup' (f := fun u => ‖pmCorr u‖)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun S hS => hdt' S hS⟩)
  · unfold maxDegCorr
    refine Finset.sup'_le _ _ fun t' ht' => ?_
    have hdt' : HasDegLe d t' := (Finset.mem_filter.mp ht').2
    obtain ⟨t, hdt, hle⟩ := h2 t' hdt'
    exact le_trans hle (Finset.le_sup' (f := fun u => ‖pmCorr u‖)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun S hS => hdt S hS⟩))

/-- Explicit affine conversion of a `{0, 1}^n` degree-`≤ d` symmetric polynomial `c : Fin (d+1) → ℤ`
into a symmetric `{-1, 1}^n` `MultilinearPoly n p` for odd `p ≥ 3`. -/
def symToPM (n d p : ℕ) (c : Fin (d + 1) → ℤ) : MultilinearPoly n p :=
  fun S => ∑ j : Fin (d + 1),
    if S.card ≤ j.1 then
      (c j : ZMod p) * ((((p + 1) / 2 : ℕ) : ZMod p) ^ j.1) *
        ((-1 : ZMod p) ^ S.card) * (Nat.choose (n - S.card) (j.1 - S.card) : ZMod p)
    else 0

-- Helper: `C(hammingWeight x, j)` equals the sum over `j`-subsets of `∏_{i ∈ T} bit01 (x i)`.
private theorem choose_hammingWeight_eq_sum_powersetCard {n p : ℕ} (j : ℕ) (x : Fin n → Bool) :
    (Nat.choose (hammingWeight x) j : ZMod p) =
      ∑ T ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        ∏ i ∈ T, (if x i then (1 : ZMod p) else 0) := by
  let A : Finset (Fin n) := Finset.univ.filter (fun i => x i = true)
  have hsub : Finset.powersetCard j A ⊆ Finset.powersetCard j Finset.univ := by
    intro T hT
    rw [Finset.mem_powersetCard] at hT ⊢
    exact ⟨Finset.subset_univ _, hT.2⟩
  have hzero : ∀ T ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
      T ∉ Finset.powersetCard j A →
      ∏ i ∈ T, (if x i then (1 : ZMod p) else 0) = 0 := by
    intro T hT hnot
    rw [Finset.mem_powersetCard] at hT hnot
    have hnot_sub : ¬ (T ⊆ A) := fun hs => hnot ⟨hs, hT.2⟩
    rw [Finset.not_subset] at hnot_sub
    obtain ⟨i, hiT, hiA⟩ := hnot_sub
    have hxf : x i = false := by
      cases hx : x i
      · rfl
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hx⟩) hiA
    exact Finset.prod_eq_zero hiT (by simp [hxf])
  rw [← Finset.sum_subset hsub hzero]
  have hone : ∀ T ∈ Finset.powersetCard j A,
      ∏ i ∈ T, (if x i then (1 : ZMod p) else 0) = 1 := by
    intro T hT
    refine Finset.prod_eq_one fun i hi => ?_
    have hiA : i ∈ A := (Finset.mem_powersetCard.mp hT).1 hi
    simp [(Finset.mem_filter.mp hiA).2]
  rw [Finset.sum_congr rfl hone, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_one]
  rfl

-- Helper: number of `j`-subsets `T ⊆ univ` containing a fixed `S` with `S.card ≤ j` is `C(n - S.card, j - S.card)`.
private theorem card_powersetCard_containing {n j : ℕ} (S : Finset (Fin n)) (hSj : S.card ≤ j) :
    ((Finset.powersetCard j (Finset.univ : Finset (Fin n))).filter (fun T => S ⊆ T)).card =
      Nat.choose (n - S.card) (j - S.card) := by
  have hbij : ((Finset.powersetCard j (Finset.univ : Finset (Fin n))).filter (fun T => S ⊆ T)).card =
      (Finset.powersetCard (j - S.card) (Finset.univ \ S)).card := by
    refine Finset.card_bij (fun T _ => T \ S) ?_ ?_ ?_
    · intro T hT
      have h1 := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1
      have h2 := (Finset.mem_filter.mp hT).2
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ T) (subset_refl S),
        by rw [Finset.card_sdiff_of_subset h2, h1.2]⟩
    · intro T₁ h₁ T₂ h₂ heq
      have hsub₁ := (Finset.mem_filter.mp h₁).2
      have hsub₂ := (Finset.mem_filter.mp h₂).2
      rw [← Finset.sdiff_union_of_subset hsub₁, ← Finset.sdiff_union_of_subset hsub₂, heq]
    · intro U hU
      have hU' := Finset.mem_powersetCard.mp hU
      have hdisj : Disjoint U S := Finset.disjoint_of_subset_left hU'.1 disjoint_sdiff_self_left
      refine ⟨U ∪ S, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
        Finset.subset_union_right⟩, ?_⟩
      · rw [Finset.card_union_of_disjoint hdisj, hU'.2]; omega
      · exact Finset.union_sdiff_cancel_right hdisj
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ S),
    Finset.card_univ, Fintype.card_fin]

/-- Exact `{0, 1}^n ↔ {-1, 1}^n` evaluation, degree, symmetry, and correlation bridge for
`symToPM`: for every odd `p ≥ 3`, `symToPM n d p c` is a symmetric degree-`≤ d` multilinear
polynomial with `evalPM (symToPM n d p c) x = (symPolyEval n d c x : ZMod p)` and
`pmCorr (symToPM n d p c) = corrComplex n p 2 (symPolyEval n d c)`. -/
theorem symToPM_spec {n d p : ℕ} [NeZero p] (hp_odd : Odd p) (c : Fin (d + 1) → ℤ) :
    HasDegLe d (symToPM n d p c) ∧
    IsSymPM (symToPM n d p c) ∧
    (∀ x : Fin n → Bool, evalPM (symToPM n d p c) x = (symPolyEval n d c x : ZMod p)) ∧
    pmCorr (symToPM n d p c) = corrComplex n p 2 (symPolyEval n d c) := by
  have hdeg : HasDegLe d (symToPM n d p c) := by
    intro S hS
    by_contra hgt
    have hlt : d < S.card := Nat.lt_of_not_ge hgt
    apply hS
    unfold symToPM
    refine Finset.sum_eq_zero fun j _ => ?_
    have hnot : ¬ (S.card ≤ j.1) := by have := j.2; omega
    simp [hnot]
  have hsym : IsSymPM (symToPM n d p c) := by
    intro S T hcard
    unfold symToPM
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hcard]
  have hinv2 : (2 : ZMod p) * (((p + 1) / 2 : ℕ) : ZMod p) = 1 := by
    have hnat : 2 * ((p + 1) / 2) = p + 1 := by obtain ⟨k, rfl⟩ := hp_odd; omega
    have hcast : ((2 * ((p + 1) / 2) : ℕ) : ZMod p) = ((p + 1 : ℕ) : ZMod p) :=
      congrArg Nat.cast hnat
    simpa [Nat.cast_mul, Nat.cast_add, ZMod.natCast_self] using hcast
  have hbit : ∀ b : Bool, (if b then (1 : ZMod p) else 0) =
      (((p + 1) / 2 : ℕ) : ZMod p) * (1 - (pmBit b : ZMod p)) := by
    intro b; cases b
    · simp [pmBit]
    · simp only [pmBit, ↓reduceIte, Int.cast_neg, Int.cast_one, sub_neg_eq_add]
      rw [show (1 : ZMod p) + 1 = 2 by ring, mul_comm, hinv2]
  have heval : ∀ x : Fin n → Bool, evalPM (symToPM n d p c) x = (symPolyEval n d c x : ZMod p) := by
    intro x
    unfold symPolyEval elemSymVal
    rw [Int.cast_sum]
    -- Show each elementary symmetric degree `j` matches the corresponding `symToPM` slice!
    have hslice : ∀ j : Fin (d + 1),
        (c j : ZMod p) * (Nat.choose (hammingWeight x) j.1 : ZMod p) =
        ∑ S : Finset (Fin n),
          (if S.card ≤ j.1 then
            (c j : ZMod p) * ((((p + 1) / 2 : ℕ) : ZMod p) ^ j.1) *
              ((-1 : ZMod p) ^ S.card) * (Nat.choose (n - S.card) (j.1 - S.card) : ZMod p)
           else 0) * (pmMonom S x : ZMod p) := by
      intro j
      rw [choose_hammingWeight_eq_sum_powersetCard]
      -- Expand `∏_{i ∈ T} inv2 * (1 - pmBit (x i)) = inv2^j * ∑_{S ⊆ T} (-1)^|S| pmMonom S x`.
      have hprod_exp : ∀ T ∈ Finset.powersetCard j.1 (Finset.univ : Finset (Fin n)),
          ∏ i ∈ T, (if x i then (1 : ZMod p) else 0) =
          ((((p + 1) / 2 : ℕ) : ZMod p) ^ j.1) *
            ∑ S ∈ T.powerset, (-1 : ZMod p) ^ S.card * (pmMonom S x : ZMod p) := by
        intro T hT
        have hTcard : T.card = j.1 := (Finset.mem_powersetCard.mp hT).2
        calc ∏ i ∈ T, (if x i then (1 : ZMod p) else 0)
            = ∏ i ∈ T, ((((p + 1) / 2 : ℕ) : ZMod p) * (1 + (-(pmBit (x i) : ZMod p)))) :=
              Finset.prod_congr rfl fun i _ => by rw [hbit (x i), sub_eq_add_neg]
          _ = (∏ _i ∈ T, (((p + 1) / 2 : ℕ) : ZMod p)) *
              ∏ i ∈ T, ((1 : ZMod p) + (-(pmBit (x i) : ZMod p))) := Finset.prod_mul_distrib
          _ = ((((p + 1) / 2 : ℕ) : ZMod p) ^ j.1) *
              ∑ S ∈ T.powerset, ∏ i ∈ S, (-(pmBit (x i) : ZMod p)) := by
              rw [Finset.prod_const, hTcard, Finset.prod_one_add]
          _ = ((((p + 1) / 2 : ℕ) : ZMod p) ^ j.1) *
              ∑ S ∈ T.powerset, (-1 : ZMod p) ^ S.card * (pmMonom S x : ZMod p) := by
              congr 1
              refine Finset.sum_congr rfl fun S _ => ?_
              unfold pmMonom
              rw [Int.cast_prod]
              calc ∏ i ∈ S, (-(pmBit (x i) : ZMod p))
                  = ∏ i ∈ S, ((-1 : ZMod p) * (pmBit (x i) : ZMod p)) :=
                    Finset.prod_congr rfl fun i _ => by ring
                _ = (∏ _i ∈ S, (-1 : ZMod p)) * ∏ i ∈ S, (pmBit (x i) : ZMod p) :=
                    Finset.prod_mul_distrib
                _ = (-1 : ZMod p) ^ S.card * ∏ i ∈ S, (pmBit (x i) : ZMod p) := by
                    rw [Finset.prod_const]
      rw [Finset.sum_congr rfl hprod_exp, ← Finset.mul_sum]
      -- Swap sums over `T ∈ powersetCard j.1 univ` and `S ⊆ T`.
      have hswap : ∑ T ∈ Finset.powersetCard j.1 (Finset.univ : Finset (Fin n)),
            ∑ S ∈ T.powerset, (-1 : ZMod p) ^ S.card * (pmMonom S x : ZMod p) =
          ∑ S : Finset (Fin n),
            (if S.card ≤ j.1 then
              ((-1 : ZMod p) ^ S.card * (Nat.choose (n - S.card) (j.1 - S.card) : ZMod p)) *
                (pmMonom S x : ZMod p)
             else 0) := by
        have hind : ∀ T ∈ Finset.powersetCard j.1 (Finset.univ : Finset (Fin n)),
            ∑ S ∈ T.powerset, (-1 : ZMod p) ^ S.card * (pmMonom S x : ZMod p) =
            ∑ S : Finset (Fin n), if S ⊆ T then (-1 : ZMod p) ^ S.card * (pmMonom S x : ZMod p) else 0 := by
          intro T _
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext S; simp [Finset.mem_powerset]
        rw [Finset.sum_congr rfl hind, Finset.sum_comm]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        by_cases hle : S.card ≤ j.1
        · simp only [hle, ↓reduceIte, card_powersetCard_containing S hle]
          ring
        · have hemp : (Finset.powersetCard j.1 (Finset.univ : Finset (Fin n))).filter (fun T => S ⊆ T) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro T hT hsub
            have hTcard := (Finset.mem_powersetCard.mp hT).2
            have := Finset.card_le_card hsub
            omega
          simp [hle, hemp]
      rw [hswap, ← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      split_ifs <;> ring
    unfold evalPM symToPM
    calc ∑ S : Finset (Fin n),
          (∑ j : Fin (d + 1), if S.card ≤ j.1 then
            (c j : ZMod p) * ((((p + 1) / 2 : ℕ) : ZMod p) ^ j.1) *
              ((-1 : ZMod p) ^ S.card) * (Nat.choose (n - S.card) (j.1 - S.card) : ZMod p)
            else 0) * (pmMonom S x : ZMod p)
        = ∑ S : Finset (Fin n), ∑ j : Fin (d + 1),
            (if S.card ≤ j.1 then
              (c j : ZMod p) * ((((p + 1) / 2 : ℕ) : ZMod p) ^ j.1) *
                ((-1 : ZMod p) ^ S.card) * (Nat.choose (n - S.card) (j.1 - S.card) : ZMod p)
              else 0) * (pmMonom S x : ZMod p) :=
          Finset.sum_congr rfl fun S _ => Finset.sum_mul _ _ _
      _ = ∑ j : Fin (d + 1), ∑ S : Finset (Fin n),
            (if S.card ≤ j.1 then
              (c j : ZMod p) * ((((p + 1) / 2 : ℕ) : ZMod p) ^ j.1) *
                ((-1 : ZMod p) ^ S.card) * (Nat.choose (n - S.card) (j.1 - S.card) : ZMod p)
              else 0) * (pmMonom S x : ZMod p) := Finset.sum_comm
      _ = ∑ j : Fin (d + 1), ((c j * (Nat.choose (hammingWeight x) j.1 : ℤ) : ℤ) : ZMod p) :=
          Finset.sum_congr rfl fun j _ => by
            rw [← hslice j, Int.cast_mul, Int.cast_natCast]
  have hcorr : pmCorr (symToPM n d p c) = corrComplex n p 2 (symPolyEval n d c) := by
    rw [pmCorr_eq_corrComplex]
    unfold corrComplex
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    apply zetaPow_eq_of_modEq (NeZero.ne p)
    dsimp only
    rw [heval x]
    exact (ZMod.intCast_eq_intCast_iff _ _ p).mp (by simp)
  exact ⟨hdeg, hsym, heval, hcorr⟩

/-- Explicit switch-symmetric polynomial in `n + 1` variables built from an `n`-variable symmetric
polynomial `c : Fin (d + 1) → ℤ` via Theorem 5.2's construction. -/
def switchSymFromSym (n d p : ℕ) (c : Fin (d + 1) → ℤ) : MultilinearPoly (n + 1) p :=
  switchLift (evenPart (symToPM n d p c)) (oddPart (symToPM n d p c))

/-- Exact properties of `switchSymFromSym`: for even `n + 1`, even `d`, and odd `p`,
`switchSymFromSym n d p c` is a degree-`≤ d` switch-symmetric polynomial in `n + 1` variables
whose parity correlation equals `corrComplex n p 2 (symPolyEval n d c)`. -/
theorem switchSymFromSym_spec {n d p : ℕ} [NeZero p] (hn1_even : (n + 1) % 2 = 0)
    (hd_even : d % 2 = 0) (hp_odd : Odd p) (c : Fin (d + 1) → ℤ) :
    HasDegLe d (switchSymFromSym n d p c) ∧
    IsSwitchSym (switchSymFromSym n d p c) ∧
    pmCorr (switchSymFromSym n d p c) = corrComplex n p 2 (symPolyEval n d c) := by
  obtain ⟨hdeg, hsym, _, hcorr⟩ := symToPM_spec (n := n) (d := d) (p := p) hp_odd c
  obtain ⟨hdeg', _, hcorr', hsw⟩ := (gkv12_thm5_2_step_invariance hn1_even hd_even).1 _ hdeg
  exact ⟨hdeg', hsw hsym, hcorr'.trans hcorr⟩

/-! ## Section 2: `p = 3` Spectral Decomposition (`ω² A_2` Repair), Taylor Bounds, Table 1 `(4, 3)`
Certificate, & Theorem 1.5 -/

/-- Exact `p = 3` residue-class partition sums `A_i(r) = ∑_{k < D, r(k) ≡ i (mod 3)} (-1)^k cos(π(n - 2k)/(2D))`
for `i ∈ {0, 1, 2}` (TR12-160 §7). -/
noncomputable def p3PartSum (D n : ℕ) (r : ℕ → ℤ) (i : ℤ) : ℝ :=
  ∑ k ∈ (Finset.range D).filter (fun k => r k % 3 = i),
    (-1 : ℝ) ^ k * Real.cos (Real.pi * ((n : ℝ) - 2 * (k : ℝ)) / (2 * (D : ℝ)))

/-- **Repaired `§7` `p = 3` Spectral Decomposition (`gkv12_p3_omega_decomp`, fixing L2367/2377):**
For `ω = ζ_3 = zetaPow 3 1`, every `D, n : ℕ` and every `r : ℕ → ℤ`:
`betaSpec 3 D n 1 r = 2 * (A_0 + ω A_1 + ω² A_2)` (repairing TR12-160's typo `ω A_2`), and
`‖β‖^2 = 2((A_0 - A_1)^2 + (A_0 - A_2)^2 + (A_1 - A_2)^2) = 4((A_0 + A_1 + A_2)^2 - 3(A_0 A_1 + A_0 A_2 + A_1 A_2))`. -/
theorem gkv12_p3_omega_decomp (D n : ℕ) (r : ℕ → ℤ) :
    let ω := zetaPow 3 1
    let A0 := p3PartSum D n r 0
    let A1 := p3PartSum D n r 1
    let A2 := p3PartSum D n r 2
    betaSpec 3 D n 1 r = 2 * ((A0 : ℂ) + ω * (A1 : ℂ) + ω ^ 2 * (A2 : ℂ)) ∧
    ‖betaSpec 3 D n 1 r‖ ^ 2 =
      4 * ((A0 + A1 + A2) ^ 2 - 3 * (A0 * A1 + A0 * A2 + A1 * A2)) ∧
    ‖betaSpec 3 D n 1 r‖ ^ 2 =
      2 * ((A0 - A1) ^ 2 + (A0 - A2) ^ 2 + (A1 - A2) ^ 2) := by
  intro ω A0 A1 A2
  have hdecomp : betaSpec 3 D n 1 r = 2 * ((A0 : ℂ) + ω * (A1 : ℂ) + ω ^ 2 * (A2 : ℂ)) := by
    unfold betaSpec
    congr 1
    let S0 := (Finset.range D).filter (fun k => r k % 3 = 0)
    let S1 := (Finset.range D).filter (fun k => r k % 3 = 1)
    let S2 := (Finset.range D).filter (fun k => r k % 3 = 2)
    have hunion : Finset.range D = S0 ∪ (S1 ∪ S2) := by
      ext k; simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      constructor
      · intro hk
        have hlt : r k % 3 < 3 := Int.emod_lt_of_pos (r k) (by decide)
        have hnn : 0 ≤ r k % 3 := Int.emod_nonneg (r k) (by decide)
        omega
      · rintro (⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
    have hd12 : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]; intro k h1 h2
      have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
    have hd012 : Disjoint S0 (S1 ∪ S2) := by
      rw [Finset.disjoint_left]; intro k h0 h12
      have a := (Finset.mem_filter.mp h0).2
      rw [Finset.mem_union] at h12
      rcases h12 with h1 | h2
      · have b := (Finset.mem_filter.mp h1).2; omega
      · have b := (Finset.mem_filter.mp h2).2; omega
    rw [hunion, Finset.sum_union hd012, Finset.sum_union hd12]
    have hmod_z : ∀ (k : ℕ) (i : ℤ), r k % 3 = i → zetaPow 3 (r k) = zetaPow 3 i := by
      intro k i hi
      apply zetaPow_eq_of_modEq (by decide)
      rw [← hi]; exact (Int.mod_modEq (r k) 3).symm
    have hsum_cast : ∀ (S : Finset ℕ) (z : ℂ),
        (∀ k ∈ S, zetaPow 3 (r k) = z) →
        ∑ k ∈ S, (-1 : ℂ) ^ k * zetaPow 3 (r k) *
          (Real.cos (Real.pi * (1 : ℕ) * ((n : ℝ) - 2 * (k : ℝ)) / (2 * (D : ℝ))) : ℂ) =
        z * ((∑ k ∈ S, (-1 : ℝ) ^ k *
          Real.cos (Real.pi * ((n : ℝ) - 2 * (k : ℝ)) / (2 * (D : ℝ))) : ℝ) : ℂ) := by
      intro S z hz
      rw [Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hz k hk, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
      simp only [Nat.cast_one, mul_one]; ring
    have h0eq : ∑ k ∈ S0, (-1 : ℂ) ^ k * zetaPow 3 (r k) *
        (Real.cos (Real.pi * (1 : ℕ) * ((n : ℝ) - 2 * (k : ℝ)) / (2 * (D : ℝ))) : ℂ) = (A0 : ℂ) := by
      rw [hsum_cast S0 1 (fun k hk => by rw [hmod_z k 0 (Finset.mem_filter.mp hk).2, zetaPow_zero]),
        one_mul]; rfl
    have h1eq : ∑ k ∈ S1, (-1 : ℂ) ^ k * zetaPow 3 (r k) *
        (Real.cos (Real.pi * (1 : ℕ) * ((n : ℝ) - 2 * (k : ℝ)) / (2 * (D : ℝ))) : ℂ) = ω * (A1 : ℂ) := by
      rw [hsum_cast S1 ω (fun k hk => hmod_z k 1 (Finset.mem_filter.mp hk).2)]; rfl
    have h2eq : ∑ k ∈ S2, (-1 : ℂ) ^ k * zetaPow 3 (r k) *
        (Real.cos (Real.pi * (1 : ℕ) * ((n : ℝ) - 2 * (k : ℝ)) / (2 * (D : ℝ))) : ℂ) =
        ω ^ 2 * (A2 : ℂ) := by
      have hw2 : zetaPow 3 2 = ω ^ 2 := by
        dsimp [ω]; rw [zetaPow_pow]; congr 1
      rw [hsum_cast S2 (ω ^ 2) (fun k hk => by rw [hmod_z k 2 (Finset.mem_filter.mp hk).2, hw2])]; rfl
    rw [h0eq, h1eq, h2eq]; ring
  -- Compute `ω.re = -1/2`, `ω.im = √3/2`, `(ω^2).re = -1/2`, `(ω^2).im = -√3/2`.
  have hw_re : ω.re = -1 / 2 := by
    dsimp [ω]; unfold zetaPow
    rw [Complex.exp_ofReal_mul_I_re]
    have hpi : 2 * Real.pi * ((1 : ℤ) : ℝ) / ((3 : ℕ) : ℝ) = Real.pi - Real.pi / 3 := by
      push_cast; ring
    rw [hpi, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
  have hw_im : ω.im = Real.sqrt 3 / 2 := by
    dsimp [ω]; unfold zetaPow
    rw [Complex.exp_ofReal_mul_I_im]
    have hpi : 2 * Real.pi * ((1 : ℤ) : ℝ) / ((3 : ℕ) : ℝ) = Real.pi - Real.pi / 3 := by
      push_cast; ring
    rw [hpi, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hmul3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hre_comb : ((A0 : ℂ) + ω * (A1 : ℂ) + ω ^ 2 * (A2 : ℂ)).re = A0 - (A1 + A2) / 2 := by
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, sq, hw_re, hw_im,
      mul_zero, sub_zero]
    have h34 : Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) = 3 / 4 := by
      rw [div_mul_div_comm, hmul3]; norm_num
    rw [h34]; ring
  have him_comb : ((A0 : ℂ) + ω * (A1 : ℂ) + ω ^ 2 * (A2 : ℂ)).im = (A1 - A2) * Real.sqrt 3 / 2 := by
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, sq, hw_re, hw_im]
    ring
  have hnorm_comb : ‖(A0 : ℂ) + ω * (A1 : ℂ) + ω ^ 2 * (A2 : ℂ)‖ ^ 2 =
      (A0 + A1 + A2) ^ 2 - 3 * (A0 * A1 + A0 * A2 + A1 * A2) := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre_comb, him_comb]
    calc (A0 - (A1 + A2) / 2) * (A0 - (A1 + A2) / 2) +
          (A1 - A2) * Real.sqrt 3 / 2 * ((A1 - A2) * Real.sqrt 3 / 2)
        = (A0 - (A1 + A2) / 2) ^ 2 + (A1 - A2) ^ 2 * Real.sqrt 3 ^ 2 / 4 := by ring
      _ = (A0 + A1 + A2) ^ 2 - 3 * (A0 * A1 + A0 * A2 + A1 * A2) := by rw [hsq3]; ring
  refine ⟨hdecomp, ?_, ?_⟩
  · rw [hdecomp, norm_mul, mul_pow, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num, hnorm_comb]; ring
  · rw [hdecomp, norm_mul, mul_pow, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num, hnorm_comb]; ring

-- Elementary MVT helper: `0 ≤ f 0` and `∀ x ≥ 0, 0 ≤ f' x` implies `∀ x ≥ 0, 0 ≤ f x`.
private theorem nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ}
    (hf0 : 0 ≤ f 0) (hderiv : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hnn : ∀ x : ℝ, 0 ≤ x → 0 ≤ f' x) : ∀ x : ℝ, 0 ≤ x → 0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_iff_continuousAt.mpr fun x => (hderiv x).continuousAt).continuousOn
    · exact Differentiable.differentiableOn (fun x => (hderiv x).differentiableAt)
    · intro x hx
      rw [(hderiv x).deriv]
      exact hnn x (le_of_lt (by simpa [interior_Ici] using hx))
  intro x hx
  exact le_trans hf0 (hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx)

/-- Certified elementary Taylor degree-`6` bounds on `Real.cos x` for all `x ≥ 0`:
`1 - x²/2 + x⁴/24 - x⁶/720 ≤ cos x ≤ 1 - x²/2 + x⁴/24`. -/
theorem cos_taylor6_bounds (x : ℝ) (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x ∧
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  -- Step 1: `sin t ≤ t`.
  have h1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ t - Real.sin t :=
    nonneg_of_hasDerivAt_nonneg (by simp)
      (fun t => (hasDerivAt_id t).sub (Real.hasDerivAt_sin t))
      (fun t _ => by linarith [Real.cos_le_one t])
  -- Step 2: `1 - t^2/2 ≤ cos t`.
  have h2 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.cos t - (1 - t ^ 2 / 2) :=
    nonneg_of_hasDerivAt_nonneg (by norm_num)
      (fun t => (Real.hasDerivAt_cos t).fun_sub ((hasDerivAt_const t (1 : ℝ)).fun_sub
        ((hasDerivAt_pow 2 t).div_const 2)))
      (fun t ht => by have := h1 t ht; norm_num; linarith)
  -- Step 3: `t - t^3/6 ≤ sin t`.
  have h3 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.sin t - (t - t ^ 3 / 6) :=
    nonneg_of_hasDerivAt_nonneg (by norm_num)
      (fun t => (Real.hasDerivAt_sin t).fun_sub ((hasDerivAt_id' t).fun_sub
        ((hasDerivAt_pow 3 t).div_const 6)))
      (fun t ht => by have := h2 t ht; norm_num; linarith)
  -- Step 4: `cos t ≤ 1 - t^2/2 + t^4/24`.
  have h4 : ∀ t : ℝ, 0 ≤ t → 0 ≤ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t :=
    nonneg_of_hasDerivAt_nonneg (by norm_num)
      (fun t => (((hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 t).div_const 2)).fun_add
        ((hasDerivAt_pow 4 t).div_const 24)).fun_sub (Real.hasDerivAt_cos t))
      (fun t ht => by have := h3 t ht; norm_num; linarith)
  -- Step 5: `sin t ≤ t - t^3/6 + t^5/120`.
  have h5 : ∀ t : ℝ, 0 ≤ t → 0 ≤ (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t :=
    nonneg_of_hasDerivAt_nonneg (by norm_num)
      (fun t => (((hasDerivAt_id' t).fun_sub ((hasDerivAt_pow 3 t).div_const 6)).fun_add
        ((hasDerivAt_pow 5 t).div_const 120)).fun_sub (Real.hasDerivAt_sin t))
      (fun t ht => by have := h4 t ht; norm_num; linarith)
  -- Step 6: `1 - t^2/2 + t^4/24 - t^6/720 ≤ cos t`.
  have h6 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720) :=
    nonneg_of_hasDerivAt_nonneg (by norm_num)
      (fun t => (Real.hasDerivAt_cos t).fun_sub
        ((((hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 t).div_const 2)).fun_add
          ((hasDerivAt_pow 4 t).div_const 24)).fun_sub ((hasDerivAt_pow 6 t).div_const 720)))
      (fun t ht => by have := h5 t ht; norm_num; linarith)
  exact ⟨by linarith [h6 x hx], by linarith [h4 x hx]⟩

/-- Certified elementary Taylor degree-`7` bounds on `Real.sin x` for all `x ≥ 0`:
`x - x³/6 + x⁵/120 - x⁷/5040 ≤ sin x ≤ x - x³/6 + x⁵/120`. -/
theorem sin_taylor7_bounds (x : ℝ) (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ Real.sin x ∧
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have h5 : ∀ t : ℝ, 0 ≤ t → 0 ≤ (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t :=
    nonneg_of_hasDerivAt_nonneg (by norm_num)
      (fun t => (((hasDerivAt_id' t).fun_sub ((hasDerivAt_pow 3 t).div_const 6)).fun_add
        ((hasDerivAt_pow 5 t).div_const 120)).fun_sub (Real.hasDerivAt_sin t))
      (fun t ht => by have := (cos_taylor6_bounds t ht).2; norm_num; linarith)
  have h7 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040) :=
    nonneg_of_hasDerivAt_nonneg (by norm_num)
      (fun t => (Real.hasDerivAt_sin t).fun_sub
        ((((hasDerivAt_id' t).fun_sub ((hasDerivAt_pow 3 t).div_const 6)).fun_add
          ((hasDerivAt_pow 5 t).div_const 120)).fun_sub ((hasDerivAt_pow 7 t).div_const 5040)))
      (fun t ht => by have := (cos_taylor6_bounds t ht).1; norm_num; linarith)
  exact ⟨by linarith [h7 x hx], by linarith [h5 x hx]⟩

/-- Lower-bound table (`M = 100000`) for `cos(j π / 18)`, `j = 0, ..., 9`. -/
def cosTab18Lo : ℕ → ℤ
  | 0 => 100000
  | 1 => 98480
  | 2 => 93969
  | 3 => 86602
  | 4 => 76603
  | 5 => 64278
  | 6 => 50000
  | 7 => 34202
  | 8 => 17364
  | _ => 0

/-- Upper-bound table (`M = 100000`) for `cos(j π / 18)`, `j = 0, ..., 9`. -/
def cosTab18Hi : ℕ → ℤ
  | 0 => 100000
  | 1 => 98481
  | 2 => 93970
  | 3 => 86603
  | 4 => 76608
  | 5 => 64282
  | 6 => 50000
  | 7 => 34203
  | 8 => 17365
  | _ => 0

/-- Certified soundness of `cosTab18Lo` and `cosTab18Hi` for all `j : Fin 10`. -/
theorem cosTab18_sound (j : Fin 10) :
    (cosTab18Lo j.1 : ℝ) / 100000 ≤ Real.cos ((j.1 : ℝ) * Real.pi / 18) ∧
    Real.cos ((j.1 : ℝ) * Real.pi / 18) ≤ (cosTab18Hi j.1 : ℝ) / 100000 := by
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  -- Certify `j = 1` (`cos(π/18)`), `j = 2` (`cos(π/9)`), `j = 8` (`sin(π/18)`), `j = 7` (`sin(π/9)`).
  have hc1 : (98480 : ℝ) / 100000 ≤ Real.cos (Real.pi / 18) ∧
      Real.cos (Real.pi / 18) ≤ (98481 : ℝ) / 100000 := by
    have hlo_arg : (3.141592 : ℝ) / 18 ≤ Real.pi / 18 := by linarith
    have hhi_arg : Real.pi / 18 ≤ (3.141593 : ℝ) / 18 := by linarith
    have hmono1 : Real.cos ((3.141593 : ℝ) / 18) ≤ Real.cos (Real.pi / 18) :=
      Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith⟩ ⟨by norm_num, by linarith⟩ hhi_arg
    have hmono2 : Real.cos (Real.pi / 18) ≤ Real.cos ((3.141592 : ℝ) / 18) :=
      Real.strictAntiOn_cos.antitoneOn ⟨by norm_num, by linarith⟩ ⟨by positivity, by linarith⟩ hlo_arg
    have ht_lo := (cos_taylor6_bounds ((3.141593 : ℝ) / 18) (by norm_num)).1
    have ht_hi := (cos_taylor6_bounds ((3.141592 : ℝ) / 18) (by norm_num)).2
    constructor
    · linarith [show (98480 : ℝ) / 100000 ≤ 1 - ((3.141593 : ℝ) / 18) ^ 2 / 2 +
        ((3.141593 : ℝ) / 18) ^ 4 / 24 - ((3.141593 : ℝ) / 18) ^ 6 / 720 by norm_num]
    · linarith [show 1 - ((3.141592 : ℝ) / 18) ^ 2 / 2 +
        ((3.141592 : ℝ) / 18) ^ 4 / 24 ≤ (98481 : ℝ) / 100000 by norm_num]
  have hc2 : (93969 : ℝ) / 100000 ≤ Real.cos (2 * Real.pi / 18) ∧
      Real.cos (2 * Real.pi / 18) ≤ (93970 : ℝ) / 100000 := by
    have hlo_arg : 2 * (3.141592 : ℝ) / 18 ≤ 2 * Real.pi / 18 := by linarith
    have hhi_arg : 2 * Real.pi / 18 ≤ 2 * (3.141593 : ℝ) / 18 := by linarith
    have hmono1 : Real.cos (2 * (3.141593 : ℝ) / 18) ≤ Real.cos (2 * Real.pi / 18) :=
      Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith⟩ ⟨by norm_num, by linarith⟩ hhi_arg
    have hmono2 : Real.cos (2 * Real.pi / 18) ≤ Real.cos (2 * (3.141592 : ℝ) / 18) :=
      Real.strictAntiOn_cos.antitoneOn ⟨by norm_num, by linarith⟩ ⟨by positivity, by linarith⟩ hlo_arg
    have ht_lo := (cos_taylor6_bounds (2 * (3.141593 : ℝ) / 18) (by norm_num)).1
    have ht_hi := (cos_taylor6_bounds (2 * (3.141592 : ℝ) / 18) (by norm_num)).2
    constructor
    · linarith [show (93969 : ℝ) / 100000 ≤ 1 - (2 * (3.141593 : ℝ) / 18) ^ 2 / 2 +
        (2 * (3.141593 : ℝ) / 18) ^ 4 / 24 - (2 * (3.141593 : ℝ) / 18) ^ 6 / 720 by norm_num]
    · linarith [show 1 - (2 * (3.141592 : ℝ) / 18) ^ 2 / 2 +
        (2 * (3.141592 : ℝ) / 18) ^ 4 / 24 ≤ (93970 : ℝ) / 100000 by norm_num]
  have hs1 : (17364 : ℝ) / 100000 ≤ Real.sin (Real.pi / 18) ∧
      Real.sin (Real.pi / 18) ≤ (17365 : ℝ) / 100000 := by
    have hlo_arg : (3.141592 : ℝ) / 18 ≤ Real.pi / 18 := by linarith
    have hhi_arg : Real.pi / 18 ≤ (3.141593 : ℝ) / 18 := by linarith
    have hmono1 : Real.sin ((3.141592 : ℝ) / 18) ≤ Real.sin (Real.pi / 18) :=
      Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hlo_arg
    have hmono2 : Real.sin (Real.pi / 18) ≤ Real.sin ((3.141593 : ℝ) / 18) :=
      Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hhi_arg
    have ht_lo := (sin_taylor7_bounds ((3.141592 : ℝ) / 18) (by norm_num)).1
    have ht_hi := (sin_taylor7_bounds ((3.141593 : ℝ) / 18) (by norm_num)).2
    constructor
    · linarith [show (17364 : ℝ) / 100000 ≤ (3.141592 : ℝ) / 18 - ((3.141592 : ℝ) / 18) ^ 3 / 6 +
        ((3.141592 : ℝ) / 18) ^ 5 / 120 - ((3.141592 : ℝ) / 18) ^ 7 / 5040 by norm_num]
    · linarith [show (3.141593 : ℝ) / 18 - ((3.141593 : ℝ) / 18) ^ 3 / 6 +
        ((3.141593 : ℝ) / 18) ^ 5 / 120 ≤ (17365 : ℝ) / 100000 by norm_num]
  have hs2 : (34202 : ℝ) / 100000 ≤ Real.sin (2 * Real.pi / 18) ∧
      Real.sin (2 * Real.pi / 18) ≤ (34203 : ℝ) / 100000 := by
    have hlo_arg : 2 * (3.141592 : ℝ) / 18 ≤ 2 * Real.pi / 18 := by linarith
    have hhi_arg : 2 * Real.pi / 18 ≤ 2 * (3.141593 : ℝ) / 18 := by linarith
    have hmono1 : Real.sin (2 * (3.141592 : ℝ) / 18) ≤ Real.sin (2 * Real.pi / 18) :=
      Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hlo_arg
    have hmono2 : Real.sin (2 * Real.pi / 18) ≤ Real.sin (2 * (3.141593 : ℝ) / 18) :=
      Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hhi_arg
    have ht_lo := (sin_taylor7_bounds (2 * (3.141592 : ℝ) / 18) (by norm_num)).1
    have ht_hi := (sin_taylor7_bounds (2 * (3.141593 : ℝ) / 18) (by norm_num)).2
    constructor
    · linarith [show (34202 : ℝ) / 100000 ≤ 2 * (3.141592 : ℝ) / 18 - (2 * (3.141592 : ℝ) / 18) ^ 3 / 6 +
        (2 * (3.141592 : ℝ) / 18) ^ 5 / 120 - (2 * (3.141592 : ℝ) / 18) ^ 7 / 5040 by norm_num]
    · linarith [show 2 * (3.141593 : ℝ) / 18 - (2 * (3.141593 : ℝ) / 18) ^ 3 / 6 +
        (2 * (3.141593 : ℝ) / 18) ^ 5 / 120 ≤ (34203 : ℝ) / 100000 by norm_num]
  fin_cases j
  · simp [cosTab18Lo, cosTab18Hi]
  · simpa [cosTab18Lo, cosTab18Hi] using hc1
  · simpa [cosTab18Lo, cosTab18Hi] using hc2
  · simp only [cosTab18Lo, cosTab18Hi]; push_cast
    have harg : (3 : ℝ) * Real.pi / 18 = Real.pi / 6 := by ring
    rw [harg, Real.cos_pi_div_six]
    have hlo : (1.73204 : ℝ) ≤ Real.sqrt 3 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hhi : Real.sqrt 3 ≤ (1.73206 : ℝ) := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    constructor <;> linarith
  · simp only [cosTab18Lo, cosTab18Hi]; push_cast
    have harg : (4 : ℝ) * Real.pi / 18 = 2 * (2 * Real.pi / 18) := by ring
    rw [harg, Real.cos_two_mul]
    constructor <;> nlinarith [hc2.1, hc2.2]
  · simp only [cosTab18Lo, cosTab18Hi]; push_cast
    have harg : (5 : ℝ) * Real.pi / 18 = Real.pi / 2 - 2 * (2 * Real.pi / 18) := by ring
    rw [harg, Real.cos_pi_div_two_sub, Real.sin_two_mul]
    constructor <;> nlinarith [hc2.1, hc2.2, hs2.1, hs2.2]
  · simp only [cosTab18Lo, cosTab18Hi]; push_cast
    have harg : (6 : ℝ) * Real.pi / 18 = Real.pi / 3 := by ring
    rw [harg, Real.cos_pi_div_three]; norm_num
  · simp only [cosTab18Lo, cosTab18Hi]; push_cast
    have harg : (7 : ℝ) * Real.pi / 18 = Real.pi / 2 - 2 * Real.pi / 18 := by ring
    rw [harg, Real.cos_pi_div_two_sub]
    exact hs2
  · simp only [cosTab18Lo, cosTab18Hi]; push_cast
    have harg : (8 : ℝ) * Real.pi / 18 = Real.pi / 2 - Real.pi / 18 := by ring
    rw [harg, Real.cos_pi_div_two_sub]
    exact hs1
  · simp only [cosTab18Lo, cosTab18Hi]; push_cast
    have harg : (9 : ℝ) * Real.pi / 18 = Real.pi / 2 := by ring
    rw [harg, Real.cos_pi_div_two]; norm_num

-- Pure-`Nat` signed cosine interval helper for `r < 36`.
private def cosIv36Nat (r : ℕ) : ℤ × ℤ :=
  if r ≤ 9 then (cosTab18Lo r, cosTab18Hi r)
  else if r ≤ 18 then (-cosTab18Hi (18 - r), -cosTab18Lo (18 - r))
  else if r ≤ 27 then (-cosTab18Hi (r - 18), -cosTab18Lo (r - 18))
  else (cosTab18Lo (36 - r), cosTab18Hi (36 - r))

/-- Signed scale-`10^5` integer interval `[lo, hi]` for `cos(m π / 18)` for any `m : ℤ`. -/
def cosIv36 (m : ℤ) : ℤ × ℤ :=
  cosIv36Nat (m % 36).toNat

/-- Soundness of `cosIv36`: `(cosIv36 m).1 / 10^5 ≤ cos(m π / 18) ≤ (cosIv36 m).2 / 10^5`. -/
theorem cosIv36_sound (m : ℤ) :
    ((cosIv36 m).1 : ℝ) / 100000 ≤ Real.cos ((m : ℝ) * Real.pi / 18) ∧
    Real.cos ((m : ℝ) * Real.pi / 18) ≤ ((cosIv36 m).2 : ℝ) / 100000 := by
  let r : ℕ := (m % 36).toNat
  have hr_nn : 0 ≤ m % 36 := Int.emod_nonneg m (by decide)
  have hr_lt : m % 36 < 36 := Int.emod_lt_of_pos m (by decide)
  have hr_cast : (r : ℤ) = m % 36 := Int.toNat_of_nonneg hr_nn
  have hr_ltN : r < 36 := by omega
  have hcos_mod : Real.cos ((m : ℝ) * Real.pi / 18) = Real.cos ((r : ℝ) * Real.pi / 18) := by
    have hdiv : m = 36 * (m / 36) + (r : ℤ) := by
      rw [hr_cast]; exact (Int.mul_ediv_add_emod m 36).symm
    have harg : (m : ℝ) * Real.pi / 18 =
        (r : ℝ) * Real.pi / 18 + ((m / 36 : ℤ) : ℝ) * (2 * Real.pi) := by
      have hcast : (m : ℝ) = 36 * ((m / 36 : ℤ) : ℝ) + (r : ℝ) := by exact_mod_cast hdiv
      rw [hcast]; ring
    rw [harg, Real.cos_add_int_mul_two_pi]
  rw [hcos_mod]
  unfold cosIv36
  change ((cosIv36Nat r).1 : ℝ) / 100000 ≤ Real.cos ((r : ℝ) * Real.pi / 18) ∧
    Real.cos ((r : ℝ) * Real.pi / 18) ≤ ((cosIv36Nat r).2 : ℝ) / 100000
  unfold cosIv36Nat
  split_ifs with h1 h2 h3
  · exact cosTab18_sound ⟨r, by omega⟩
  · have harg : (r : ℝ) * Real.pi / 18 = Real.pi - ((18 - r : ℕ) : ℝ) * Real.pi / 18 := by
      rw [Nat.cast_sub h2]; push_cast; ring
    rw [harg, Real.cos_pi_sub]
    have hs := cosTab18_sound ⟨18 - r, by omega⟩
    simp only [Int.cast_neg, neg_div]
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  · have harg : (r : ℝ) * Real.pi / 18 = ((r - 18 : ℕ) : ℝ) * Real.pi / 18 + Real.pi := by
      rw [Nat.cast_sub (by omega : 18 ≤ r)]; push_cast; ring
    rw [harg, Real.cos_add_pi]
    have hs := cosTab18_sound ⟨r - 18, by omega⟩
    simp only [Int.cast_neg, neg_div]
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  · have harg : (r : ℝ) * Real.pi / 18 =
        -(((36 - r : ℕ) : ℝ) * Real.pi / 18) + 2 * Real.pi := by
      rw [Nat.cast_sub (le_of_lt hr_ltN)]; push_cast; ring
    rw [harg, Real.cos_add_two_pi, Real.cos_neg]
    exact cosTab18_sound ⟨36 - r, by omega⟩

-- Interval addition, subtraction, and squaring on `ℤ × ℤ`.
private def ivAdd (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 + b.1, a.2 + b.2)
private def ivSub (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 - b.2, a.2 - b.1)
private def ivSq (a : ℤ × ℤ) : ℤ × ℤ :=
  if 0 ≤ a.1 then (a.1 * a.1, a.2 * a.2)
  else if a.2 ≤ 0 then (a.2 * a.2, a.1 * a.1)
  else (0, max (a.1 * a.1) (a.2 * a.2))

private theorem ivAdd_sound {a b : ℤ × ℤ} {x y S : ℝ}
    (hx : (a.1 : ℝ) / S ≤ x ∧ x ≤ (a.2 : ℝ) / S)
    (hy : (b.1 : ℝ) / S ≤ y ∧ y ≤ (b.2 : ℝ) / S) :
    ((ivAdd a b).1 : ℝ) / S ≤ x + y ∧ x + y ≤ ((ivAdd a b).2 : ℝ) / S := by
  dsimp [ivAdd]; push_cast
  rw [add_div, add_div]
  exact ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩

private theorem ivSub_sound {a b : ℤ × ℤ} {x y S : ℝ}
    (hx : (a.1 : ℝ) / S ≤ x ∧ x ≤ (a.2 : ℝ) / S)
    (hy : (b.1 : ℝ) / S ≤ y ∧ y ≤ (b.2 : ℝ) / S) :
    ((ivSub a b).1 : ℝ) / S ≤ x - y ∧ x - y ≤ ((ivSub a b).2 : ℝ) / S := by
  dsimp [ivSub]; push_cast
  rw [sub_div, sub_div]
  exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

private theorem ivSq_sound {a : ℤ × ℤ} {x S : ℝ} (hS : 0 < S)
    (hx : (a.1 : ℝ) / S ≤ x ∧ x ≤ (a.2 : ℝ) / S) :
    ((ivSq a).1 : ℝ) / S ^ 2 ≤ x ^ 2 ∧ x ^ 2 ≤ ((ivSq a).2 : ℝ) / S ^ 2 := by
  have hS2 : 0 < S ^ 2 := pow_pos hS 2
  dsimp only [ivSq]
  split_ifs with h1 h2
  · have h1R : (0 : ℝ) ≤ (a.1 : ℝ) / S := div_nonneg (by exact_mod_cast h1) hS.le
    push_cast
    rw [show (a.1 : ℝ) * (a.1 : ℝ) / S ^ 2 = ((a.1 : ℝ) / S) ^ 2 by ring,
      show (a.2 : ℝ) * (a.2 : ℝ) / S ^ 2 = ((a.2 : ℝ) / S) ^ 2 by ring]
    exact ⟨by nlinarith [hx.1, h1R], by nlinarith [hx.1, hx.2, h1R]⟩
  · have h2R : (a.2 : ℝ) / S ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h2) hS.le
    push_cast
    rw [show (a.1 : ℝ) * (a.1 : ℝ) / S ^ 2 = ((a.1 : ℝ) / S) ^ 2 by ring,
      show (a.2 : ℝ) * (a.2 : ℝ) / S ^ 2 = ((a.2 : ℝ) / S) ^ 2 by ring]
    exact ⟨by nlinarith [hx.2, h2R], by nlinarith [hx.1, hx.2, h2R]⟩
  · constructor
    · simp only [Int.cast_zero, zero_div]; exact sq_nonneg x
    · have hle1 : ((a.1 : ℝ) / S) ^ 2 ≤ ((max (a.1 * a.1) (a.2 * a.2) : ℤ) : ℝ) / S ^ 2 := by
        rw [show ((a.1 : ℝ) / S) ^ 2 = ((a.1 * a.1 : ℤ) : ℝ) / S ^ 2 by push_cast; ring]
        exact div_le_div_of_nonneg_right (by exact_mod_cast le_max_left (a.1 * a.1) (a.2 * a.2)) hS2.le
      have hle2 : ((a.2 : ℝ) / S) ^ 2 ≤ ((max (a.1 * a.1) (a.2 * a.2) : ℤ) : ℝ) / S ^ 2 := by
        rw [show ((a.2 : ℝ) / S) ^ 2 = ((a.2 * a.2 : ℤ) : ℝ) / S ^ 2 by push_cast; ring]
        exact div_le_div_of_nonneg_right (by exact_mod_cast le_max_right (a.1 * a.1) (a.2 * a.2)) hS2.le
      by_cases hxn : 0 ≤ x
      · exact le_trans (by nlinarith [hx.2, hxn]) hle2
      · exact le_trans (by nlinarith [hx.1, hxn]) hle1

-- Precomputed binomial residue table `C(k, j + 1) % 3` for `k < 9`, `j < 4`.
private def binomMod3 (k j : ℕ) : ℕ :=
  match k, j with
  | 0, _ => 0
  | 1, 0 => 1 | 1, _ => 0
  | 2, 0 => 2 | 2, 1 => 1 | 2, _ => 0
  | 3, 2 => 1 | 3, _ => 0
  | 4, 0 => 1 | 4, 2 => 1 | 4, 3 => 1 | 4, _ => 0
  | 5, 0 => 2 | 5, 1 => 1 | 5, 2 => 1 | 5, 3 => 2 | 5, _ => 0
  | 6, 2 => 2 | 6, _ => 0
  | 7, 0 => 1 | 7, 2 => 2 | 7, 3 => 2 | 7, _ => 0
  | 8, 0 => 2 | 8, 1 => 1 | 8, 2 => 2 | 8, 3 => 1 | 8, _ => 0
  | _, _ => 0

private theorem binomMod3_eq (k : Fin 9) (j : Fin 4) :
    binomMod3 k.1 j.1 = Nat.choose k.1 (j.1 + 1) % 3 := by
  revert k j; decide

-- Fast pure-`Nat`-indexed per-`k` signed weight interval `(-1)^k cos((nMod - 2k) π / 18)`.
private def wIv43 (nMod k : ℕ) : ℤ × ℤ :=
  let iv := cosIv36Nat ((nMod + 36 - 2 * k) % 36)
  if k % 2 = 0 then iv else (-iv.2, -iv.1)

private def addToBucket (r : ℕ) (w : ℤ × ℤ)
    (acc : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) :=
  match r with
  | 0 => (ivAdd acc.1 w, acc.2.1, acc.2.2)
  | 1 => (acc.1, ivAdd acc.2.1 w, acc.2.2)
  | _ => (acc.1, acc.2.1, ivAdd acc.2.2 w)

-- Compute the 3 residue-class intervals `(A0, A1, A2)` at scale `10^5` for tuple `(c1, c2, c3, c4)` and `nMod < 18`.
private def accumA43 (c1 c2 c3 c4 nMod : ℕ) : ℕ → (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)
  | 0 => ((0, 0), (0, 0), (0, 0))
  | k + 1 =>
      let acc := accumA43 c1 c2 c3 c4 nMod k
      let r := (c1 * binomMod3 k 0 + c2 * binomMod3 k 1 + c3 * binomMod3 k 2 + c4 * binomMod3 k 3) % 3
      addToBucket r (wIv43 nMod k) acc

-- Unrolled 9-step evaluator reusing precomputed `w0..w8` across all `81` tuples for fast kernel `decide`.
private def betaSqFromW (c1 c2 c3 c4 : ℕ) (w0 w1 w2 w3 w4 w5 w6 w7 w8 : ℤ × ℤ) : ℤ × ℤ :=
  let z : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) := ((0, 0), (0, 0), (0, 0))
  let s0 := addToBucket 0 w0 z
  let s1 := addToBucket (c1 % 3) w1 s0
  let s2 := addToBucket ((c1 * 2 + c2) % 3) w2 s1
  let s3 := addToBucket (c3 % 3) w3 s2
  let s4 := addToBucket ((c1 + c3 + c4) % 3) w4 s3
  let s5 := addToBucket ((c1 * 2 + c2 + c3 + c4 * 2) % 3) w5 s4
  let s6 := addToBucket ((c3 * 2) % 3) w6 s5
  let s7 := addToBucket ((c1 + c3 * 2 + c4 * 2) % 3) w7 s6
  let s8 := addToBucket ((c1 * 2 + c2 + c3 * 2 + c4) % 3) w8 s7
  let d01 := ivSq (ivSub s8.1 s8.2.1)
  let d02 := ivSq (ivSub s8.1 s8.2.2)
  let d12 := ivSq (ivSub s8.2.1 s8.2.2)
  (2 * (d01.1 + d02.1 + d12.1), 2 * (d01.2 + d02.2 + d12.2))

/-- Scale-`10^{10}` integer interval `[lo, hi]` for `‖betaSpec 3 9 n 1 (elemSymVal 4 c)‖^2`,
indexed by `c_1, c_2, c_3, c_4 ∈ {0, 1, 2}` and `nMod = n % 18`. -/
def betaSqIv43 (c1 c2 c3 c4 nMod : ℕ) : ℤ × ℤ :=
  let (a0, a1, a2) := accumA43 c1 c2 c3 c4 nMod 9
  let d01 := ivSq (ivSub a0 a1)
  let d02 := ivSq (ivSub a0 a2)
  let d12 := ivSq (ivSub a1 a2)
  (2 * (d01.1 + d02.1 + d12.1), 2 * (d01.2 + d02.2 + d12.2))

private theorem betaSqIv43_eq_fromW (c1 c2 c3 c4 nMod : ℕ) :
    betaSqIv43 c1 c2 c3 c4 nMod =
      betaSqFromW c1 c2 c3 c4 (wIv43 nMod 0) (wIv43 nMod 1) (wIv43 nMod 2) (wIv43 nMod 3)
        (wIv43 nMod 4) (wIv43 nMod 5) (wIv43 nMod 6) (wIv43 nMod 7) (wIv43 nMod 8) := by
  simp [betaSqIv43, betaSqFromW, accumA43, binomMod3]

-- Fast kernel-decidable verifier over all `81` normalized tuples × `18` residues:
-- precomputes `w0..w8` once per residue `m < 18` (`162` trig lookups instead of `13,122`).
private def checkTuplesForW (w0 w1 w2 w3 w4 w5 w6 w7 w8 : ℤ × ℤ) : ℕ → Bool
  | 0 => true
  | idx + 1 =>
      let c1 := idx % 3
      let c2 := (idx / 3) % 3
      let c3 := (idx / 9) % 3
      let c4 := (idx / 27) % 3
      decide ((betaSqFromW c1 c2 c3 c4 w0 w1 w2 w3 w4 w5 w6 w7 w8).2 ≤ 577070000000) &&
      checkTuplesForW w0 w1 w2 w3 w4 w5 w6 w7 w8 idx

private def checkAllN18Fast : ℕ → Bool
  | 0 => true
  | m + 1 =>
      let w0 := wIv43 m 0; let w1 := wIv43 m 1; let w2 := wIv43 m 2
      let w3 := wIv43 m 3; let w4 := wIv43 m 4; let w5 := wIv43 m 5
      let w6 := wIv43 m 6; let w7 := wIv43 m 7; let w8 := wIv43 m 8
      checkTuplesForW w0 w1 w2 w3 w4 w5 w6 w7 w8 81 && checkAllN18Fast m

private def checkStar43 : ℕ → Bool
  | 0 => true
  | m + 1 =>
      decide (577010000000 ≤ (betaSqFromW 2 2 2 0
        (wIv43 m 0) (wIv43 m 1) (wIv43 m 2) (wIv43 m 3) (wIv43 m 4)
        (wIv43 m 5) (wIv43 m 6) (wIv43 m 7) (wIv43 m 8)).1) && checkStar43 m

private theorem checkAllN18Fast_true : checkAllN18Fast 18 = true := by decide

private theorem checkStar43_true : checkStar43 18 = true := by decide

private theorem checkTuplesForW_sound {w0 w1 w2 w3 w4 w5 w6 w7 w8 : ℤ × ℤ} :
    ∀ {K : ℕ}, checkTuplesForW w0 w1 w2 w3 w4 w5 w6 w7 w8 K = true →
      ∀ idx < K, (betaSqFromW (idx % 3) ((idx / 3) % 3) ((idx / 9) % 3) ((idx / 27) % 3)
        w0 w1 w2 w3 w4 w5 w6 w7 w8).2 ≤ 577070000000
  | 0, _, _, hidx => by omega
  | K + 1, h, idx, hidx => by
      simp only [checkTuplesForW, Bool.and_eq_true, decide_eq_true_eq] at h
      by_cases heq : idx = K
      · subst heq; exact h.1
      · exact checkTuplesForW_sound h.2 idx (by omega)

private theorem checkAllTuples43_sound :
    ∀ {M : ℕ}, checkAllN18Fast M = true →
      ∀ m < M, ∀ idx < 81,
        (betaSqIv43 (idx % 3) ((idx / 3) % 3) ((idx / 9) % 3) ((idx / 27) % 3) m).2 ≤ 577070000000
  | 0, _, _, hm => by omega
  | M + 1, h, m, hm => by
      simp only [checkAllN18Fast, Bool.and_eq_true] at h
      by_cases heq : m = M
      · subst heq
        intro idx hidx
        rw [betaSqIv43_eq_fromW]
        exact checkTuplesForW_sound h.1 idx hidx
      · exact checkAllTuples43_sound h.2 m (by omega)

private theorem checkStar43_sound :
    ∀ {M : ℕ}, checkStar43 M = true →
      ∀ m < M, 577010000000 ≤ (betaSqIv43 2 2 2 0 m).1
  | 0, _, _, hm => by omega
  | M + 1, h, m, hm => by
      simp only [checkStar43, Bool.and_eq_true, decide_eq_true_eq] at h
      by_cases heq : m = M
      · subst heq; rw [betaSqIv43_eq_fromW]; exact h.1
      · exact checkStar43_sound h.2 m (by omega)

-- Soundness of `betaSqIv43` relating it to `‖betaSpec 3 9 n 1 (elemSymVal 4 c)‖^2`.
private theorem betaSqIv43_sound (n : ℕ) (c : Fin 5 → ℤ) :
    let c1 : ℕ := (c 1 % 3).toNat
    let c2 : ℕ := (c 2 % 3).toNat
    let c3 : ℕ := (c 3 % 3).toNat
    let c4 : ℕ := (c 4 % 3).toNat
    ((betaSqIv43 c1 c2 c3 c4 (n % 18)).1 : ℝ) / (100000 : ℝ) ^ 2 ≤
      ‖betaSpec 3 9 n 1 (elemSymVal 4 c)‖ ^ 2 ∧
    ‖betaSpec 3 9 n 1 (elemSymVal 4 c)‖ ^ 2 ≤
      ((betaSqIv43 c1 c2 c3 c4 (n % 18)).2 : ℝ) / (100000 : ℝ) ^ 2 := by
  intro c1 c2 c3 c4
  -- Normalize `c` by setting `c' 0 = 0` and keeping `c' j = c j` for `j = 1..4`:
  -- `elemSymVal 4 c k = c 0 + elemSymVal 4 c' k`, so `‖betaSpec‖` is unchanged!
  let c' : Fin 5 → ℤ := fun j => if j.1 = 0 then 0 else c j
  have hnorm_c' : ‖betaSpec 3 9 n 1 (elemSymVal 4 c)‖ = ‖betaSpec 3 9 n 1 (elemSymVal 4 c')‖ := by
    have hfac : betaSpec 3 9 n 1 (elemSymVal 4 c) =
        zetaPow 3 (c 0) * betaSpec 3 9 n 1 (elemSymVal 4 c') := by
      unfold betaSpec
      conv_rhs => rw [mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      have he : elemSymVal 4 c k = c 0 + elemSymVal 4 c' k := by
        unfold elemSymVal
        rw [Fin.sum_univ_five, Fin.sum_univ_five]
        simp [c']; ring
      rw [he, zetaPow_add]
      ring
    rw [hfac, norm_mul, zetaPow_norm, one_mul]
  rw [hnorm_c']
  -- Reduce `n` modulo `18`: `n = (n % 18) + 18 * (n / 18)`, shifting `cos` by `(n / 18) * π` (global sign!).
  have hnorm_mod18 : ‖betaSpec 3 9 n 1 (elemSymVal 4 c')‖ =
      ‖betaSpec 3 9 (n % 18) 1 (elemSymVal 4 c')‖ := by
    have hfac : betaSpec 3 9 n 1 (elemSymVal 4 c') =
        (-1 : ℂ) ^ (n / 18) * betaSpec 3 9 (n % 18) 1 (elemSymVal 4 c') := by
      unfold betaSpec
      conv_rhs => rw [mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      have hn_eq : (n : ℝ) = ((n % 18 : ℕ) : ℝ) + 18 * ((n / 18 : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mod_add_div n 18).symm
      have harg : Real.pi * ((1 : ℕ) : ℝ) * ((n : ℝ) - 2 * (k : ℝ)) / (2 * ((9 : ℕ) : ℝ)) =
          Real.pi * ((1 : ℕ) : ℝ) * (((n % 18 : ℕ) : ℝ) - 2 * (k : ℝ)) / (2 * ((9 : ℕ) : ℝ)) +
            ((n / 18 : ℕ) : ℝ) * Real.pi := by
        rw [hn_eq]; push_cast; ring
      have hcos_shift : Real.cos (Real.pi * ((1 : ℕ) : ℝ) * ((n : ℝ) - 2 * (k : ℝ)) / (2 * ((9 : ℕ) : ℝ))) =
          (-1 : ℝ) ^ (n / 18) *
            Real.cos (Real.pi * ((1 : ℕ) : ℝ) * (((n % 18 : ℕ) : ℝ) - 2 * (k : ℝ)) / (2 * ((9 : ℕ) : ℝ))) := by
        rw [harg]
        set θ := Real.pi * ((1 : ℕ) : ℝ) * (((n % 18 : ℕ) : ℝ) - 2 * (k : ℝ)) / (2 * ((9 : ℕ) : ℝ))
        induction (n / 18) with
        | zero => simp
        | succ m ih =>
            rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, Real.cos_add_pi, ih, pow_succ]
            ring
      rw [hcos_shift, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
      ring
    rw [hfac, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  rw [hnorm_mod18]
  -- Now apply `gkv12_p3_omega_decomp` at `n % 18`!
  rw [(gkv12_p3_omega_decomp 9 (n % 18) (elemSymVal 4 c')).2.2]
  -- Show by induction on `K ≤ 9` that `accumA43 c1 c2 c3 c4 (n % 18) K` bounds the partial `p3PartSum`s!
  let w : ℕ → ℝ := fun k =>
    (-1 : ℝ) ^ k * Real.cos (Real.pi * (((n % 18 : ℕ) : ℝ) - 2 * (k : ℝ)) / (2 * (9 : ℝ)))
  have hmod_r : ∀ k < 9,
      elemSymVal 4 c' k % 3 =
        (((c1 * binomMod3 k 0 + c2 * binomMod3 k 1 + c3 * binomMod3 k 2 +
          c4 * binomMod3 k 3) % 3 : ℕ) : ℤ) := by
    intro k hk
    have hval : elemSymVal 4 c' k =
        c 1 * (Nat.choose k 1 : ℤ) + c 2 * (Nat.choose k 2 : ℤ) +
        c 3 * (Nat.choose k 3 : ℤ) + c 4 * (Nat.choose k 4 : ℤ) := by
      unfold elemSymVal; rw [Fin.sum_univ_five]; simp [c']
    have hc_eq : ∀ j : Fin 5, ((c j % 3).toNat : ℤ) = c j % 3 := fun j =>
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
    have hb0 : binomMod3 k 0 = Nat.choose k 1 % 3 := binomMod3_eq ⟨k, hk⟩ ⟨0, by omega⟩
    have hb1 : binomMod3 k 1 = Nat.choose k 2 % 3 := binomMod3_eq ⟨k, hk⟩ ⟨1, by omega⟩
    have hb2 : binomMod3 k 2 = Nat.choose k 3 % 3 := binomMod3_eq ⟨k, hk⟩ ⟨2, by omega⟩
    have hb3 : binomMod3 k 3 = Nat.choose k 4 % 3 := binomMod3_eq ⟨k, hk⟩ ⟨3, by omega⟩
    rw [hval, hb0, hb1, hb2, hb3]
    have hmod_eq : elemSymVal 4 c' k ≡
        ((c1 * (Nat.choose k 1 % 3) + c2 * (Nat.choose k 2 % 3) +
          c3 * (Nat.choose k 3 % 3) + c4 * (Nat.choose k 4 % 3) : ℕ) : ℤ) [ZMOD 3] := by
      rw [hval]
      push_cast
      dsimp only [c1, c2, c3, c4]
      rw [hc_eq 1, hc_eq 2, hc_eq 3, hc_eq 4]
      have hterm : ∀ (a : ℤ) (b : ℕ), a * (b : ℤ) ≡ (a % 3) * ((b % 3 : ℕ) : ℤ) [ZMOD 3] := by
        intro a b
        refine Int.ModEq.mul (Int.mod_modEq a 3).symm ?_
        exact_mod_cast (Nat.mod_modEq b 3).symm
      exact (((hterm (c 1) (Nat.choose k 1)).add (hterm (c 2) (Nat.choose k 2))).add
        (hterm (c 3) (Nat.choose k 3))).add (hterm (c 4) (Nat.choose k 4))
    rw [← hval]
    have hnat_cast : (((c1 * (Nat.choose k 1 % 3) + c2 * (Nat.choose k 2 % 3) +
        c3 * (Nat.choose k 3 % 3) + c4 * (Nat.choose k 4 % 3)) % 3 : ℕ) : ℤ) =
        ((c1 * (Nat.choose k 1 % 3) + c2 * (Nat.choose k 2 % 3) +
          c3 * (Nat.choose k 3 % 3) + c4 * (Nat.choose k 4 % 3) : ℕ) : ℤ) % 3 := by
      exact_mod_cast rfl
    rw [hnat_cast]
    exact hmod_eq
  have haccum : ∀ K ≤ 9,
      let (a0, a1, a2) := accumA43 c1 c2 c3 c4 (n % 18) K
      let pS : ℤ → ℝ := fun i => ∑ k ∈ (Finset.range K).filter (fun k => elemSymVal 4 c' k % 3 = i), w k
      ((a0.1 : ℝ) / 100000 ≤ pS 0 ∧ pS 0 ≤ (a0.2 : ℝ) / 100000) ∧
      ((a1.1 : ℝ) / 100000 ≤ pS 1 ∧ pS 1 ≤ (a1.2 : ℝ) / 100000) ∧
      ((a2.1 : ℝ) / 100000 ≤ pS 2 ∧ pS 2 ≤ (a2.2 : ℝ) / 100000) := by
    intro K hK
    induction K with
    | zero =>
        simp [accumA43]
    | succ k ih =>
        have hk9 : k < 9 := by omega
        obtain ⟨ih0, ih1, ih2⟩ := ih (by omega)
        dsimp only [accumA43]
        have hw_eq : wIv43 (n % 18) k =
            let iv := cosIv36 (((n % 18 : ℕ) : ℤ) - 2 * (k : ℤ))
            if k % 2 = 0 then iv else (-iv.2, -iv.1) := by
          unfold wIv43 cosIv36
          have hmod_nat : ((((n % 18 : ℕ) : ℤ) - 2 * (k : ℤ)) % 36).toNat =
              (n % 18 + 36 - 2 * k) % 36 := by
            have hn18 : n % 18 < 18 := Nat.mod_lt n (by decide)
            omega
          rw [hmod_nat]
        have hwiv : ((wIv43 (n % 18) k).1 : ℝ) / 100000 ≤ w k ∧
            w k ≤ ((wIv43 (n % 18) k).2 : ℝ) / 100000 := by
          rw [hw_eq]
          have hcos_iv := cosIv36_sound (((n % 18 : ℕ) : ℤ) - 2 * (k : ℤ))
          have harg : ((((n % 18 : ℕ) : ℤ) - 2 * (k : ℤ) : ℤ) : ℝ) * Real.pi / 18 =
              Real.pi * (((n % 18 : ℕ) : ℝ) - 2 * (k : ℝ)) / (2 * (9 : ℝ)) := by
            rw [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_natCast]
            ring
          rw [harg] at hcos_iv
          dsimp only [w]
          by_cases hev : k % 2 = 0
          · simp only [hev, ↓reduceIte]
            have hp : (-1 : ℝ) ^ k = 1 := by
              rw [show k = 2 * (k / 2) by omega, pow_mul]; norm_num
            rw [hp, one_mul]; exact hcos_iv
          · simp only [hev, ↓reduceIte, Int.cast_neg, neg_div]
            have hp : (-1 : ℝ) ^ k = -1 := by
              rw [show k = 2 * (k / 2) + 1 by omega, pow_succ, pow_mul]; norm_num
            rw [hp, neg_one_mul]
            exact ⟨by linarith [hcos_iv.2], by linarith [hcos_iv.1]⟩
        set r := (c1 * binomMod3 k 0 + c2 * binomMod3 k 1 + c3 * binomMod3 k 2 + c4 * binomMod3 k 3) % 3
        have hr_lt : r < 3 := Nat.mod_lt _ (by decide)
        have hr_eq : elemSymVal 4 c' k % 3 = (r : ℤ) := hmod_r k hk9
        have hstep_sum : ∀ i : ℤ,
            ∑ j ∈ (Finset.range (k + 1)).filter (fun j => elemSymVal 4 c' j % 3 = i), w j =
            (∑ j ∈ (Finset.range k).filter (fun j => elemSymVal 4 c' j % 3 = i), w j) +
            if (r : ℤ) = i then w k else 0 := by
          intro i
          rw [Finset.range_add_one, Finset.filter_insert]
          have hnot : k ∉ (Finset.range k).filter (fun j => elemSymVal 4 c' j % 3 = i) := by
            simp
          rw [hr_eq]
          split_ifs with hri
          · rw [Finset.sum_insert hnot, add_comm]
          · simp
        by_cases hr0 : r = 0
        · simp only [hr0, addToBucket, hstep_sum]
          refine ⟨by simpa using ivAdd_sound ih0 hwiv,
            by simpa using ih1, by simpa using ih2⟩
        · by_cases hr1 : r = 1
          · simp only [hr1, addToBucket, hstep_sum]
            refine ⟨by simpa using ih0,
              by simpa using ivAdd_sound ih1 hwiv, by simpa using ih2⟩
          · have hr2 : r = 2 := by omega
            simp only [hr2, addToBucket, hstep_sum]
            refine ⟨by simpa using ih0, by simpa using ih1,
              by simpa using ivAdd_sound ih2 hwiv⟩
  have hacc := haccum 9 le_rfl
  generalize hA_eq : accumA43 c1 c2 c3 c4 (n % 18) 9 = A at hacc
  rcases A with ⟨a0, a1, a2⟩
  obtain ⟨hA0, hA1, hA2⟩ := hacc
  have hM : (0 : ℝ) < 100000 := by norm_num
  have hd01 := ivSq_sound hM (ivSub_sound hA0 hA1)
  have hd02 := ivSq_sound hM (ivSub_sound hA0 hA2)
  have hd12 := ivSq_sound hM (ivSub_sound hA1 hA2)
  unfold betaSqIv43
  rw [hA_eq]
  dsimp only
  dsimp only at hd01 hd02 hd12
  have hS : ∀ i : ℤ, ∑ k ∈ (Finset.range 9).filter (fun k => elemSymVal 4 c' k % 3 = i), w k =
      p3PartSum 9 (n % 18) (elemSymVal 4 c') i := fun _ => rfl
  rw [hS 0, hS 1] at hd01
  rw [hS 0, hS 2] at hd02
  rw [hS 1, hS 2] at hd12
  push_cast
  constructor <;> linarith [hd01.1, hd01.2, hd02.1, hd02.2, hd12.1, hd12.2]

/-- **Certified Table 1 `(d, p) = (4, 3)` (`D = 9`) Spectral Bounds (`gkv12_table1_4_3_cert`):**
Proved by pure kernel `decide` (zero `native_decide`) over all `81` normalized degree-`≤ 4` `ZMod 3`
symmetric polynomials × `18` residues:
1. For EVERY `n : ℕ` and EVERY degree-`≤ 4` symmetric polynomial `c : Fin 5 → ℤ`,
   `‖betaSpec 3 9 n 1 (elemSymVal 4 c)‖ ^ 2 ≤ 57707 / 1000`;
2. For EVERY `n : ℕ`, the explicit polynomial `c* = (0, 2, 2, 2, 0)` achieves
   `57701 / 1000 ≤ ‖betaSpec 3 9 n 1 (elemSymVal 4 c*)‖ ^ 2`
   (matching TR12-160 Table 1's `|β| ≈ 7.5963` uniformly across all `n`). -/
theorem gkv12_table1_4_3_cert :
    (∀ (n : ℕ) (c : Fin 5 → ℤ), ‖betaSpec 3 9 n 1 (elemSymVal 4 c)‖ ^ 2 ≤ (57707 : ℝ) / 1000) ∧
    (∃ cStar : Fin 5 → ℤ, ∀ n : ℕ, (57701 : ℝ) / 1000 ≤ ‖betaSpec 3 9 n 1 (elemSymVal 4 cStar)‖ ^ 2) := by
  constructor
  · intro n c
    have hsound := (betaSqIv43_sound n c).2
    let c1 := (c 1 % 3).toNat
    let c2 := (c 2 % 3).toNat
    let c3 := (c 3 % 3).toNat
    let c4 := (c 4 % 3).toNat
    have hc_lt : ∀ j : Fin 5, (c j % 3).toNat < 3 := fun j => by
      have h1 := Int.emod_lt_of_pos (c j) (by decide : (0 : ℤ) < 3)
      have h2 := Int.emod_nonneg (c j) (by decide : (3 : ℤ) ≠ 0)
      omega
    have hc1 : c1 < 3 := hc_lt 1
    have hc2 : c2 < 3 := hc_lt 2
    have hc3 : c3 < 3 := hc_lt 3
    have hc4 : c4 < 3 := hc_lt 4
    let idx := c1 + 3 * c2 + 9 * c3 + 27 * c4
    have hidx : idx < 81 := by dsimp [idx]; omega
    have hchk := checkAllTuples43_sound checkAllN18Fast_true (n % 18) (Nat.mod_lt n (by decide))
      idx hidx
    have hi1 : idx % 3 = c1 := by dsimp [idx]; omega
    have hi2 : (idx / 3) % 3 = c2 := by dsimp [idx]; omega
    have hi3 : (idx / 9) % 3 = c3 := by dsimp [idx]; omega
    have hi4 : (idx / 27) % 3 = c4 := by dsimp [idx]; omega
    rw [hi1, hi2, hi3, hi4] at hchk
    have hR : ((betaSqIv43 c1 c2 c3 c4 (n % 18)).2 : ℝ) ≤ 577070000000 := by exact_mod_cast hchk
    calc ‖betaSpec 3 9 n 1 (elemSymVal 4 c)‖ ^ 2
        ≤ ((betaSqIv43 c1 c2 c3 c4 (n % 18)).2 : ℝ) / (100000 : ℝ) ^ 2 := hsound
      _ ≤ (577070000000 : ℝ) / (100000 : ℝ) ^ 2 := by linarith
      _ = (57707 : ℝ) / 1000 := by norm_num
  · let cStar : Fin 5 → ℤ := fun j => match j.1 with | 1 => 2 | 2 => 2 | 3 => 2 | _ => 0
    refine ⟨cStar, fun n => ?_⟩
    have hsound := (betaSqIv43_sound n cStar).1
    have hchk := checkStar43_sound checkStar43_true (n % 18) (Nat.mod_lt n (by decide))
    have hc1 : (cStar 1 % 3).toNat = 2 := by decide
    have hc2 : (cStar 2 % 3).toNat = 2 := by decide
    have hc3 : (cStar 3 % 3).toNat = 2 := by decide
    have hc4 : (cStar 4 % 3).toNat = 0 := by decide
    rw [hc1, hc2, hc3, hc4] at hsound
    have hR : (577010000000 : ℝ) ≤ ((betaSqIv43 2 2 2 0 (n % 18)).1 : ℝ) := by exact_mod_cast hchk
    calc (57701 : ℝ) / 1000
        = (577010000000 : ℝ) / (100000 : ℝ) ^ 2 := by norm_num
      _ ≤ ((betaSqIv43 2 2 2 0 (n % 18)).1 : ℝ) / (100000 : ℝ) ^ 2 := by linarith
      _ ≤ ‖betaSpec 3 9 n 1 (elemSymVal 4 cStar)‖ ^ 2 := hsound

/-- **General Theorem 1.5 Meta-Theorem (`gkv12_thm1_5_general_from_beta_gap`):**
For any odd prime `p`, `t ≥ 1`, `D = p ^ t ≥ 5`, even degree `d < D`, and constants `0 < L ≤ U`
and `r > 0` satisfying `r * α_1 * U < L` where `‖β_1(c, n)‖ ≤ U` uniformly and
`∀ n, ∃ c, L ≤ ‖β_1(c, n)‖`, there exists `N₀` such that for every **even** `n ≥ N₀` (`n = m + 1`),
there is an explicit degree-`≤ d` switch-symmetric polynomial `t_sw` beating EVERY degree-`≤ d`
symmetric polynomial `S` by factor `> r`. -/
theorem gkv12_thm1_5_general_from_beta_gap {p t d : ℕ} [NeZero p] (hp_prime : p.Prime)
    (hp_odd : Odd p) (_ht : 1 ≤ t) (hD5 : 5 ≤ p ^ t) (hd_even : d % 2 = 0) (hd_lt : d < p ^ t)
    {L U r : ℝ} (_hL_pos : 0 < L) (hr_pos : 0 < r)
    (hgap : r * alphaSpec (p ^ t) 1 * U < L)
    (hub : ∀ (n : ℕ) (c : Fin (d + 1) → ℤ), ‖betaSpec p (p ^ t) n 1 (elemSymVal d c)‖ ≤ U)
    (hlb : ∀ n : ℕ, ∃ c : Fin (d + 1) → ℤ, L ≤ ‖betaSpec p (p ^ t) n 1 (elemSymVal d c)‖) :
    ∃ N₀ : ℕ, ∀ (m : ℕ), N₀ ≤ m + 1 → (m + 1) % 2 = 0 →
      ∃ t_sw : MultilinearPoly (m + 1) p,
        HasDegLe d t_sw ∧ IsSwitchSym t_sw ∧
        ∀ S : Fin (d + 1) → ℤ,
          r * ‖corrComplex (m + 1) p 2 (symPolyEval (m + 1) d S)‖ < ‖pmCorr t_sw‖ := by
  set D := p ^ t
  have hD_odd : Odd D := hp_odd.pow
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr (by omega)
  have ha1_pos : 0 < alphaSpec D 1 := (alphaSpec_pos_of_lt (by omega : 1 < D)).1
  have ha3_pos : 0 < alphaSpec D 3 := (alphaSpec_pos_of_lt (by omega : 3 < D)).1
  -- Set margin `δ = (L - r * α_1 * U) / (D * (1 + r * α_1)) > 0`.
  have hden_pos : 0 < (D : ℝ) * (1 + r * alphaSpec D 1) := by positivity
  let δ : ℝ := (L - r * alphaSpec D 1 * U) / ((D : ℝ) * (1 + r * alphaSpec D 1))
  have hδ_pos : 0 < δ := div_pos (by linarith) hden_pos
  have hE1 := gkv12_erratum_E1_repaired (D := D) (by omega)
  have hratio_lt1 : alphaSpec D 3 / alphaSpec D 1 < 1 := by
    have : (0 : ℝ) < 4 / (D : ℝ) ^ 2 := by positivity
    linarith [hE1.2.1]
  have htend : Filter.Tendsto (fun k : ℕ => (D : ℝ) * (alphaSpec D 3 / alphaSpec D 1) ^ k)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hE1.1 hratio_lt1).const_mul (D : ℝ)
  have hev := (tendsto_order.mp htend).2 δ hδ_pos
  rw [Filter.eventually_atTop] at hev
  obtain ⟨M0, hM0⟩ := hev
  refine ⟨max 2 (M0 + 1), fun m hm_ge hm1_even => ?_⟩
  have hm_ge_M0 : M0 ≤ m := by omega
  have hm1_ge_M0 : M0 ≤ m + 1 := by omega
  have hm1 : 1 ≤ m := by omega
  -- Helper: tail bound `‖D⁻¹ * ∑_{j ∈ tail} α_j^k β_j‖ < δ * α_1^k` for any `k ≥ M0` and `c`.
  have htail : ∀ (k : ℕ) (hk : M0 ≤ k) (hk1 : 1 ≤ k) (c : Fin (d + 1) → ℤ),
      ‖((D : ℂ))⁻¹ * ∑ j ∈ (oddLt D).erase 1,
        (alphaSpec D j : ℂ) ^ k * betaSpec p D k j (elemSymVal d c)‖ <
      δ * (alphaSpec D 1) ^ k := by
    intro k hk _ c
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hcard : ((oddLt D).erase 1).card ≤ D / 2 := by
      have hsub : oddLt D ⊆ (Finset.range (D / 2)).image (fun j => 2 * j + 1) := by
        intro j hj
        simp only [oddLt, Finset.mem_filter, Finset.mem_range, Finset.mem_image] at hj ⊢
        exact ⟨j / 2, by omega, by omega⟩
      exact le_trans Finset.card_erase_le (le_trans (Finset.card_le_card hsub)
        (le_trans Finset.card_image_le (by simp)))
    have hsum_le : ‖∑ j ∈ (oddLt D).erase 1,
        (alphaSpec D j : ℂ) ^ k * betaSpec p D k j (elemSymVal d c)‖ ≤
        (D : ℝ) ^ 2 * (alphaSpec D 3) ^ k := by
      calc _ ≤ ∑ j ∈ (oddLt D).erase 1, ‖(alphaSpec D j : ℂ) ^ k *
              betaSpec p D k j (elemSymVal d c)‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ (oddLt D).erase 1, (alphaSpec D 3) ^ k * (2 * (D : ℝ)) := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hj_ne := (Finset.mem_erase.mp hj).1
              have hj_mem := (Finset.mem_erase.mp hj).2
              have hj_lt : j < D := Finset.mem_range.mp (Finset.mem_filter.mp hj_mem).1
              have hj_odd : j % 2 = 1 := (Finset.mem_filter.mp hj_mem).2
              have hj_pos := (alphaSpec_pos_of_lt hj_lt).1
              have hj_le3 : alphaSpec D j ≤ alphaSpec D 3 := by
                by_cases h3 : j = 3
                · rw [h3]
                · exact (alphaSpec_strictAnti (by omega) hj_lt).le
              rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hj_pos.le]
              exact mul_le_mul (pow_le_pow_left₀ hj_pos.le hj_le3 k) (betaSpec_norm_le _ _ _ _ _)
                (norm_nonneg _) (pow_nonneg ha3_pos.le k)
        _ = (((oddLt D).erase 1).card : ℝ) * ((alphaSpec D 3) ^ k * (2 * (D : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((D / 2 : ℕ) : ℝ) * ((alphaSpec D 3) ^ k * (2 * (D : ℝ))) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
        _ ≤ (D : ℝ) ^ 2 * (alphaSpec D 3) ^ k := by
              have h2div : 2 * ((D / 2 : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast Nat.mul_div_le D 2
              nlinarith [show (0 : ℝ) ≤ (D : ℝ) * (alphaSpec D 3) ^ k by positivity]
    calc ((D : ℝ))⁻¹ * _
        ≤ ((D : ℝ))⁻¹ * ((D : ℝ) ^ 2 * (alphaSpec D 3) ^ k) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hD_pos.le)
      _ = ((D : ℝ) * (alphaSpec D 3 / alphaSpec D 1) ^ k) * (alphaSpec D 1) ^ k := by
          rw [div_pow]; field_simp [hD_pos.ne', ha1_pos.ne']
      _ < δ * (alphaSpec D 1) ^ k :=
          mul_lt_mul_of_pos_right (hM0 k hk) (pow_pos ha1_pos k)
  -- Pick `c_m` achieving `‖β_1(c_m, m)‖ ≥ L` on `m` variables, and lift to `switchSymFromSym m d p c_m`!
  obtain ⟨cm, hcm⟩ := hlb m
  refine ⟨switchSymFromSym m d p cm, ?_, ?_, fun S => ?_⟩
  · exact (switchSymFromSym_spec hm1_even hd_even hp_odd cm).1
  · exact (switchSymFromSym_spec hm1_even hd_even hp_odd cm).2.1
  · rw [(switchSymFromSym_spec hm1_even hd_even hp_odd cm).2.2]
    have h1_mem : 1 ∈ oddLt D := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), rfl⟩
    -- Lower bound `‖corr(cm, m)‖ > (L / D - δ) * α_1^m`.
    have hlb_sw : (L / (D : ℝ) - δ) * (alphaSpec D 1) ^ m <
        ‖corrComplex m p 2 (symPolyEval m d cm)‖ := by
      rw [show symPolyEval m d cm = fun x => elemSymVal d cm (hammingWeight x) from rfl,
        corrComplex_sym]
      have hper := symPoly_prime_pow_periodic hp_prime hd_lt cm
      rw [gkv12_lem2_1_spectral_parity hp_prime.ne_zero hD_odd hm1 _ hper,
        ← Finset.add_sum_erase _ _ h1_mem, mul_add]
      have hlead : L / (D : ℝ) * (alphaSpec D 1) ^ m ≤
          ‖((D : ℂ))⁻¹ * ((alphaSpec D 1 : ℂ) ^ m * betaSpec p D m 1 (elemSymVal d cm))‖ := by
        rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg ha1_pos.le]
        have hrw : ((D : ℝ))⁻¹ * ((alphaSpec D 1) ^ m * ‖betaSpec p D m 1 (elemSymVal d cm)‖) =
            (‖betaSpec p D m 1 (elemSymVal d cm)‖ / (D : ℝ)) * (alphaSpec D 1) ^ m := by
          field_simp [hD_pos.ne']
        rw [hrw]
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcm hD_pos.le)
          (pow_nonneg ha1_pos.le m)
      have hrev := norm_sub_norm_le
        (((D : ℂ))⁻¹ * ((alphaSpec D 1 : ℂ) ^ m * betaSpec p D m 1 (elemSymVal d cm)))
        (-(((D : ℂ))⁻¹ * ∑ j ∈ (oddLt D).erase 1,
          (alphaSpec D j : ℂ) ^ m * betaSpec p D m j (elemSymVal d cm)))
      rw [sub_neg_eq_add, norm_neg] at hrev
      linarith [htail m hm_ge_M0 hm1 cm]
    -- Upper bound `‖corr(S, m + 1)‖ < (U / D + δ) * α_1^(m + 1)`.
    have hub_sym : ‖corrComplex (m + 1) p 2 (symPolyEval (m + 1) d S)‖ <
        (U / (D : ℝ) + δ) * (alphaSpec D 1) ^ (m + 1) := by
      rw [show symPolyEval (m + 1) d S = fun x => elemSymVal d S (hammingWeight x) from rfl,
        corrComplex_sym]
      have hper := symPoly_prime_pow_periodic hp_prime hd_lt S
      rw [gkv12_lem2_1_spectral_parity hp_prime.ne_zero hD_odd (by omega) _ hper,
        ← Finset.add_sum_erase _ _ h1_mem, mul_add]
      have hlead : ‖((D : ℂ))⁻¹ * ((alphaSpec D 1 : ℂ) ^ (m + 1) *
            betaSpec p D (m + 1) 1 (elemSymVal d S))‖ ≤
          U / (D : ℝ) * (alphaSpec D 1) ^ (m + 1) := by
        rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg ha1_pos.le]
        have hrw : ((D : ℝ))⁻¹ * ((alphaSpec D 1) ^ (m + 1) *
              ‖betaSpec p D (m + 1) 1 (elemSymVal d S)‖) =
            (‖betaSpec p D (m + 1) 1 (elemSymVal d S)‖ / (D : ℝ)) * (alphaSpec D 1) ^ (m + 1) := by
          field_simp [hD_pos.ne']
        rw [hrw]
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hub (m + 1) S) hD_pos.le)
          (pow_nonneg ha1_pos.le (m + 1))
      have htri := norm_add_le
        (((D : ℂ))⁻¹ * ((alphaSpec D 1 : ℂ) ^ (m + 1) * betaSpec p D (m + 1) 1 (elemSymVal d S)))
        (((D : ℂ))⁻¹ * ∑ j ∈ (oddLt D).erase 1,
          (alphaSpec D j : ℂ) ^ (m + 1) * betaSpec p D (m + 1) j (elemSymVal d S))
      linarith [htail (m + 1) hm1_ge_M0 (by omega) S]
    -- Compare coefficients: `r * (U / D + δ) * α_1 = L / D - δ` by choice of `δ`!
    have hcoeff_eq : r * (U / (D : ℝ) + δ) * alphaSpec D 1 = L / (D : ℝ) - δ := by
      dsimp only [δ]
      have h1 : (1 : ℝ) + r * alphaSpec D 1 ≠ 0 := by positivity
      field_simp [hD_pos.ne', h1]
      ring
    calc r * ‖corrComplex (m + 1) p 2 (symPolyEval (m + 1) d S)‖
        < r * ((U / (D : ℝ) + δ) * (alphaSpec D 1) ^ (m + 1)) :=
          mul_lt_mul_of_pos_left hub_sym hr_pos
      _ = (r * (U / (D : ℝ) + δ) * alphaSpec D 1) * (alphaSpec D 1) ^ m := by
          rw [pow_succ]; ring
      _ = (L / (D : ℝ) - δ) * (alphaSpec D 1) ^ m := by rw [hcoeff_eq]
      _ < ‖corrComplex m p 2 (symPolyEval m d cm)‖ := hlb_sw

/-- **Theorem 1.5 (`gkv12_thm1_5_switch_beats_sym_4_3`):** For `(d, p) = (4, 3)` (`D = 9`), there
exists `N₀` such that for every sufficiently large **even** `n ≥ N₀` (`n = m + 1`), there exists an
explicit degree-`≤ 4` switch-symmetric polynomial `t_sw : MultilinearPoly (m + 1) 3` beating EVERY
degree-`≤ 4` symmetric polynomial `S` mod `3` against parity by constant factor `> 1.015`
(reflecting `1 / α_1 = 1 / cos(π / 18) ≈ 1.01543 > 1.015`). -/
theorem gkv12_thm1_5_switch_beats_sym_4_3 :
    ∃ N₀ : ℕ, ∀ (m : ℕ), N₀ ≤ m + 1 → (m + 1) % 2 = 0 →
      ∃ t_sw : MultilinearPoly (m + 1) 3,
        HasDegLe 4 t_sw ∧ IsSwitchSym t_sw ∧
        ∀ S : Fin 5 → ℤ,
          (1015 / 1000 : ℝ) * ‖corrComplex (m + 1) 3 2 (symPolyEval (m + 1) 4 S)‖ <
            ‖pmCorr t_sw‖ := by
  let L : ℝ := Real.sqrt (57701 / 1000)
  let U : ℝ := Real.sqrt (57707 / 1000)
  have hL_pos : 0 < L := Real.sqrt_pos.mpr (by norm_num)
  have hcos_hi : alphaSpec 9 1 ≤ (98481 : ℝ) / 100000 := by
    have h1 := (cosTab18_sound ⟨1, by omega⟩).2
    have harg : Real.pi * ((1 : ℕ) : ℝ) / (2 * ((9 : ℕ) : ℝ)) = ((1 : ℕ) : ℝ) * Real.pi / 18 := by
      push_cast; ring
    unfold alphaSpec
    rw [harg]
    simpa [cosTab18Hi] using h1
  have ha1_pos : 0 < alphaSpec 9 1 := (alphaSpec_pos_of_lt (by omega : 1 < 9)).1
  have hgap : (1015 / 1000 : ℝ) * alphaSpec 9 1 * U < L := by
    have h1 : (1015 / 1000 : ℝ) * alphaSpec 9 1 * U ≤
        (1015 / 1000 : ℝ) * ((98481 : ℝ) / 100000) * U := by
      have hU_nn : 0 ≤ U := Real.sqrt_nonneg _
      nlinarith
    have h2 : (1015 / 1000 : ℝ) * ((98481 : ℝ) / 100000) * U < L := by
      have hlhs_nn : 0 ≤ (1015 / 1000 : ℝ) * ((98481 : ℝ) / 100000) * U := by positivity
      have hsq : ((1015 / 1000 : ℝ) * ((98481 : ℝ) / 100000) * U) ^ 2 < L ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
        norm_num
      nlinarith [hL_pos]
    linarith
  have hub : ∀ (n : ℕ) (c : Fin 5 → ℤ), ‖betaSpec 3 9 n 1 (elemSymVal 4 c)‖ ≤ U := by
    intro n c
    have h := gkv12_table1_4_3_cert.1 n c
    exact (Real.le_sqrt (norm_nonneg _) (by norm_num)).mpr h
  have hlb : ∀ n : ℕ, ∃ c : Fin 5 → ℤ, L ≤ ‖betaSpec 3 9 n 1 (elemSymVal 4 c)‖ := by
    obtain ⟨cStar, hcStar⟩ := gkv12_table1_4_3_cert.2
    intro n
    refine ⟨cStar, ?_⟩
    exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hcStar n⟩
  exact gkv12_thm1_5_general_from_beta_gap (p := 3) (t := 2) (d := 4)
    Nat.prime_three (by decide) (by omega) (by norm_num) (by decide) (by norm_num)
    hL_pos (by norm_num) hgap hub hlb

/-! ## Section 3: Theorem 7.1 (`p = 3` Optimality of `β*`) & Concrete Table 1 `(2, 3)` Witness -/

/-- **Theorem 7.1 (`gkv12_thm7_1_p3_beta_optimal`):** For `p = 3`, every odd `D ≥ 3`, every `n : ℕ`,
and EVERY arbitrary function `r : ℕ → ℤ` in Eq. (8), `‖betaSpec 3 D n 1 r‖ ≤ ‖betaStar n 3 1 D‖`. -/
theorem gkv12_thm7_1_p3_beta_optimal {D : ℕ} (hD_odd : Odd D) (hD3 : 3 ≤ D) (n : ℕ) (r : ℕ → ℤ) :
    ‖betaSpec 3 D n 1 r‖ ≤ ‖betaStar n 3 1 D‖ := by
  let w : ℕ → ℝ := fun k =>
    (-1 : ℝ) ^ k * Real.cos (Real.pi * ((n : ℝ) - 2 * (k : ℝ)) / (2 * (D : ℝ)))
  let A0 := p3PartSum D n r 0
  let A1 := p3PartSum D n r 1
  let A2 := p3PartSum D n r 2
  -- Step 1: `A0 + A1 + A2 = ∑_{k < D} w k = 0` by `sum_alt_cos_eq_zero`!
  have hsum_zero : A0 + A1 + A2 = 0 := by
    let S0 := (Finset.range D).filter (fun k => r k % 3 = 0)
    let S1 := (Finset.range D).filter (fun k => r k % 3 = 1)
    let S2 := (Finset.range D).filter (fun k => r k % 3 = 2)
    have hunion : Finset.range D = S0 ∪ (S1 ∪ S2) := by
      ext k; simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      constructor
      · intro hk
        have hlt : r k % 3 < 3 := Int.emod_lt_of_pos (r k) (by decide)
        have hnn : 0 ≤ r k % 3 := Int.emod_nonneg (r k) (by decide)
        omega
      · rintro (⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
    have hd12 : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]; intro k h1 h2
      have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
    have hd012 : Disjoint S0 (S1 ∪ S2) := by
      rw [Finset.disjoint_left]; intro k h0 h12
      have a := (Finset.mem_filter.mp h0).2
      rw [Finset.mem_union] at h12
      rcases h12 with h1 | h2
      · have b := (Finset.mem_filter.mp h1).2; omega
      · have b := (Finset.mem_filter.mp h2).2; omega
    have heq : A0 + A1 + A2 = ∑ k ∈ Finset.range D, w k := by
      rw [hunion, Finset.sum_union hd012, Finset.sum_union hd12]
      dsimp only [A0, A1, A2, p3PartSum, w, S0, S1, S2]; ring
    rw [heq]
    exact sum_alt_cos_eq_zero hD_odd hD3 n
  -- Step 2: `|A0| + |A1| + |A2| ≤ ∑_{k < D} |w k|`.
  let W : ℝ := ∑ k ∈ Finset.range D, |w k|
  have habs_le : |A0| + |A1| + |A2| ≤ W := by
    let S0 := (Finset.range D).filter (fun k => r k % 3 = 0)
    let S1 := (Finset.range D).filter (fun k => r k % 3 = 1)
    let S2 := (Finset.range D).filter (fun k => r k % 3 = 2)
    have hunion : Finset.range D = S0 ∪ (S1 ∪ S2) := by
      ext k; simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      constructor
      · intro hk
        have hlt : r k % 3 < 3 := Int.emod_lt_of_pos (r k) (by decide)
        have hnn : 0 ≤ r k % 3 := Int.emod_nonneg (r k) (by decide)
        omega
      · rintro (⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
    have hd12 : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]; intro k h1 h2
      have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
    have hd012 : Disjoint S0 (S1 ∪ S2) := by
      rw [Finset.disjoint_left]; intro k h0 h12
      have a := (Finset.mem_filter.mp h0).2
      rw [Finset.mem_union] at h12
      rcases h12 with h1 | h2
      · have b := (Finset.mem_filter.mp h1).2; omega
      · have b := (Finset.mem_filter.mp h2).2; omega
    have hW : W = ∑ k ∈ S0, |w k| + ∑ k ∈ S1, |w k| + ∑ k ∈ S2, |w k| := by
      dsimp only [W]; rw [hunion, Finset.sum_union hd012, Finset.sum_union hd12]; ring
    rw [hW]
    have h0 : |A0| ≤ ∑ k ∈ S0, |w k| := Finset.abs_sum_le_sum_abs _ _
    have h1 : |A1| ≤ ∑ k ∈ S1, |w k| := Finset.abs_sum_le_sum_abs _ _
    have h2 : |A2| ≤ ∑ k ∈ S2, |w k| := Finset.abs_sum_le_sum_abs _ _
    linarith
  -- Step 3: Algebraic bound for any three reals summing to `0`:
  -- `‖β(r)‖^2 = 6 * (A0^2 + A1^2 + A2^2) ≤ 3 * W^2`!
  have hbeta_ub : ‖betaSpec 3 D n 1 r‖ ^ 2 ≤ 3 * W ^ 2 := by
    have hsq := (gkv12_p3_omega_decomp D n r).2.1
    have halg : 4 * ((A0 + A1 + A2) ^ 2 - 3 * (A0 * A1 + A0 * A2 + A1 * A2)) =
        6 * (A0 ^ 2 + A1 ^ 2 + A2 ^ 2) := by
      nlinarith [hsum_zero]
    rw [hsq, halg]
    -- Among `A0, A1, A2` summing to `0`, at least two have the same sign (`u * v ≥ 0`).
    have h3real : ∀ u v z : ℝ, u + v + z = 0 → 0 ≤ u * v →
        |u| + |v| + |z| ≤ W → 2 * (u ^ 2 + v ^ 2 + z ^ 2) ≤ W ^ 2 := by
      intro u v z hsum huv hle
      have h2z : 2 * |z| ≤ W := by
        have habs : |u| + |v| = |u + v| := by
          rcases le_or_gt 0 u with hu | hu
          · rcases lt_or_eq_of_le hu with hu_pos | rfl
            · have hv : 0 ≤ v := by nlinarith
              rw [abs_of_nonneg hu, abs_of_nonneg hv, abs_of_nonneg (by linarith)]
            · simp
          · have hv : v ≤ 0 := by nlinarith
            rw [abs_of_neg hu, abs_of_nonpos hv, abs_of_nonpos (by linarith)]; ring
        have hz : |u + v| = |z| := by rw [show u + v = -z by linarith, abs_neg]
        linarith
      have hW_nn : 0 ≤ W := le_trans (by positivity) h2z
      have hsq_z : 4 * z ^ 2 ≤ W ^ 2 := by
        have h1 : (2 * |z|) ^ 2 ≤ W ^ 2 := by nlinarith [abs_nonneg z]
        have h2 : (2 * |z|) ^ 2 = 4 * z ^ 2 := by rw [mul_pow, sq_abs]; ring
        linarith
      have hident : 2 * (u ^ 2 + v ^ 2 + z ^ 2) = 4 * z ^ 2 - 4 * (u * v) := by
        have hz : z = -(u + v) := by linarith
        rw [hz]; ring
      linarith
    have h2le : 2 * (A0 ^ 2 + A1 ^ 2 + A2 ^ 2) ≤ W ^ 2 := by
      rcases le_or_gt 0 (A0 * A1) with h01 | h01
      · exact h3real A0 A1 A2 hsum_zero h01 habs_le
      · rcases le_or_gt 0 (A0 * A2) with h02 | h02
        · have h := h3real A0 A2 A1 (by linarith) h02 (by linarith)
          linarith
        · have h12 : 0 ≤ A1 * A2 := by
            rcases le_or_gt 0 A0 with h0 | h0
            · have h1 : A1 < 0 := by nlinarith
              have h2 : A2 < 0 := by nlinarith
              nlinarith
            · have h1 : 0 < A1 := by nlinarith
              have h2 : 0 < A2 := by nlinarith
              nlinarith
          have h := h3real A1 A2 A0 (by linarith) h12 (by linarith)
          linarith
    linarith
  -- Step 4: Exact equality `‖betaStar n 3 1 D‖^2 = 3 * W^2` via `rStar = betaStarFn n 1 D`!
  have hstar_eq : ‖betaStar n 3 1 D‖ ^ 2 = 3 * W ^ 2 := by
    -- Compute `rStar = betaStarFn n 1 D` directly on `w k` (`rStar k = 0` iff `s * w k ≥ 0`).
    let s : ℝ := (-1 : ℝ) ^ (n / 2)
    have hs_sq : s ^ 2 = 1 := by
      dsimp only [s]; rw [← pow_mul, mul_comm, pow_mul]; norm_num
    let rStar := betaStarFn n 1 D
    have hbetaStar_eq : betaSpec 3 D n 1 rStar = betaStar n 3 1 D :=
      gkv12_thm3_1_betaStar hD_odd hD3 n 3 1
    rw [← hbetaStar_eq, (gkv12_p3_omega_decomp D n rStar).2.2]
    -- `rStar k ∈ {0, 1}`, so `A2* = 0`, and `s * w k` has constant sign on each residue class.
    have hrStar_bin : ∀ k < D, rStar k = 0 ∨ rStar k = 1 := by
      intro k _
      dsimp only [rStar, betaStarFn]
      split_ifs <;> simp
    have hA2_zero : p3PartSum D n rStar 2 = 0 := by
      unfold p3PartSum
      refine Finset.sum_eq_zero fun k hk => ?_
      have hkD := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      have h2 := (Finset.mem_filter.mp hk).2
      rcases hrStar_bin k hkD with h0 | h1
      · simp [h0] at h2
      · simp [h1] at h2
    -- Relate the sign of `(-1)^kp cos(...)` in `betaStarFn` to `s * w k`!
    have hsign_rel : ∀ k < D,
        (rStar k = 0 → 0 ≤ s * w k) ∧ (rStar k = 1 → s * w k < 0) := by
      intro k hk
      let m := n / 2
      let kp := (k + D - m % D) % D
      have hD_pos : 0 < D := by omega
      have hD_posR : (0 : ℝ) < D := Nat.cast_pos.mpr hD_pos
      -- Express `k = kp + m + q * D` for an integer `q`, and show `s * w k = (-1)^kp * cos((n%2 - 2 kp) π / (2D))`!
      have hmod_k : (k : ℤ) ≡ (kp : ℤ) + (m : ℤ) [ZMOD (D : ℤ)] := by
        have h1 : (kp : ℤ) ≡ ((k + D - m % D : ℕ) : ℤ) [ZMOD (D : ℤ)] := by
          dsimp only [kp]
          exact Int.natCast_modEq_iff.mpr (Nat.mod_modEq (k + D - m % D) D)
        have h2 : ((k + D - m % D : ℕ) : ℤ) = (k : ℤ) + (D : ℤ) - ((m % D : ℕ) : ℤ) := by
          have hlt : m % D < D := Nat.mod_lt m hD_pos
          omega
        have h3 : ((m % D : ℕ) : ℤ) ≡ (m : ℤ) [ZMOD (D : ℤ)] :=
          Int.natCast_modEq_iff.mpr (Nat.mod_modEq m D)
        rw [Int.modEq_iff_dvd] at h1 h3 ⊢
        obtain ⟨q1, hq1⟩ := h1
        obtain ⟨q3, hq3⟩ := h3
        refine ⟨1 + q3 - q1, ?_⟩
        linarith
      obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hmod_k.symm
      have hk_eq : (k : ℤ) = (kp : ℤ) + (m : ℤ) + (D : ℤ) * q := by linarith
      have hsw_eq : s * w k =
          (-1 : ℝ) ^ kp * Real.cos (Real.pi * (((n % 2 : ℕ) : ℝ) - 2 * (kp : ℝ)) / (2 * (D : ℝ))) := by
        dsimp only [s, w]
        have hn_eq : (n : ℝ) = 2 * (m : ℝ) + ((n % 2 : ℕ) : ℝ) := by
          exact_mod_cast (Nat.div_add_mod n 2).symm
        have hkR : (k : ℝ) = (kp : ℝ) + (m : ℝ) + (D : ℝ) * (q : ℝ) := by exact_mod_cast hk_eq
        have harg : Real.pi * ((n : ℝ) - 2 * (k : ℝ)) / (2 * (D : ℝ)) =
            Real.pi * (((n % 2 : ℕ) : ℝ) - 2 * (kp : ℝ)) / (2 * (D : ℝ)) - (q : ℝ) * Real.pi := by
          rw [hn_eq, hkR]; field_simp [hD_posR.ne']; ring
        have hcos_q : Real.cos (Real.pi * (((n % 2 : ℕ) : ℝ) - 2 * (kp : ℝ)) / (2 * (D : ℝ)) -
              (q : ℝ) * Real.pi) =
            (-1 : ℝ) ^ q.natAbs *
              Real.cos (Real.pi * (((n % 2 : ℕ) : ℝ) - 2 * (kp : ℝ)) / (2 * (D : ℝ))) := by
          have hsub : ∀ z : ℤ, ∀ θ : ℝ,
              Real.cos (θ - (z : ℝ) * Real.pi) = (-1 : ℝ) ^ z.natAbs * Real.cos θ := by
            intro z θ
            cases z with
            | ofNat a =>
                simp only [Int.ofNat_eq_natCast, Int.cast_natCast, Int.natAbs_natCast]
                induction a with
                | zero => simp
                | succ a ih =>
                    rw [Nat.cast_succ, add_mul, one_mul, ← sub_sub, Real.cos_sub_pi, ih, pow_succ]
                    ring
            | negSucc a =>
                simp only [Int.cast_negSucc, Int.natAbs_negSucc, neg_mul, sub_neg_eq_add]
                induction a with
                | zero => simp [Real.cos_add_pi]
                | succ a ih =>
                    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, Real.cos_add_pi, ih]
                    rw [show (a + 1).succ = a.succ + 1 from rfl, pow_succ (-1 : ℝ) a.succ]
                    ring
          exact hsub q _
        have hpow_parity : (-1 : ℝ) ^ m * (-1 : ℝ) ^ k * (-1 : ℝ) ^ q.natAbs = (-1 : ℝ) ^ kp := by
          have hpar : (m + k + q.natAbs) % 2 = kp % 2 := by
            obtain ⟨v, hv⟩ := hD_odd
            have hDq : (D : ℤ) * q = 2 * ((v : ℤ) * q) + q := by
              have hDv : (D : ℤ) = 2 * (v : ℤ) + 1 := by exact_mod_cast hv
              rw [hDv]; ring
            have hqabs : q % 2 = (q.natAbs : ℤ) % 2 := by
              cases q with
              | ofNat a => simp
              | negSucc a => omega
            omega
          have hneg1 : ∀ a b : ℕ, a % 2 = b % 2 → (-1 : ℝ) ^ a = (-1 : ℝ) ^ b := by
            intro a b hab
            rcases Nat.mod_two_eq_zero_or_one a with ha | ha
            · have hb : b % 2 = 0 := by omega
              rw [show a = 2 * (a / 2) by omega, show b = 2 * (b / 2) by omega, pow_mul, pow_mul]
              norm_num
            · have hb : b % 2 = 1 := by omega
              rw [show a = 2 * (a / 2) + 1 by omega, show b = 2 * (b / 2) + 1 by omega,
                pow_succ, pow_succ, pow_mul, pow_mul]
              norm_num
          rw [← pow_add, ← pow_add]
          exact hneg1 (m + k + q.natAbs) kp hpar
        rw [harg, hcos_q]
        calc (-1 : ℝ) ^ m * ((-1 : ℝ) ^ k * ((-1 : ℝ) ^ q.natAbs *
              Real.cos (Real.pi * (((n % 2 : ℕ) : ℝ) - 2 * (kp : ℝ)) / (2 * (D : ℝ)))))
            = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ k * (-1 : ℝ) ^ q.natAbs) *
              Real.cos (Real.pi * (((n % 2 : ℕ) : ℝ) - 2 * (kp : ℝ)) / (2 * (D : ℝ))) := by ring
          _ = _ := by rw [hpow_parity]
      rw [hsw_eq]
      dsimp only [rStar, betaStarFn]
      by_cases hev : n % 2 = 0
      · simp only [hev, ↓reduceIte, Nat.cast_zero, zero_sub]
        have harg : Real.pi * -(2 * (kp : ℝ)) / (2 * (D : ℝ)) = -((kp : ℝ) * Real.pi / (D : ℝ)) := by
          field_simp [hD_posR.ne']
        rw [harg, Real.cos_neg]
        split_ifs with hnn
        · exact ⟨fun _ => hnn, fun h => by norm_num at h⟩
        · exact ⟨fun h => by norm_num at h, fun _ => lt_of_not_ge hnn⟩
      · have hodd : n % 2 = 1 := by omega
        simp only [hev, ↓reduceIte]
        rw [hodd]
        have harg : Real.pi * (((1 : ℕ) : ℝ) - 2 * (kp : ℝ)) / (2 * (D : ℝ)) =
            -((2 * (kp : ℝ) - 1) * Real.pi / (2 * (D : ℝ))) := by push_cast; ring
        rw [harg, Real.cos_neg]
        split_ifs with hnn
        · exact ⟨fun _ => hnn, fun h => by norm_num at h⟩
        · exact ⟨fun h => by norm_num at h, fun _ => lt_of_not_ge hnn⟩
    -- Therefore `s * (A0* - A1*) = ∑_{k < D} |w k| = W`!
    have hdiff_W : s * (p3PartSum D n rStar 0 - p3PartSum D n rStar 1) = W := by
      let S0 := (Finset.range D).filter (fun k => rStar k % 3 = 0)
      let S1 := (Finset.range D).filter (fun k => rStar k % 3 = 1)
      have hunion : Finset.range D = S0 ∪ S1 := by
        ext k; simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
        constructor
        · intro hk; rcases hrStar_bin k hk with h0 | h1
          · exact Or.inl ⟨hk, by simp [h0]⟩
          · exact Or.inr ⟨hk, by simp [h1]⟩
        · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
      have hdisj : Disjoint S0 S1 := by
        rw [Finset.disjoint_left]; intro k h0 h1
        have a := (Finset.mem_filter.mp h0).2; have b := (Finset.mem_filter.mp h1).2; omega
      have hS0 : s * p3PartSum D n rStar 0 = ∑ k ∈ S0, |w k| := by
        unfold p3PartSum
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkD := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
        have hmod0 := (Finset.mem_filter.mp hk).2
        have hr0 : rStar k = 0 := by rcases hrStar_bin k hkD with h0 | h1; exact h0; simp [h1] at hmod0
        have hnn := (hsign_rel k hkD).1 hr0
        have hs_abs : |s| = 1 := by
          dsimp [s]; rw [abs_pow, abs_neg, abs_one, one_pow]
        calc s * w k = |s * w k| := (abs_of_nonneg hnn).symm
          _ = |s| * |w k| := abs_mul s (w k)
          _ = |w k| := by rw [hs_abs, one_mul]
      have hS1 : -(s * p3PartSum D n rStar 1) = ∑ k ∈ S1, |w k| := by
        unfold p3PartSum
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkD := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
        have hmod1 := (Finset.mem_filter.mp hk).2
        have hr1 : rStar k = 1 := by rcases hrStar_bin k hkD with h0 | h1; simp [h0] at hmod1; exact h1
        have hneg := (hsign_rel k hkD).2 hr1
        have hs_abs : |s| = 1 := by
          dsimp [s]; rw [abs_pow, abs_neg, abs_one, one_pow]
        calc -(s * w k) = |s * w k| := (abs_of_neg hneg).symm
          _ = |s| * |w k| := abs_mul s (w k)
          _ = |w k| := by rw [hs_abs, one_mul]
      dsimp only [W]
      rw [hunion, Finset.sum_union hdisj, ← hS0, ← hS1]
      ring
    -- Also `A0* + A1* = 0` (`A0* = -A1*`), so `2 * ((A0*-A1*)^2 + A0*^2 + A1*^2) = 3 * (A0* - A1*)^2 = 3 * W^2`!
    have hsum_star : p3PartSum D n rStar 0 + p3PartSum D n rStar 1 = 0 := by
      let S0 := (Finset.range D).filter (fun k => rStar k % 3 = 0)
      let S1 := (Finset.range D).filter (fun k => rStar k % 3 = 1)
      have hunion : Finset.range D = S0 ∪ S1 := by
        ext k; simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
        constructor
        · intro hk; rcases hrStar_bin k hk with h0 | h1
          · exact Or.inl ⟨hk, by simp [h0]⟩
          · exact Or.inr ⟨hk, by simp [h1]⟩
        · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
      have hdisj : Disjoint S0 S1 := by
        rw [Finset.disjoint_left]; intro k h0 h1
        have a := (Finset.mem_filter.mp h0).2; have b := (Finset.mem_filter.mp h1).2; omega
      have heq : p3PartSum D n rStar 0 + p3PartSum D n rStar 1 = ∑ k ∈ Finset.range D, w k := by
        rw [hunion, Finset.sum_union hdisj]; rfl
      rw [heq]
      exact sum_alt_cos_eq_zero hD_odd hD3 n
    rw [hA2_zero, sub_zero, sub_zero]
    have hW2 : W ^ 2 = (p3PartSum D n rStar 0 - p3PartSum D n rStar 1) ^ 2 := by
      rw [← hdiff_W, mul_pow, hs_sq, one_mul]
    rw [hW2]
    nlinarith [hsum_star]
  -- Conclude `‖betaSpec 3 D n 1 r‖ ≤ ‖betaStar n 3 1 D‖` from squared inequality!
  have hsq : ‖betaSpec 3 D n 1 r‖ ^ 2 ≤ ‖betaStar n 3 1 D‖ ^ 2 := by linarith
  nlinarith [norm_nonneg (betaSpec 3 D n 1 r), norm_nonneg (betaStar n 3 1 D)]

/-- Concrete Table 1 `(d, p) = (2, 3)` (`D = 3`) exact optimality theorem combining Theorem 7.1
with repaired Lemma 3.3: for every degree-`≤ 2` symmetric polynomial `c : Fin 3 → ℤ` mod `3`,
`‖β(c, n)‖ ≤ 2 √3` for even `n` and `‖β(c, n)‖ ≤ 3` for odd `n`, and both bounds are attained. -/
theorem gkv12_table1_2_3_exact (n : ℕ) :
    (n % 2 = 0 →
      (∀ c : Fin 3 → ℤ, ‖betaSpec 3 3 n 1 (elemSymVal 2 c)‖ ≤ 2 * Real.sqrt 3) ∧
      (∃ c : Fin 3 → ℤ, ‖betaSpec 3 3 n 1 (elemSymVal 2 c)‖ = 2 * Real.sqrt 3)) ∧
    (n % 2 = 1 →
      (∀ c : Fin 3 → ℤ, ‖betaSpec 3 3 n 1 (elemSymVal 2 c)‖ ≤ 3) ∧
      (∃ c : Fin 3 → ℤ, ‖betaSpec 3 3 n 1 (elemSymVal 2 c)‖ = 3)) := by
  have hopt := fun r => gkv12_thm7_1_p3_beta_optimal (D := 3) (by decide) le_rfl n r
  have hrep := gkv12_lem3_3_p3_D3_repaired n
  have hex : ∃ c : Fin 3 → ℤ, betaSpec 3 3 n 1 (elemSymVal 2 c) = betaStar n 3 1 3 := by
    obtain ⟨c, hc⟩ := gkv12_lem3_4_sym_interpolation 2 (fun k => betaStarFn n 1 3 k.1)
    refine ⟨c, ?_⟩
    rw [← gkv12_thm3_1_betaStar (by decide : Odd 3) le_rfl n 3 1]
    unfold betaSpec; congr 1
    refine Finset.sum_congr rfl fun k hk => by rw [hc ⟨k, Finset.mem_range.mp hk⟩]
  obtain ⟨cStar, hcStar⟩ := hex
  constructor
  · intro hev
    have hval := (hrep.1 hev).2
    exact ⟨fun c => by rw [← hval]; exact hopt _, ⟨cStar, by rw [hcStar, hval]⟩⟩
  · intro hodd
    have hval := (hrep.2 hodd).2
    exact ⟨fun c => by rw [← hval]; exact hopt _, ⟨cStar, by rw [hcStar, hval]⟩⟩

end PNP.GKV12SwitchSymmetricAndSearch
