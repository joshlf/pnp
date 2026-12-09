/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.INW94SpectralExpanderCore
import PNP.INW94RecursiveGeneratorCore
import PNP.INW94ROBPAndNetworkFoolingTheorem
import PNP.HPV24SpectralINWLowerBoundCore
import PNP.HPV24WidthHSGAndOptimalINWExistence
import PNP.HozaLv25SumOfINWRobustCore
import PNP.HozaLv25SumsetSmallBiasBarrier

/-!
# Spectral Incomparability of `INW` vs. `INW^{⊕ t}` (`Hoza–Lv '25`, Sections 5–6)

This module formalizes Sections 5 and 6 (`Theorem 1.9` and `Theorem 1.10`) of William M. Hoza and
Zelin Lv, *On Sums of INW Pseudorandom Generators* (*APPROX/RANDOM '25*,
`doi:10.4230/LIPIcs.APPROX/RANDOM.2025.67`, ECCC TR25-050):

1. **Self-Contained `INW(λ)` Small-Bias & Quadratic `𝔽₂`-Polynomial XOR Theorem (`Section 1`):**
   - Eliminates external `[KNP11]` and `[BV10a]`/`[Vio09]` dependencies completely:
     proves directly via orthogonal `(f_⊥, g_⊥)` spectral variance and AM–GM that every `INW(λ)`
     generator with `0 ≤ λ < 1 / 2` is `(λ / (1 - λ))`-biased, and proves directly via character
     duality over `Im(Q + Qᵀ)` and Parseval/Cauchy–Schwarz that the XOR of two `β`-biased
     distributions fools every quadratic `𝔽₂`-polynomial within `2 √β`.
   - Deduces **`Theorem 1.9` Item 1**: `INW(λ)^{⊕ 2}` fools all quadratic `𝔽₂`-polynomials within
     `2 √(λ / (1 - λ))`.
2. **Hadamard Inner-Product Expander `H*_{2^m}` & `Theorem 1.9` Item 2 (`Proposition 5.1`,
   `[F-HOZALV25-4]`):**
   - Constructs `hadamardExpanderGraph m'` (`H*_{2^(m'+1)}`) explicitly on `Cube (m'+1)` with degree
     `2 ^ m'`, proves symmetry, proves every edge `(x, y)` satisfies `⟨x, y⟩ = 0`, and bounds
     `λ(H*_{2^m}) ≤ 5 · 2 ^ (-m / 2)` directly from `parseval` plus the defect `Δ` norm.
   - Proves **`Theorem 1.9` Item 2** at every level `j ≥ 4` (`m_j = 2 ^ (j - 1) ≥ 8 ≥ 6`), yielding
     `Ω(n)` seed length for `INW`, paired with explicit `[F-HOZALV25-4]` boundary witnesses at
     `j = 3` (`m_3 = 4`) and `m = 5`.
3. **Collision Distinguisher `F_{m,w,ℓ}` & Repaired `Theorem 1.10` (`Section 6`, `[F-HOZALV25-1]`,
   `[F-HOZALV25-3]`):**
   - Defines `fFmwl` (`Definition 6.1`), proves `hozaLv25_lemma6_2` (`≤ (1 - 1/w)^ℓ + λ(wℓ + ℓ - 1)`),
     proves `hozaLv25_lemma6_3` via Hoeffding's CGF and collision union bound, constructs `K_w` and
     `hozaLv25_prop6_4`, proves `hozaLv25_lemma6_5` directly from `hozaLv25_prop2_7`, and establishes
     **`[F-HOZALV25-1]` repaired `Theorem 1.10`** for `λ ∈ (10000 (log₂ n) / n, 1 / 2)` along with
     the explicit pigeonhole refutation of printed `λ ≥ 1000 / n` at `(n = 2 ^ 30, λ = 1001 / 2 ^ 30)`.
-/

set_option autoImplicit false

namespace PNP.HozaLv25INWIncomparabilityCore

open scoped BigOperators
open Finset PNP.INW94SpectralExpanderCore PNP.INW94RecursiveGeneratorCore
open PNP.INW94ROBPAndNetworkFoolingTheorem PNP.HPV24SpectralINWLowerBoundCore
open PNP.HPV24WidthHSGAndOptimalINWExistence PNP.HozaLv25SumOfINWRobustCore
open PNP.HozaLv25SumsetSmallBiasBarrier

/-! ## Section 1: Self-Contained `INW(λ)` Small-Bias & Quadratic `𝔽₂`-XOR (`Theorem 1.9` Item 1) -/

section SmallBiasAndQuadraticXOR

private theorem chi_pm {m : ℕ} (a x : Cube m) : chi a x = 1 ∨ chi a x = -1 := by
  unfold chi; rcases zmod2_cases (dot a x) with h | h <;> rw [h] <;> [left; right] <;> norm_num [sgn_zero, sgn_one]

private theorem finset_sq_sum_le_card_mul_sum_sq {α : Type} [DecidableEq α]
    (s : Finset α) (f : α → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  by_cases hs : s.Nonempty
  · have : Nonempty { i : α // i ∈ s } := ⟨⟨hs.choose, hs.choose_spec⟩⟩
    have hcs := avg_mul_sq_le (fun i : { i : α // i ∈ s } => f i.1) (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, avg_const] at hcs
    have hsum1 : avg (fun i : { i : α // i ∈ s } => f i.1) = (∑ i ∈ s, f i) / (s.card : ℝ) := by
      unfold avg; rw [Fintype.card_coe, Finset.sum_coe_sort s f]
    have hsum2 : avg (fun i : { i : α // i ∈ s } => f i.1 ^ 2) = (∑ i ∈ s, f i ^ 2) / (s.card : ℝ) := by
      unfold avg; rw [Fintype.card_coe, Finset.sum_coe_sort s (fun i => f i ^ 2)]
    rw [hsum1, hsum2, div_pow] at hcs
    have hcard_pos : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
    have hmul := (div_le_div_iff₀ (sq_pos_of_pos hcard_pos) hcard_pos).mp hcs
    have hle : (∑ i ∈ s, f i) ^ 2 * (s.card : ℝ) ≤ ((s.card : ℝ) * ∑ i ∈ s, f i ^ 2) * (s.card : ℝ) := by nlinarith
    exact le_of_mul_le_mul_right hle hcard_pos
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]; simp

/-- Bijection `Word (Fin 2) k → Cube (2 ^ k)` reading each recursive coordinate into `ZMod 2`. -/
def wordToCube {k : ℕ} (x : Word (Fin 2) k) : Cube (2 ^ k) :=
  fun j => fin2ToZMod2 (wordIdx x j)

/-- First half of a mask `a : Cube (2 ^ (k + 1))`. -/
def cubeLeft {k : ℕ} (a : Cube (2 ^ (k + 1))) : Cube (2 ^ k) :=
  fun j => a ⟨j.1, Nat.lt_of_lt_of_le j.2 (by rw [pow_succ', two_mul]; exact Nat.le_add_right _ _)⟩

/-- Second half of a mask `a : Cube (2 ^ (k + 1))`. -/
def cubeRight {k : ℕ} (a : Cube (2 ^ (k + 1))) : Cube (2 ^ k) :=
  fun j => a ⟨2 ^ k + j.1, by
    have h2 := j.2; have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ', two_mul]
    omega⟩

/-- A mask `a : Cube (2 ^ (k + 1))` is nonzero iff `cubeLeft a ≠ 0 ∨ cubeRight a ≠ 0`. -/
theorem cube_split_ne_zero {k : ℕ} (a : Cube (2 ^ (k + 1))) (ha : a ≠ 0) :
    cubeLeft a ≠ 0 ∨ cubeRight a ≠ 0 := by
  by_contra h; push Not at h; apply ha
  funext j
  by_cases hj : j.1 < 2 ^ k
  · simpa [cubeLeft] using congrFun h.1 ⟨j.1, hj⟩
  · have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ', two_mul]
    have hj2 := j.2
    have hR := congrFun h.2 ⟨j.1 - 2 ^ k, by omega⟩
    have hidx : (⟨2 ^ k + (j.1 - 2 ^ k), by omega⟩ : Fin (2 ^ (k + 1))) = j :=
      Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt hj))
    dsimp only [cubeRight, Pi.zero_apply] at hR ⊢
    rwa [hidx] at hR

/-- Dot product against `wordToCube (k := k + 1) (x, y)` splits over left and right halves. -/
theorem dot_wordToCube_split {k : ℕ} (a : Cube (2 ^ (k + 1))) (x y : Word (Fin 2) k) :
    dot a (wordToCube (k := k + 1) ((x, y) : Word (Fin 2) k × Word (Fin 2) k)) =
      dot (cubeLeft a) (wordToCube x) + dot (cubeRight a) (wordToCube y) := by
  unfold dot wordToCube
  have heq : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ', two_mul]
  let e : Fin (2 ^ k + 2 ^ k) ≃ Fin (2 ^ (k + 1)) := finCongr heq.symm
  rw [← Fintype.sum_equiv e _ (fun i : Fin (2 ^ (k + 1)) =>
    a i * fin2ToZMod2 (wordIdx (k := k + 1) ((x, y) : Word (Fin 2) k × Word (Fin 2) k) i))
    fun _ => rfl, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (e (Fin.castAdd (2 ^ k) i)).1 < 2 ^ k := i.2
    have hL : a (e (Fin.castAdd (2 ^ k) i)) = cubeLeft a i := rfl
    have hW : wordIdx (k := k + 1) ((x, y) : Word (Fin 2) k × Word (Fin 2) k)
        (e (Fin.castAdd (2 ^ k) i)) = wordIdx x i := by simp [e, wordIdx, i.2]
    rw [hL, hW]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hval : (e (Fin.natAdd (2 ^ k) i)).1 = 2 ^ k + i.1 := by simp [e, Nat.add_comm]
    have hnot : ¬ (e (Fin.natAdd (2 ^ k) i)).1 < 2 ^ k := by rw [hval]; exact Nat.not_lt.mpr (Nat.le_add_right _ _)
    have hR : a (e (Fin.natAdd (2 ^ k) i)) = cubeRight a i := rfl
    have hW : wordIdx (k := k + 1) ((x, y) : Word (Fin 2) k × Word (Fin 2) k)
        (e (Fin.natAdd (2 ^ k) i)) = wordIdx y i := by
      dsimp only [wordIdx]; simp only [hnot, ↓reduceDIte]
      congr 1; exact Fin.ext (by dsimp only; omega)
    rw [hR, hW]

/-- Fourier character on `wordToCube (k := k + 1) (x, y)` factors over `cubeLeft` and `cubeRight`. -/
theorem chi_wordToCube_split {k : ℕ} (a : Cube (2 ^ (k + 1))) (x y : Word (Fin 2) k) :
    chi a (wordToCube (k := k + 1) ((x, y) : Word (Fin 2) k × Word (Fin 2) k)) =
      chi (cubeLeft a) (wordToCube x) * chi (cubeRight a) (wordToCube y) := by
  unfold chi; rw [dot_wordToCube_split, sgn_add]

/-- `wordToCube` is additive with respect to `wordXor`. -/
theorem wordToCube_wordXor : ∀ {k : ℕ} (x y : Word (Fin 2) k),
    wordToCube (wordXor x y) = wordToCube x + wordToCube y
  | 0, x, y => funext fun _ => fin2ToZMod2_xorFin2 x y
  | k + 1, x, y => by
    obtain ⟨x₁, x₂⟩ := (x : Word (Fin 2) k × Word (Fin 2) k)
    obtain ⟨y₁, y₂⟩ := (y : Word (Fin 2) k × Word (Fin 2) k)
    funext j
    have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ', two_mul]
    simp only [wordToCube, Pi.add_apply]
    change fin2ToZMod2 (wordIdx (k := k + 1) ((wordXor x₁ y₁, wordXor x₂ y₂) :
        Word (Fin 2) k × Word (Fin 2) k) j) = _
    by_cases hj : j.1 < 2 ^ k
    · simpa [wordToCube, wordIdx, hj] using congrFun (wordToCube_wordXor x₁ y₁) ⟨j.1, hj⟩
    · have hj' : j.1 - 2 ^ k < 2 ^ k := by have := j.2; omega
      simpa [wordToCube, wordIdx, hj] using congrFun (wordToCube_wordXor x₂ y₂) ⟨j.1 - 2 ^ k, hj'⟩

/-- `wordToCube` maps `finXorWord` to the finite sum in `Cube (2 ^ k)`. -/
theorem wordToCube_finXorWord {k : ℕ} :
    ∀ {t : ℕ} (x : Fin t → Word (Fin 2) k),
      wordToCube (finXorWord x) = ∑ i : Fin t, wordToCube (x i)
  | 0, _ => funext fun j => by
    simp only [wordToCube, finXorWord, Finset.univ_eq_empty, Finset.sum_empty, Pi.zero_apply,
      wordIdx_wordZero]
    rfl
  | t + 1, x => by
    simp only [finXorWord, Fin.sum_univ_castSucc, wordToCube_wordXor,
      wordToCube_finXorWord (fun i => x i.castSucc)]

/-- Cardinality of `Word (Fin 2) k` is `2 ^ (2 ^ k)`. -/
theorem card_word_fin2 : ∀ k : ℕ, Fintype.card (Word (Fin 2) k) = 2 ^ (2 ^ k)
  | 0 => by simp [Word]; decide
  | k + 1 => by
    change Fintype.card (Word (Fin 2) k × Word (Fin 2) k) = 2 ^ (2 ^ (k + 1))
    rw [Fintype.card_prod, card_word_fin2 k, ← pow_add, pow_succ', two_mul]

/-- Equivalence `Word (Fin 2) k ≃ Cube (2 ^ k)` via `wordToCube`. -/
noncomputable def wordToCubeEquiv (k : ℕ) : Word (Fin 2) k ≃ Cube (2 ^ k) :=
  Equiv.ofBijective wordToCube ((Fintype.bijective_iff_injective_and_card wordToCube).2 ⟨by
    intro x y hxy
    induction k with
    | zero =>
      have h0 := congrFun hxy ⟨0, by decide⟩
      simp only [wordToCube, wordIdx] at h0
      change fin2ToZMod2 x = fin2ToZMod2 y at h0
      fin_cases x <;> fin_cases y <;> first | rfl | exact absurd h0 (by decide)
    | succ k ih =>
      obtain ⟨x₁, x₂⟩ := (x : Word (Fin 2) k × Word (Fin 2) k)
      obtain ⟨y₁, y₂⟩ := (y : Word (Fin 2) k × Word (Fin 2) k)
      have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ', two_mul]
      have h1 : wordToCube x₁ = wordToCube y₁ := funext fun j => by
        have h0 := congrFun hxy ⟨j.1, Nat.lt_of_lt_of_le j.2 (by rw [pow_succ', two_mul]; exact Nat.le_add_right _ _)⟩
        simpa [wordToCube, wordIdx, j.2] using h0
      have h2 : wordToCube x₂ = wordToCube y₂ := funext fun j => by
        have hnot : ¬ (2 ^ k + j.1 < 2 ^ k) := by omega
        have h0 := congrFun hxy ⟨2 ^ k + j.1, by have := j.2; omega⟩
        simpa [wordToCube, wordIdx, hnot] using h0
      exact Prod.ext (ih h1) (ih h2),
    by rw [card_word_fin2, card_cube]⟩)

private theorem spectral_variance_am_gm_step {V L : Type} [Fintype V] [Fintype L]
    [Nonempty V] [Nonempty L] {H : LabelledGraph V L} {lam : ℝ}
    (hspec : IsSpectral H lam) (hlam1 : lam ≤ 1)
    (F G : V → ℝ) (hF2 : ∀ u, F u ^ 2 = 1) (hG2 : ∀ u, G u ^ 2 = 1) :
    |avg (fun u => F u * walk H G u)| ≤ lam + (1 - lam) * max (avg F ^ 2) (avg G ^ 2) := by
  obtain ⟨hlam0, hreg, hperp⟩ := hspec
  let a := avg F
  let b := avg G
  let Fp : V → ℝ := fun u => F u - a
  let Gp : V → ℝ := fun u => G u - b
  have hFp0 : avg Fp = 0 := by dsimp only [Fp, a]; rw [avg_sub, avg_const, sub_self]
  have hGp0 : avg Gp = 0 := by dsimp only [Gp, b]; rw [avg_sub, avg_const, sub_self]
  have hWGp0 : avg (walk H Gp) = 0 := by rw [hreg, hGp0]
  have hFp2 : avg (fun u => Fp u ^ 2) = 1 - a ^ 2 := by
    have hfun : (fun u => Fp u ^ 2) = fun u => (1 - 2 * a * F u) + a ^ 2 := funext fun u => by
      dsimp only [Fp]; nlinarith [hF2 u]
    rw [hfun, avg_add, avg_sub, avg_const, avg_const_mul, avg_const]; change 1 - 2 * a * a + a ^ 2 = _; ring
  have hGp2 : avg (fun u => Gp u ^ 2) = 1 - b ^ 2 := by
    have hfun : (fun u => Gp u ^ 2) = fun u => (1 - 2 * b * G u) + b ^ 2 := funext fun u => by
      dsimp only [Gp]; nlinarith [hG2 u]
    rw [hfun, avg_add, avg_sub, avg_const, avg_const_mul, avg_const]; change 1 - 2 * b * b + b ^ 2 = _; ring
  have ha2_le : a ^ 2 ≤ 1 := by linarith [avg_nonneg fun u => sq_nonneg (Fp u)]
  have hb2_le : b ^ 2 ≤ 1 := by linarith [avg_nonneg fun u => sq_nonneg (Gp u)]
  have hwalkG : ∀ u, walk H G u = b + walk H Gp u := fun u => by
    have hsum : G = fun v => b + Gp v := funext fun v => by dsimp only [Gp]; ring
    conv_lhs => rw [hsum]
    rw [walk_add, walk_const]
  have havg_eq : avg (fun u => F u * walk H G u) = a * b + avg (fun u => Fp u * walk H Gp u) := by
    have hfun : (fun u => F u * walk H G u) =
        fun u => (b * F u + a * walk H Gp u) + Fp u * walk H Gp u := funext fun u => by
      rw [hwalkG u]; dsimp only [Fp]; ring
    rw [hfun, avg_add, avg_add, avg_const_mul, avg_const_mul, hWGp0]
    change b * a + a * 0 + avg (fun u => Fp u * walk H Gp u) = _; ring
  have hcs := avg_mul_sq_le Fp (walk H Gp)
  have hbd_sq : avg (fun u => Fp u * walk H Gp u) ^ 2 ≤ lam ^ 2 * ((1 - a ^ 2) * (1 - b ^ 2)) := by
    have h1 := hperp Gp hGp0; rw [hGp2] at h1; rw [hFp2] at hcs
    have hnn : 0 ≤ 1 - a ^ 2 := sub_nonneg.mpr ha2_le
    calc avg (fun u => Fp u * walk H Gp u) ^ 2
        ≤ (1 - a ^ 2) * avg (fun u => walk H Gp u ^ 2) := hcs
      _ ≤ (1 - a ^ 2) * (lam ^ 2 * (1 - b ^ 2)) := mul_le_mul_of_nonneg_left h1 hnn
      _ = lam ^ 2 * ((1 - a ^ 2) * (1 - b ^ 2)) := by ring
  have hperp_abs : |avg (fun u => Fp u * walk H Gp u)| ≤ lam * Real.sqrt ((1 - a ^ 2) * (1 - b ^ 2)) := by
    have hr := Real.abs_le_sqrt hbd_sq
    rwa [Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq hlam0] at hr
  have ham_prod : Real.sqrt ((1 - a ^ 2) * (1 - b ^ 2)) ≤ 1 - (a ^ 2 + b ^ 2) / 2 := by
    have hsq : (1 - a ^ 2) * (1 - b ^ 2) ≤ (1 - (a ^ 2 + b ^ 2) / 2) ^ 2 := by
      have : 0 ≤ (a ^ 2 - b ^ 2) ^ 2 := sq_nonneg _; linarith
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by linarith))
  have hab_le : |a * b| ≤ (a ^ 2 + b ^ 2) / 2 := by
    have hsq : (a * b) ^ 2 ≤ ((a ^ 2 + b ^ 2) / 2) ^ 2 := by
      have : 0 ≤ (a ^ 2 - b ^ 2) ^ 2 := sq_nonneg _; linarith
    exact (Real.abs_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  have hmax : (a ^ 2 + b ^ 2) / 2 ≤ max (a ^ 2) (b ^ 2) := by
    linarith [le_max_left (a ^ 2) (b ^ 2), le_max_right (a ^ 2) (b ^ 2)]
  have h1lam : 0 ≤ 1 - lam := sub_nonneg.mpr hlam1
  calc |avg (fun u => F u * walk H G u)|
      = |a * b + avg (fun u => Fp u * walk H Gp u)| := by rw [havg_eq]
    _ ≤ |a * b| + |avg (fun u => Fp u * walk H Gp u)| := abs_add_le _ _
    _ ≤ (a ^ 2 + b ^ 2) / 2 + lam * (1 - (a ^ 2 + b ^ 2) / 2) := by
        linarith [mul_le_mul_of_nonneg_left ham_prod hlam0]
    _ = lam + (1 - lam) * ((a ^ 2 + b ^ 2) / 2) := by ring
    _ ≤ lam + (1 - lam) * max (a ^ 2) (b ^ 2) := by gcongr

/-- **Self-Contained `[KNP11]` Elimination:**
every `INW(λ)` tower (`0 ≤ λ < 1 / 2`) is `(λ / (1 - λ))`-biased against all nontrivial Fourier
characters on `Cube (2 ^ ℓ)` (`≤ 2 * λ`). Proved directly by induction on `k ≤ ℓ` via orthogonal
spectral variance without invoking `[KNP11]`. -/
theorem inw_tower_small_bias {ℓ : ℕ} (T : INWGraphTower 2 ℓ) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam_half : lam < 1 / 2)
    (hT : SatisfiesConstraint T (fun _ : Fin ℓ => lam)) :
    ∀ k : ℕ, ∀ (hk : k ≤ ℓ) (a : Cube (2 ^ k)), a ≠ 0 →
      |avg (fun z : Seed (Fin 2) (extLab ℓ T.deg) k =>
        chi a (wordToCube (T.genAt k hk z)))| ≤ lam / (1 - lam)
  | 0, hk, a, ha => by
    change |avg (fun z : Word (Fin 2) 0 => chi a (wordToCube z))| ≤ lam / (1 - lam)
    have heqv : (fun z : Word (Fin 2) 0 => chi a (wordToCube z)) = fun z => chi a (wordToCubeEquiv 0 z) := rfl
    rw [heqv, avg_equiv (wordToCubeEquiv 0) (chi a), avg, sum_chi,
      ite_eq_right_iff.mpr fun h => absurd h ha, zero_div, abs_zero]
    exact div_nonneg hlam0 (sub_pos.mpr (by linarith)).le
  | k + 1, hk, a, ha => by
    have hk_lt : k < ℓ := by omega
    have hsplit_a := cube_split_ne_zero a ha
    let F : Seed (Fin 2) (extLab ℓ T.deg) k → ℝ :=
      fun z₁ => chi (cubeLeft a) (wordToCube (T.genAt k hk_lt.le z₁))
    let G : Seed (Fin 2) (extLab ℓ T.deg) k → ℝ :=
      fun z₁ => chi (cubeRight a) (wordToCube (T.genAt k hk_lt.le z₁))
    have hF2 : ∀ z₁, F z₁ ^ 2 = 1 := fun z₁ => by simpa [F, sq] using chi_mul_self (cubeLeft a) _
    have hG2 : ∀ z₁, G z₁ ^ 2 = 1 := fun z₁ => by simpa [G, sq] using chi_mul_self (cubeRight a) _
    have hwalk_eq :
        avg (fun z : Seed (Fin 2) (extLab ℓ T.deg) (k + 1) =>
          chi a (wordToCube (T.genAt (k + 1) hk z))) =
        avg (fun z₁ => F z₁ * walk (T.graph ⟨k, hk_lt⟩) G z₁) := by
      have he1 : avg (fun z : Seed (Fin 2) (extLab ℓ T.deg) (k + 1) =>
          chi a (wordToCube (T.genAt (k + 1) hk z))) =
          avg (fun z₁ : Seed (Fin 2) (extLab ℓ T.deg) k =>
            avg (fun e : extLab ℓ T.deg k =>
              F z₁ * G ((T.graph ⟨k, hk_lt⟩).nbr z₁ (extLabEquiv T.deg ⟨k, hk_lt⟩ e)))) := by
        rw [← avg_prod (f := fun p : Seed (Fin 2) (extLab ℓ T.deg) k × extLab ℓ T.deg k =>
          F p.1 * G ((T.graph ⟨k, hk_lt⟩).nbr p.1 (extLabEquiv T.deg ⟨k, hk_lt⟩ p.2)))]
        exact congrArg avg (funext fun ⟨z₁, e⟩ => chi_wordToCube_split a _ _)
      rw [he1]
      refine congrArg avg (funext fun z₁ => ?_); rw [avg_const_mul]; congr 1
      exact avg_equiv (extLabEquiv T.deg ⟨k, hk_lt⟩)
        (fun e' : Fin (T.deg ⟨k, hk_lt⟩) => G ((T.graph ⟨k, hk_lt⟩).nbr z₁ e'))
    rw [hwalk_eq]
    have hS : IsSpectral (T.graph ⟨k, hk_lt⟩) lam := (hT ⟨k, hk_lt⟩).2
    have hneS : Nonempty (Seed (Fin 2) (extLab ℓ T.deg) k) :=
      @Seed.instNonempty (Fin 2) _ inferInstance (extLabNonempty T.deg_pos) k
    have hneL : Nonempty (Fin (T.deg ⟨k, hk_lt⟩)) := ⟨⟨0, T.deg_pos ⟨k, hk_lt⟩⟩⟩
    have hboth : cubeLeft a ≠ 0 → cubeRight a ≠ 0 →
        |avg (fun z₁ => F z₁ * walk (T.graph ⟨k, hk_lt⟩) G z₁)| ≤ lam / (1 - lam) := by
      intro haL haR
      have ihL := inw_tower_small_bias T hlam0 hlam_half hT k hk_lt.le (cubeLeft a) haL
      have ihR := inw_tower_small_bias T hlam0 hlam_half hT k hk_lt.le (cubeRight a) haR
      have hstep := spectral_variance_am_gm_step hS (by linarith) F G hF2 hG2
      have hmax_sq : max (avg F ^ 2) (avg G ^ 2) ≤ (lam / (1 - lam)) ^ 2 := max_le
        (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ihL 2)
        (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ihR 2)
      have h1lam : 0 ≤ 1 - lam := by linarith
      have hid : lam + (1 - lam) * (lam / (1 - lam)) ^ 2 = lam / (1 - lam) := by
        have hne : 1 - lam ≠ 0 := (by linarith); field_simp [hne]; ring
      exact hstep.trans ((add_le_add_right (mul_le_mul_of_nonneg_left hmax_sq h1lam) lam).trans_eq hid)
    rcases hsplit_a with haL | haR
    · by_cases haR : cubeRight a = 0
      · have hG1 : G = fun _ => 1 := funext fun z₁ => by dsimp only [G]; rw [haR, chi_zero_left]
        rw [hG1, walk_const]
        simpa [mul_one, F] using inw_tower_small_bias T hlam0 hlam_half hT k hk_lt.le (cubeLeft a) haL
      · exact hboth haL haR
    · by_cases haL : cubeLeft a = 0
      · have hF1 : F = fun _ => 1 := funext fun z₁ => by dsimp only [F]; rw [haL, chi_zero_left]
        rw [hF1]; simp_rw [one_mul]; rw [hS.2.1 G]
        exact inw_tower_small_bias T hlam0 hlam_half hT k hk_lt.le (cubeRight a) haR
      · exact hboth haL haR

/-- **Quadratic Polynomials over `𝔽₂` (`QuadPoly n`):**
degree-`≤ 2` polynomial `c₀ + ⟨ℓ, x⟩ + ∑_{i, j} Q_{i,j} x_i x_j` over `ZMod 2`. -/
structure QuadPoly (n : ℕ) : Type where
  -- Constant term `c₀ ∈ 𝔽₂`.
  const : ZMod 2
  -- Linear coefficient vector `ℓ ∈ 𝔽₂ⁿ`.
  lin : Cube n
  -- Quadratic coefficient matrix `Q ∈ 𝔽₂^{n × n}`.
  quad : Fin n → Fin n → ZMod 2

/-- Evaluate a quadratic polynomial `q : QuadPoly n` on `x : Cube n`. -/
def QuadPoly.eval {n : ℕ} (q : QuadPoly n) (x : Cube n) : ZMod 2 :=
  q.const + dot q.lin x + ∑ i : Fin n, ∑ j : Fin n, q.quad i j * x i * x j

/-- Symmetric bilinear polarization matrix `M_{i,j} = Q_{i,j} + Q_{j,i}` of `q`. -/
def QuadPoly.symMat {n : ℕ} (q : QuadPoly n) (i j : Fin n) : ZMod 2 :=
  q.quad i j + q.quad j i

private theorem zmod2_add_self (u : ZMod 2) : u + u = 0 := by rcases zmod2_cases u with h | h <;> rw [h] <;> decide

private theorem cube_add_assoc_cancel {n : ℕ} (a b : Cube n) : a + (a + b) = b := by
  rw [← add_assoc, cube_add_self, zero_add]

private theorem f2MatMul_add {n : ℕ} (M : Fin n → Fin n → ZMod 2) (x y : Cube n) :
    f2MatMul M (x + y) = f2MatMul M x + f2MatMul M y :=
  funext fun i => by simp only [f2MatMul, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem f2MatMul_zero {n : ℕ} (M : Fin n → Fin n → ZMod 2) : f2MatMul M 0 = 0 :=
  funext fun i => by simp [f2MatMul]

private theorem dot_f2MatMul_symm {n : ℕ} (q : QuadPoly n) (x y : Cube n) :
    dot x (f2MatMul q.symMat y) = dot y (f2MatMul q.symMat x) := by
  unfold dot f2MatMul QuadPoly.symMat
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

private theorem quadPoly_eval_add {n : ℕ} (q : QuadPoly n) (x y : Cube n) :
    q.eval (x + y) = q.eval x + q.eval y + q.const + dot x (f2MatMul q.symMat y) := by
  unfold QuadPoly.eval dot f2MatMul QuadPoly.symMat
  have hlin : ∑ i : Fin n, q.lin i * (x + y) i =
      (∑ i : Fin n, q.lin i * x i) + (∑ i : Fin n, q.lin i * y i) := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have hquad : ∑ i : Fin n, ∑ j : Fin n, q.quad i j * (x + y) i * (x + y) j =
      (∑ i : Fin n, ∑ j : Fin n, q.quad i j * x i * x j) +
      (∑ i : Fin n, ∑ j : Fin n, q.quad i j * y i * y j) +
      ∑ i : Fin n, x i * ∑ j : Fin n, (q.quad i j + q.quad j i) * y j := by
    have hsplit : ∀ i j : Fin n, q.quad i j * (x + y) i * (x + y) j =
        q.quad i j * x i * x j + q.quad i j * y i * y j +
        (q.quad i j * x i * y j + q.quad i j * y i * x j) := fun i j => by
      simp only [Pi.add_apply]; ring
    simp_rw [hsplit, Finset.sum_add_distrib]; congr 1
    have hswp : (∑ i : Fin n, ∑ j : Fin n, q.quad i j * y i * x j) =
        ∑ i : Fin n, ∑ j : Fin n, q.quad j i * x i * y j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hswp, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hlin, hquad]
  have h3c : q.const = (q.const + q.const) + q.const := by rw [zmod2_add_self, zero_add]
  conv_lhs => rw [h3c]
  ring

/-- Image subgroup `Im(Q + Qᵀ) ⊆ 𝔽₂ⁿ` of the symmetric polarization of `q`. -/
def imMat {n : ℕ} (q : QuadPoly n) : Finset (Cube n) :=
  Finset.univ.image (f2MatMul q.symMat)

/-- Kernel subspace `ker(Q + Qᵀ) ⊆ 𝔽₂ⁿ` of the symmetric polarization of `q`. -/
def kerMat {n : ℕ} (q : QuadPoly n) : Finset (Cube n) :=
  Finset.univ.filter fun y : Cube n => f2MatMul q.symMat y = 0

private theorem zero_mem_imMat {n : ℕ} (q : QuadPoly n) : (0 : Cube n) ∈ imMat q :=
  Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, f2MatMul_zero q.symMat⟩

private theorem imMat_add_mem {n : ℕ} (q : QuadPoly n) {u v : Cube n}
    (hu : u ∈ imMat q) (hv : v ∈ imMat q) : u + v ∈ imMat q := by
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hu; obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hv
  exact Finset.mem_image.mpr ⟨a + b, Finset.mem_univ _, f2MatMul_add q.symMat a b⟩

private theorem zero_mem_kerMat {n : ℕ} (q : QuadPoly n) : (0 : Cube n) ∈ kerMat q :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ 0, f2MatMul_zero q.symMat⟩

private theorem kerMat_add_mem {n : ℕ} (q : QuadPoly n) {u v : Cube n}
    (hu : u ∈ kerMat q) (hv : v ∈ kerMat q) : u + v ∈ kerMat q := by
  rw [kerMat, Finset.mem_filter] at hu hv ⊢
  exact ⟨Finset.mem_univ _, by rw [f2MatMul_add, hu.2, hv.2, add_zero]⟩

private theorem mem_kerMat_iff_forall_dot {n : ℕ} (q : QuadPoly n) (y : Cube n) :
    y ∈ kerMat q ↔ ∀ w ∈ imMat q, dot w y = 0 := by
  rw [kerMat, Finset.mem_filter]
  constructor
  · rintro ⟨_, hy⟩ w hw
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hw
    rw [dot_comm, dot_f2MatMul_symm, hy]; simp [dot]
  · intro h
    refine ⟨Finset.mem_univ _, funext fun i => ?_⟩
    let ei : Cube n := fun j => if j = i then 1 else 0
    have hdot := h (f2MatMul q.symMat ei) (Finset.mem_image.mpr ⟨ei, Finset.mem_univ _, rfl⟩)
    rw [dot_comm, dot_f2MatMul_symm] at hdot
    simpa [dot, ei] using hdot

private theorem sum_chi_imMat {n : ℕ} (q : QuadPoly n) (y : Cube n) :
    ∑ w ∈ imMat q, chi w y = if y ∈ kerMat q then ((imMat q).card : ℝ) else 0 := by
  by_cases hy : y ∈ kerMat q
  · simp only [hy, ↓reduceIte]
    have hall : ∀ w ∈ imMat q, chi w y = 1 := fun w hw => by
      unfold chi; rw [(mem_kerMat_iff_forall_dot q y).mp hy w hw, sgn_zero]
    rw [Finset.sum_congr rfl hall, Finset.sum_const, nsmul_eq_mul, mul_one]
  · simp only [hy, ↓reduceIte]
    have hnot : ¬ ∀ w ∈ imMat q, dot w y = 0 := fun h => hy ((mem_kerMat_iff_forall_dot q y).mpr h)
    push Not at hnot
    obtain ⟨w₀, hw₀, hdot₀⟩ := hnot
    have h1 : dot w₀ y = 1 := by rcases zmod2_cases (dot w₀ y) with h | h <;> tauto
    have hchi0 : chi w₀ y = -1 := by unfold chi; rw [h1, sgn_one]
    have hneg : ∑ w ∈ imMat q, chi w y = - ∑ w ∈ imMat q, chi w y := by
      calc ∑ w ∈ imMat q, chi w y
          = ∑ w ∈ imMat q, chi (w + w₀) y := by
            symm
            refine Finset.sum_bij (fun w _ => w + w₀) (fun w hw => imMat_add_mem q hw hw₀)
              (fun a _ b _ hab => by simpa [add_assoc, cube_add_self, add_zero] using congrArg (· + w₀) hab)
              (fun b hb => ⟨b + w₀, imMat_add_mem q hb hw₀, by rw [add_assoc, cube_add_self, add_zero]⟩)
              (fun _ _ => rfl)
        _ = ∑ w ∈ imMat q, (- chi w y) := Finset.sum_congr rfl fun w _ => by
            have hd : dot (w + w₀) y = dot w y + dot w₀ y := by
              rw [dot_comm, dot_add_right, dot_comm y w, dot_comm y w₀]
            have hmul : chi (w + w₀) y = chi w y * chi w₀ y := by unfold chi; rw [hd, sgn_add]
            rw [hmul, hchi0]; ring
        _ = - ∑ w ∈ imMat q, chi w y := by rw [Finset.sum_neg_distrib]
    linarith

private theorem ind_kerMat_eq {n : ℕ} (q : QuadPoly n) (y : Cube n) :
    (if f2MatMul q.symMat y = 0 then (1 : ℝ) else 0) =
      (1 / ((imMat q).card : ℝ)) * ∑ w ∈ imMat q, chi w y := by
  have him_pos : (0 : ℝ) < ((imMat q).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨0, zero_mem_imMat q⟩
  rw [sum_chi_imMat]
  have hiff : y ∈ kerMat q ↔ f2MatMul q.symMat y = 0 := by simp [kerMat]
  split_ifs with h1 h2 <;> simp_all [him_pos.ne']

private theorem quadPoly_xor_sq_le {n : ℕ} (q : QuadPoly n)
    {L₁ L₂ : Type} [Fintype L₁] [Nonempty L₁] [Fintype L₂] [Nonempty L₂]
    (X : L₁ → Cube n) (Y : L₂ → Cube n) {β : ℝ} (hβ : 0 ≤ β)
    (hX : ∀ a : Cube n, a ≠ 0 → |bias X a| ≤ β)
    (hY : ∀ a : Cube n, a ≠ 0 → |bias Y a| ≤ β) :
    avg (fun p : L₁ × L₂ => sgn (q.eval (X p.1 + Y p.2))) ^ 2 ≤
      1 / ((imMat q).card : ℝ) + β ^ 2 + β := by
  let f : Cube n → ℝ := fun u => sgn (q.eval u)
  have h1 : avg (fun p : L₁ × L₂ => f (X p.1 + Y p.2)) ^ 2 =
      avg (fun l₂ : L₂ => avg (fun l₁ : L₁ => f (X l₁ + Y l₂))) ^ 2 := by rw [avg_prod, avg_comm]
  have hcs := avg_mul_sq_le (fun l₂ : L₂ => avg (fun l₁ : L₁ => f (X l₁ + Y l₂))) (fun _ => 1)
  simp only [mul_one, one_pow, avg_const] at hcs
  have hexp : avg (fun l₂ : L₂ => avg (fun l₁ : L₁ => f (X l₁ + Y l₂)) ^ 2) =
      avg (fun p : L₁ × L₁ => avg (fun l₂ : L₂ => f (X p.1 + Y l₂) * f (X p.2 + Y l₂))) := by
    have hsq : ∀ l₂ : L₂, avg (fun l₁ : L₁ => f (X l₁ + Y l₂)) ^ 2 =
        avg (fun p : L₁ × L₁ => f (X p.1 + Y l₂) * f (X p.2 + Y l₂)) := fun l₂ => by
      rw [avg_prod]
      have hin : ∀ a : L₁, avg (fun b : L₁ => f (X a + Y l₂) * f (X b + Y l₂)) =
          f (X a + Y l₂) * avg (fun b : L₁ => f (X b + Y l₂)) := fun a => avg_const_mul _ _
      simp_rw [hin, avg_mul_const, sq]
    simp_rw [hsq]; exact avg_comm _
  have hpt : ∀ p : L₁ × L₁,
      avg (fun l₂ : L₂ => f (X p.1 + Y l₂) * f (X p.2 + Y l₂)) ≤
        (if f2MatMul q.symMat (X p.1 + X p.2) = 0 then (1 : ℝ) else 0) + β := by
    intro p
    let d := X p.1 + X p.2
    let m := f2MatMul q.symMat d
    let c := sgn (q.eval d + q.const) * chi m (X p.1)
    have hfact : ∀ l₂ : L₂, f (X p.1 + Y l₂) * f (X p.2 + Y l₂) = c * chi m (Y l₂) := by
      intro l₂
      have heq_sum : X p.2 + Y l₂ = (X p.1 + Y l₂) + d := funext fun j => by
        dsimp only [d, Pi.add_apply]
        calc X p.2 j + Y l₂ j = (X p.1 j + X p.1 j) + X p.2 j + Y l₂ j := by rw [zmod2_add_self, zero_add]
          _ = (X p.1 j + Y l₂ j) + (X p.1 j + X p.2 j) := by ring
      have hev := quadPoly_eval_add q (X p.1 + Y l₂) d
      rw [← heq_sum] at hev
      have hf2 : f (X p.1 + Y l₂) ^ 2 = 1 := by
        dsimp only [f]; rcases zmod2_cases (q.eval (X p.1 + Y l₂)) with h | h <;>
          rw [h] <;> norm_num [sgn_zero, sgn_one]
      have hdot : dot (X p.1 + Y l₂) m = dot m (X p.1) + dot m (Y l₂) := by rw [dot_comm, dot_add_right]
      have hev' : q.eval (X p.2 + Y l₂) =
          q.eval (X p.1 + Y l₂) + (q.eval d + q.const) + dot m (X p.1) + dot m (Y l₂) := by
        rw [hev, hdot]; ring
      have hmul_sgn : f (X p.2 + Y l₂) = f (X p.1 + Y l₂) * (c * chi m (Y l₂)) := by
        dsimp only [f, c, chi]; rw [hev', sgn_add, sgn_add, sgn_add]; ring
      rw [hmul_sgn, ← mul_assoc, ← sq, hf2, one_mul]
    have hc_abs : |c| = 1 := by
      have h1 : |sgn (q.eval d + q.const)| = 1 := by
        rcases zmod2_cases (q.eval d + q.const) with h | h <;> rw [h] <;> norm_num [sgn_zero, sgn_one]
      have h2 : |chi m (X p.1)| = 1 := by rcases chi_pm m (X p.1) with h | h <;> rw [h] <;> norm_num
      dsimp only [c]; rw [abs_mul, h1, h2, mul_one]
    have habs : avg (fun l₂ : L₂ => f (X p.1 + Y l₂) * f (X p.2 + Y l₂)) ≤ |bias Y m| := by
      refine (le_abs_self _).trans ?_
      simp_rw [hfact, avg_const_mul]; rw [abs_mul, hc_abs, one_mul]; rfl
    refine habs.trans ?_
    by_cases hm0 : m = 0
    · have hb0 : bias Y 0 = 1 := by simp [bias, chi_zero_left, avg_const]
      change |bias Y m| ≤ (if m = 0 then (1 : ℝ) else 0) + β
      simp only [hm0, ↓reduceIte, hb0, abs_one]; linarith
    · change |bias Y m| ≤ (if m = 0 then (1 : ℝ) else 0) + β
      simp only [hm0, ↓reduceIte, zero_add]; exact hY m hm0
  have him_pos : (0 : ℝ) < ((imMat q).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨0, zero_mem_imMat q⟩
  have havg_ind :
      avg (fun p : L₁ × L₁ => if f2MatMul q.symMat (X p.1 + X p.2) = 0 then (1 : ℝ) else 0) =
      (1 / ((imMat q).card : ℝ)) * ∑ w ∈ imMat q, bias X w ^ 2 := by
    simp_rw [ind_kerMat_eq]; rw [avg_const_mul, avg_sum]; congr 1
    refine Finset.sum_congr rfl fun w _ => ?_
    have hsplit_w : ∀ p : L₁ × L₁, chi w (X p.1 + X p.2) = chi w (X p.1) * chi w (X p.2) :=
      fun p => chi_add_right w (X p.1) (X p.2)
    simp_rw [hsplit_w]; rw [avg_prod]
    have hin : ∀ a : L₁, avg (fun b : L₁ => chi w (X a) * chi w (X b)) =
        chi w (X a) * avg (fun b : L₁ => chi w (X b)) := fun a => avg_const_mul _ _
    simp_rw [hin, avg_mul_const]; change bias X w * bias X w = _; ring
  have hsum_bias : (1 / ((imMat q).card : ℝ)) * ∑ w ∈ imMat q, bias X w ^ 2 ≤
      1 / ((imMat q).card : ℝ) + β ^ 2 := by
    have hsplit0 : ∑ w ∈ imMat q, bias X w ^ 2 = 1 + ∑ w ∈ (imMat q).erase 0, bias X w ^ 2 := by
      rw [← Finset.add_sum_erase (imMat q) (fun w => bias X w ^ 2) (zero_mem_imMat q)]
      simp [bias, chi_zero_left, avg_const]
    have hrest : ∑ w ∈ (imMat q).erase 0, bias X w ^ 2 ≤ (((imMat q).erase 0).card : ℝ) * β ^ 2 := by
      calc ∑ w ∈ (imMat q).erase 0, bias X w ^ 2
          ≤ ∑ _w ∈ (imMat q).erase 0, β ^ 2 := Finset.sum_le_sum fun w hw => by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hX w (Finset.ne_of_mem_erase hw)) 2
        _ = (((imMat q).erase 0).card : ℝ) * β ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_er : (((imMat q).erase 0).card : ℝ) ≤ ((imMat q).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.erase_subset 0 (imMat q))
    have hdiv_le : (((imMat q).erase 0).card : ℝ) * (1 / ((imMat q).card : ℝ)) ≤ 1 := by
      rw [← div_eq_mul_one_div, div_le_one him_pos]; exact hcard_er
    have hfin : (1 / ((imMat q).card : ℝ)) * (1 + (((imMat q).erase 0).card : ℝ) * β ^ 2) ≤
        1 / ((imMat q).card : ℝ) + β ^ 2 := by
      rw [mul_add, mul_one, mul_comm (1 / ((imMat q).card : ℝ)), mul_assoc]; nlinarith [sq_nonneg β]
    rw [hsplit0]
    exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans hfin
  calc avg (fun p : L₁ × L₂ => f (X p.1 + Y p.2)) ^ 2
      = avg (fun l₂ : L₂ => avg (fun l₁ : L₁ => f (X l₁ + Y l₂))) ^ 2 := h1
    _ ≤ avg (fun l₂ : L₂ => avg (fun l₁ : L₁ => f (X l₁ + Y l₂)) ^ 2) := hcs
    _ = avg (fun p : L₁ × L₁ => avg (fun l₂ : L₂ => f (X p.1 + Y l₂) * f (X p.2 + Y l₂))) := hexp
    _ ≤ avg (fun p : L₁ × L₁ => (if f2MatMul q.symMat (X p.1 + X p.2) = 0 then (1 : ℝ) else 0) + β) :=
        avg_mono hpt
    _ = avg (fun p : L₁ × L₁ => if f2MatMul q.symMat (X p.1 + X p.2) = 0 then (1 : ℝ) else 0) + β := by
        rw [avg_add, avg_const]
    _ = (1 / ((imMat q).card : ℝ)) * ∑ w ∈ imMat q, bias X w ^ 2 + β := by rw [havg_ind]
    _ ≤ 1 / ((imMat q).card : ℝ) + β ^ 2 + β := by linarith

private theorem quadPoly_unif_sq_le {n : ℕ} (q : QuadPoly n) :
    avg (fun u : Cube n => sgn (q.eval u)) ^ 2 ≤ 1 / ((imMat q).card : ℝ) := by
  have hzero : ∀ a : Cube n, a ≠ 0 → |bias (fun u : Cube n => u) a| ≤ (0 : ℝ) := fun a ha => by
    unfold bias avg; rw [sum_chi, ite_eq_right_iff.mpr fun h => absurd h ha, zero_div, abs_zero]
  have hsq := quadPoly_xor_sq_le q (fun u : Cube n => u) (fun u : Cube n => u) le_rfl hzero hzero
  have heq : avg (fun p : Cube n × Cube n => sgn (q.eval (p.1 + p.2))) =
      avg (fun u : Cube n => sgn (q.eval u)) := by
    rw [avg_prod]
    have hin : ∀ x : Cube n, avg (fun y : Cube n => sgn (q.eval (x + y))) =
        avg (fun u : Cube n => sgn (q.eval u)) := fun x =>
      avg_equiv (Equiv.addLeft x) (fun u => sgn (q.eval u))
    simp_rw [hin, avg_const]
  rw [heq] at hsq; linarith

private theorem quadPoly_small_im_fourier_vanish {n : ℕ} (q : QuadPoly n) :
    ∃ α : Cube n,
      (∀ y₀ ∈ kerMat q, sgn (q.eval y₀ + q.const) = chi α y₀) ∧
      (∀ w : Cube n, α + w ∉ imMat q → fhat (fun x => sgn (q.eval x + q.const)) w = 0) := by
  let g : Cube n → ℝ := fun x => sgn (q.eval x + q.const)
  have hg_ker : ∀ {y₁ y₂ : Cube n}, y₂ ∈ kerMat q → g (y₁ + y₂) = g y₁ * g y₂ := by
    intro y₁ y₂ hy₂
    have hm : f2MatMul q.symMat y₂ = 0 := (Finset.mem_filter.mp hy₂).2
    have hev := quadPoly_eval_add q y₁ y₂
    rw [hm] at hev
    have hdot0 : dot y₁ (0 : Cube n) = 0 := by simp [dot]
    dsimp only [g]; rw [hev, hdot0, add_zero]
    have hlin : q.eval y₁ + q.eval y₂ + q.const + q.const =
        (q.eval y₁ + q.const) + (q.eval y₂ + q.const) := by
      rw [show (q.eval y₁ + q.const) + (q.eval y₂ + q.const) =
        q.eval y₁ + q.eval y₂ + (q.const + q.const) by ring, zmod2_add_self, add_zero, add_assoc, zmod2_add_self,
        add_zero]
    rw [hlin, sgn_add]
  have hsum_pos : (0 : ℝ) < ∑ α : Cube n, ∑ y ∈ kerMat q, g y * chi α y := by
    rw [Finset.sum_comm]
    have hterm : ∀ y ∈ kerMat q, ∑ α : Cube n, g y * chi α y = if y = 0 then (2 : ℝ) ^ n else 0 := by
      intro y _; rw [← Finset.mul_sum]
      have hcomm : ∑ α : Cube n, chi α y = ∑ α : Cube n, chi y α := Finset.sum_congr rfl fun α _ => chi_comm α y
      rw [hcomm, sum_chi]
      by_cases hy0 : y = 0
      · subst hy0
        have hg0 : g 0 = 1 := by dsimp only [g]; simp [QuadPoly.eval, dot, zmod2_add_self, sgn_zero]
        simp [hg0]
      · simp [hy0]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (kerMat q) 0]
    simp only [zero_mem_kerMat q, ↓reduceIte]; positivity
  have hex : ∃ α : Cube n, ∑ y ∈ kerMat q, g y * chi α y ≠ 0 := by
    by_contra h; push Not at h
    have hz : ∑ α : Cube n, ∑ y ∈ kerMat q, g y * chi α y = 0 := Finset.sum_eq_zero fun α _ => h α
    linarith
  obtain ⟨α, hα⟩ := hex
  have hker_chi : ∀ y₀ ∈ kerMat q, g y₀ = chi α y₀ := fun y₀ hy₀ => by
    have hshift : ∑ y ∈ kerMat q, g y * chi α y =
        (g y₀ * chi α y₀) * ∑ y ∈ kerMat q, g y * chi α y := by
      calc ∑ y ∈ kerMat q, g y * chi α y
          = ∑ y ∈ kerMat q, g (y + y₀) * chi α (y + y₀) := by
            symm
            refine Finset.sum_bij (fun y _ => y + y₀) (fun y hy => kerMat_add_mem q hy hy₀)
              (fun a _ b _ hab => by simpa [add_assoc, cube_add_self, add_zero] using congrArg (· + y₀) hab)
              (fun b hb => ⟨b + y₀, kerMat_add_mem q hb hy₀, by rw [add_assoc, cube_add_self, add_zero]⟩)
              (fun _ _ => rfl)
        _ = (g y₀ * chi α y₀) * ∑ y ∈ kerMat q, g y * chi α y := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by rw [hg_ker hy₀, chi_add_right]; ring
    have hmul1 : g y₀ * chi α y₀ = 1 := by
      rcases mul_eq_zero.mp (show (g y₀ * chi α y₀ - 1) * ∑ y ∈ kerMat q, g y * chi α y = 0 by linarith)
        with h0 | h0
      · linarith
      · exact absurd h0 hα
    calc g y₀ = (g y₀ * chi α y₀) * chi α y₀ := by rw [mul_assoc, chi_mul_self, mul_one]
      _ = chi α y₀ := by rw [hmul1, one_mul]
  refine ⟨α, hker_chi, fun w hw => ?_⟩
  have him_pos : (0 : ℝ) < ((imMat q).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨0, zero_mem_imMat q⟩
  have hker_sum0 : ∑ y ∈ kerMat q, chi (α + w) y = 0 := by
    have h1 : ∀ y : Cube n,
        (if y ∈ kerMat q then (1 : ℝ) else 0) * chi (α + w) y =
        (1 / ((imMat q).card : ℝ)) * ∑ u ∈ imMat q, chi (u + (α + w)) y := fun y => by
      have hif : (if y ∈ kerMat q then (1 : ℝ) else 0) =
          if f2MatMul q.symMat y = 0 then (1 : ℝ) else 0 := by simp [kerMat]
      rw [hif, ind_kerMat_eq, mul_assoc, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun u _ => ?_
      have hd : dot (u + (α + w)) y = dot u y + dot (α + w) y := by
        rw [dot_comm, dot_add_right, dot_comm y u, dot_comm y (α + w)]
      unfold chi; rw [hd, sgn_add]
    have hfilt : ∑ y ∈ kerMat q, chi (α + w) y =
        ∑ y : Cube n, (if y ∈ kerMat q then (1 : ℝ) else 0) * chi (α + w) y := by
      have : ∀ y : Cube n, (if y ∈ kerMat q then (1 : ℝ) else 0) * chi (α + w) y =
          if y ∈ kerMat q then chi (α + w) y else 0 := fun y => by split_ifs <;> simp
      simp_rw [this, ← Finset.sum_filter]; simp
    calc ∑ y ∈ kerMat q, chi (α + w) y
        = ∑ y : Cube n, (1 / ((imMat q).card : ℝ)) * ∑ u ∈ imMat q, chi (u + (α + w)) y := by
            rw [hfilt]; exact Finset.sum_congr rfl fun y _ => h1 y
      _ = (1 / ((imMat q).card : ℝ)) * ∑ u ∈ imMat q, ∑ y : Cube n, chi (u + (α + w)) y := by
            rw [← Finset.mul_sum, Finset.sum_comm]
      _ = 0 := by
            have hzero : ∑ u ∈ imMat q, ∑ y : Cube n, chi (u + (α + w)) y = 0 :=
              Finset.sum_eq_zero fun u hu => by
                rw [sum_chi, ite_eq_right_iff.mpr fun heq => ?_]
                exfalso; apply hw
                have hu_eq : α + w = u := by
                  calc α + w = u + (α + w) + u := by rw [add_right_comm, cube_add_self, zero_add]
                    _ = u := by rw [heq, zero_add]
                rwa [hu_eq]
            rw [hzero, mul_zero]
  have hex_neg : ∃ y₀ ∈ kerMat q, chi (α + w) y₀ = -1 := by
    by_contra h; push Not at h
    have hall1 : ∀ y ∈ kerMat q, chi (α + w) y = 1 := fun y hy => by
      rcases chi_pm (α + w) y with hp | hm
      · exact hp
      · exact absurd hm (h y hy)
    have hcard_pos : (0 : ℝ) < ((kerMat q).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨0, zero_mem_kerMat q⟩
    rw [Finset.sum_congr rfl hall1, Finset.sum_const, nsmul_eq_mul, mul_one] at hker_sum0
    linarith
  obtain ⟨y₀, hy₀, hneg⟩ := hex_neg
  have hflip : fhat g w = - fhat g w := by
    have hfun : (fun x : Cube n => g (Equiv.addRight y₀ x) * chi w (Equiv.addRight y₀ x)) =
        fun x => (-1 : ℝ) * (g x * chi w x) := funext fun x => by
      simp only [Equiv.coe_addRight]
      rw [hg_ker hy₀, chi_add_right, hker_chi y₀ hy₀]
      have hchi_aw : chi α y₀ * chi w y₀ = chi (α + w) y₀ := by
        have hd : dot (α + w) y₀ = dot α y₀ + dot w y₀ := by
          rw [dot_comm, dot_add_right, dot_comm y₀ α, dot_comm y₀ w]
        unfold chi; rw [hd, sgn_add]
      calc g x * chi α y₀ * (chi w x * chi w y₀)
          = (g x * chi w x) * (chi α y₀ * chi w y₀) := by ring
        _ = (-1 : ℝ) * (g x * chi w x) := by rw [hchi_aw, hneg]; ring
    calc fhat g w = avg (fun x => g x * chi w x) := rfl
      _ = avg (fun x => g (Equiv.addRight y₀ x) * chi w (Equiv.addRight y₀ x)) :=
          (avg_equiv (Equiv.addRight y₀) (fun x => g x * chi w x)).symm
      _ = avg (fun x => (-1 : ℝ) * (g x * chi w x)) := congrArg avg hfun
      _ = - fhat g w := by rw [avg_const_mul]; unfold fhat; ring
  linarith

/-- **Self-Contained `[BV10a]` / `[Vio09]` Quadratic `𝔽₂`-Polynomial XOR Theorem:**
for any `β ∈ [0, 1]` and any two `β`-biased generators `X : L₁ → Cube n`, `Y : L₂ → Cube n`,
`X ⊕ Y` fools every quadratic polynomial `q : QuadPoly n` within `2 * Real.sqrt β`. -/
theorem xor_two_small_bias_fools_quadPoly {n : ℕ} (q : QuadPoly n)
    {L₁ L₂ : Type} [Fintype L₁] [Nonempty L₁] [Fintype L₂] [Nonempty L₂]
    (X : L₁ → Cube n) (Y : L₂ → Cube n) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hX : ∀ a : Cube n, a ≠ 0 → |bias X a| ≤ β)
    (hY : ∀ a : Cube n, a ≠ 0 → |bias Y a| ≤ β) :
    |avg (fun p : L₁ × L₂ => if q.eval (X p.1 + Y p.2) = 0 then (0 : ℝ) else 1) -
      avg (fun u : Cube n => if q.eval u = 0 then (0 : ℝ) else 1)| ≤ 2 * Real.sqrt β := by
  have hind : ∀ u : Cube n, (if q.eval u = 0 then (0 : ℝ) else 1) = (1 - sgn (q.eval u)) / 2 :=
    fun u => by rcases zmod2_cases (q.eval u) with h | h <;> rw [h] <;> norm_num [sgn_zero, sgn_one]
  have hdiff_eq :
      avg (fun p : L₁ × L₂ => if q.eval (X p.1 + Y p.2) = 0 then (0 : ℝ) else 1) -
      avg (fun u : Cube n => if q.eval u = 0 then (0 : ℝ) else 1) =
      (avg (fun u : Cube n => sgn (q.eval u)) -
        avg (fun p : L₁ × L₂ => sgn (q.eval (X p.1 + Y p.2)))) / 2 := by
    simp_rw [hind, show ∀ r : ℝ, (1 - r) / 2 = (1 / 2 : ℝ) + (- (1 / 2 : ℝ)) * r by intro r; ring]
    rw [avg_add, avg_const, avg_const_mul, avg_add, avg_const, avg_const_mul]; ring
  rw [hdiff_eq, abs_div, show |(2 : ℝ)| = 2 by norm_num]
  by_cases hβz : β = 0
  · subst hβz
    let g : Cube n → ℝ := fun x => sgn (q.eval x + q.const)
    have hsgn_g : ∀ u : Cube n, sgn (q.eval u) = sgn q.const * g u := fun u => by
      dsimp only [g]
      have hq : q.eval u = q.const + (q.eval u + q.const) := by
        rw [← add_assoc, add_comm q.const (q.eval u), add_assoc, zmod2_add_self, add_zero]
      conv_lhs => rw [hq, sgn_add]
    have hzero_diff : avg (fun u : Cube n => sgn (q.eval u)) -
        avg (fun p : L₁ × L₂ => sgn (q.eval (X p.1 + Y p.2))) = 0 := by
      simp_rw [hsgn_g, avg_const_mul]
      have hU : avg g = fhat g 0 := (fhat_zero g).symm
      have hXY : avg (fun p : L₁ × L₂ => g (X p.1 + Y p.2)) = fhat g 0 := by
        have hfour : (fun p : L₁ × L₂ => g (X p.1 + Y p.2)) =
            fun p => ∑ w : Cube n, fhat g w * (chi w (X p.1) * chi w (Y p.2)) := funext fun p => by
          rw [← fourier_inversion g (X p.1 + Y p.2)]
          exact Finset.sum_congr rfl fun w _ => by rw [chi_add_right]
        rw [hfour, avg_sum]
        have hterm : ∀ w : Cube n,
            avg (fun p : L₁ × L₂ => fhat g w * (chi w (X p.1) * chi w (Y p.2))) =
            if w = 0 then fhat g 0 else 0 := fun w => by
          rw [avg_const_mul, avg_prod]
          have hin : ∀ l₁ : L₁, avg (fun l₂ : L₂ => chi w (X l₁) * chi w (Y l₂)) =
              chi w (X l₁) * bias Y w := fun l₁ => avg_const_mul _ _
          simp_rw [hin, avg_mul_const]
          change fhat g w * (bias X w * bias Y w) = _
          by_cases hw : w = 0
          · subst hw; simp [bias, chi_zero_left, avg_const]
          · simp only [hw, ↓reduceIte, abs_nonpos_iff.mp (hX w hw), zero_mul, mul_zero]
        rw [Finset.sum_congr rfl fun w _ => hterm w, Finset.sum_ite_eq' Finset.univ 0]
        simp
      rw [hU, hXY, sub_self]
    rw [hzero_diff, abs_zero, zero_div]; positivity
  · have hβ_pos : 0 < β := lt_of_le_of_ne hβ0 (Ne.symm hβz)
    by_cases him : 1 / β ≤ ((imMat q).card : ℝ)
    · have hinv : 1 / ((imMat q).card : ℝ) ≤ β := (div_le_iff₀ (by
        exact_mod_cast Finset.card_pos.mpr ⟨0, zero_mem_imMat q⟩)).2 (by
        have := (div_le_iff₀ hβ_pos).1 him; nlinarith)
      have hsq_xy := quadPoly_xor_sq_le q X Y hβ0 hX hY
      have hsq_u := quadPoly_unif_sq_le q
      have hβ2 : β ^ 2 ≤ β := by nlinarith
      have hxy_abs : |avg (fun p : L₁ × L₂ => sgn (q.eval (X p.1 + Y p.2)))| ≤ Real.sqrt (3 * β) :=
        Real.abs_le_sqrt (by linarith)
      have hu_abs : |avg (fun u : Cube n => sgn (q.eval u))| ≤ Real.sqrt β := Real.abs_le_sqrt (by linarith)
      have hrt3 : Real.sqrt (3 * β) ≤ 2 * Real.sqrt β := by
        rw [Real.sqrt_mul (by norm_num)]
        have hs3 : Real.sqrt 3 ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
        nlinarith [Real.sqrt_nonneg β]
      have htri : |avg (fun u : Cube n => sgn (q.eval u)) -
            avg (fun p : L₁ × L₂ => sgn (q.eval (X p.1 + Y p.2)))| ≤ 3 * Real.sqrt β :=
        (abs_sub _ _).trans ((add_le_add hu_abs hxy_abs).trans (by linarith))
      rw [div_le_iff₀ (by norm_num)]; linarith [Real.sqrt_nonneg β]
    · push Not at him
      obtain ⟨α, _, hvan⟩ := quadPoly_small_im_fourier_vanish q
      let g : Cube n → ℝ := fun x => sgn (q.eval x + q.const)
      let Shat : Finset (Cube n) := (imMat q).image (fun u => α + u)
      have hsgn_g : ∀ u : Cube n, sgn (q.eval u) = sgn q.const * g u := fun u => by
        dsimp only [g]
        have hq : q.eval u = q.const + (q.eval u + q.const) := by
          rw [← add_assoc, add_comm q.const (q.eval u), add_assoc, zmod2_add_self, add_zero]
        conv_lhs => rw [hq, sgn_add]
      have hdiff_g :
          |avg (fun u : Cube n => sgn (q.eval u)) -
            avg (fun p : L₁ × L₂ => sgn (q.eval (X p.1 + Y p.2)))| =
          |avg (fun p : L₁ × L₂ => g (X p.1 + Y p.2)) - avg g| := by
        simp_rw [hsgn_g, avg_const_mul, ← mul_sub, abs_mul]
        have hc : |sgn q.const| = 1 := by
          rcases zmod2_cases q.const with h | h <;> rw [h] <;> norm_num [sgn_zero, sgn_one]
        rw [hc, one_mul, abs_sub_comm]
      have hsup : ∀ w : Cube n, w ∉ Shat → fhat g w = 0 := fun w hw => hvan w fun hu =>
        hw (Finset.mem_image.mpr ⟨α + w, hu, by rw [← add_assoc, cube_add_self, zero_add]⟩)
      have hfour_diff : avg (fun p : L₁ × L₂ => g (X p.1 + Y p.2)) - avg g =
          ∑ w ∈ Shat.erase 0, fhat g w * bias X w * bias Y w := by
        have hfour : (fun p : L₁ × L₂ => g (X p.1 + Y p.2)) =
            fun p => ∑ w ∈ Shat, fhat g w * (chi w (X p.1) * chi w (Y p.2)) := funext fun p => by
          rw [← fourier_inversion g (X p.1 + Y p.2)]; symm
          rw [← Finset.sum_subset (Finset.subset_univ Shat) fun w _ hw => by rw [hsup w hw, zero_mul]]
          exact Finset.sum_congr rfl fun w _ => by rw [chi_add_right]
        rw [hfour, avg_sum]
        have hterm : ∀ w ∈ Shat,
            avg (fun p : L₁ × L₂ => fhat g w * (chi w (X p.1) * chi w (Y p.2))) =
            fhat g w * bias X w * bias Y w := fun w _ => by
          rw [avg_const_mul, avg_prod]
          have hin : ∀ l₁ : L₁, avg (fun l₂ : L₂ => chi w (X l₁) * chi w (Y l₂)) =
              chi w (X l₁) * bias Y w := fun l₁ => avg_const_mul _ _
          simp_rw [hin, avg_mul_const]; change fhat g w * (bias X w * bias Y w) = _; ring
        rw [Finset.sum_congr rfl hterm]
        by_cases h0 : (0 : Cube n) ∈ Shat
        · rw [← Finset.add_sum_erase Shat _ h0]; simp [bias, chi_zero_left, avg_const, ← fhat_zero]
        · have hf0 : fhat g 0 = 0 := hsup 0 h0
          rw [← fhat_zero, hf0, sub_zero, Finset.erase_eq_of_notMem h0]
      have hcs_l1 : (∑ w ∈ Shat.erase 0, |fhat g w|) ^ 2 ≤ ((imMat q).card : ℝ) := by
        have h1 := finset_sq_sum_le_card_mul_sum_sq (Shat.erase 0) (fun w => |fhat g w|)
        have hcard : ((Shat.erase 0).card : ℝ) ≤ ((imMat q).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card (Finset.erase_subset 0 Shat)).trans Finset.card_image_le
        have hpar : ∑ w ∈ Shat.erase 0, |fhat g w| ^ 2 ≤ 1 := by
          have hsub : ∑ w ∈ Shat.erase 0, |fhat g w| ^ 2 ≤ ∑ w : Cube n, fhat g w ^ 2 := by
            simp_rw [sq_abs]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
          have hg2 : avg (fun u : Cube n => g u ^ 2) = 1 := by
            have : (fun u : Cube n => g u ^ 2) = fun _ => 1 := funext fun u => by
              dsimp only [g]; rcases zmod2_cases (q.eval u + q.const) with h | h <;>
                rw [h] <;> norm_num [sgn_zero, sgn_one]
            rw [this, avg_const]
          have hpg := parseval g g; simp_rw [← sq] at hpg; rw [← hpg, hg2] at hsub; exact hsub
        exact (h1.trans (mul_le_mul hcard hpar (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (by positivity))).trans_eq (mul_one _)
      have hl1_bd : ∑ w ∈ Shat.erase 0, |fhat g w| ≤ Real.sqrt (1 / β) :=
        (Real.le_sqrt_of_sq_le hcs_l1).trans (Real.sqrt_le_sqrt him.le)
      have hbd : |avg (fun p : L₁ × L₂ => g (X p.1 + Y p.2)) - avg g| ≤ Real.sqrt β := by
        rw [hfour_diff]
        have htri : |∑ w ∈ Shat.erase 0, fhat g w * bias X w * bias Y w| ≤
            ∑ w ∈ Shat.erase 0, |fhat g w| * β ^ 2 := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w hw => ?_)
          rw [abs_mul, abs_mul, mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hx := hX w (Finset.ne_of_mem_erase hw); have hy := hY w (Finset.ne_of_mem_erase hw)
          calc |bias X w| * |bias Y w| ≤ β * β := mul_le_mul hx hy (abs_nonneg _) hβ0
            _ = β ^ 2 := by ring
        rw [← Finset.sum_mul] at htri
        have hmul_rt : Real.sqrt (1 / β) * β ^ 2 = β * Real.sqrt β := by
          rw [one_div, Real.sqrt_inv]
          have hrt : Real.sqrt β * Real.sqrt β = β := Real.mul_self_sqrt hβ0
          have hr0 : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ_pos).ne'
          calc (Real.sqrt β)⁻¹ * β ^ 2
              = (Real.sqrt β)⁻¹ * ((Real.sqrt β * Real.sqrt β) * β) := by rw [hrt]; ring
            _ = ((Real.sqrt β)⁻¹ * Real.sqrt β) * (Real.sqrt β * β) := by ring
            _ = β * Real.sqrt β := by rw [inv_mul_cancel₀ hr0, one_mul]; ring
        calc |∑ w ∈ Shat.erase 0, fhat g w * bias X w * bias Y w|
            ≤ (∑ w ∈ Shat.erase 0, |fhat g w|) * β ^ 2 := htri
          _ ≤ Real.sqrt (1 / β) * β ^ 2 := mul_le_mul_of_nonneg_right hl1_bd (sq_nonneg β)
          _ = β * Real.sqrt β := hmul_rt
          _ ≤ 1 * Real.sqrt β := mul_le_mul_of_nonneg_right hβ1 (Real.sqrt_nonneg _)
          _ = Real.sqrt β := one_mul _
      rw [hdiff_g, div_le_iff₀ (by norm_num)]; linarith [Real.sqrt_nonneg β]

/-- **`Theorem 1.9` Item 1 (`Hoza–Lv '25`, Self-Contained):**
for every `ℓ : ℕ`, every `0 ≤ λ < 1 / 2`, every pair of `INW(λ)` towers `T : Fin 2 → INWGraphTower 2 ℓ`,
and every quadratic `𝔽₂`-polynomial `q : QuadPoly (2 ^ ℓ)`, `T 0 ⊕ T 1` fools `q` within error
`2 * Real.sqrt (λ / (1 - λ))` (`< 3 * Real.sqrt λ`). -/
theorem hozaLv25_thm1_9_item1 {ℓ : ℕ} (T : Fin 2 → INWGraphTower 2 ℓ) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam_half : lam < 1 / 2)
    (hT : ∀ i : Fin 2, SatisfiesConstraint (T i) (fun _ : Fin ℓ => lam))
    (q : QuadPoly (2 ^ ℓ)) :
    |avg (fun z : ∀ i : Fin 2, Seed (Fin 2) (extLab ℓ (T i).deg) ℓ =>
        if q.eval (wordToCube (inwXorGen T z)) = 0 then (0 : ℝ) else 1) -
      avg (fun u : Cube (2 ^ ℓ) => if q.eval u = 0 then (0 : ℝ) else 1)| ≤
        2 * Real.sqrt (lam / (1 - lam)) := by
  let β := lam / (1 - lam)
  have hβ0 : 0 ≤ β := div_nonneg hlam0 (sub_pos.mpr (by linarith)).le
  have hβ1 : β ≤ 1 := (div_le_one (sub_pos.mpr (by linarith))).mpr (by linarith)
  let eProd : (∀ i : Fin 2, Seed (Fin 2) (extLab ℓ (T i).deg) ℓ) ≃
      Seed (Fin 2) (extLab ℓ (T 0).deg) ℓ × Seed (Fin 2) (extLab ℓ (T 1).deg) ℓ :=
    { toFun := fun z => (z 0, z 1)
      invFun := fun p => fun | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2
      left_inv := fun z => funext fun i => by fin_cases i <;> rfl
      right_inv := fun p => Prod.ext rfl rfl }
  have hgen_eq : ∀ z : ∀ i : Fin 2, Seed (Fin 2) (extLab ℓ (T i).deg) ℓ,
      wordToCube (inwXorGen T z) = wordToCube ((T 0).gen (z 0)) + wordToCube ((T 1).gen (z 1)) := fun z => by
    unfold inwXorGen; rw [wordToCube_finXorWord, Fin.sum_univ_two]
  simp_rw [hgen_eq]
  rw [← avg_equiv eProd.symm
    (fun z => if q.eval (wordToCube ((T 0).gen (z 0)) + wordToCube ((T 1).gen (z 1))) = 0
      then (0 : ℝ) else 1)]
  have hclean : (fun p : Seed (Fin 2) (extLab ℓ (T 0).deg) ℓ × Seed (Fin 2) (extLab ℓ (T 1).deg) ℓ =>
      if q.eval (wordToCube ((T 0).gen (eProd.symm p 0)) +
          wordToCube ((T 1).gen (eProd.symm p 1))) = 0 then (0 : ℝ) else 1) =
      fun p => if q.eval (wordToCube ((T 0).gen p.1) + wordToCube ((T 1).gen p.2)) = 0
        then (0 : ℝ) else 1 := rfl
  rw [hclean]
  have h0ne : Nonempty (Seed (Fin 2) (extLab ℓ (T 0).deg) ℓ) :=
    @Seed.instNonempty (Fin 2) _ inferInstance (extLabNonempty (T 0).deg_pos) ℓ
  have h1ne : Nonempty (Seed (Fin 2) (extLab ℓ (T 1).deg) ℓ) :=
    @Seed.instNonempty (Fin 2) _ inferInstance (extLabNonempty (T 1).deg_pos) ℓ
  exact xor_two_small_bias_fools_quadPoly q (fun z => wordToCube ((T 0).gen z))
    (fun z => wordToCube ((T 1).gen z)) hβ0 hβ1
    (fun a ha => inw_tower_small_bias (T 0) hlam0 hlam_half (hT 0) ℓ le_rfl a ha)
    (fun a ha => inw_tower_small_bias (T 1) hlam0 hlam_half (hT 1) ℓ le_rfl a ha)

end SmallBiasAndQuadraticXOR

/-! ## Section 2: `Proposition 5.1` (`H*_{2^m}`) & `Theorem 1.9` Item 2 (`[F-HOZALV25-4]`) -/

section HadamardExpanderAndThm19Item2

/-- Parity of all coordinates in `Cube m`. -/
def cubeParity {m : ℕ} (u : Cube m) : ZMod 2 :=
  ∑ i : Fin m, u i

/-- Every coordinate `a` satisfies `a * a = a` in `ZMod 2`, hence `dot u u = cubeParity u`. -/
theorem dot_self_eq_cubeParity {m : ℕ} (u : Cube m) : dot u u = cubeParity u := by
  unfold dot cubeParity
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases zmod2_cases (u i) with h | h <;> rw [h] <;> decide

private noncomputable def affineHyperplaneEquiv {m' : ℕ} (w : Cube (m' + 1)) (i₀ : Fin (m' + 1))
    (hi₀ : w i₀ = 1) (c : ZMod 2) :
    Fin (2 ^ m') ≃ {v : Cube (m' + 1) // dot w v = c} :=
  let eFin : Fin (2 ^ m') ≃ Cube m' :=
    (finCongr (card_cube (m := m')).symm).trans (Fintype.equivFin (Cube m')).symm
  let ins : Cube m' → Cube (m' + 1) :=
    fun y => Fin.insertNth i₀ (c + ∑ j : Fin m', w (i₀.succAbove j) * y j) y
  let eSub : Cube m' ≃ {v : Cube (m' + 1) // dot w v = c} :=
    { toFun := fun y => ⟨ins y, by
        unfold dot ins
        rw [Fin.sum_univ_succAbove _ i₀, Fin.insertNth_apply_same, hi₀, one_mul]
        simp_rw [Fin.insertNth_apply_succAbove]
        rw [add_assoc, zmod2_add_self, add_zero]⟩
      invFun := fun v j => v.1 (i₀.succAbove j)
      left_inv := fun y => funext fun j => by
        dsimp only [ins]; exact @Fin.insertNth_apply_succAbove m' (fun _ => ZMod 2) i₀ _ y j
      right_inv := fun v => Subtype.ext (funext fun k => by
        by_cases hk : k = i₀
        · subst hk
          have hv := v.2
          unfold dot at hv
          rw [Fin.sum_univ_succAbove _ k, hi₀, one_mul] at hv
          change ins (fun j => v.1 (k.succAbove j)) k = v.1 k
          dsimp only [ins]; rw [Fin.insertNth_apply_same]
          have hsum_c := congrArg (· + ∑ j : Fin m', w (k.succAbove j) * v.1 (k.succAbove j)) hv.symm
          calc c + ∑ j : Fin m', w (k.succAbove j) * v.1 (k.succAbove j)
              = (v.1 k + ∑ i : Fin m', w (k.succAbove i) * v.1 (k.succAbove i)) +
                  ∑ j : Fin m', w (k.succAbove j) * v.1 (k.succAbove j) := hsum_c
            _ = v.1 k + ((∑ i : Fin m', w (k.succAbove i) * v.1 (k.succAbove i)) +
                  ∑ j : Fin m', w (k.succAbove j) * v.1 (k.succAbove j)) := by ring
            _ = v.1 k := by
                have hadd : ∀ a : ZMod 2, a + a = 0 := zmod2_add_self
                rw [hadd, add_zero]
        · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hk
          subst hj
          change ins (fun j' => v.1 (i₀.succAbove j')) (i₀.succAbove j) = v.1 (i₀.succAbove j)
          exact Fin.insertNth_apply_succAbove i₀ _ _ j) }
  eFin.trans eSub

private noncomputable def hadamardEvenParityEquiv (m' : ℕ) :
    Fin (2 ^ m') ≃ {v : Cube (m' + 1) // cubeParity v = 0} :=
  (affineHyperplaneEquiv (fun _ => 1) 0 rfl 0).trans
    { toFun := fun v => ⟨v.1, by simpa [dot, cubeParity] using v.2⟩
      invFun := fun v => ⟨v.1, by simpa [dot, cubeParity] using v.2⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }

private noncomputable def hadamardOddParityEquiv (m' : ℕ) :
    Fin (2 ^ m') ≃ {v : Cube (m' + 1) // cubeParity v = 1} :=
  (affineHyperplaneEquiv (fun _ => 1) 0 rfl 1).trans
    { toFun := fun v => ⟨v.1, by simpa [dot, cubeParity] using v.2⟩
      invFun := fun v => ⟨v.1, by simpa [dot, cubeParity] using v.2⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }

private noncomputable def hadamardDotZeroEquiv {m' : ℕ} (u : Cube (m' + 1)) (hu : u ≠ 0) :
    Fin (2 ^ m') ≃ {v : Cube (m' + 1) // dot u v = 0} :=
  let hpivot : ∃ i : Fin (m' + 1), u i = 1 := by
    by_contra h; push Not at h; apply hu; funext i
    rcases zmod2_cases (u i) with h0 | h1; exact h0; exact absurd h1 (h i)
  affineHyperplaneEquiv u (Classical.choose hpivot) (Classical.choose_spec hpivot) 0

/-- **`Proposition 5.1` (`H*_{2^m}`, Hadamard Inner-Product Expander):**
explicit `2 ^ m'`-regular undirected multigraph on `Cube (m' + 1)` whose every edge `(x, y)`
satisfies `dot x y = 0`. -/
noncomputable def hadamardExpanderGraph (m' : ℕ) : LabelledGraph (Cube (m' + 1)) (Fin (2 ^ m')) where
  nbr u e :=
    if hu0 : u = 0 then (hadamardOddParityEquiv m' e).1
    else if _hpar : cubeParity u = 1 then (hadamardDotZeroEquiv u hu0 e).1
    else let v := (hadamardDotZeroEquiv u hu0 e).1; if v = 0 then u else v

/-- Defect matrix entry `Δ_{u, v}` in `H*_{2^m} = (A + Δ) / D`. -/
def hadamardDelta {m' : ℕ} (u v : Cube (m' + 1)) : ℝ :=
  if u = 0 then (if cubeParity v = 0 then -1 else 0)
  else if cubeParity u = 0 then (if v = 0 then -1 else if v = u then 1 else 0)
  else 0

private theorem hadamardDelta_symm {m' : ℕ} (u v : Cube (m' + 1)) :
    hadamardDelta u v = hadamardDelta v u := by
  unfold hadamardDelta
  by_cases hu : u = 0 <;> by_cases hv : v = 0
  · subst hu hv; rfl
  · subst hu; simp only [↓reduceIte, hv]
  · subst hv; simp only [hu, ↓reduceIte]
  · by_cases heq : u = v
    · subst heq; rfl
    · have hne' : v ≠ u := fun h => heq h.symm
      simp only [hu, hv, heq, hne', ↓reduceIte]
      split_ifs <;> rfl

private theorem card_filter_equiv_eq {α β : Type} [Fintype α] [DecidableEq β]
    {P : β → Prop} [DecidablePred P] (e : α ≃ {y : β // P y}) (v : β) :
    (Finset.univ.filter fun a : α => (e a).1 = v).card = if P v then 1 else 0 := by
  by_cases hv : P v
  · simp only [hv, ↓reduceIte, Finset.card_eq_one]
    refine ⟨e.symm ⟨v, hv⟩, Finset.eq_singleton_iff_unique_mem.mpr ⟨by simp, fun a ha => ?_⟩⟩
    rw [Finset.mem_filter] at ha; apply e.injective; ext; simp [ha.2]
  · simp only [hv, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun a _ heq => hv (heq ▸ (e a).2)

private theorem hadamardExpander_walkMat_eq {m' : ℕ} (u v : Cube (m' + 1)) :
    walkMat (hadamardExpanderGraph m') u v =
      ((if dot u v = 0 then (1 : ℝ) else 0) + hadamardDelta u v) / (2 ^ m' : ℝ) := by
  rw [walkMat_eq_card_div, Fintype.card_fin]; push_cast; congr 1
  dsimp only [hadamardExpanderGraph, hadamardDelta]
  by_cases hu0 : u = 0
  · subst hu0
    have hdot0 : dot (0 : Cube (m' + 1)) v = 0 := by simp [dot]
    simp only [↓reduceDIte, ↓reduceIte, hdot0, card_filter_equiv_eq (hadamardOddParityEquiv m') v]
    rcases zmod2_cases (cubeParity v) with hp | hp <;> simp [hp]
  · by_cases hpar : cubeParity u = 1
    · have h10 : (1 : ZMod 2) ≠ 0 := by decide
      simp only [hu0, hpar, h10, ↓reduceDIte, ↓reduceIte,
        card_filter_equiv_eq (hadamardDotZeroEquiv u hu0) v]
      by_cases hdot : dot u v = 0 <;> simp [hdot]
    · have hpar0 : cubeParity u = 0 := by rcases zmod2_cases (cubeParity u) with h | h <;> tauto
      have h01 : (0 : ZMod 2) ≠ 1 := by decide
      have hdot_self : dot u u = 0 := by rw [dot_self_eq_cubeParity, hpar0]
      simp only [hu0, hpar0, h01, ↓reduceDIte, ↓reduceIte]
      by_cases hv0 : v = 0
      · subst hv0
        have hdot_u0 : dot u (0 : Cube (m' + 1)) = 0 := by simp [dot]
        have hnone : (Finset.univ.filter fun e : Fin (2 ^ m') =>
            (if (hadamardDotZeroEquiv u hu0 e).1 = 0 then u
              else (hadamardDotZeroEquiv u hu0 e).1) = 0).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro e _ heq; split_ifs at heq; exact hu0 heq; contradiction
        rw [hnone, Nat.cast_zero]; simp [hdot_u0]
      · by_cases hvu : v = u
        · subst hvu
          have heq_set : (Finset.univ.filter fun e : Fin (2 ^ m') =>
              (if (hadamardDotZeroEquiv v hv0 e).1 = 0 then v
                else (hadamardDotZeroEquiv v hv0 e).1) = v) =
              { (hadamardDotZeroEquiv v hv0).symm ⟨0, by simp [dot]⟩,
                (hadamardDotZeroEquiv v hv0).symm ⟨v, hdot_self⟩ } := by
            ext e
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton]
            split_ifs with he0
            · constructor
              · intro _; left; apply (hadamardDotZeroEquiv v hv0).injective; ext; simp [he0]
              · intro _; rfl
            · constructor
              · intro hev; right; apply (hadamardDotZeroEquiv v hv0).injective; ext; simp [hev]
              · rintro (h | h)
                · have h1 := congrArg (fun a => (hadamardDotZeroEquiv v hv0 a).1) h
                  simp only [Equiv.apply_symm_apply] at h1; exact absurd h1 he0
                · have h1 := congrArg (fun a => (hadamardDotZeroEquiv v hv0 a).1) h
                  simpa only [Equiv.apply_symm_apply] using h1
          have hne_pre : (hadamardDotZeroEquiv v hv0).symm ⟨0, by simp [dot]⟩ ≠
              (hadamardDotZeroEquiv v hv0).symm ⟨v, hdot_self⟩ := fun h => by
            have h0v := congrArg (fun a => (hadamardDotZeroEquiv v hv0 a).1) h
            simp only [Equiv.apply_symm_apply] at h0v; exact hv0 h0v.symm
          rw [heq_set, Finset.card_pair hne_pre]
          simp [hdot_self, hv0]; norm_num
        · have heq_set : (Finset.univ.filter fun e : Fin (2 ^ m') =>
              (if (hadamardDotZeroEquiv u hu0 e).1 = 0 then u
                else (hadamardDotZeroEquiv u hu0 e).1) = v) =
              Finset.univ.filter fun e : Fin (2 ^ m') => (hadamardDotZeroEquiv u hu0 e).1 = v := by
            ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hne : u ≠ v := fun h => hvu h.symm
            split_ifs with he0
            · constructor
              · intro h; exact absurd h hne
              · intro h; exact absurd (he0.symm.trans h).symm hv0
            · rfl
          rw [heq_set, card_filter_equiv_eq (hadamardDotZeroEquiv u hu0) v]
          simp [hv0, hvu]

/-- Every edge `(u, nbr u e)` of `hadamardExpanderGraph m'` has `dot u (nbr u e) = 0`. -/
theorem hadamardExpander_edge_dot_zero {m' : ℕ} (u : Cube (m' + 1)) (e : Fin (2 ^ m')) :
    dot u ((hadamardExpanderGraph m').nbr u e) = 0 := by
  dsimp only [hadamardExpanderGraph]
  split_ifs with hu0 _hpar h0
  · subst hu0; simp [dot]
  · exact (hadamardDotZeroEquiv u hu0 e).2
  · have hp0 : cubeParity u = 0 := by rcases zmod2_cases (cubeParity u) with h | h <;> tauto
    rw [dot_self_eq_cubeParity, hp0]
  · exact (hadamardDotZeroEquiv u hu0 e).2

/-- **`Proposition 5.1` (`Hoza–Lv '25`):**
`hadamardExpanderGraph m'` (`H*_{2^(m'+1)}`) is a `5 * 2 ^ (-(m' + 1 : ℝ) / 2)`-spectral
undirected expander on `Cube (m' + 1)`. -/
theorem prop5_1_hadamard_expander (m' : ℕ) :
    IsUndirectedSpectral (hadamardExpanderGraph m') (5 * (2 : ℝ) ^ (-((m' + 1 : ℕ) : ℝ) / 2)) := by
  have hsym : IsSymmetricWalk (hadamardExpanderGraph m') := fun u v => by
    rw [hadamardExpander_walkMat_eq, hadamardExpander_walkMat_eq, dot_comm, hadamardDelta_symm]
  refine ⟨hsym, by positivity, hsym.inRegular, fun g hg => ?_⟩
  have hDpos : (0 : ℝ) < (2 ^ m' : ℝ) := by positivity
  let walkA : Cube (m' + 1) → ℝ := fun u => fhat g u
  let walkΔ : Cube (m' + 1) → ℝ := fun u =>
    (1 / (2 ^ m' : ℝ)) * ∑ v : Cube (m' + 1), hadamardDelta u v * g v
  have hwalk_eq : ∀ u : Cube (m' + 1), walk (hadamardExpanderGraph m') g u = walkA u + walkΔ u := by
    intro u; rw [walk_eq_mulVec]
    have hterm : ∀ v : Cube (m' + 1), walkMat (hadamardExpanderGraph m') u v * g v =
        ((if dot u v = 0 then (1 : ℝ) else 0) * g v) / (2 ^ m' : ℝ) +
          (hadamardDelta u v * g v) / (2 ^ m' : ℝ) := fun v => by
      rw [hadamardExpander_walkMat_eq]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_div]
    have hA_eq : (∑ v : Cube (m' + 1), (if dot u v = 0 then (1 : ℝ) else 0) * g v) / (2 ^ m' : ℝ) =
        walkA u := by
      have hind : ∀ v : Cube (m' + 1), (if dot u v = 0 then (1 : ℝ) else 0) = (1 + chi u v) / 2 :=
        fun v => by unfold chi; rcases zmod2_cases (dot u v) with h | h <;>
          rw [h] <;> norm_num [sgn_zero, sgn_one]
      have hsum_eq : ∑ v : Cube (m' + 1), (if dot u v = 0 then (1 : ℝ) else 0) * g v =
          (∑ v : Cube (m' + 1), g v) / 2 + (∑ v : Cube (m' + 1), g v * chi u v) / 2 := by
        have hpt : ∀ v : Cube (m' + 1), (if dot u v = 0 then (1 : ℝ) else 0) * g v =
            g v / 2 + (g v * chi u v) / 2 := fun v => by rw [hind v]; ring
        simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_div]
      have hgsum0 : ∑ v : Cube (m' + 1), g v = 0 := by
        unfold avg at hg
        exact (div_eq_zero_iff.mp hg).resolve_right (by positivity)
      rw [hsum_eq, hgsum0, zero_div, zero_add]
      unfold walkA fhat avg
      rw [card_cube, pow_succ']
      push_cast; field_simp [hDpos.ne']
    rw [hA_eq]; dsimp only [walkΔ]; ring
  have hnormA : avg (fun u => walkA u ^ 2) =
      (1 / ((2 ^ (m' + 1) : ℕ) : ℝ)) * avg (fun v => g v ^ 2) := by
    have hpar := parseval g g; simp_rw [← sq] at hpar
    dsimp only [walkA]; rw [avg, card_cube, ← hpar]; ring
  have hnormΔ : avg (fun u => walkΔ u ^ 2) ≤
      (16 / ((2 ^ (m' + 1) : ℕ) : ℝ)) * avg (fun v => g v ^ 2) := by
    let E : Finset (Cube (m' + 1)) := Finset.univ.filter fun v : Cube (m' + 1) => cubeParity v = 0
    have hE_card : E.card = 2 ^ m' := by
      simpa [E, Fintype.card_subtype] using Fintype.card_congr (hadamardEvenParityEquiv m').symm
    let S2 := ∑ v : Cube (m' + 1), g v ^ 2
    have h0_bd : (∑ v : Cube (m' + 1), hadamardDelta 0 v * g v) ^ 2 ≤ (2 ^ m' : ℝ) * S2 := by
      have hpt : (∑ v : Cube (m' + 1), hadamardDelta 0 v * g v) = - ∑ v ∈ E, g v := by
        have h1 : ∀ v : Cube (m' + 1), hadamardDelta 0 v * g v = - (if v ∈ E then g v else 0) :=
          fun v => by dsimp only [hadamardDelta, E]; simp; split_ifs <;> ring
        rw [Finset.sum_congr rfl fun v _ => h1 v, Finset.sum_neg_distrib, Finset.sum_ite_mem,
          Finset.univ_inter]
      rw [hpt, neg_sq]
      calc (∑ v ∈ E, g v) ^ 2 ≤ (E.card : ℝ) * ∑ v ∈ E, g v ^ 2 :=
            finset_sq_sum_le_card_mul_sum_sq E g
        _ ≤ (2 ^ m' : ℝ) * S2 := by
            rw [hE_card, Nat.cast_pow, Nat.cast_ofNat]
            exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.subset_univ E) fun v _ _ => sq_nonneg (g v)) hDpos.le
    have hne0_bd : ∑ u ∈ E.erase 0, (∑ v : Cube (m' + 1), hadamardDelta u v * g v) ^ 2 ≤
        2 * (2 ^ m' : ℝ) * S2 := by
      have hpt : ∀ u ∈ E.erase 0, (∑ v : Cube (m' + 1), hadamardDelta u v * g v) ^ 2 ≤
          2 * g u ^ 2 + 2 * g 0 ^ 2 := fun u hu => by
        have hu0 : u ≠ 0 := Finset.ne_of_mem_erase hu
        have hpar : cubeParity u = 0 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu)).2
        have hsum : ∑ v : Cube (m' + 1), hadamardDelta u v * g v = g u - g 0 := by
          have h1 : ∀ v : Cube (m' + 1), hadamardDelta u v * g v =
              (if v = u then g u else 0) - (if v = 0 then g 0 else 0) := fun v => by
            dsimp only [hadamardDelta]
            by_cases hv0 : v = 0
            · subst hv0; simp [hu0, hpar, hu0.symm]
            · by_cases hvu : v = u
              · subst hvu; simp [hu0, hpar]
              · simp [hu0, hpar, hv0, hvu]
          rw [Finset.sum_congr rfl fun v _ => h1 v, Finset.sum_sub_distrib,
            Finset.sum_ite_eq' Finset.univ u, Finset.sum_ite_eq' Finset.univ 0]
          simp
        rw [hsum]; linarith [sq_nonneg (g u + g 0)]
      have hsum1 : ∑ u ∈ E.erase 0, (2 * g u ^ 2 + 2 * g 0 ^ 2) ≤
          2 * S2 + 2 * ((E.erase 0).card : ℝ) * g 0 ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        have hsub : ∑ u ∈ E.erase 0, g u ^ 2 ≤ S2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ => sq_nonneg (g v)
        linarith
      have hg0_le : g 0 ^ 2 ≤ S2 := Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ 0)
      have hcard_er : ((E.erase 0).card : ℝ) ≤ (2 ^ m' : ℝ) - 1 := by
        have h0E : (0 : Cube (m' + 1)) ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [cubeParity]⟩
        rw [Finset.card_erase_of_mem h0E, hE_card]
        have h1 : 1 ≤ 2 ^ m' := Nat.one_le_two_pow
        rw [Nat.cast_sub h1, Nat.cast_one]; push_cast; rfl
      have hDm1 : 1 ≤ (2 ^ m' : ℝ) := by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ m')
      have hcg0 : 2 * ((E.erase 0).card : ℝ) * g 0 ^ 2 ≤ 2 * ((2 ^ m' : ℝ) - 1) * S2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hcard_er (by norm_num)) hg0_le (sq_nonneg _) (by linarith)
      calc ∑ u ∈ E.erase 0, (∑ v : Cube (m' + 1), hadamardDelta u v * g v) ^ 2
          ≤ ∑ u ∈ E.erase 0, (2 * g u ^ 2 + 2 * g 0 ^ 2) := Finset.sum_le_sum hpt
        _ ≤ 2 * S2 + 2 * ((E.erase 0).card : ℝ) * g 0 ^ 2 := hsum1
        _ ≤ 2 * S2 + 2 * ((2 ^ m' : ℝ) - 1) * S2 := add_le_add le_rfl hcg0
        _ = 2 * (2 ^ m' : ℝ) * S2 := by ring
    have htotal : ∑ u : Cube (m' + 1), (∑ v : Cube (m' + 1), hadamardDelta u v * g v) ^ 2 ≤
        4 * (2 ^ m' : ℝ) * S2 := by
      have hsplit : ∑ u : Cube (m' + 1), (∑ v : Cube (m' + 1), hadamardDelta u v * g v) ^ 2 =
          (∑ v : Cube (m' + 1), hadamardDelta 0 v * g v) ^ 2 +
            ∑ u ∈ E.erase 0, (∑ v : Cube (m' + 1), hadamardDelta u v * g v) ^ 2 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Cube (m' + 1)))]
        congr 1; symm
        refine Finset.sum_subset (Finset.erase_subset_erase 0 (Finset.subset_univ E)) fun u hu hnot => ?_
        have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
        have hpar : cubeParity u ≠ 0 := fun hp =>
          hnot (Finset.mem_erase.mpr ⟨hu0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩)
        have hz : ∀ v : Cube (m' + 1), hadamardDelta u v * g v = 0 := fun v => by
          dsimp only [hadamardDelta]; simp [hu0, hpar]
        rw [Finset.sum_eq_zero fun v _ => hz v, zero_pow (by decide)]
      rw [hsplit]
      have hS2nn : 0 ≤ S2 := Finset.sum_nonneg fun v _ => sq_nonneg (g v)
      have h2m : (2 ^ m' : ℝ) * S2 ≤ 2 * (2 ^ m' : ℝ) * S2 :=
        mul_le_mul_of_nonneg_right (by linarith) hS2nn
      linarith
    have havg_eq : avg (fun u : Cube (m' + 1) => walkΔ u ^ 2) =
        (∑ u : Cube (m' + 1), (∑ v : Cube (m' + 1), hadamardDelta u v * g v) ^ 2) /
          (((2 ^ (m' + 1) : ℕ) : ℝ) * (2 ^ m' : ℝ) ^ 2) := by
      unfold avg; rw [card_cube]
      have hpt : (fun u : Cube (m' + 1) => walkΔ u ^ 2) = fun u =>
          (∑ v : Cube (m' + 1), hadamardDelta u v * g v) ^ 2 / (2 ^ m' : ℝ) ^ 2 := funext fun u => by
        dsimp only [walkΔ]; rw [mul_pow, one_div, inv_pow, ← div_eq_inv_mul]
      simp_rw [hpt, ← Finset.sum_div, div_div, mul_comm ((2 ^ m' : ℝ) ^ 2)]
    have hS2_eq : S2 = ((2 ^ (m' + 1) : ℕ) : ℝ) * avg (fun v => g v ^ 2) := by
      unfold avg; rw [card_cube]
      have hpos : ((2 ^ (m' + 1) : ℕ) : ℝ) ≠ 0 := by positivity
      rw [mul_div_cancel₀ _ hpos]
    have h16 : (4 * (2 ^ m' : ℝ) * S2) / (((2 ^ (m' + 1) : ℕ) : ℝ) * (2 ^ m' : ℝ) ^ 2) =
        (8 / ((2 ^ (m' + 1) : ℕ) : ℝ)) * avg (fun v => g v ^ 2) := by
      rw [hS2_eq, pow_succ']; push_cast
      have hpos1 : (2 : ℝ) * (2 : ℝ) ^ m' ≠ 0 := by positivity
      have hpos2 : (2 : ℝ) ^ m' ≠ 0 := by positivity
      field_simp [hpos1, hpos2]; ring
    have havg_nn : 0 ≤ avg (fun v => g v ^ 2) := avg_nonneg fun _ => sq_nonneg _
    rw [havg_eq]
    calc (∑ u : Cube (m' + 1), (∑ v : Cube (m' + 1), hadamardDelta u v * g v) ^ 2) /
          (((2 ^ (m' + 1) : ℕ) : ℝ) * (2 ^ m' : ℝ) ^ 2)
        ≤ (4 * (2 ^ m' : ℝ) * S2) / (((2 ^ (m' + 1) : ℕ) : ℝ) * (2 ^ m' : ℝ) ^ 2) := by gcongr
      _ = (8 / ((2 ^ (m' + 1) : ℕ) : ℝ)) * avg (fun v => g v ^ 2) := h16
      _ ≤ (16 / ((2 ^ (m' + 1) : ℕ) : ℝ)) * avg (fun v => g v ^ 2) := by gcongr; norm_num
  have hpow_eq : (5 * (2 : ℝ) ^ (-((m' + 1 : ℕ) : ℝ) / 2)) ^ 2 = 25 / ((2 ^ (m' + 1) : ℕ) : ℝ) := by
    have hpow : (2 : ℝ) ^ (-((m' + 1 : ℕ) : ℝ)) = 1 / ((2 ^ (m' + 1) : ℕ) : ℝ) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]; push_cast; rfl
    calc (5 * (2 : ℝ) ^ (-((m' + 1 : ℕ) : ℝ) / 2)) ^ 2
        = 25 * ((2 : ℝ) ^ (-((m' + 1 : ℕ) : ℝ) / 2)) ^ 2 := by ring
      _ = 25 * ((2 : ℝ) ^ ((-((m' + 1 : ℕ) : ℝ) / 2) * 2)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; push_cast; rfl
      _ = 25 * (2 : ℝ) ^ (-((m' + 1 : ℕ) : ℝ)) := by ring_nf
      _ = 25 / ((2 ^ (m' + 1) : ℕ) : ℝ) := by rw [hpow, mul_one_div]
  have hcombine : avg (fun u => (walkA u + walkΔ u) ^ 2) ≤
      (25 / ((2 ^ (m' + 1) : ℕ) : ℝ)) * avg (fun v => g v ^ 2) := by
    let α := (1 / ((2 ^ (m' + 1) : ℕ) : ℝ)) * avg (fun v => g v ^ 2)
    have hαnn : 0 ≤ α := mul_nonneg (by positivity) (avg_nonneg fun _ => sq_nonneg _)
    have hcs : avg (fun u => walkA u * walkΔ u) ≤ 4 * α := by
      have h1 := abs_avg_mul_le walkA walkΔ
      have hA_rt : Real.sqrt (avg (fun u => walkA u ^ 2)) ≤ Real.sqrt α :=
        Real.sqrt_le_sqrt hnormA.le
      have hΔ_rt : Real.sqrt (avg (fun u => walkΔ u ^ 2)) ≤ 4 * Real.sqrt α := by
        have h16α : (16 / ((2 ^ (m' + 1) : ℕ) : ℝ)) * avg (fun v => g v ^ 2) = 4 ^ 2 * α := by
          dsimp only [α]; ring
        rw [h16α] at hnormΔ
        exact (Real.sqrt_le_sqrt hnormΔ).trans_eq (by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)])
      calc avg (fun u => walkA u * walkΔ u) ≤ |avg (fun u => walkA u * walkΔ u)| := le_abs_self _
        _ ≤ Real.sqrt (avg (fun u => walkA u ^ 2)) * Real.sqrt (avg (fun u => walkΔ u ^ 2)) := h1
        _ ≤ Real.sqrt α * (4 * Real.sqrt α) := mul_le_mul hA_rt hΔ_rt (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = 4 * (Real.sqrt α * Real.sqrt α) := by ring
        _ = 4 * α := by rw [Real.mul_self_sqrt hαnn]
    have hsq : avg (fun u => (walkA u + walkΔ u) ^ 2) =
        avg (fun u => walkA u ^ 2) + 2 * avg (fun u => walkA u * walkΔ u) + avg (fun u => walkΔ u ^ 2) := by
      have hfn : (fun u => (walkA u + walkΔ u) ^ 2) =
          fun u => walkA u ^ 2 + 2 * (walkA u * walkΔ u) + walkΔ u ^ 2 := funext fun u => by ring
      rw [hfn, avg_add, avg_add, avg_const_mul]
    have hnormA_α : avg (fun u => walkA u ^ 2) = α := hnormA
    have hnormΔ_α : avg (fun u => walkΔ u ^ 2) ≤ 16 * α := hnormΔ.trans_eq (by dsimp only [α]; ring)
    have h25_α : 25 * α = (25 / ((2 ^ (m' + 1) : ℕ) : ℝ)) * avg (fun v => g v ^ 2) := by
      dsimp only [α]; ring
    linarith
  simp_rw [hwalk_eq]; rwa [hpow_eq]

private noncomputable def hadamardTowerAtR {ℓ : ℕ} (r : Fin ℓ) (hr3 : 3 ≤ r.1) : INWGraphTower 2 ℓ :=
  let m' := 2 ^ r.1 - 1
  let Lcard := 2 ^ m'
  let baseDeg := t1BaseDeg Lcard (2 ^ r.1) r
  have hm'_eq : m' + 1 = 2 ^ r.1 := by
    have : 8 ≤ 2 ^ r.1 := le_trans (by decide : 8 ≤ 2 ^ 3) (two_pow_le_two_pow hr3)
    dsimp only [m']; omega
  have hpos : ∀ j, 0 < baseDeg j := fun j => by dsimp only [baseDeg, t1BaseDeg]; split_ifs <;> positivity
  let eC : Cube (m' + 1) ≃ Word (Fin 2) r.1 :=
    (Equiv.cast (congrArg Cube hm'_eq)).trans (wordToCubeEquiv r.1).symm
  let Hr : LabelledGraph (Seed (Fin 2) (extLab ℓ (extendDeg ℓ r baseDeg)) r.1)
      (Fin (baseDeg ⟨r.1, Nat.lt_succ_self r.1⟩)) :=
    have hdeg_r : baseDeg ⟨r.1, Nat.lt_succ_self r.1⟩ = 2 ^ m' := by simp [baseDeg, t1BaseDeg, Lcard]
    relabelEdges ((hadamardExpanderGraph m').transport (eC.trans (t1WordEquiv r Lcard).symm))
      (finCongr hdeg_r)
  extendTowerAtR r baseDeg hpos (fun j => t1PrefixCompleteGraph Lcard (2 ^ r.1) r j) Hr

private theorem genAt_fst_left {d₀ ℓ r0 : ℕ} (T : INWGraphTower d₀ ℓ) :
    ∀ k : ℕ, ∀ (hr : r0 ≤ k) (hk : k ≤ ℓ) (z : Seed (Fin d₀) (extLab ℓ T.deg) k),
      ∃ z0 : Seed (Fin d₀) (extLab ℓ T.deg) r0,
        (fun j : Fin (2 ^ r0) =>
          wordIdx (T.genAt r0 (hr.trans hk) z0) j) =
        fun j : Fin (2 ^ r0) =>
          wordIdx (T.genAt k hk z) ⟨j.1, Nat.lt_of_lt_of_le j.2 (two_pow_le_two_pow hr)⟩ := by
  intro k hr hk z
  induction k with
  | zero => have : r0 = 0 := by omega
            subst this
            exact ⟨z, funext fun j => rfl⟩
  | succ k ih =>
    by_cases hkr : r0 = k + 1
    · subst hkr; exact ⟨z, rfl⟩
    · obtain ⟨z₁, _⟩ := (z : Seed (Fin d₀) (extLab ℓ T.deg) k × extLab ℓ T.deg k)
      obtain ⟨z0, hz0⟩ := ih (by omega) (by omega) z₁
      refine ⟨z0, funext fun j => ?_⟩
      have h1 := congrFun hz0 j
      have hj : j.1 < 2 ^ k := Nat.lt_of_lt_of_le j.2 (two_pow_le_two_pow (by omega))
      rw [h1]
      change wordIdx (T.genAt k (by omega) z₁) ⟨j.1, hj⟩ =
        wordIdx (k := k + 1) ((T.genAt k (by omega) z₁, _) : Word (Fin d₀) k × Word (Fin d₀) k) _
      simp [wordIdx, hj]

/-- Quadratic inner-product polynomial `IP_{2 m}(x, y) = ∑_{i < m} u_i u_{m + i}` on `Cube N`. -/
def ipQuadPoly (m N : ℕ) (_h : 2 * m ≤ N) : QuadPoly N where
  const := 0
  lin := 0
  quad a b := if a.1 < m then (if b.1 = m + a.1 then 1 else 0) else 0

private theorem ipQuadPoly_eval {m N : ℕ} (h : 2 * m ≤ N) (u : Cube N) :
    (ipQuadPoly m N h).eval u = ∑ i : Fin m, u ⟨i.1, by omega⟩ * u ⟨m + i.1, by omega⟩ := by
  unfold QuadPoly.eval ipQuadPoly dot
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
  have heq : N = m + (N - m) := by omega
  let e : Fin (m + (N - m)) ≃ Fin N := finCongr heq.symm
  rw [← Fintype.sum_equiv e _ (fun a : Fin N =>
    ∑ b : Fin N, (if a.1 < m then (if b.1 = m + a.1 then (1 : ZMod 2) else 0) else 0) *
      u a * u b) fun _ => rfl, Fin.sum_univ_add]
  have hzero : ∑ i : Fin (N - m), ∑ b : Fin N,
      (if (e (Fin.natAdd m i)).1 < m then
        (if b.1 = m + (e (Fin.natAdd m i)).1 then (1 : ZMod 2) else 0) else 0) *
        u (e (Fin.natAdd m i)) * u b = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun b _ => by
      have hnot : ¬ (e (Fin.natAdd m i)).1 < m := by simp [e]
      simp [hnot]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : (e (Fin.castAdd (N - m) i)).1 < m := by simp [e]
  have h1 : (e (Fin.castAdd (N - m) i)).1 = i.1 := by simp [e]
  let idx : Fin N := ⟨m + i.1, by omega⟩
  have heq_idx : ∀ b : Fin N,
      (if (e (Fin.castAdd (N - m) i)).1 < m then
        (if b.1 = m + (e (Fin.castAdd (N - m) i)).1 then (1 : ZMod 2) else 0) else 0) *
        u (e (Fin.castAdd (N - m) i)) * u b =
      if b = idx then u ⟨i.1, by omega⟩ * u idx else 0 := fun b => by
    have he_eq : e (Fin.castAdd (N - m) i) = ⟨i.1, by omega⟩ := Fin.ext h1
    simp only [h1, i.2, ↓reduceIte]
    by_cases hb : b = idx
    · subst hb; rw [he_eq]; simp [show idx.1 = m + i.1 from rfl]
    · have hbne : b.1 ≠ m + i.1 := fun heq => hb (Fin.ext heq)
      simp [hbne, hb]
  rw [Finset.sum_congr rfl fun b _ => heq_idx b, Finset.sum_ite_eq' Finset.univ idx]
  simp [idx]

private theorem ipQuadPoly_unif_gt {m N : ℕ} (hm : 6 ≤ m) (h : 2 * m ≤ N) :
    (49 : ℝ) / 100 < avg (fun u : Cube N => if (ipQuadPoly m N h).eval u = 0 then (0 : ℝ) else 1) := by
  let e : Cube N ≃ (Cube m × Cube m) × Cube (N - 2 * m) :=
    { toFun := fun u =>
        ((fun i => u ⟨i.1, by omega⟩, fun i => u ⟨m + i.1, by omega⟩), fun j => u ⟨2 * m + j.1, by omega⟩)
      invFun := fun p k =>
        if hk1 : k.1 < m then p.1.1 ⟨k.1, hk1⟩
        else if hk2 : k.1 < 2 * m then p.1.2 ⟨k.1 - m, by omega⟩
        else p.2 ⟨k.1 - 2 * m, by omega⟩
      left_inv := fun u => funext fun k => by
        by_cases hk1 : k.1 < m
        · simp [hk1]
        · by_cases hk2 : k.1 < 2 * m
          · simp only [hk1, ↓reduceDIte, hk2]
            exact congrArg u (Fin.ext (Nat.add_sub_cancel' (Nat.not_lt.mp hk1)))
          · simp only [hk1, hk2, ↓reduceDIte]
            exact congrArg u (Fin.ext (Nat.add_sub_cancel' (Nat.not_lt.mp hk2)))
      right_inv := fun p => Prod.ext (Prod.ext (funext fun i => by simp [i.2])
        (funext fun i => by
          have h1 : ¬ m + i.1 < m := Nat.not_lt.mpr (Nat.le_add_right _ _)
          have h2 : m + i.1 < 2 * m := by have := i.2; omega
          simp only [h1, h2, ↓reduceDIte]
          exact congrArg p.1.2 (Fin.ext (Nat.add_sub_cancel_left m i.1))))
        (funext fun j => by
          have h1 : ¬ 2 * m + j.1 < m := by omega
          have h2 : ¬ 2 * m + j.1 < 2 * m := Nat.not_lt.mpr (Nat.le_add_right _ _)
          simp only [h1, h2, ↓reduceDIte]
          exact congrArg p.2 (Fin.ext (Nat.add_sub_cancel_left (2 * m) j.1))) }
  have hev_eq : ∀ u : Cube N,
      (if (ipQuadPoly m N h).eval u = 0 then (0 : ℝ) else 1) = (1 - chi (e u).1.1 (e u).1.2) / 2 := fun u => by
    rw [ipQuadPoly_eval h u]
    have hd : ∑ i : Fin m, u ⟨i.1, by omega⟩ * u ⟨m + i.1, by omega⟩ = dot (e u).1.1 (e u).1.2 := rfl
    rw [hd]
    rcases zmod2_cases (dot (e u).1.1 (e u).1.2) with h0 | h1
    · unfold chi; simp [h0, sgn_zero]
    · unfold chi; simp [h1, sgn_one]
  simp_rw [hev_eq]
  rw [← avg_equiv e.symm (fun u : Cube N => (1 - chi (e u).1.1 (e u).1.2) / 2)]
  have hclean : (fun p : (Cube m × Cube m) × Cube (N - 2 * m) =>
      (1 - chi (e (e.symm p)).1.1 (e (e.symm p)).1.2) / 2) =
      fun p => (1 / 2 : ℝ) - (1 / 2 : ℝ) * chi p.1.1 p.1.2 := funext fun p => by
    rw [e.apply_symm_apply]; ring
  rw [hclean, avg_sub, avg_const, avg_const_mul, avg_prod]
  have hchi_avg : avg (fun x : Cube m => avg (fun y : Cube m => chi x y)) = (1 : ℝ) / ((2 ^ m : ℕ) : ℝ) := by
    have hpt : ∀ x : Cube m, avg (fun y : Cube m => chi x y) = if x = 0 then (1 : ℝ) else 0 := fun x => by
      unfold avg; rw [sum_chi, card_cube]; split_ifs <;> simp
    rw [congrArg avg (funext hpt), avg, Finset.sum_ite_eq' Finset.univ 0, card_cube]; simp
  have hin : ∀ p1 : Cube m × Cube m, avg (fun _ : Cube (N - 2 * m) => chi p1.1 p1.2) = chi p1.1 p1.2 :=
    fun _ => avg_const _
  simp_rw [hin]; rw [avg_prod, hchi_avg]
  have h64 : (64 : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by
    have hnat : 64 ≤ 2 ^ m := le_trans (by decide : 64 ≤ 2 ^ 6) (two_pow_le_two_pow hm)
    exact_mod_cast hnat
  have hinv : (1 : ℝ) / ((2 ^ m : ℕ) : ℝ) ≤ 1 / 64 := one_div_le_one_div_of_le (by norm_num) h64
  linarith

private theorem hadamard_lam_lt_rpow_8 {m : ℕ} (hm : 7 ≤ m) :
    5 * (2 : ℝ) ^ (-(m : ℝ) / 2) < (2 : ℝ) ^ (-(m : ℝ) / 8) := by
  have hm_r : (7 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h2m : (5 : ℝ) < (2 : ℝ) ^ (3 * (m : ℝ) / 8) := by
    have h1 : (5 : ℝ) < (2 : ℝ) ^ (21 / 8 : ℝ) := by
      have hpow : (5 : ℝ) ^ (8 : ℕ) < (2 : ℝ) ^ (21 : ℕ) := by norm_num
      calc (5 : ℝ) = ((5 : ℝ) ^ (8 : ℕ)) ^ (1 / 8 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        _ < ((2 : ℝ) ^ (21 : ℕ)) ^ (1 / 8 : ℝ) :=
            Real.rpow_lt_rpow (by positivity) hpow (by norm_num)
        _ = (2 : ℝ) ^ (21 / 8 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    exact lt_of_lt_of_le h1 (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have hid : (2 : ℝ) ^ (3 * (m : ℝ) / 8) * (2 : ℝ) ^ (-(m : ℝ) / 2) = (2 : ℝ) ^ (-(m : ℝ) / 8) := by
    rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-(m : ℝ) / 2)]

private theorem hadamardTowerAtR_sat {ℓ : ℕ} (r : Fin ℓ) (hr3 : 3 ≤ r.1) {lam : Fin ℓ → ℝ}
    (hlam0 : ∀ j, 0 ≤ lam j) (hr_ge : 5 * (2 : ℝ) ^ (-((2 ^ r.1 : ℕ) : ℝ) / 2) ≤ lam r) :
    SatisfiesConstraint (hadamardTowerAtR r hr3) lam := by
  intro j
  let m' := 2 ^ r.1 - 1
  let Lcard := 2 ^ m'
  let baseDeg := t1BaseDeg Lcard (2 ^ r.1) r
  have hm8 : 8 ≤ 2 ^ r.1 := le_trans (by decide : 8 ≤ 2 ^ 3) (two_pow_le_two_pow hr3)
  have hm'_eq : m' + 1 = 2 ^ r.1 := by dsimp only [m']; omega
  have hpos : ∀ k, 0 < baseDeg k := fun k => by dsimp only [baseDeg, t1BaseDeg]; split_ifs <;> positivity
  have hne : Nonempty (Seed (Fin 2) (extLab ℓ (extendDeg ℓ r baseDeg)) j.1) :=
    @Seed.instNonempty (Fin 2) _ inferInstance (extLabNonempty (extendDeg_pos r hpos)) j.1
  by_cases hjlt : j.1 < r.1
  · dsimp only [hadamardTowerAtR, extendTowerAtR]; simp only [hjlt, ↓reduceDIte]
    exact (((completeGraph_isUndirectedSpectral _).relabelEdges _).relabelEdges _).mono (hlam0 j)
  · by_cases hjeq : j.1 = r.1
    · have heqr : r = j := Fin.ext hjeq.symm; subst heqr
      dsimp only [hadamardTowerAtR, extendTowerAtR]; simp only [lt_irrefl, ↓reduceDIte]
      have hprop := prop5_1_hadamard_expander m'
      have hl_eq : 5 * (2 : ℝ) ^ (-((m' + 1 : ℕ) : ℝ) / 2) =
          5 * (2 : ℝ) ^ (-((2 ^ r.1 : ℕ) : ℝ) / 2) := by rw [hm'_eq]
      let eC : Cube (m' + 1) ≃ Word (Fin 2) r.1 :=
        (Equiv.cast (congrArg Cube hm'_eq)).trans (wordToCubeEquiv r.1).symm
      have hdeg_r : baseDeg ⟨r.1, Nat.lt_succ_self r.1⟩ = Lcard := by simp [baseDeg, t1BaseDeg, Lcard]
      have hdeg_j : extendDeg ℓ r baseDeg r = baseDeg ⟨r.1, Nat.lt_succ_self r.1⟩ := by simp [extendDeg]
      exact (((hprop.transport (eC.trans (t1WordEquiv r Lcard).symm)).relabelEdges
        (finCongr hdeg_r)).relabelEdges (finCongr hdeg_j)).mono (hl_eq ▸ hr_ge)
    · dsimp only [hadamardTowerAtR, extendTowerAtR]; simp only [hjlt, hjeq, ↓reduceDIte]
      exact ((completeGraph_isUndirectedSpectral _).relabelEdges _).mono (hlam0 j)

private theorem dot_cast_eq {a b : ℕ} (h : a = b) (x y : Cube a) :
    dot (Equiv.cast (congrArg Cube h) x) (Equiv.cast (congrArg Cube h) y) = dot x y := by
  subst h; rfl

/-- **`Theorem 1.9` Item 2 (`Hoza–Lv '25`, Repaired `j ≥ 4` per `[F-HOZALV25-4]`):**
if `INW 2 ℓ lam` (`ℓ ≥ 5`, `0 ≤ lam j`) fools all quadratic `𝔽₂`-polynomials within error `0.49`:
1. At every level `r : Fin ℓ` with `3 ≤ r.1` (1-indexed `j = r + 1 ≥ 4`, `m_j = 2 ^ r.1 ≥ 8 ≥ 6`),
   `lam r < 5 · 2 ^ (-2 ^ r.1 / 2) < 2 ^ (-2 ^ r.1 / 8)`;
2. Every `INW` tower `T` satisfying `lam` has `T.seedLen ≥ 2 ^ ℓ / 16 + 1 = Ω(n)`. -/
theorem hozaLv25_thm1_9_item2 {ℓ : ℕ} (hℓ : 5 ≤ ℓ) {lam : Fin ℓ → ℝ}
    (hlam0 : ∀ j, 0 ≤ lam j)
    (hfools : ∀ (T : INWGraphTower 2 ℓ), SatisfiesConstraint T lam →
      ∀ (q : QuadPoly (2 ^ ℓ)),
        |avg (fun z : Seed (Fin 2) (extLab ℓ T.deg) ℓ =>
            if q.eval (wordToCube (T.gen z)) = 0 then (0 : ℝ) else 1) -
          avg (fun u : Cube (2 ^ ℓ) => if q.eval u = 0 then (0 : ℝ) else 1)| ≤ 49 / 100) :
    (∀ r : Fin ℓ, 3 ≤ r.1 →
      lam r < 5 * (2 : ℝ) ^ (-((2 ^ r.1 : ℕ) : ℝ) / 2) ∧
        5 * (2 : ℝ) ^ (-((2 ^ r.1 : ℕ) : ℝ) / 2) < (2 : ℝ) ^ (-((2 ^ r.1 : ℕ) : ℝ) / 8)) ∧
    (∀ T : INWGraphTower 2 ℓ, SatisfiesConstraint T lam →
      ((2 ^ ℓ : ℕ) : ℝ) / 16 + 1 ≤ T.seedLen) := by
  have hlam_bound : ∀ r : Fin ℓ, 3 ≤ r.1 → lam r < 5 * (2 : ℝ) ^ (-((2 ^ r.1 : ℕ) : ℝ) / 2) := by
    intro r hr3; by_contra hge; push Not at hge
    let T := hadamardTowerAtR r hr3
    have hm8 : 8 ≤ 2 ^ r.1 := le_trans (by decide : 8 ≤ 2 ^ 3) (two_pow_le_two_pow hr3)
    have hm'_eq : (2 ^ r.1 - 1) + 1 = 2 ^ r.1 := by omega
    have hsat : SatisfiesConstraint T lam := hadamardTowerAtR_sat r hr3 hlam0 hge
    have h2m_le : 2 * (2 ^ r.1) ≤ 2 ^ ℓ := by
      calc 2 * 2 ^ r.1 = 2 ^ (r.1 + 1) := by rw [pow_succ', two_mul]
        _ ≤ 2 ^ ℓ := two_pow_le_two_pow r.2
    let q := ipQuadPoly (2 ^ r.1) (2 ^ ℓ) h2m_le
    have hgen0 : ∀ z : Seed (Fin 2) (extLab ℓ T.deg) ℓ, q.eval (wordToCube (T.gen z)) = 0 := by
      intro z; rw [ipQuadPoly_eval h2m_le (wordToCube (T.gen z))]
      obtain ⟨z0, hz0⟩ := genAt_fst_left T (r0 := r.1 + 1) ℓ r.2 le_rfl z
      have hdot_eq : ∑ i : Fin (2 ^ r.1),
          wordToCube (T.gen z) ⟨i.1, by omega⟩ * wordToCube (T.gen z) ⟨2 ^ r.1 + i.1, by omega⟩ =
          dot (wordToCube (T.genAt r.1 r.2.le z0.1))
            (wordToCube (T.genAt r.1 r.2.le ((T.graph r).nbr z0.1 (extLabEquiv T.deg r z0.2)))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi_lt : i.1 < 2 ^ (r.1 + 1) := Nat.lt_of_lt_of_le i.2 (by rw [pow_succ', two_mul]; omega)
        have h2i_lt : 2 ^ r.1 + i.1 < 2 ^ (r.1 + 1) := by have := i.2; rw [pow_succ', two_mul]; omega
        have h1 := congrFun hz0 ⟨i.1, hi_lt⟩
        have h2 := congrFun hz0 ⟨2 ^ r.1 + i.1, h2i_lt⟩
        have hL : wordToCube (T.genAt (r.1 + 1) r.2 z0) ⟨i.1, hi_lt⟩ = wordToCube (T.genAt r.1 r.2.le z0.1) i := by
          change fin2ToZMod2 (wordIdx (k := r.1 + 1) ((T.genAt r.1 r.2.le z0.1, T.genAt r.1 r.2.le
              ((T.graph r).nbr z0.1 (extLabEquiv T.deg r z0.2))) : Word (Fin 2) r.1 × Word (Fin 2) r.1)
            ⟨i.1, hi_lt⟩) = _; simp [wordToCube, wordIdx, i.2]
        have hR : wordToCube (T.genAt (r.1 + 1) r.2 z0) ⟨2 ^ r.1 + i.1, h2i_lt⟩ =
            wordToCube (T.genAt r.1 r.2.le ((T.graph r).nbr z0.1 (extLabEquiv T.deg r z0.2))) i := by
          have hnot : ¬ (2 ^ r.1 + i.1 < 2 ^ r.1) := by omega
          change fin2ToZMod2 (wordIdx (k := r.1 + 1) ((T.genAt r.1 r.2.le z0.1, T.genAt r.1 r.2.le
              ((T.graph r).nbr z0.1 (extLabEquiv T.deg r z0.2))) : Word (Fin 2) r.1 × Word (Fin 2) r.1)
            ⟨2 ^ r.1 + i.1, h2i_lt⟩) = _
          simp only [wordToCube, wordIdx, hnot, ↓reduceDIte]
          exact congrArg (fun idx => fin2ToZMod2 (wordIdx _ idx)) (Fin.ext (Nat.add_sub_cancel_left _ _))
        change fin2ToZMod2 (wordIdx (T.genAt ℓ le_rfl z) ⟨(⟨i.1, hi_lt⟩ : Fin (2 ^ (r.1 + 1))).1, _⟩) *
            fin2ToZMod2 (wordIdx (T.genAt ℓ le_rfl z) ⟨(⟨2 ^ r.1 + i.1, h2i_lt⟩ : Fin (2 ^ (r.1 + 1))).1, _⟩) = _
        rw [← h1, ← h2]; exact congrArg₂ (· * ·) hL hR
      rw [hdot_eq]
      let Glt : ∀ j : Fin r.1, LabelledGraph (Seed (Fin 2) (extLab ℓ T.deg) j.1)
          (Fin (T.deg ⟨j.1, by omega⟩)) := fun j =>
        relabelEdges (t1PrefixCompleteGraph (2 ^ (2 ^ r.1 - 1)) (2 ^ r.1) r j)
          (finCongr (by simp [T, hadamardTowerAtR, extendTowerAtR, extendDeg, j.2.le]))
      have hG : ∀ j : Fin r.1, T.graph ⟨j.1, by omega⟩ = Glt j := fun j => by
        dsimp only [T, hadamardTowerAtR, extendTowerAtR, Glt]; simp only [j.2, ↓reduceDIte]
      have hgen_r : ∀ w, T.genAt r.1 r.2.le w = t1WordEquiv r (2 ^ (2 ^ r.1 - 1)) w := fun w =>
        (genAtPrefix_eq_genAt r T Glt hG r.1 le_rfl w).symm
      rw [hgen_r, hgen_r]
      let m' := 2 ^ r.1 - 1
      let eC : Cube (m' + 1) ≃ Word (Fin 2) r.1 :=
        (Equiv.cast (congrArg Cube hm'_eq)).trans (wordToCubeEquiv r.1).symm
      let efull := eC.trans (t1WordEquiv (m := 2 ^ r.1) r (2 ^ m')).symm
      obtain ⟨e', hr_nbr⟩ : ∃ e' : Fin (2 ^ m'), (T.graph r).nbr z0.1 (extLabEquiv T.deg r z0.2) =
          efull ((hadamardExpanderGraph m').nbr (efull.symm z0.1) e') := by
        dsimp only [T, hadamardTowerAtR, extendTowerAtR]
        simp only [lt_irrefl, ↓reduceDIte, relabelEdges, LabelledGraph.transport]; exact ⟨_, rfl⟩
      rw [hr_nbr]
      have hw_eq : ∀ u : Cube (m' + 1),
          wordToCube (t1WordEquiv r (2 ^ m') (efull u)) = Equiv.cast (congrArg Cube hm'_eq) u := fun u => by
        dsimp only [efull, eC]; rw [Equiv.trans_apply, Equiv.apply_symm_apply]
        exact (wordToCubeEquiv r.1).apply_symm_apply _
      have hw1 : wordToCube (t1WordEquiv r (2 ^ m') z0.1) =
          Equiv.cast (congrArg Cube hm'_eq) (efull.symm z0.1) := by
        have h1 := hw_eq (efull.symm z0.1)
        dsimp only [T, hadamardTowerAtR, extendTowerAtR] at h1 ⊢; rwa [Equiv.apply_symm_apply] at h1
      rw [hw1, hw_eq, dot_cast_eq hm'_eq]
      exact hadamardExpander_edge_dot_zero _ _
    have havg0 : avg (fun z : Seed (Fin 2) (extLab ℓ T.deg) ℓ =>
        if q.eval (wordToCube (T.gen z)) = 0 then (0 : ℝ) else 1) = 0 := by simp [hgen0, avg]
    have hf := hfools T hsat q; rw [havg0, zero_sub, abs_neg] at hf
    have hunif_nn : 0 ≤ avg (fun u : Cube (2 ^ ℓ) => if q.eval u = 0 then (0 : ℝ) else 1) :=
      avg_nonneg fun _ => by split_ifs <;> norm_num
    rw [abs_of_nonneg hunif_nn] at hf
    linarith [ipQuadPoly_unif_gt (m := 2 ^ r.1) (N := 2 ^ ℓ) (by omega) h2m_le]
  refine ⟨fun r hr3 => ⟨hlam_bound r hr3, hadamard_lam_lt_rpow_8 (le_trans (by decide : 7 ≤ 2 ^ 3)
      (two_pow_le_two_pow hr3))⟩, fun T hT => ?_⟩
  have hlog_ge : ∀ k : ℕ, 4 ≤ k → k ≤ ℓ →
      ((2 ^ k : ℕ) : ℝ) / 16 + 1 ≤ Real.logb 2 (T.seedCardAt k : ℝ) := by
    intro k hk4 hkℓ
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk4' : k < 4
      · have hk3 : k = 3 := by omega
        subst hk3
        have hr_lt : (3 : ℕ) < ℓ := by omega
        have hlam_lt : lam ⟨3, hr_lt⟩ < 1 / 2 := by
          have h1 := (hlam_bound ⟨3, hr_lt⟩ le_rfl).trans (hadamard_lam_lt_rpow_8 (by decide : 7 ≤ 2 ^ 3))
          have h2 : (2 : ℝ) ^ (-((2 ^ 3 : ℕ) : ℝ) / 8) = 1 / 2 := by norm_num
          linarith
        have hV2 : 2 ≤ T.seedCardAt 3 := (by decide : 2 ≤ 2).trans (T.d0_le_seedCardAt hr_lt.le)
        have hne : Nonempty (Fin (T.deg ⟨3, hr_lt⟩)) := ⟨⟨0, T.deg_pos ⟨3, hr_lt⟩⟩⟩
        have hdeg2 : 2 ≤ T.deg ⟨3, hr_lt⟩ := by
          simpa only [Fintype.card_fin] using (hozaLv25_prop2_7 (hT ⟨3, hr_lt⟩) hV2).2.2 (by linarith)
        have hcard4 : 4 ≤ T.seedCardAt 4 := by
          rw [T.seedCardAt_succ ⟨3, hr_lt⟩]; exact le_trans (by norm_num) (Nat.mul_le_mul hV2 hdeg2)
        have hlog4 : (2 : ℝ) ≤ Real.logb 2 (T.seedCardAt 4 : ℝ) := by
          calc (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) := by rw [Real.logb_pow]; simp
            _ ≤ Real.logb 2 (T.seedCardAt 4 : ℝ) :=
                Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hcard4)
        linarith [hlog4, show ((2 ^ (3 + 1) : ℕ) : ℝ) / 16 + 1 = 2 by norm_num]
      · have hih := ih (by omega) (by omega)
        have hr_lt : k < ℓ := by omega
        have hr3 : (3 : ℕ) ≤ (⟨k, hr_lt⟩ : Fin ℓ).1 := by show 3 ≤ k; omega
        have hlam_lt : lam ⟨k, hr_lt⟩ < (2 : ℝ) ^ (-((2 ^ k : ℕ) : ℝ) / 8) :=
          (hlam_bound ⟨k, hr_lt⟩ hr3).trans
            (hadamard_lam_lt_rpow_8 (le_trans (by decide : 7 ≤ 2 ^ 3) (two_pow_le_two_pow hr3)))
        have hV2 : 2 ≤ T.seedCardAt k := (by decide : 2 ≤ 2).trans (T.d0_le_seedCardAt hr_lt.le)
        have hne : Nonempty (Fin (T.deg ⟨k, hr_lt⟩)) := ⟨⟨0, T.deg_pos ⟨k, hr_lt⟩⟩⟩
        have hcard_pos : (0 : ℝ) < (T.seedCardAt k : ℝ) := by exact_mod_cast (by omega : 0 < T.seedCardAt k)
        have hdeg_pos : (0 : ℝ) < (T.deg ⟨k, hr_lt⟩ : ℝ) := by exact_mod_cast T.deg_pos ⟨k, hr_lt⟩
        rw [T.seedCardAt_succ ⟨k, hr_lt⟩, Nat.cast_mul, Real.logb_mul hcard_pos.ne' hdeg_pos.ne']
        have hlog_d1 : ((2 ^ k : ℕ) : ℝ) / 16 ≤ Real.logb 2 (T.deg ⟨k, hr_lt⟩ : ℝ) := by
          have hk16 : (16 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
            exact_mod_cast le_trans (by decide : 16 ≤ 2 ^ 4) (two_pow_le_two_pow (by omega))
          have hlog_dense : ((T.seedCardAt k : ℝ) + 1) / 2 ≤ (T.deg ⟨k, hr_lt⟩ : ℝ) →
              ((2 ^ k : ℕ) : ℝ) / 16 ≤ Real.logb 2 (T.deg ⟨k, hr_lt⟩ : ℝ) := fun hd_ge => by
            have hhalf : (T.seedCardAt k : ℝ) / 2 ≤ (T.deg ⟨k, hr_lt⟩ : ℝ) := by linarith
            have hlog_d : Real.logb 2 (T.seedCardAt k : ℝ) - 1 ≤ Real.logb 2 (T.deg ⟨k, hr_lt⟩ : ℝ) := by
              calc Real.logb 2 (T.seedCardAt k : ℝ) - 1
                  = Real.logb 2 ((T.seedCardAt k : ℝ) / 2) := by
                    rw [Real.logb_div hcard_pos.ne' (by norm_num), Real.logb_self_eq_one (by norm_num)]
                _ ≤ Real.logb 2 (T.deg ⟨k, hr_lt⟩ : ℝ) :=
                    Real.logb_le_logb_of_le (by norm_num) (by positivity) hhalf
            linarith
          by_cases h0 : lam ⟨k, hr_lt⟩ = 0
          · have hbd0 := (hozaLv25_prop2_7 (hT ⟨k, hr_lt⟩) hV2).2.1 h0
            rw [Fintype.card_fin] at hbd0
            exact hlog_dense hbd0
          · have hpos : 0 < lam ⟨k, hr_lt⟩ := lt_of_le_of_ne (hlam0 ⟨k, hr_lt⟩) (Ne.symm h0)
            have hbd := (hozaLv25_prop2_7 (hT ⟨k, hr_lt⟩) hV2).1 hpos
            rw [Fintype.card_fin] at hbd
            have hcard_eq : Fintype.card (Seed (Fin 2) (extLab ℓ T.deg) (⟨k, hr_lt⟩ : Fin ℓ).1) =
                T.seedCardAt k := rfl
            rw [hcard_eq] at hbd
            rcases min_cases (1 / (2 * lam ⟨k, hr_lt⟩ ^ 2)) (((T.seedCardAt k : ℝ) + 1) / 2) with
                ⟨hmin, _⟩ | ⟨hmin, _⟩
            · rw [hmin] at hbd
              have hinv_ge : (2 : ℝ) ^ (((2 ^ k : ℕ) : ℝ) / 4 - 1) ≤ 1 / (2 * lam ⟨k, hr_lt⟩ ^ 2) := by
                have hsq : lam ⟨k, hr_lt⟩ ^ 2 ≤ (2 : ℝ) ^ (-((2 ^ k : ℕ) : ℝ) / 4) := by
                  have hp := pow_le_pow_left₀ hpos.le hlam_lt.le 2
                  have heq : ((2 : ℝ) ^ (-((2 ^ k : ℕ) : ℝ) / 8)) ^ 2 = (2 : ℝ) ^ (-((2 ^ k : ℕ) : ℝ) / 4) := by
                    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
                  linarith
                have h2l : 2 * lam ⟨k, hr_lt⟩ ^ 2 ≤ (2 : ℝ) ^ (1 - ((2 ^ k : ℕ) : ℝ) / 4) := by
                  rw [show (1 : ℝ) - ((2 ^ k : ℕ) : ℝ) / 4 = 1 + (-((2 ^ k : ℕ) : ℝ) / 4) by ring,
                    Real.rpow_add (by norm_num), Real.rpow_one]
                  linarith
                have hinv := one_div_le_one_div_of_le (by positivity : 0 < 2 * lam ⟨k, hr_lt⟩ ^ 2) h2l
                have hpow_inv : 1 / (2 : ℝ) ^ (1 - ((2 ^ k : ℕ) : ℝ) / 4) =
                    (2 : ℝ) ^ (((2 ^ k : ℕ) : ℝ) / 4 - 1) := by
                  rw [one_div, ← Real.rpow_neg (by norm_num)]; congr 1; ring
                linarith
              have hlog_bd : ((2 ^ k : ℕ) : ℝ) / 4 - 1 ≤ Real.logb 2 (T.deg ⟨k, hr_lt⟩ : ℝ) := by
                calc ((2 ^ k : ℕ) : ℝ) / 4 - 1
                    = Real.logb 2 ((2 : ℝ) ^ (((2 ^ k : ℕ) : ℝ) / 4 - 1)) := by
                        rw [Real.logb_rpow (by norm_num) (by norm_num)]
                  _ ≤ Real.logb 2 (1 / (2 * lam ⟨k, hr_lt⟩ ^ 2)) :=
                        Real.logb_le_logb_of_le (by norm_num) (by positivity) hinv_ge
                  _ ≤ Real.logb 2 (T.deg ⟨k, hr_lt⟩ : ℝ) :=
                        Real.logb_le_logb_of_le (by norm_num) (by positivity) hbd
              linarith
            · rw [hmin] at hbd; exact hlog_dense hbd
        have hstep_num : ((2 ^ (k + 1) : ℕ) : ℝ) / 16 + 1 =
            (((2 ^ k : ℕ) : ℝ) / 16 + 1) + ((2 ^ k : ℕ) : ℝ) / 16 := by
          rw [pow_succ]; push_cast; ring
        linarith
  exact hlog_ge ℓ (by omega) le_rfl

/-- **`Theorem 1.9` (`Hoza–Lv '25`, Repaired `j ≥ 4`):**
combines Item 1 (`INW(λ)^{⊕ 2}` fools all quadratic `𝔽₂`-polynomials within `2 √(λ / (1 - λ))`)
with Item 2 (any `INW(λ)` that `0.49`-fools all quadratic `𝔽₂`-polynomials requires
`λ_j < 5 · 2 ^ (-2^{j-1}/2) < 2 ^ (-2^{j-1}/8)` for all `j ≥ 4` and `Ω(n)` seed length). -/
theorem hozaLv25_thm1_9 {ℓ : ℕ} (hℓ : 5 ≤ ℓ) :
    (∀ (T : Fin 2 → INWGraphTower 2 ℓ) {lam : ℝ}, 0 ≤ lam → lam < 1 / 2 →
      (∀ i : Fin 2, SatisfiesConstraint (T i) (fun _ : Fin ℓ => lam)) →
      ∀ (q : QuadPoly (2 ^ ℓ)),
        |avg (fun z : ∀ i : Fin 2, Seed (Fin 2) (extLab ℓ (T i).deg) ℓ =>
            if q.eval (wordToCube (inwXorGen T z)) = 0 then (0 : ℝ) else 1) -
          avg (fun u : Cube (2 ^ ℓ) => if q.eval u = 0 then (0 : ℝ) else 1)| ≤
            2 * Real.sqrt (lam / (1 - lam))) ∧
    (∀ {lam : Fin ℓ → ℝ}, (∀ j, 0 ≤ lam j) →
      (∀ (T : INWGraphTower 2 ℓ), SatisfiesConstraint T lam →
        ∀ (q : QuadPoly (2 ^ ℓ)),
          |avg (fun z : Seed (Fin 2) (extLab ℓ T.deg) ℓ =>
              if q.eval (wordToCube (T.gen z)) = 0 then (0 : ℝ) else 1) -
            avg (fun u : Cube (2 ^ ℓ) => if q.eval u = 0 then (0 : ℝ) else 1)| ≤ 49 / 100) →
      (∀ r : Fin ℓ, 3 ≤ r.1 →
        lam r < 5 * (2 : ℝ) ^ (-((2 ^ r.1 : ℕ) : ℝ) / 2) ∧
          5 * (2 : ℝ) ^ (-((2 ^ r.1 : ℕ) : ℝ) / 2) < (2 : ℝ) ^ (-((2 ^ r.1 : ℕ) : ℝ) / 8)) ∧
      (∀ T : INWGraphTower 2 ℓ, SatisfiesConstraint T lam →
        ((2 ^ ℓ : ℕ) : ℝ) / 16 + 1 ≤ T.seedLen)) :=
  ⟨fun T _ h0 h1 hT q => hozaLv25_thm1_9_item1 T h0 h1 hT q,
   fun h0 hf => hozaLv25_thm1_9_item2 hℓ h0 hf⟩

/-- **`[F-HOZALV25-4]` `Theorem 1.9` (`j = 3` and `m = 5`) Boundary Refutations:**
at `j = 3` (`m_3 = 4`), `𝔼[IP₈] = (1 - 2 ^ (-4)) / 2 = 15 / 32 < 0.49` and `5 · 2 ^ (-4/2) = 5 / 4 > 1`;
at `m = 5`, `𝔼[IP₁₀] = (1 - 2 ^ (-5)) / 2 = 31 / 64 < 0.49`; only `m ≥ 6` (`j ≥ 4`, `m_4 = 8`) clears `0.49`. -/
theorem hozalv25_f4_j3_m5_refutations :
    ((1 - (2 : ℝ) ^ (-(4 : ℝ))) / 2 = 15 / 32 ∧ (15 / 32 : ℝ) < 49 / 100 ∧
      5 * (2 : ℝ) ^ (-(4 : ℝ) / 2) = 5 / 4 ∧ (1 : ℝ) < 5 / 4) ∧
    ((1 - (2 : ℝ) ^ (-(5 : ℝ))) / 2 = 31 / 64 ∧ (31 / 64 : ℝ) < 49 / 100) ∧
    ((49 : ℝ) / 100 < (1 - (2 : ℝ) ^ (-(6 : ℝ))) / 2 ∧
      5 * (2 : ℝ) ^ (-(7 : ℝ) / 2) < (2 : ℝ) ^ (-(7 : ℝ) / 8)) := by
  have h1 : ((1 - (2 : ℝ) ^ (-(4 : ℝ))) / 2 = 15 / 32 ∧ (15 / 32 : ℝ) < 49 / 100 ∧
      5 * (2 : ℝ) ^ (-(4 : ℝ) / 2) = 5 / 4 ∧ (1 : ℝ) < 5 / 4) := by
    rw [show (-(4 : ℝ)) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast,
      show (-(4 : ℕ) : ℝ) / 2 = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]
    norm_num
  have h2 : ((1 - (2 : ℝ) ^ (-(5 : ℝ))) / 2 = 31 / 64 ∧ (31 / 64 : ℝ) < 49 / 100) := by
    rw [show (-(5 : ℝ)) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]; norm_num
  have h3 : (49 : ℝ) / 100 < (1 - (2 : ℝ) ^ (-(6 : ℝ))) / 2 := by
    rw [show (-(6 : ℝ)) = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]; norm_num
  exact ⟨h1, h2, h3, hadamard_lam_lt_rpow_8 le_rfl⟩

end HadamardExpanderAndThm19Item2

/-! ## Section 3: Collision Distinguisher `F_{m,w,ℓ}` & Repaired `Theorem 1.10` (`[F-HOZALV25-1]`) -/

section CollisionDistinguisherAndThm110

/-- **`Definition 6.1` (`F_{m, w, ℓ}`):**
collision-avoidance distinguisher mapping `ℓ` pairs `(x^(k), y^(k)) ∈ {0, 1}^m × {0, 1}^m` to `1`
iff `∀ k ∈ Fin ℓ, h(x^(k)) ≠ h(y^(k))`. -/
def fFmwl {m w ℓ : ℕ} (h : Cube m → Fin w) (x : Fin ℓ → Cube m × Cube m) : ℝ :=
  if ∀ k : Fin ℓ, h (x k).1 ≠ h (x k).2 then 1 else 0

/-- Partition a binary word of length `2 ^ (k_m + 1 + k_ℓ)` into `2 ^ k_ℓ` pairs in
`Cube (2 ^ k_m) × Cube (2 ^ k_m)`. -/
def wordToPairs (k_m : ℕ) : (k_ℓ : ℕ) → Word (Fin 2) (k_m + 1 + k_ℓ) →
    Fin (2 ^ k_ℓ) → Cube (2 ^ k_m) × Cube (2 ^ k_m)
  | 0, x, _ => let p := (x : Word (Fin 2) k_m × Word (Fin 2) k_m); (wordToCube p.1, wordToCube p.2)
  | k_ℓ + 1, x, idx =>
    let p := (x : Word (Fin 2) (k_m + 1 + k_ℓ) × Word (Fin 2) (k_m + 1 + k_ℓ))
    if h : idx.1 < 2 ^ k_ℓ then wordToPairs k_m k_ℓ p.1 ⟨idx.1, h⟩
    else wordToPairs k_m k_ℓ p.2 ⟨idx.1 - 2 ^ k_ℓ, by
      have hp : 2 ^ (k_ℓ + 1) = 2 ^ k_ℓ + 2 ^ k_ℓ := by rw [pow_succ', two_mul]
      have := idx.2; omega⟩

/-- Equivalence `(Word (Fin 2) (k_m + 1 + k_ℓ)) ≃ (Fin (2 ^ k_ℓ) → Cube (2 ^ k_m) × Cube (2 ^ k_m))`
via `wordToPairs`. -/
noncomputable def wordToPairsEquiv (k_m : ℕ) :
    (k_ℓ : ℕ) → Word (Fin 2) (k_m + 1 + k_ℓ) ≃ (Fin (2 ^ k_ℓ) → Cube (2 ^ k_m) × Cube (2 ^ k_m))
  | 0 =>
    (Equiv.prodCongr (wordToCubeEquiv k_m) (wordToCubeEquiv k_m)).trans
      { toFun := fun p _ => p, invFun := fun f => f ⟨0, by decide⟩,
        left_inv := fun _ => rfl, right_inv := fun f => funext fun i => by fin_cases i; rfl }
  | k_ℓ + 1 =>
    let ih := wordToPairsEquiv k_m k_ℓ
    (Equiv.prodCongr ih ih).trans
      { toFun := fun p idx =>
          if h : idx.1 < 2 ^ k_ℓ then p.1 ⟨idx.1, h⟩
          else p.2 ⟨idx.1 - 2 ^ k_ℓ, by
            have hp : 2 ^ (k_ℓ + 1) = 2 ^ k_ℓ + 2 ^ k_ℓ := by rw [pow_succ', two_mul]
            have := idx.2; omega⟩
        invFun := fun f =>
          (fun idx => f ⟨idx.1, Nat.lt_of_lt_of_le idx.2 (by rw [pow_succ', two_mul]; exact Nat.le_add_right _ _)⟩,
           fun idx => f ⟨2 ^ k_ℓ + idx.1, by
            have hp : 2 ^ (k_ℓ + 1) = 2 ^ k_ℓ + 2 ^ k_ℓ := by rw [pow_succ', two_mul]
            have := idx.2; omega⟩)
        left_inv := fun p => Prod.ext (funext fun idx => by simp [idx.2]) (funext fun idx => by
          have hp : 2 ^ (k_ℓ + 1) = 2 ^ k_ℓ + 2 ^ k_ℓ := by rw [pow_succ', two_mul]
          have hidx := idx.2
          have hnot : ¬ (2 ^ k_ℓ + idx.1 < 2 ^ k_ℓ) := Nat.not_lt.mpr (Nat.le_add_right _ _)
          simp only [hnot, ↓reduceDIte]
          exact congrArg p.2 (Fin.ext (Nat.add_sub_cancel_left _ _)))
        right_inv := fun f => funext fun idx => by
          have hp : 2 ^ (k_ℓ + 1) = 2 ^ k_ℓ + 2 ^ k_ℓ := by rw [pow_succ', two_mul]
          have hidx := idx.2
          by_cases h : idx.1 < 2 ^ k_ℓ
          · simp [h]
          · simp only [h, ↓reduceDIte]
            exact congrArg f (Fin.ext (Nat.add_sub_cancel' (Nat.not_lt.mp h))) }

private theorem fFmwl_wordToPairs_succ {k_m k_ℓ w : ℕ} (h : Cube (2 ^ k_m) → Fin w)
    (x₁ x₂ : Word (Fin 2) (k_m + 1 + k_ℓ)) :
    fFmwl h (wordToPairs k_m (k_ℓ + 1) ((x₁, x₂) :
        Word (Fin 2) (k_m + 1 + k_ℓ) × Word (Fin 2) (k_m + 1 + k_ℓ))) =
      fFmwl h (wordToPairs k_m k_ℓ x₁) * fFmwl h (wordToPairs k_m k_ℓ x₂) := by
  unfold fFmwl
  have hiff : (∀ idx : Fin (2 ^ (k_ℓ + 1)),
      h (wordToPairs k_m (k_ℓ + 1) ((x₁, x₂) :
          Word (Fin 2) (k_m + 1 + k_ℓ) × Word (Fin 2) (k_m + 1 + k_ℓ)) idx).1 ≠
      h (wordToPairs k_m (k_ℓ + 1) ((x₁, x₂) :
          Word (Fin 2) (k_m + 1 + k_ℓ) × Word (Fin 2) (k_m + 1 + k_ℓ)) idx).2) ↔
      (∀ idx₁ : Fin (2 ^ k_ℓ), h (wordToPairs k_m k_ℓ x₁ idx₁).1 ≠
        h (wordToPairs k_m k_ℓ x₁ idx₁).2) ∧
      (∀ idx₂ : Fin (2 ^ k_ℓ), h (wordToPairs k_m k_ℓ x₂ idx₂).1 ≠
        h (wordToPairs k_m k_ℓ x₂ idx₂).2) := by
    have hp : 2 ^ (k_ℓ + 1) = 2 ^ k_ℓ + 2 ^ k_ℓ := by rw [pow_succ', two_mul]
    constructor
    · intro hall; refine ⟨fun idx₁ => ?_, fun idx₂ => ?_⟩
      · simpa [wordToPairs, idx₁.2] using hall ⟨idx₁.1, by omega⟩
      · have hnot : ¬ (2 ^ k_ℓ + idx₂.1 < 2 ^ k_ℓ) := by omega
        have heq : (2 ^ k_ℓ + idx₂.1) - 2 ^ k_ℓ = idx₂.1 := by omega
        simpa [wordToPairs, hnot, heq] using hall ⟨2 ^ k_ℓ + idx₂.1, by have := idx₂.2; omega⟩
    · rintro ⟨hL, hR⟩ idx
      change h (if hlt : idx.1 < 2 ^ k_ℓ then wordToPairs k_m k_ℓ x₁ ⟨idx.1, hlt⟩ else
          wordToPairs k_m k_ℓ x₂ _).1 ≠
        h (if hlt : idx.1 < 2 ^ k_ℓ then wordToPairs k_m k_ℓ x₁ ⟨idx.1, hlt⟩ else
          wordToPairs k_m k_ℓ x₂ _).2
      split_ifs with hlt; exact hL ⟨idx.1, hlt⟩; exact hR _
  by_cases h1 : ∀ idx : Fin (2 ^ (k_ℓ + 1)),
      h (wordToPairs k_m (k_ℓ + 1) ((x₁, x₂) :
          Word (Fin 2) (k_m + 1 + k_ℓ) × Word (Fin 2) (k_m + 1 + k_ℓ)) idx).1 ≠
      h (wordToPairs k_m (k_ℓ + 1) ((x₁, x₂) :
          Word (Fin 2) (k_m + 1 + k_ℓ) × Word (Fin 2) (k_m + 1 + k_ℓ)) idx).2
  · obtain ⟨hL, hR⟩ := hiff.mp h1; simp [h1, hL, hR]
  · by_cases hL : ∀ idx₁ : Fin (2 ^ k_ℓ),
        h (wordToPairs k_m k_ℓ x₁ idx₁).1 ≠ h (wordToPairs k_m k_ℓ x₁ idx₁).2
    · have hR : ¬ ∀ idx₂ : Fin (2 ^ k_ℓ),
          h (wordToPairs k_m k_ℓ x₂ idx₂).1 ≠ h (wordToPairs k_m k_ℓ x₂ idx₂).2 :=
        fun hR => h1 (hiff.mpr ⟨hL, hR⟩)
      simp [h1, hL, hR]
    · simp [h1, hL]

private theorem lemma6_2_rec {k_m w L : ℕ} (h : Cube (2 ^ k_m) → Fin w)
    (T : INWGraphTower 2 L) {lam : ℝ} (hlam0 : 0 ≤ lam) (hT : SatisfiesConstraint T (fun _ => lam)) :
    ∀ (k_ℓ : ℕ) (hk : k_m + 1 + k_ℓ ≤ L),
      avg (fun z : Seed (Fin 2) (extLab L T.deg) (k_m + 1 + k_ℓ) =>
        fFmwl h (wordToPairs k_m k_ℓ (T.genAt (k_m + 1 + k_ℓ) hk z))) ≤
        (1 - 1 / (w : ℝ)) ^ (2 ^ k_ℓ) +
          lam * ((w : ℝ) * ((2 ^ k_ℓ : ℕ) : ℝ) + ((2 ^ k_ℓ : ℕ) : ℝ) - 1)
  | 0, hk => by
    have hnw : Nonempty (Fin w) := ⟨h 0⟩
    have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (Fintype.card_pos (α := Fin w)).trans_eq (Fintype.card_fin w)
    have hkm_lt : k_m < L := by omega
    have hns : Nonempty (Seed (Fin 2) (extLab L T.deg) k_m) :=
      @Seed.instNonempty (Fin 2) _ inferInstance (extLabNonempty T.deg_pos) k_m
    have hnl : Nonempty (Fin (T.deg ⟨k_m, hkm_lt⟩)) := ⟨⟨0, T.deg_pos ⟨k_m, hkm_lt⟩⟩⟩
    have hsum_fn : ∀ z : Seed (Fin 2) (extLab L T.deg) (k_m + 1),
        fFmwl h (wordToPairs k_m 0 (T.genAt (k_m + 1) hk z)) =
        ∑ u : Fin w, (if h (wordToCube (T.genAt k_m hkm_lt.le z.1)) = u then (1 : ℝ) else 0) *
          (if h (wordToCube (T.genAt k_m hkm_lt.le
            ((T.graph ⟨k_m, hkm_lt⟩).nbr z.1 (extLabEquiv T.deg ⟨k_m, hkm_lt⟩ z.2)))) ≠ u
            then (1 : ℝ) else 0) := by
      intro z
      let x := wordToCube (T.genAt k_m hkm_lt.le z.1)
      let y := wordToCube (T.genAt k_m hkm_lt.le
        ((T.graph ⟨k_m, hkm_lt⟩).nbr z.1 (extLabEquiv T.deg ⟨k_m, hkm_lt⟩ z.2)))
      have hterm : ∀ u : Fin w,
          (if h x = u then (1 : ℝ) else 0) * (if h y ≠ u then (1 : ℝ) else 0) =
          if u = h x then (if h x ≠ h y then (1 : ℝ) else 0) else 0 := fun u => by split_ifs <;> simp_all
      rw [Finset.sum_congr rfl fun u _ => hterm u, Finset.sum_ite_eq' Finset.univ (h x)]
      simp only [Finset.mem_univ, ↓reduceIte]; unfold fFmwl
      have hiff : (∀ k : Fin 1, h (wordToPairs k_m 0 (T.genAt (k_m + 1) hk z) k).1 ≠
          h (wordToPairs k_m 0 (T.genAt (k_m + 1) hk z) k).2) ↔ h x ≠ h y :=
        ⟨fun hall => hall ⟨0, by decide⟩, fun hne k => by fin_cases k; exact hne⟩
      by_cases ha : ∀ k : Fin 1, h (wordToPairs k_m 0 (T.genAt (k_m + 1) hk z) k).1 ≠
          h (wordToPairs k_m 0 (T.genAt (k_m + 1) hk z) k).2
      · have hb : h x ≠ h y := hiff.mp ha; simp [ha, hb]
      · have hb : ¬ (h x ≠ h y) := fun hb => ha (hiff.mpr hb); simp [ha, hb]
    simp_rw [hsum_fn]; rw [avg_sum]
    let p : Fin w → ℝ := fun u => avg (fun z₁ : Seed (Fin 2) (extLab L T.deg) k_m =>
      if h (wordToCube (T.genAt k_m hkm_lt.le z₁)) = u then (1 : ℝ) else 0)
    have hmix_u : ∀ u : Fin w,
        avg (fun z : Seed (Fin 2) (extLab L T.deg) (k_m + 1) =>
          (if h (wordToCube (T.genAt k_m hkm_lt.le z.1)) = u then (1 : ℝ) else 0) *
          (if h (wordToCube (T.genAt k_m hkm_lt.le
            ((T.graph ⟨k_m, hkm_lt⟩).nbr z.1 (extLabEquiv T.deg ⟨k_m, hkm_lt⟩ z.2)))) ≠ u
            then (1 : ℝ) else 0)) ≤ p u * (1 - p u) + lam := by
      intro u
      let f_u : Seed (Fin 2) (extLab L T.deg) k_m → ℝ :=
        fun z₁ => if h (wordToCube (T.genAt k_m hkm_lt.le z₁)) = u then 1 else 0
      let g_u : Seed (Fin 2) (extLab L T.deg) k_m → ℝ :=
        fun z₁ => if h (wordToCube (T.genAt k_m hkm_lt.le z₁)) ≠ u then 1 else 0
      have heqv : avg (fun z : Seed (Fin 2) (extLab L T.deg) (k_m + 1) =>
            f_u z.1 * g_u ((T.graph ⟨k_m, hkm_lt⟩).nbr z.1 (extLabEquiv T.deg ⟨k_m, hkm_lt⟩ z.2))) =
          avg (fun z₁ => avg (fun e' : Fin (T.deg ⟨k_m, hkm_lt⟩) =>
            f_u z₁ * g_u ((T.graph ⟨k_m, hkm_lt⟩).nbr z₁ e'))) := by
        change avg (fun z : Seed (Fin 2) (extLab L T.deg) k_m × extLab L T.deg k_m =>
            f_u z.1 * g_u ((T.graph ⟨k_m, hkm_lt⟩).nbr z.1 (extLabEquiv T.deg ⟨k_m, hkm_lt⟩ z.2))) = _
        rw [avg_prod]; exact congrArg avg (funext fun z₁ => avg_equiv (extLabEquiv T.deg ⟨k_m, hkm_lt⟩)
          (fun e' => f_u z₁ * g_u ((T.graph ⟨k_m, hkm_lt⟩).nbr z₁ e')))
      rw [heqv]
      have hmix := expander_mixing_lemma (hT ⟨k_m, hkm_lt⟩).2 f_u g_u
      have hg_avg : avg g_u = 1 - p u := by
        have hfn : g_u = fun z₁ => 1 - f_u z₁ := funext fun z₁ => by dsimp only [f_u, g_u]; split_ifs <;> simp_all
        rw [hfn, avg_sub, avg_const]
      have hf2 : Real.sqrt (avg (fun z₁ => f_u z₁ ^ 2)) ≤ 1 := by
        rw [Real.sqrt_le_one]
        exact (avg_mono fun z₁ => by dsimp only [f_u]; split_ifs <;> norm_num).trans (avg_const 1).le
      have hg2 : Real.sqrt (avg (fun z₁ => g_u z₁ ^ 2)) ≤ 1 := by
        rw [Real.sqrt_le_one]
        exact (avg_mono fun z₁ => by dsimp only [g_u]; split_ifs <;> norm_num).trans (avg_const 1).le
      have hprod_le : lam * Real.sqrt (avg (fun z₁ => f_u z₁ ^ 2)) *
          Real.sqrt (avg (fun z₁ => g_u z₁ ^ 2)) ≤ lam := by
        calc lam * Real.sqrt (avg (fun z₁ => f_u z₁ ^ 2)) * Real.sqrt (avg (fun z₁ => g_u z₁ ^ 2))
            ≤ lam * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hf2 hlam0) hg2 (Real.sqrt_nonneg _) (by positivity)
          _ = lam := by ring
      have h1 := (le_abs_self _).trans hmix; rw [hg_avg] at h1
      change avg (fun z₁ => avg (fun e' => f_u z₁ * g_u ((T.graph ⟨k_m, hkm_lt⟩).nbr z₁ e'))) ≤
        p u * (1 - p u) + lam
      linarith
    have hsum_p1 : ∑ u : Fin w, p u = 1 := by
      dsimp only [p]; rw [← avg_sum]
      have h1 : (fun z₁ : Seed (Fin 2) (extLab L T.deg) k_m =>
          ∑ u : Fin w, if h (wordToCube (T.genAt k_m hkm_lt.le z₁)) = u then (1 : ℝ) else 0) = fun _ => 1 :=
        funext fun z₁ => by simp
      rw [h1, avg_const]
    have hcs_w : 1 / (w : ℝ) ≤ ∑ u : Fin w, p u ^ 2 := by
      have h1 := finset_sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (Fin w)) p
      rw [hsum_p1, one_pow, Finset.card_univ, Fintype.card_fin] at h1
      rwa [div_le_iff₀ hw_pos, mul_comm]
    calc ∑ u : Fin w, avg _
        ≤ ∑ u : Fin w, (p u * (1 - p u) + lam) := Finset.sum_le_sum fun u _ => hmix_u u
      _ = (∑ u : Fin w, p u) - (∑ u : Fin w, p u ^ 2) + (w : ℝ) * lam := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hsub : ∑ u : Fin w, p u * (1 - p u) = (∑ u : Fin w, p u) - ∑ u : Fin w, p u ^ 2 := by
            simp_rw [mul_sub, mul_one, ← sq, Finset.sum_sub_distrib]
          linarith
      _ ≤ 1 - 1 / (w : ℝ) + (w : ℝ) * lam := by linarith
      _ = (1 - 1 / (w : ℝ)) ^ (2 ^ 0) + lam * ((w : ℝ) * ((2 ^ 0 : ℕ) : ℝ) + ((2 ^ 0 : ℕ) : ℝ) - 1) := by
          simp; ring
  | k_ℓ + 1, hk => by
    have hk_lt : k_m + 1 + k_ℓ < L := by omega
    have hnw : Nonempty (Fin w) := ⟨h 0⟩
    have hw_ge1 : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast (Fintype.card_pos (α := Fin w)).trans_eq (Fintype.card_fin w)
    have hns : Nonempty (Seed (Fin 2) (extLab L T.deg) (k_m + 1 + k_ℓ)) :=
      @Seed.instNonempty (Fin 2) _ inferInstance (extLabNonempty T.deg_pos) (k_m + 1 + k_ℓ)
    have hnl : Nonempty (Fin (T.deg ⟨k_m + 1 + k_ℓ, hk_lt⟩)) := ⟨⟨0, T.deg_pos ⟨k_m + 1 + k_ℓ, hk_lt⟩⟩⟩
    let f_half : Seed (Fin 2) (extLab L T.deg) (k_m + 1 + k_ℓ) → ℝ := fun z₁ =>
      fFmwl h (wordToPairs k_m k_ℓ (T.genAt (k_m + 1 + k_ℓ) hk_lt.le z₁))
    have hsplit_p : avg (fun z : Seed (Fin 2) (extLab L T.deg) (k_m + 1 + (k_ℓ + 1)) =>
          fFmwl h (wordToPairs k_m (k_ℓ + 1) (T.genAt (k_m + 1 + (k_ℓ + 1)) hk z))) =
        avg (fun p : Seed (Fin 2) (extLab L T.deg) (k_m + 1 + k_ℓ) × extLab L T.deg (k_m + 1 + k_ℓ) =>
          f_half p.1 * f_half ((T.graph ⟨k_m + 1 + k_ℓ, hk_lt⟩).nbr p.1
            (extLabEquiv T.deg ⟨k_m + 1 + k_ℓ, hk_lt⟩ p.2))) :=
      congrArg avg (funext fun p => fFmwl_wordToPairs_succ h _ _)
    have heqv : avg (fun z : Seed (Fin 2) (extLab L T.deg) (k_m + 1 + (k_ℓ + 1)) =>
          fFmwl h (wordToPairs k_m (k_ℓ + 1) (T.genAt (k_m + 1 + (k_ℓ + 1)) hk z))) =
        avg (fun z₁ => avg (fun e' : Fin (T.deg ⟨k_m + 1 + k_ℓ, hk_lt⟩) =>
          f_half z₁ * f_half ((T.graph ⟨k_m + 1 + k_ℓ, hk_lt⟩).nbr z₁ e'))) := by
      rw [hsplit_p, avg_prod]
      exact congrArg avg (funext fun z₁ => avg_equiv (extLabEquiv T.deg ⟨k_m + 1 + k_ℓ, hk_lt⟩)
        (fun e' => f_half z₁ * f_half ((T.graph ⟨k_m + 1 + k_ℓ, hk_lt⟩).nbr z₁ e')))
    rw [heqv]
    have hmix := expander_mixing_lemma (hT ⟨k_m + 1 + k_ℓ, hk_lt⟩).2 f_half f_half
    have hf2 : Real.sqrt (avg (fun z₁ => f_half z₁ ^ 2)) ≤ 1 := by
      rw [Real.sqrt_le_one]
      exact (avg_mono fun z₁ => by unfold f_half fFmwl; split_ifs <;> norm_num).trans (avg_const 1).le
    have hsq_le : lam * Real.sqrt (avg (fun z₁ => f_half z₁ ^ 2)) *
        Real.sqrt (avg (fun z₁ => f_half z₁ ^ 2)) ≤ lam := by
      calc lam * Real.sqrt (avg (fun z₁ => f_half z₁ ^ 2)) * Real.sqrt (avg (fun z₁ => f_half z₁ ^ 2))
          ≤ lam * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hf2 hlam0) hf2 (Real.sqrt_nonneg _) (by positivity)
        _ = lam := by ring
    have hmix_bd : avg (fun z₁ => avg (fun e' => f_half z₁ * f_half ((T.graph ⟨k_m + 1 + k_ℓ, hk_lt⟩).nbr z₁ e'))) ≤
        avg f_half * avg f_half + lam := by linarith [(le_abs_self _).trans hmix]
    have ih := lemma6_2_rec h T hlam0 hT k_ℓ hk_lt.le
    have hf_bounds : 0 ≤ avg f_half ∧ avg f_half ≤ 1 :=
      ⟨avg_nonneg fun z₁ => by unfold f_half fFmwl; split_ifs <;> norm_num,
       (avg_mono fun z₁ => by unfold f_half fFmwl; split_ifs <;> norm_num).trans (avg_const 1).le⟩
    let p_half : ℝ := (1 - 1 / (w : ℝ)) ^ (2 ^ k_ℓ)
    let eps : ℝ := lam * ((w : ℝ) * ((2 ^ k_ℓ : ℕ) : ℝ) + ((2 ^ k_ℓ : ℕ) : ℝ) - 1)
    have hp_nn : 0 ≤ p_half := pow_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ hw_ge1 (by positivity : (0 : ℝ) ≤ w))) _
    have hk_ge1 : (1 : ℝ) ≤ ((2 ^ k_ℓ : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
    have heps_nn : 0 ≤ eps := mul_nonneg hlam0 (by nlinarith [hw_ge1, hk_ge1])
    have hprod_le : avg f_half * avg f_half ≤ p_half ^ 2 + 2 * eps := by
      by_cases h1 : p_half + eps ≤ 1
      · have hsq : avg f_half * avg f_half ≤ (p_half + eps) * (p_half + eps) :=
          mul_le_mul ih ih hf_bounds.1 (by linarith)
        have h3 : eps * (p_half + eps) ≤ eps * 1 := mul_le_mul_of_nonneg_left h1 heps_nn
        nlinarith [mul_le_mul_of_nonneg_left (show eps ≤ eps by rfl) hp_nn, show p_half ≤ 1 by linarith]
      · push Not at h1
        have hprod1 : avg f_half * avg f_half ≤ (p_half + eps) * 1 :=
          mul_le_mul ih hf_bounds.2 hf_bounds.1 (by linarith)
        nlinarith [sq_nonneg p_half, mul_le_mul_of_nonneg_left h1.le hp_nn]
    have hp2 : p_half ^ 2 = (1 - 1 / (w : ℝ)) ^ (2 ^ (k_ℓ + 1)) := by
      dsimp only [p_half]
      rw [← pow_mul, show 2 ^ k_ℓ * 2 = 2 ^ (k_ℓ + 1) by rw [pow_succ', two_mul]; ring]
    have h2eps : 2 * eps + lam =
        lam * ((w : ℝ) * ((2 ^ (k_ℓ + 1) : ℕ) : ℝ) + ((2 ^ (k_ℓ + 1) : ℕ) : ℝ) - 1) := by
      dsimp only [eps]; rw [pow_succ', two_mul]; push_cast; ring
    linarith

/-- **`Lemma 6.2` (`Hoza–Lv '25`, Expected `F_{m,w,ℓ}` Value Under `INW(λ)`):**
for `m = 2 ^ k_m`, `ℓ = 2 ^ k_ℓ`, `0 ≤ λ`, and any `T ∈ INW(λ)` (`L = k_m + 1 + k_ℓ`),
`𝔼_{z}[f(T(z))] ≤ (1 - 1 / w)^ℓ + λ * (w * ℓ + ℓ - 1)`. -/
theorem hozaLv25_lemma6_2 {k_m w k_ℓ : ℕ} (h : Cube (2 ^ k_m) → Fin w)
    (T : INWGraphTower 2 (k_m + 1 + k_ℓ)) {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hT : SatisfiesConstraint T (fun _ => lam)) :
    avg (fun z : Seed (Fin 2) (extLab (k_m + 1 + k_ℓ) T.deg) (k_m + 1 + k_ℓ) =>
      fFmwl h (wordToPairs k_m k_ℓ (T.gen z))) ≤
      (1 - 1 / (w : ℝ)) ^ (2 ^ k_ℓ) +
        lam * ((w : ℝ) * ((2 ^ k_ℓ : ℕ) : ℝ) + ((2 ^ k_ℓ : ℕ) : ℝ) - 1) :=
  lemma6_2_rec h T hlam0 hT k_ℓ le_rfl

private theorem prob_single_generator_bad_bias {n s : ℕ} (hs : 1 ≤ s) {δ : ℝ} (hδ : 0 < δ)
    (a : Cube n) (ha : a ≠ 0) :
    avg (fun g : Cube s → Cube n => if δ < |bias g a| then (1 : ℝ) else 0) ≤
      2 * Real.exp (- (δ ^ 2) * ((2 ^ (s - 1) : ℕ) : ℝ)) := by
  let eS : Cube s ≃ Fin (2 ^ s) := (Fintype.equivFin (Cube s)).trans (finCongr (card_cube (m := s)))
  let eF : (Cube s → Cube n) ≃ (Fin (2 ^ s) → Cube n) := Equiv.piCongrLeft' (fun _ => Cube n) eS
  have heqv_bias : ∀ g : Cube s → Cube n, bias g a = avg (fun k : Fin (2 ^ s) => chi a ((eF g) k)) :=
    fun g => by
      unfold bias
      simpa [eF] using avg_equiv eS (fun k : Fin (2 ^ s) => chi a ((eF g) k))
  rw [← avg_equiv eF.symm (fun g => if δ < |bias g a| then (1 : ℝ) else 0)]
  have hclean : (fun h : Fin (2 ^ s) → Cube n => if δ < |bias (eF.symm h) a| then (1 : ℝ) else 0) =
      fun h => if δ < |avg (fun k : Fin (2 ^ s) => chi a (h k))| then (1 : ℝ) else 0 :=
    funext fun h => by have hb := heqv_bias (eF.symm h); rw [Equiv.apply_symm_apply] at hb; rw [hb]
  rw [hclean]
  have hone_tail : ∀ Y : Cube n → ℝ, (∀ y, Y y = 1 ∨ Y y = -1) → avg Y = 0 →
      avg (fun h : Fin (2 ^ s) → Cube n => if δ < avg (fun k : Fin (2 ^ s) => Y (h k)) then (1 : ℝ) else 0) ≤
        Real.exp (- (δ ^ 2) * ((2 ^ (s - 1) : ℕ) : ℝ)) := by
    intro Y hY_pm hY_avg
    let X : Cube n → ℝ := fun y => (Y y + 1) / 2
    have hX : ∀ y, 0 ≤ X y ∧ X y ≤ 1 := fun y => by
      rcases hY_pm y with h | h <;> dsimp only [X] <;> rw [h] <;> norm_num
    have hX_avg : avg X = 1 / 2 := by
      have hfn : X = fun y => (1 / 2 : ℝ) * Y y + 1 / 2 := funext fun y => by dsimp only [X]; ring
      rw [hfn, avg_add, avg_const_mul, hY_avg, avg_const]; ring
    have hpt : ∀ h : Fin (2 ^ s) → Cube n,
        (if δ < avg (fun k => Y (h k)) then (1 : ℝ) else 0) ≤
        Real.exp (- (δ ^ 2) * ((2 ^ s : ℕ) : ℝ)) *
          ∏ k : Fin (2 ^ s), Real.exp (2 * δ * (X (h k) - 1 / 2)) := fun h => by
      rw [← Real.exp_sum, ← Real.exp_add]
      split_ifs with hgt
      · refine Real.one_le_exp ?_
        have hY_eq : ∀ k, Y (h k) = 2 * (X (h k) - 1 / 2) := fun k => by dsimp only [X]; ring
        have hsum_gt : δ * ((2 ^ s : ℕ) : ℝ) < ∑ k : Fin (2 ^ s), Y (h k) := by
          unfold avg at hgt; rw [Fintype.card_fin] at hgt; exact (lt_div_iff₀ (by positivity)).mp hgt
        simp_rw [hY_eq, ← Finset.mul_sum] at hsum_gt
        rw [← Finset.mul_sum]
        nlinarith [mul_lt_mul_of_pos_left (by linarith : δ * ((2 ^ s : ℕ) : ℝ) / 2 <
          ∑ k : Fin (2 ^ s), (X (h k) - 1 / 2)) (by positivity : 0 < 2 * δ)]
      · exact (Real.exp_pos _).le
    have hprod_avg : avg (fun h : Fin (2 ^ s) → Cube n =>
          Real.exp (- (δ ^ 2) * ((2 ^ s : ℕ) : ℝ)) *
            ∏ k : Fin (2 ^ s), Real.exp (2 * δ * (X (h k) - 1 / 2))) ≤
        Real.exp (- (δ ^ 2) * ((2 ^ (s - 1) : ℕ) : ℝ)) := by
      rw [avg_const_mul, avg_fin_pi_prod (2 ^ s) (fun _ y => Real.exp (2 * δ * (X y - 1 / 2)))]
      have hmgf : ∀ _k : Fin (2 ^ s), avg (fun y : Cube n => Real.exp (2 * δ * (X y - 1 / 2))) ≤
            Real.exp ((2 * δ) ^ 2 / 8) := fun _ => by simpa only [hX_avg] using hoeffding_cgf_le hX (2 * δ)
      have hprod_le : (∏ _k : Fin (2 ^ s), avg (fun y : Cube n => Real.exp (2 * δ * (X y - 1 / 2)))) ≤
          Real.exp (((2 ^ s : ℕ) : ℝ) * (δ ^ 2 / 2)) := by
        calc ∏ _k : Fin (2 ^ s), avg _
            ≤ ∏ _k : Fin (2 ^ s), Real.exp ((2 * δ) ^ 2 / 8) :=
              Finset.prod_le_prod₀ (fun _ _ => avg_nonneg fun _ => (Real.exp_pos _).le) fun k _ => hmgf k
          _ = Real.exp ((2 * δ) ^ 2 / 8) ^ (2 ^ s) := by rw [Finset.prod_const, Finset.card_fin]
          _ = Real.exp (((2 ^ s : ℕ) : ℝ) * (δ ^ 2 / 2)) := by rw [← Real.exp_nat_mul]; ring_nf
      have heq_exp : - (δ ^ 2) * ((2 ^ s : ℕ) : ℝ) + ((2 ^ s : ℕ) : ℝ) * (δ ^ 2 / 2) =
          - (δ ^ 2) * ((2 ^ (s - 1) : ℕ) : ℝ) := by
        have hp2 : 2 ^ s = 2 * 2 ^ (s - 1) := by
          conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ, mul_comm]
        rw [hp2]; push_cast; ring
      calc Real.exp (- (δ ^ 2) * ((2 ^ s : ℕ) : ℝ)) * ∏ k : Fin (2 ^ s), avg _
          ≤ Real.exp (- (δ ^ 2) * ((2 ^ s : ℕ) : ℝ)) *
              Real.exp (((2 ^ s : ℕ) : ℝ) * (δ ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le
        _ = Real.exp (- (δ ^ 2) * ((2 ^ (s - 1) : ℕ) : ℝ)) := by rw [← Real.exp_add, heq_exp]
    exact (avg_mono hpt).trans hprod_avg
  have hplus := hone_tail (chi a) (fun y => chi_pm a y)
    (by unfold avg; rw [sum_chi, ite_eq_right_iff.mpr fun h => absurd h ha, zero_div])
  have hminus := hone_tail (fun y => - chi a y) (fun y => by
    rcases chi_pm a y with h | h <;> [right; left] <;> linarith)
    (by unfold avg; simp_rw [Finset.sum_neg_distrib, sum_chi, ite_eq_right_iff.mpr fun h => absurd h ha]; norm_num)
  have hsplit : avg (fun h : Fin (2 ^ s) → Cube n =>
        if δ < |avg (fun k => chi a (h k))| then (1 : ℝ) else 0) ≤
      avg (fun h : Fin (2 ^ s) → Cube n => if δ < avg (fun k => chi a (h k)) then (1 : ℝ) else 0) +
      avg (fun h : Fin (2 ^ s) → Cube n => if δ < avg (fun k => - chi a (h k)) then (1 : ℝ) else 0) := by
    rw [← avg_add]; refine avg_mono fun h => ?_
    have hneg_avg : avg (fun k => - chi a (h k)) = - avg (fun k => chi a (h k)) := by
      unfold avg; rw [Finset.sum_neg_distrib, neg_div]
    rw [hneg_avg]
    by_cases hgt : δ < |avg (fun k => chi a (h k))|
    · simp only [hgt, ↓reduceIte]
      rcases abs_cases (avg (fun k => chi a (h k))) with ⟨h1, _⟩ | ⟨h1, _⟩
      · have hpos : δ < avg (fun k => chi a (h k)) := by linarith
        simp only [hpos, ↓reduceIte]; linarith [show (0 : ℝ) ≤ if δ < - avg (fun k => chi a (h k))
          then 1 else 0 by split_ifs <;> norm_num]
      · have hneg' : δ < - avg (fun k => chi a (h k)) := by linarith
        simp only [hneg', ↓reduceIte]; linarith [show (0 : ℝ) ≤ if δ < avg (fun k => chi a (h k))
          then 1 else 0 by split_ifs <;> norm_num]
    · simp only [hgt, ↓reduceIte]; positivity
  linarith

private theorem prob_xor_sum_eq_inv_two_pow {t s n : ℕ} (x y : Fin t → Cube s) (hxy : x ≠ y) :
    avg (fun G : Fin t → Cube s → Cube n =>
      if (∑ i : Fin t, G i (x i)) = (∑ i : Fin t, G i (y i)) then (1 : ℝ) else 0) =
      1 / ((2 ^ n : ℕ) : ℝ) := by
  have hex : ∃ i₀ : Fin t, x i₀ ≠ y i₀ := by by_contra h; push Not at h; exact hxy (funext h)
  obtain ⟨i₀, hi₀⟩ := hex
  let restType := { p : Fin t × Cube s // p ≠ (i₀, x i₀) }
  let e : (Fin t → Cube s → Cube n) ≃ Cube n × (restType → Cube n) :=
    { toFun := fun G => (G i₀ (x i₀), fun p => G p.1.1 p.1.2)
      invFun := fun q i u => if h : (i, u) = (i₀, x i₀) then q.1 else q.2 ⟨(i, u), h⟩
      left_inv := fun G => funext fun i => funext fun u => by
        dsimp only; split_ifs with h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rfl; rfl
      right_inv := fun q => Prod.ext (by simp) (funext fun p => by simp [p.2]) }
  rw [← avg_equiv e.symm, avg_prod, avg_comm]
  have hinner : ∀ r : restType → Cube n,
      avg (fun u : Cube n =>
        if (∑ i : Fin t, e.symm (u, r) i (x i)) = (∑ i : Fin t, e.symm (u, r) i (y i))
        then (1 : ℝ) else 0) = 1 / ((2 ^ n : ℕ) : ℝ) := fun r => by
    let Sx : Cube n := ∑ i : Fin t, if h : i = i₀ then 0 else r ⟨(i, x i), fun hh =>
      h (Prod.mk.inj hh).1⟩
    let Sy : Cube n := ∑ i : Fin t, r ⟨(i, y i), fun h => by
      obtain ⟨rfl, hy⟩ := Prod.mk.inj h; exact hi₀ hy.symm⟩
    have hrew : ∀ u : Cube n,
        ((∑ i : Fin t, e.symm (u, r) i (x i)) = (∑ i : Fin t, e.symm (u, r) i (y i))) ↔
        u = Sx + Sy := fun u => by
      have hx_sum : ∑ i : Fin t, e.symm (u, r) i (x i) = u + Sx := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
        refine congrArg₂ (· + ·) (by simp [e]) ?_
        have hSx : Sx = ∑ i ∈ Finset.univ.erase i₀,
            (if h : i = i₀ then (0 : Cube n) else r ⟨(i, x i), fun hh => h (Prod.mk.inj hh).1⟩) := by
          dsimp only [Sx]
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
          simp
        rw [hSx]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne_i : i ≠ i₀ := Finset.ne_of_mem_erase hi
        simp [e, hne_i]
      have hy_sum : ∑ i : Fin t, e.symm (u, r) i (y i) = Sy :=
        Finset.sum_congr rfl fun i _ => by
          have hne : (i, y i) ≠ (i₀, x i₀) := fun h => by obtain ⟨rfl, hy⟩ := Prod.mk.inj h; exact hi₀ hy.symm
          change (if h : (i, y i) = (i₀, x i₀) then u else r ⟨(i, y i), h⟩) = r ⟨(i, y i), hne⟩
          simp only [hne, ↓reduceDIte]
      rw [hx_sum, hy_sum]
      exact ⟨fun h => by
          calc u = (u + Sx) + Sx := by rw [add_assoc, cube_add_self, add_zero]
            _ = Sy + Sx := congrArg (· + Sx) h
            _ = Sx + Sy := add_comm _ _,
        fun h => by rw [h, add_comm Sx Sy, add_assoc, cube_add_self, add_zero]⟩
    have hpt : (fun u : Cube n =>
        if (∑ i : Fin t, e.symm (u, r) i (x i)) = (∑ i : Fin t, e.symm (u, r) i (y i))
        then (1 : ℝ) else 0) = fun u => if u = Sx + Sy then 1 else 0 :=
      funext fun u => if_congr (hrew u) rfl rfl
    rw [hpt, avg, Finset.sum_ite_eq' Finset.univ (Sx + Sy), card_cube]; simp [one_div]
  simp_rw [hinner, avg_const]

/-- Core probabilistic-method existence lemma for an injective sum of `t` `δ`-biased generators
`G : Fin t → Cube s → Cube n`, whenever `1 ≤ s`, `1 ≤ t`, `1 ≤ n`, and
`(2 : ℝ) ^ (2 * s * t) / 2 ^ n + 2 * t * 2 ^ n * Real.exp (-δ^2 * 2 ^ (s - 1)) < 1`. -/
theorem exists_injective_xor_small_bias_of_bound {n s t : ℕ} (_hn : 1 ≤ n) (hs : 1 ≤ s) (_ht : 1 ≤ t)
    {δ : ℝ} (hδ0 : 0 < δ)
    (hsum_lt : ((2 ^ (2 * s * t) : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) +
      2 * (t : ℝ) * ((2 ^ n : ℕ) : ℝ) * Real.exp (- (δ ^ 2) * ((2 ^ (s - 1) : ℕ) : ℝ)) < 1) :
    ∃ G : Fin t → Cube s → Cube n,
      (∀ i : Fin t, ∀ a : Cube n, a ≠ 0 → |bias (G i) a| ≤ δ) ∧
      Function.Injective (fun x : Fin t → Cube s => ∑ i : Fin t, G i (x i)) := by
  let badBias : (Fin t → Cube s → Cube n) → ℝ := fun G =>
    ∑ i : Fin t, ∑ a ∈ Finset.univ.erase (0 : Cube n), if δ < |bias (G i) a| then (1 : ℝ) else 0
  let badCol : (Fin t → Cube s → Cube n) → ℝ := fun G =>
    ∑ p ∈ Finset.univ.filter (fun p : (Fin t → Cube s) × (Fin t → Cube s) => p.1 ≠ p.2),
      if (∑ i : Fin t, G i (p.1 i)) = (∑ i : Fin t, G i (p.2 i)) then (1 : ℝ) else 0
  have hbias_avg : avg badBias ≤
      2 * (t : ℝ) * ((2 ^ n : ℕ) : ℝ) * Real.exp (- (δ ^ 2) * ((2 ^ (s - 1) : ℕ) : ℝ)) := by
    unfold badBias; rw [avg_sum]
    have hterm : ∀ i : Fin t,
        avg (fun G : Fin t → Cube s → Cube n =>
          ∑ a ∈ Finset.univ.erase (0 : Cube n), if δ < |bias (G i) a| then (1 : ℝ) else 0) ≤
        2 * ((2 ^ n : ℕ) : ℝ) * Real.exp (- (δ ^ 2) * ((2 ^ (s - 1) : ℕ) : ℝ)) := fun i => by
      rw [avg_sum]
      have ha_bd : ∀ a ∈ Finset.univ.erase (0 : Cube n),
          avg (fun G : Fin t → Cube s → Cube n => if δ < |bias (G i) a| then (1 : ℝ) else 0) ≤
            2 * Real.exp (- (δ ^ 2) * ((2 ^ (s - 1) : ℕ) : ℝ)) := fun a ha => by
        let eI : (Fin t → Cube s → Cube n) ≃
            (Cube s → Cube n) × ({ j : Fin t // j ≠ i } → Cube s → Cube n) :=
          { toFun := fun G => (G i, fun j => G j.1)
            invFun := fun p j => if h : j = i then p.1 else p.2 ⟨j, h⟩
            left_inv := fun G => funext fun j => by dsimp only; split_ifs with h <;> simp [h]
            right_inv := fun p => Prod.ext (by simp) (funext fun j => by simp [j.2]) }
        rw [← avg_equiv eI.symm (fun G : Fin t → Cube s → Cube n =>
          if δ < |bias (G i) a| then (1 : ℝ) else 0), avg_prod]
        have hconst_i : ∀ r : { j : Fin t // j ≠ i } → Cube s → Cube n,
            avg (fun g : Cube s → Cube n =>
              if δ < |bias (eI.symm (g, r) i) a| then (1 : ℝ) else 0) =
            avg (fun g : Cube s → Cube n => if δ < |bias g a| then (1 : ℝ) else 0) :=
          fun _ => by dsimp only [eI]; simp
        rw [avg_comm]; simp_rw [hconst_i, avg_const]
        exact prob_single_generator_bad_bias hs hδ0 a (Finset.ne_of_mem_erase ha)
      have hcard_er : (((Finset.univ.erase (0 : Cube n)).card : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by
        exact_mod_cast (Finset.card_le_card (Finset.erase_subset 0 Finset.univ)).trans_eq
          (by rw [Finset.card_univ, card_cube])
      calc ∑ a ∈ Finset.univ.erase (0 : Cube n), avg _
          ≤ ∑ _a ∈ Finset.univ.erase (0 : Cube n), 2 * Real.exp (- (δ ^ 2) * ((2 ^ (s - 1) : ℕ) : ℝ)) :=
              Finset.sum_le_sum ha_bd
        _ = ((Finset.univ.erase (0 : Cube n)).card : ℝ) *
              (2 * Real.exp (- (δ ^ 2) * ((2 ^ (s - 1) : ℕ) : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((2 ^ n : ℕ) : ℝ) * (2 * Real.exp (- (δ ^ 2) * ((2 ^ (s - 1) : ℕ) : ℝ))) := by gcongr
        _ = _ := by ring
    calc ∑ i : Fin t, avg _
        ≤ ∑ _i : Fin t, 2 * ((2 ^ n : ℕ) : ℝ) * Real.exp (- (δ ^ 2) * ((2 ^ (s - 1) : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = _ := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  have hcol_avg : avg badCol ≤ ((2 ^ (2 * s * t) : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) := by
    unfold badCol; rw [avg_sum]
    have hterm : ∀ p ∈ Finset.univ.filter
        (fun p : (Fin t → Cube s) × (Fin t → Cube s) => p.1 ≠ p.2),
        avg (fun G : Fin t → Cube s → Cube n =>
          if (∑ i : Fin t, G i (p.1 i)) = (∑ i : Fin t, G i (p.2 i)) then (1 : ℝ) else 0) =
          1 / ((2 ^ n : ℕ) : ℝ) := fun p hp =>
      prob_xor_sum_eq_inv_two_pow p.1 p.2 (Finset.mem_filter.mp hp).2
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hcard_le : ((Finset.univ.filter
        (fun p : (Fin t → Cube s) × (Fin t → Cube s) => p.1 ≠ p.2)).card : ℝ) ≤
        ((2 ^ (2 * s * t) : ℕ) : ℝ) := by
      have hc : (Finset.univ.filter
          (fun p : (Fin t → Cube s) × (Fin t → Cube s) => p.1 ≠ p.2)).card ≤ 2 ^ (2 * s * t) := by
        calc (Finset.univ.filter _).card ≤ Fintype.card ((Fin t → Cube s) × (Fin t → Cube s)) :=
              Finset.card_filter_le _ _
          _ = 2 ^ (s * t) * 2 ^ (s * t) := by
              rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, card_cube, ← pow_mul]
          _ = 2 ^ (2 * s * t) := by rw [← pow_add]; congr 1; ring
      exact_mod_cast hc
    rw [mul_one_div]; gcongr
  have htot_lt : avg (fun G => badBias G + badCol G) < 1 := by rw [avg_add]; linarith
  have hex_good : ∃ G : Fin t → Cube s → Cube n, badBias G + badCol G < 1 := by
    by_contra h; push Not at h
    linarith [show (1 : ℝ) ≤ avg (fun G => badBias G + badCol G) from
      (avg_const (α := Fin t → Cube s → Cube n) 1).symm.trans_le (avg_mono h)]
  obtain ⟨G, hG⟩ := hex_good
  have hbad_nat : ∃ k : ℕ, badBias G + badCol G = (k : ℝ) := by
    refine ⟨(∑ i : Fin t, ∑ a ∈ Finset.univ.erase (0 : Cube n), if δ < |bias (G i) a| then 1 else 0) +
      (∑ p ∈ Finset.univ.filter (fun p : (Fin t → Cube s) × (Fin t → Cube s) => p.1 ≠ p.2),
        if (∑ i : Fin t, G i (p.1 i)) = (∑ i : Fin t, G i (p.2 i)) then 1 else 0), ?_⟩
    dsimp only [badBias, badCol]; push_cast; congr 1
  obtain ⟨k, hk_eq⟩ := hbad_nat
  have hk1 : (k : ℝ) < ((1 : ℕ) : ℝ) := by rw [← hk_eq, Nat.cast_one]; exact hG
  have hk0 : k = 0 := Nat.lt_one_iff.mp (Nat.cast_lt.mp hk1)
  have hboth0 : badBias G = 0 ∧ badCol G = 0 := by
    have hb0 : 0 ≤ badBias G := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have hc0 : 0 ≤ badCol G := Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    rw [hk0, Nat.cast_zero] at hk_eq; exact ⟨by linarith, by linarith⟩
  refine ⟨G, fun i a ha => ?_, fun x y hxy => ?_⟩
  · have hsum_z := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num).mp hboth0.1 i (Finset.mem_univ i)
    have hterm_z := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by split_ifs <;> norm_num).mp hsum_z
      a (Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩)
    by_contra hgt; push Not at hgt; simp only [hgt, ↓reduceIte] at hterm_z; norm_num at hterm_z
  · by_contra hne
    have hterm_z := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by split_ifs <;> norm_num).mp
      hboth0.2 (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    simp only [hxy, ↓reduceIte] at hterm_z; norm_num at hterm_z

private theorem lemma6_3_core_numeric {n : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hs_fit : 4 * (Nat.floor (2 * Real.logb 2 (1 / δ) + Real.logb 2 (n : ℝ)) + 10) ≤ n) :
    let s := Nat.floor (2 * Real.logb 2 (1 / δ) + Real.logb 2 (n : ℝ)) + 10
    let t := n / (4 * s)
    1 ≤ n ∧ 1 ≤ s ∧ 1 ≤ t ∧
    ((2 ^ (2 * s * t) : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) +
      2 * (t : ℝ) * ((2 ^ n : ℕ) : ℝ) * Real.exp (- (δ ^ 2) * ((2 ^ (s - 1) : ℕ) : ℝ)) < 1 := by
  intro s t
  have hs10 : 10 ≤ s := by dsimp only [s]; omega
  have hn40 : 40 ≤ n := by omega
  have ht1 : 1 ≤ t := by dsimp only [t]; exact Nat.div_pos hs_fit (by omega)
  refine ⟨by omega, by omega, ht1, ?_⟩
  have hcol_half : ((2 ^ (2 * s * t) : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) < 1 / 2 := by
    have h2st : 2 * s * t + 20 ≤ n := by
      have hdiv : 4 * (s * t) ≤ n := (mul_assoc 4 s t).symm ▸ Nat.mul_div_le n (4 * s)
      have h2m : 2 * (2 * s * t) = 4 * (s * t) := by ring
      omega
    have hpow_n : 2 ^ (2 * s * t) * 2 ^ 20 ≤ 2 ^ n :=
      (pow_add 2 (2 * s * t) 20).symm.trans_le (Nat.pow_le_pow_right (by omega) h2st)
    have hpow_r : ((2 ^ (2 * s * t) : ℕ) : ℝ) * (2 ^ 20 : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast hpow_n
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [show (2 : ℝ) < (2 ^ 20 : ℝ) by norm_num, show (0 : ℝ) < ((2 ^ (2 * s * t) : ℕ) : ℝ) by positivity]
  have hbias_half :
      2 * (t : ℝ) * ((2 ^ n : ℕ) : ℝ) * Real.exp (- (δ ^ 2) * ((2 ^ (s - 1) : ℕ) : ℝ)) < 1 / 2 := by
    have h1δ : 1 < 1 / δ := (one_lt_div hδ0).mpr hδ1
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hlt_floor : 2 * Real.logb 2 (1 / δ) + Real.logb 2 (n : ℝ) < ((s - 9 : ℕ) : ℝ) := by
      have hf := Nat.lt_floor_add_one (2 * Real.logb 2 (1 / δ) + Real.logb 2 (n : ℝ))
      have hs_eq : ((Nat.floor (2 * Real.logb 2 (1 / δ) + Real.logb 2 (n : ℝ)) : ℕ) : ℝ) + 1 =
          ((s - 9 : ℕ) : ℝ) := by exact_mod_cast (by dsimp only [s]; omega :
        Nat.floor (2 * Real.logb 2 (1 / δ) + Real.logb 2 (n : ℝ)) + 1 = s - 9)
      linarith
    have hpow_gt : (n : ℝ) / δ ^ 2 < ((2 ^ (s - 9) : ℕ) : ℝ) := by
      have h2exp : (n : ℝ) / δ ^ 2 = (2 : ℝ) ^ (2 * Real.logb 2 (1 / δ) + Real.logb 2 (n : ℝ)) := by
        rw [Real.rpow_add (by norm_num), mul_comm 2 (Real.logb 2 (1 / δ)), Real.rpow_mul (by norm_num),
          Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
          Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
        have hsq_eq : (1 / δ) ^ (2 : ℝ) = (1 / δ) ^ (2 : ℕ) := by
          rw [← Real.rpow_natCast (1 / δ) 2, Nat.cast_ofNat]
        rw [hsq_eq]; field_simp [hδ0.ne']
      rw [h2exp, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt_floor
    have h256 : 256 * (n : ℝ) < (δ ^ 2) * ((2 ^ (s - 1) : ℕ) : ℝ) := by
      have hp : 2 ^ (s - 1) = 256 * 2 ^ (s - 9) := by rw [show s - 1 = 8 + (s - 9) by omega, pow_add]; norm_num
      rw [hp, Nat.cast_mul, Nat.cast_ofNat]
      have hmul : δ ^ 2 * ((n : ℝ) / δ ^ 2) < δ ^ 2 * ((2 ^ (s - 9) : ℕ) : ℝ) :=
        mul_lt_mul_of_pos_left hpow_gt (sq_pos_of_pos hδ0)
      have hδn : δ ^ 2 * ((n : ℝ) / δ ^ 2) = (n : ℝ) := by field_simp [hδ0.ne']
      nlinarith
    have h4exp : (4 : ℝ) ≤ Real.exp 2 := by
      have hpow4 : (3 / 2 : ℝ) ^ 4 ≤ Real.exp (1 / 2) ^ 4 :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]) 4
      rw [← Real.exp_nat_mul] at hpow4; norm_num at hpow4; linarith
    have h2t_le : 2 * (t : ℝ) * ((2 ^ n : ℕ) : ℝ) ≤ (4 : ℝ) ^ n := by
      have ht_le_n : t ≤ n := Nat.div_le_self _ _
      have hn_pow : 2 * t ≤ 2 ^ n := le_trans (Nat.mul_le_mul_left 2 ht_le_n) (by
        have h2n : ∀ k : ℕ, 40 ≤ k → 2 * k ≤ 2 ^ k := fun k hk => by
          induction k with
          | zero => omega
          | succ k ih =>
            by_cases hk40 : k < 40
            · have hk39 : k = 39 := (by omega); subst hk39; decide
            · have := ih (by omega); rw [pow_succ', two_mul]; omega
        exact h2n n hn40)
      have hmul_nat : (2 * t) * 2 ^ n ≤ 4 ^ n := (Nat.mul_le_mul_right _ hn_pow).trans_eq (by rw [← mul_pow]; norm_num)
      have hmul_r : ((2 * t : ℕ) : ℝ) * ((2 ^ n : ℕ) : ℝ) ≤ ((4 ^ n : ℕ) : ℝ) := by exact_mod_cast hmul_nat
      simpa [Nat.cast_pow, mul_assoc] using hmul_r
    have hexp_n : (4 : ℝ) ^ n * Real.exp (- (256 * (n : ℝ))) < 1 / 2 := by
      have hcomb := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h4exp n)
        (Real.exp_pos (- (256 * (n : ℝ)))).le
      rw [← Real.exp_nat_mul, ← Real.exp_add] at hcomb
      have he1 : ((n : ℝ) * 2 + - (256 * (n : ℝ))) ≤ -254 := by
        have : (1 : ℝ) ≤ (n : ℝ) := (by exact_mod_cast (by omega : 1 ≤ n)); linarith
      have he2 : Real.exp (-254 : ℝ) < 1 / 2 := by
        have hlin : (255 : ℝ) ≤ Real.exp 254 := by linarith [Real.add_one_le_exp (254 : ℝ)]
        rw [Real.exp_neg, ← one_div]; exact (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
      exact hcomb.trans_lt ((Real.exp_le_exp.mpr he1).trans_lt he2)
    have hexp_mono := Real.exp_le_exp.mpr (by linarith : - (δ ^ 2) * ((2 ^ (s - 1) : ℕ) : ℝ) ≤ - (256 * (n : ℝ)))
    calc 2 * (t : ℝ) * ((2 ^ n : ℕ) : ℝ) * Real.exp (- (δ ^ 2) * ((2 ^ (s - 1) : ℕ) : ℝ))
        ≤ (4 : ℝ) ^ n * Real.exp (- (256 * (n : ℝ))) := mul_le_mul h2t_le hexp_mono (Real.exp_pos _).le (by positivity)
      _ < 1 / 2 := hexp_n
  linarith

/-- **`Lemma 6.3` (`Hoza–Lv '25`, Injective Sum of `δ`-Biased Generators):**
for every `n ≥ 1` and `δ ∈ (0, 1)`, in the non-degenerate regime
`4 * (Nat.floor (2 * Real.logb 2 (1 / δ) + Real.logb 2 n) + 10) ≤ n`, there exist
`s = Nat.floor (2 * Real.logb 2 (1 / δ) + Real.logb 2 n) + 10 > 2 log₂(1/δ) + log₂ n`,
`t = n / (4 * s) ≥ 1`, and `δ`-biased generators `G : Fin t → Cube s → Cube n` whose bitwise sum
`x ↦ ∑ i, G i (x i)` is injective. -/
theorem hozaLv25_lemma6_3 {n : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hs_fit : 4 * (Nat.floor (2 * Real.logb 2 (1 / δ) + Real.logb 2 (n : ℝ)) + 10) ≤ n) :
    let s := Nat.floor (2 * Real.logb 2 (1 / δ) + Real.logb 2 (n : ℝ)) + 10
    let t := n / (4 * s)
    1 ≤ s ∧ 1 ≤ t ∧
    2 * Real.logb 2 (1 / δ) + Real.logb 2 (n : ℝ) < (s : ℝ) ∧
    ∃ G : Fin t → Cube s → Cube n,
      (∀ i : Fin t, ∀ a : Cube n, a ≠ 0 → |bias (G i) a| ≤ δ) ∧
      Function.Injective (fun x : Fin t → Cube s => ∑ i : Fin t, G i (x i)) := by
  intro s t
  obtain ⟨hn1, hs1, ht1, hbd⟩ := lemma6_3_core_numeric hδ0 hδ1 hs_fit
  obtain ⟨G, hbias, hinj⟩ := exists_injective_xor_small_bias_of_bound hn1 hs1 ht1 hδ0 hbd
  have hlt : 2 * Real.logb 2 (1 / δ) + Real.logb 2 (n : ℝ) < (s : ℝ) := by
    have hf := Nat.lt_floor_add_one (2 * Real.logb 2 (1 / δ) + Real.logb 2 (n : ℝ))
    have hs_r : ((Nat.floor (2 * Real.logb 2 (1 / δ) + Real.logb 2 (n : ℝ)) : ℕ) : ℝ) + 1 ≤
        (s : ℝ) := by exact_mod_cast (by dsimp only [s]; omega)
    linarith
  exact ⟨hs1, ht1, hlt, G, hbias, hinj⟩

/-- **`[F-HOZALV25-1]` `Lemma 6.3` Pigeonhole Refutation for Tiny `δ`:**
whenever `1 ≤ n`, `1 ≤ t`, `0 < δ ≤ 2 ^ (-n)`, and `s > 2 * log₂(1 / δ) + log₂ n`, NO family
`G : Fin t → Cube s → Cube n` can have an injective sum `x ↦ ∑ i, G i (x i)` because `s > n`. -/
theorem hozalv25_f1_lemma6_3_pigeonhole_refutation {n s t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ_tiny : δ ≤ (2 : ℝ) ^ (-(n : ℝ)))
    (hs_gt : 2 * Real.logb 2 (1 / δ) + Real.logb 2 (n : ℝ) < (s : ℝ))
    (G : Fin t → Cube s → Cube n) :
    ¬ Function.Injective (fun x : Fin t → Cube s => ∑ i : Fin t, G i (x i)) := by
  intro hinj
  have hinv_ge : (2 : ℝ) ^ (n : ℝ) ≤ 1 / δ := by
    have h1 := one_div_le_one_div_of_le hδ0 hδ_tiny
    rwa [one_div, ← Real.rpow_neg (by norm_num), neg_neg] at h1
  have hlog_ge : (n : ℝ) ≤ Real.logb 2 (1 / δ) := by
    calc (n : ℝ) = Real.logb 2 ((2 : ℝ) ^ (n : ℝ)) := by rw [Real.logb_rpow (by norm_num) (by norm_num)]
      _ ≤ Real.logb 2 (1 / δ) := Real.logb_le_logb_of_le (by norm_num) (by positivity) hinv_ge
  have hn_log : 0 ≤ Real.logb 2 (n : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  have hns : n < s := by exact_mod_cast (by linarith : (n : ℝ) < (s : ℝ))
  have hcard := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_fun, Fintype.card_fin, card_cube, card_cube, ← pow_mul] at hcard
  have hpow_lt : 2 ^ n < 2 ^ (s * t) := Nat.pow_lt_pow_right (by norm_num)
    (lt_of_lt_of_le hns (Nat.le_mul_of_pos_right s ht))
  omega

/-- Complete graph without self-loops `K_w` on `Fin w` (`2 ≤ w`), degree `w - 1`. -/
def noLoopCompleteGraph (w : ℕ) (hw : 2 ≤ w) : LabelledGraph (Fin w) (Fin (w - 1)) where
  nbr u e := ⟨(u.1 + e.1 + 1) % w, Nat.mod_lt _ (by omega)⟩

private theorem noLoopCompleteGraph_nbr_ne {w : ℕ} (hw : 2 ≤ w) (u : Fin w) (e : Fin (w - 1)) :
    (noLoopCompleteGraph w hw).nbr u e ≠ u := by
  intro h; have hval := congrArg Fin.val h; dsimp only [noLoopCompleteGraph] at hval
  have hmod : (u.1 + e.1 + 1) % w = if u.1 + e.1 + 1 < w then u.1 + e.1 + 1 else u.1 + e.1 + 1 - w := by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have : u.1 + e.1 + 1 < 2 * w := by omega
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  split_ifs at hmod <;> omega

private theorem noLoopCompleteGraph_isUndirectedSpectral (w : ℕ) (hw : 2 ≤ w) :
    IsUndirectedSpectral (noLoopCompleteGraph w hw) (1 / ((w : ℝ) - 1)) := by
  have hw1 : (0 : ℝ) < (w : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
    linarith
  have hmat : ∀ u v : Fin w, walkMat (noLoopCompleteGraph w hw) u v =
      if u = v then 0 else 1 / ((w : ℝ) - 1) := by
    intro u v
    rw [walkMat_eq_card_div, Fintype.card_fin]
    have hw_cast : ((w - 1 : ℕ) : ℝ) = (w : ℝ) - 1 := by simp [Nat.cast_sub (by omega : 1 ≤ w)]
    rw [hw_cast]
    by_cases huv : u = v
    · subst huv
      have hz : (Finset.univ.filter fun e : Fin (w - 1) =>
          (noLoopCompleteGraph w hw).nbr u e = u).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact fun e _ => noLoopCompleteGraph_nbr_ne hw u e
      simp [hz]
    · simp only [huv, ↓reduceIte]
      let k := (v.1 + w - u.1 - 1) % w
      have hk_lt : k < w - 1 := by
        by_cases hlt : u.1 < v.1
        · have hk1 : k = v.1 - u.1 - 1 := by
            have heq : v.1 + w - u.1 - 1 = w + (v.1 - u.1 - 1) := by omega
            dsimp only [k]; rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          omega
        · have hgt : v.1 < u.1 := by have := Fin.val_ne_of_ne huv; omega
          have hk2 : k = v.1 + w - u.1 - 1 := Nat.mod_eq_of_lt (by omega)
          omega
      have hone : (Finset.univ.filter fun e : Fin (w - 1) =>
          (noLoopCompleteGraph w hw).nbr u e = v).card = 1 := by
        rw [Finset.card_eq_one]
        refine ⟨⟨k, hk_lt⟩, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun e he => Fin.ext ?_⟩⟩
        · rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, Fin.ext ?_⟩
          dsimp only [noLoopCompleteGraph, k]
          have h1 : (u.1 + (v.1 + w - u.1 - 1) % w + 1) % w = (u.1 + (v.1 + w - u.1 - 1) + 1) % w := by
            conv_lhs => rw [add_assoc, add_comm ((v.1 + w - u.1 - 1) % w) 1, ← add_assoc]
            rw [Nat.add_mod_mod]; congr 1; omega
          rw [h1, show u.1 + (v.1 + w - u.1 - 1) + 1 = w + v.1 by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt v.2]
        · rw [Finset.mem_filter] at he; have hmod_e := congrArg Fin.val he.2
          dsimp only [noLoopCompleteGraph] at hmod_e; dsimp only [k]
          by_cases hlt : u.1 + e.1 + 1 < w
          · rw [Nat.mod_eq_of_lt hlt] at hmod_e
            rw [show v.1 + w - u.1 - 1 = w + e.1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          · have h2w : u.1 + e.1 + 1 < 2 * w := by omega
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod_e
            rw [show v.1 + w - u.1 - 1 = e.1 by omega, Nat.mod_eq_of_lt (by omega)]
      rw [hone, Nat.cast_one]
  have hsym : IsSymmetricWalk (noLoopCompleteGraph w hw) := fun u v => by
    rw [hmat, hmat]; split_ifs with h1 h2 <;> simp_all
  have hnl : Nonempty (Fin (w - 1)) := ⟨⟨0, by omega⟩⟩
  refine ⟨hsym, by positivity, hsym.inRegular, fun g hg => ?_⟩
  have hsum0 : ∑ v : Fin w, g v = 0 := by
    have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
    unfold avg at hg; rw [Fintype.card_fin] at hg
    exact (div_eq_zero_iff.mp hg).resolve_right hw_pos.ne'
  have hwalk_eq : ∀ u : Fin w, walk (noLoopCompleteGraph w hw) g u = - g u / ((w : ℝ) - 1) := fun u => by
    rw [walk_eq_mulVec]
    have hpt : ∀ v : Fin w, walkMat (noLoopCompleteGraph w hw) u v * g v =
        if u = v then 0 else g v / ((w : ℝ) - 1) := fun v => by rw [hmat u v]; split_ifs <;> ring
    have hsub : ∑ v : Fin w, (if u = v then (0 : ℝ) else g v / ((w : ℝ) - 1)) =
        (∑ v : Fin w, g v / ((w : ℝ) - 1)) - g u / ((w : ℝ) - 1) := by
      have h1 : ∀ v : Fin w, (if u = v then (0 : ℝ) else g v / ((w : ℝ) - 1)) =
          g v / ((w : ℝ) - 1) - if v = u then g u / ((w : ℝ) - 1) else 0 := fun v => by
        by_cases hv : v = u
        · subst hv; simp
        · have hne : u ≠ v := fun h => hv h.symm
          simp [hv, hne]
      rw [Finset.sum_congr rfl fun v _ => h1 v, Finset.sum_sub_distrib,
        Finset.sum_ite_eq' Finset.univ u]
      simp
    rw [Finset.sum_congr rfl fun v _ => hpt v, hsub, ← Finset.sum_div, hsum0, zero_div, zero_sub]
    ring
  simp_rw [hwalk_eq]
  have hsq_eq : avg (fun u : Fin w => (- g u / ((w : ℝ) - 1)) ^ 2) =
      (1 / ((w : ℝ) - 1)) ^ 2 * avg (fun u : Fin w => g u ^ 2) := by
    have hfn : (fun u : Fin w => (- g u / ((w : ℝ) - 1)) ^ 2) =
        fun u => (1 / ((w : ℝ) - 1)) ^ 2 * g u ^ 2 := funext fun u => by ring
    rw [hfn, avg_const_mul]
  exact hsq_eq.le

private def cubeDropLast {s q : ℕ} (hq : q ≤ s) (u : Cube s) : Cube (s - q) :=
  fun i => u ⟨i.1, by omega⟩

private def cubeTakeLast {s q : ℕ} (hq : q ≤ s) (u : Cube s) : Cube q :=
  fun j => u ⟨(s - q) + j.1, by omega⟩

private def cubeSplitLastEquiv {s q : ℕ} (hq : q ≤ s) : Cube s ≃ Cube (s - q) × Cube q where
  toFun u := (cubeDropLast hq u, cubeTakeLast hq u)
  invFun p k := if hk : k.1 < s - q then p.1 ⟨k.1, hk⟩ else p.2 ⟨k.1 - (s - q), by omega⟩
  left_inv u := funext fun k => by
    have hk_le : k.1 < s := k.2
    by_cases hk : k.1 < s - q
    · simp [cubeDropLast, hk]
    · simp only [hk, ↓reduceDIte, cubeTakeLast]
      exact congrArg u (Fin.ext (Nat.add_sub_cancel' (Nat.not_lt.mp hk)))
  right_inv p := Prod.ext (funext fun i => by simp [cubeDropLast, i.2])
    (funext fun j => by
      have hj_le : j.1 < q := j.2
      have hnot : ¬ ((s - q) + j.1 < s - q) := Nat.not_lt.mpr (Nat.le_add_right _ _)
      simp only [cubeTakeLast, hnot, ↓reduceDIte]
      exact congrArg p.2 (Fin.ext (Nat.add_sub_cancel_left (s - q) j.1)))

private noncomputable def prop64CubeToFinEquiv (k : ℕ) : Cube k ≃ Fin (2 ^ k) :=
  (Fintype.equivFin (Cube k)).trans (finCongr (card_cube (m := k)))

private def prop64BaseDeg {L : ℕ} (r1 : Fin L) (s q : ℕ) (j : Fin (r1.1 + 1)) : ℕ :=
  if j.1 + 1 < r1.1 then 2 ^ (2 ^ j.1)
  else if j.1 < r1.1 then 2 ^ s
  else 2 ^ (2 ^ (r1.1 - 1) + (s - q)) * (2 ^ q - 1)

private theorem prop64BaseDeg_pos {L : ℕ} (r1 : Fin L) (s q : ℕ) (hq1 : 1 ≤ q)
    (j : Fin (r1.1 + 1)) : 0 < prop64BaseDeg r1 s q j := by
  dsimp only [prop64BaseDeg]; split_ifs
  · exact Nat.two_pow_pos _
  · exact Nat.two_pow_pos _
  · have : 2 ≤ 2 ^ q := le_trans (by decide : 2 ≤ 2 ^ 1) (two_pow_le_two_pow hq1)
    exact Nat.mul_pos (Nat.two_pow_pos _) (by omega)

private theorem prop64ExtendCard_prefix {L : ℕ} (r1 : Fin L) (s q : ℕ) :
    ∀ k : ℕ, k ≤ r1.1 - 1 → extendCard L r1 (prop64BaseDeg r1 s q) k = 2 ^ (2 ^ k)
  | 0, _ => by simp [extendCard]
  | k + 1, hk => by
    rw [extendCard, prop64ExtendCard_prefix r1 s q k (by omega)]
    have hk_le : k ≤ r1.1 := by omega
    have hlt : k + 1 < r1.1 := by omega
    simp only [hk_le, ↓reduceDIte, prop64BaseDeg, hlt, ↓reduceIte]
    rw [← pow_add, show 2 ^ k + 2 ^ k = 2 ^ (k + 1) by rw [pow_succ', two_mul]]

private noncomputable def prop64PrefixCompleteGraph {L : ℕ} (r1 : Fin L) (hr1 : 1 ≤ r1.1) (s q : ℕ)
    (j : Fin (r1.1 - 1)) :
    LabelledGraph (Seed (Fin 2) (extLab L (extendDeg L r1 (prop64BaseDeg r1 s q))) j.1)
      (Fin (prop64BaseDeg r1 s q ⟨j.1, by omega⟩)) :=
  have hcard : prop64BaseDeg r1 s q ⟨j.1, by omega⟩ =
      Fintype.card (Seed (Fin 2) (extLab L (extendDeg L r1 (prop64BaseDeg r1 s q))) j.1) := by
    rw [seedCard_extendDeg r1 _ j.1 (by omega), prop64ExtendCard_prefix r1 s q j.1 j.2.le]
    have hlt : j.1 + 1 < r1.1 := by omega
    simp [prop64BaseDeg, hlt]
  relabelEdges (completeGraph _) (finCongr hcard)

private noncomputable def prop64LevelRWordEquiv {L : ℕ} (r1 : Fin L) (hr1 : 1 ≤ r1.1) (s q : ℕ) :
    Seed (Fin 2) (extLab L (extendDeg L r1 (prop64BaseDeg r1 s q))) (r1.1 - 1) ≃
      Word (Fin 2) (r1.1 - 1) :=
  let r0 : Fin L := ⟨r1.1 - 1, by omega⟩
  let deg := extendDeg L r1 (prop64BaseDeg r1 s q)
  let Gpref : ∀ j : Fin r0.1, LabelledGraph (Seed (Fin 2) (extLab L deg) j.1)
      (Fin (deg ⟨j.1, by have hjr : j.1 < r1.1 - 1 := j.2; omega⟩)) := fun j =>
    have hjr : j.1 < r1.1 - 1 := j.2
    have hdeg_eq : deg ⟨j.1, by omega⟩ = prop64BaseDeg r1 s q ⟨j.1, by omega⟩ := by
      have hj_le : j.1 ≤ r1.1 := by omega
      simp [deg, extendDeg, hj_le]
    relabelEdges (prop64PrefixCompleteGraph r1 hr1 s q ⟨j.1, hjr⟩) (finCongr hdeg_eq)
  Equiv.ofBijective (genAtPrefix r0 deg Gpref r0.1 le_rfl)
    (genAtPrefix_bijective r0 deg Gpref (fun j => by
      have hjr : j.1 < r1.1 - 1 := j.2
      have hcard : deg ⟨j.1, by omega⟩ = Fintype.card (Seed (Fin 2) (extLab L deg) j.1) := by
        rw [seedCard_extendDeg r1 _ j.1 (by omega), prop64ExtendCard_prefix r1 s q j.1 hjr.le]
        have hlt : j.1 + 1 < r1.1 := by omega
        have hj_le : j.1 ≤ r1.1 := by omega
        simp [deg, extendDeg, hj_le, prop64BaseDeg, hlt]
      exact ⟨(finCongr hcard).trans (Fintype.equivFin _).symm, fun _ _ => rfl⟩) r0.1 le_rfl)

private noncomputable def prop64LevelRCayleyGraph {L : ℕ} (r1 : Fin L) (hr1 : 1 ≤ r1.1)
    {s q : ℕ} (Gi : Cube s → Cube (2 ^ (r1.1 - 1))) :
    LabelledGraph (Seed (Fin 2) (extLab L (extendDeg L r1 (prop64BaseDeg r1 s q))) (r1.1 - 1))
      (Fin (prop64BaseDeg r1 s q ⟨r1.1 - 1, by omega⟩)) :=
  let eV : Seed (Fin 2) (extLab L (extendDeg L r1 (prop64BaseDeg r1 s q))) (r1.1 - 1) ≃
      Cube (2 ^ (r1.1 - 1)) := (prop64LevelRWordEquiv r1 hr1 s q).trans (wordToCubeEquiv (r1.1 - 1))
  let hdeg_eq : prop64BaseDeg r1 s q ⟨r1.1 - 1, by omega⟩ = 2 ^ s := by
    have h1 : ¬ ((r1.1 - 1) + 1 < r1.1) := by omega
    have h2 : r1.1 - 1 < r1.1 := by omega
    simp [prop64BaseDeg, h1, h2]
  relabelEdges ((cayley Gi).transport eV.symm) ((finCongr hdeg_eq).trans (prop64CubeToFinEquiv s).symm)

private noncomputable def prop64LevelR1Equiv {L : ℕ} (r1 : Fin L) (hr1 : 1 ≤ r1.1)
    {s q : ℕ} (hq : q ≤ s) :
    Seed (Fin 2) (extLab L (extendDeg L r1 (prop64BaseDeg r1 s q))) r1.1 ≃
      (Seed (Fin 2) (extLab L (extendDeg L r1 (prop64BaseDeg r1 s q))) (r1.1 - 1) × Cube (s - q)) ×
        Fin (2 ^ q) :=
  let deg := extendDeg L r1 (prop64BaseDeg r1 s q)
  have hr_eq : r1.1 - 1 + 1 = r1.1 := by omega
  let eSeedSplit : Seed (Fin 2) (extLab L deg) r1.1 ≃
      Seed (Fin 2) (extLab L deg) (r1.1 - 1) × extLab L deg (r1.1 - 1) :=
    Equiv.cast (congrArg (Seed (Fin 2) (extLab L deg)) hr_eq.symm)
  have hdeg_r : deg ⟨r1.1 - 1, by omega⟩ = 2 ^ s := by
    have h1 : ¬ ((r1.1 - 1) + 1 < r1.1) := by omega
    have h2 : r1.1 - 1 < r1.1 := by omega
    simp [deg, extendDeg, show r1.1 - 1 ≤ r1.1 by omega, prop64BaseDeg, h1, h2]
  let eExt : extLab L deg (r1.1 - 1) ≃ Cube (s - q) × Cube q :=
    (extLabEquiv deg ⟨r1.1 - 1, by omega⟩).trans
      ((finCongr hdeg_r).trans ((prop64CubeToFinEquiv s).symm.trans (cubeSplitLastEquiv hq)))
  eSeedSplit.trans ((Equiv.prodCongr (Equiv.refl _) eExt).trans
    ((Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr (Equiv.refl _) (prop64CubeToFinEquiv q))))

private noncomputable def prop64LevelR1NoLoopGraph {L : ℕ} (r1 : Fin L) (hr1 : 1 ≤ r1.1)
    {s q : ℕ} (hq1 : 1 ≤ q) (hq : q ≤ s) :
    LabelledGraph (Seed (Fin 2) (extLab L (extendDeg L r1 (prop64BaseDeg r1 s q))) r1.1)
      (Fin (prop64BaseDeg r1 s q ⟨r1.1, Nat.lt_succ_self r1.1⟩)) :=
  let deg := extendDeg L r1 (prop64BaseDeg r1 s q)
  let eV := prop64LevelR1Equiv r1 hr1 hq
  have hw2 : 2 ≤ 2 ^ q := le_trans (by decide : 2 ≤ 2 ^ 1) (two_pow_le_two_pow hq1)
  let G_tens := tensorGraph (completeGraph (Seed (Fin 2) (extLab L deg) (r1.1 - 1) × Cube (s - q)))
    (noLoopCompleteGraph (2 ^ q) hw2)
  have hcard_L : Fintype.card (Fin (prop64BaseDeg r1 s q ⟨r1.1, Nat.lt_succ_self r1.1⟩)) =
      Fintype.card (Fin (Fintype.card (Seed (Fin 2) (extLab L deg) (r1.1 - 1) × Cube (s - q))) ×
        Fin (2 ^ q - 1)) := by
    have h1 : ¬ (r1.1 + 1 < r1.1) := by omega
    have hc_prod : Fintype.card (Seed (Fin 2) (extLab L deg) (r1.1 - 1) × Cube (s - q)) =
        2 ^ (2 ^ (r1.1 - 1) + (s - q)) := by
      rw [Fintype.card_prod, seedCard_extendDeg r1 _ _ (by omega), prop64ExtendCard_prefix r1 s q _ le_rfl,
        card_cube, pow_add]
    simp [prop64BaseDeg, h1, Fintype.card_prod, hc_prod]
  relabelEdges (G_tens.transport eV.symm) (Fintype.equivOfCardEq hcard_L)

private noncomputable def prop64Tower {L : ℕ} (r1 : Fin L) (hr1 : 1 ≤ r1.1)
    {s q : ℕ} (hq1 : 1 ≤ q) (hq : q ≤ s) (Gi : Cube s → Cube (2 ^ (r1.1 - 1))) :
    INWGraphTower 2 L :=
  extendTowerAtR r1 (prop64BaseDeg r1 s q) (prop64BaseDeg_pos r1 s q hq1)
    (fun j => if hj : j.1 < r1.1 - 1 then prop64PrefixCompleteGraph r1 hr1 s q ⟨j.1, hj⟩
    else
      have hj2 : j.1 < r1.1 := j.2
      have hnot : ¬ j.1 < r1.1 - 1 := hj
      have heq : prop64BaseDeg r1 s q ⟨j.1, by omega⟩ =
          prop64BaseDeg r1 s q ⟨r1.1 - 1, by omega⟩ := by congr 1; exact Fin.ext (by dsimp only; omega)
      have hj_eq : r1.1 - 1 = j.1 := by omega
      relabelEdges (hj_eq ▸ prop64LevelRCayleyGraph r1 hr1 Gi) (finCongr heq))
    (prop64LevelR1NoLoopGraph r1 hr1 hq1 hq)

private theorem isUndirectedSpectral_eq_rec {k1 k2 : ℕ} (hk : k1 = k2) {V : ℕ → Type} {L : Type}
    [∀ k, Fintype (V k)] [∀ k, DecidableEq (V k)] [∀ k, Nonempty (V k)] [Fintype L] [Nonempty L]
    {G : LabelledGraph (V k1) L} {lam : ℝ} (hG : IsUndirectedSpectral G lam) :
    IsUndirectedSpectral (hk ▸ G) lam := by
  subst hk; exact hG

private theorem prop64LevelRCayleyGraph_sat {L : ℕ} (r1 : Fin L) (hr1 : 1 ≤ r1.1)
    {s q : ℕ} (Gi : Cube s → Cube (2 ^ (r1.1 - 1))) {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hbias : ∀ a : Cube (2 ^ (r1.1 - 1)), a ≠ 0 → |bias Gi a| ≤ lam) :
    IsUndirectedSpectral (@prop64LevelRCayleyGraph L r1 hr1 s q Gi) lam := by
  have hcay : IsUndirectedSpectral (cayley Gi) lam :=
    ⟨cayley_isSymmetricWalk Gi, cayley_isSpectral Gi hlam0 hbias⟩
  let eV : Seed (Fin 2) (extLab L (extendDeg L r1 (prop64BaseDeg r1 s q))) (r1.1 - 1) ≃
      Cube (2 ^ (r1.1 - 1)) := (prop64LevelRWordEquiv r1 hr1 s q).trans (wordToCubeEquiv (r1.1 - 1))
  have hdeg_eq : prop64BaseDeg r1 s q ⟨r1.1 - 1, by omega⟩ = 2 ^ s := by
    have h1 : ¬ ((r1.1 - 1) + 1 < r1.1) := by omega
    have h2 : r1.1 - 1 < r1.1 := by omega
    simp [prop64BaseDeg, h1, h2]
  exact (hcay.transport eV.symm).relabelEdges ((finCongr hdeg_eq).trans (prop64CubeToFinEquiv s).symm)

private theorem prop64Tower_sat {L : ℕ} (r1 : Fin L) (hr1 : 1 ≤ r1.1)
    {s q : ℕ} (hq1 : 1 ≤ q) (hq : q ≤ s) (Gi : Cube s → Cube (2 ^ (r1.1 - 1)))
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hbias : ∀ a : Cube (2 ^ (r1.1 - 1)), a ≠ 0 → |bias Gi a| ≤ lam)
    (hKw : 1 / ((2 ^ q : ℝ) - 1) ≤ lam) :
    SatisfiesConstraint (prop64Tower r1 hr1 hq1 hq Gi) (fun _ => lam) := by
  intro j; dsimp only [prop64Tower, extendTowerAtR]
  have hne_all : ∀ k : ℕ, Nonempty (Seed (Fin 2) (extLab L (extendDeg L r1 (prop64BaseDeg r1 s q))) k) :=
    fun k => @Seed.instNonempty (Fin 2) _ inferInstance
      (extLabNonempty (extendDeg_pos r1 (prop64BaseDeg_pos r1 s q hq1))) k
  have hne := hne_all j.1
  by_cases hjlt : j.1 < r1.1
  · simp only [hjlt, ↓reduceDIte]
    by_cases hjlt0 : j.1 < r1.1 - 1
    · simp only [hjlt0, ↓reduceDIte]
      exact (((completeGraph_isUndirectedSpectral _).relabelEdges _).relabelEdges _).mono hlam0
    · simp only [hjlt0, ↓reduceDIte]
      have hj_eq : r1.1 - 1 = j.1 := by omega
      have hne_b : ∀ k0 : Fin (r1.1 + 1), Nonempty (Fin (prop64BaseDeg r1 s q k0)) :=
        fun k0 => ⟨⟨0, prop64BaseDeg_pos r1 s q hq1 k0⟩⟩
      have hne_d : Nonempty (Fin (extendDeg L r1 (prop64BaseDeg r1 s q) j)) :=
        ⟨⟨0, extendDeg_pos r1 (prop64BaseDeg_pos r1 s q hq1) j⟩⟩
      have heqr := isUndirectedSpectral_eq_rec hj_eq
        (V := Seed (Fin 2) (extLab L (extendDeg L r1 (prop64BaseDeg r1 s q))))
        (prop64LevelRCayleyGraph_sat r1 hr1 (q := q) Gi hlam0 hbias)
      exact (heqr.relabelEdges _).relabelEdges _
  · by_cases hjeq : j.1 = r1.1
    · have heqr : r1 = j := Fin.ext hjeq.symm; subst heqr
      simp only [lt_irrefl, ↓reduceDIte]
      have hw2 : 2 ≤ 2 ^ q := le_trans (by decide : 2 ≤ 2 ^ 1) (two_pow_le_two_pow hq1)
      have hne_pre : Nonempty (Seed (Fin 2) (extLab L (extendDeg L r1 (prop64BaseDeg r1 s q)))
          (r1.1 - 1) × Cube (s - q)) := ⟨((hne_all (r1.1 - 1)).some, 0)⟩
      have hne_d : Nonempty (Fin (extendDeg L r1 (prop64BaseDeg r1 s q) r1)) :=
        ⟨⟨0, extendDeg_pos r1 (prop64BaseDeg_pos r1 s q hq1) r1⟩⟩
      have hne_b : Nonempty (Fin (prop64BaseDeg r1 s q ⟨r1.1, Nat.lt_succ_self r1.1⟩)) :=
        ⟨⟨0, prop64BaseDeg_pos r1 s q hq1 _⟩⟩
      have hnl : Nonempty (Fin (2 ^ q - 1)) := ⟨⟨0, by omega⟩⟩
      have htens := tensorGraph_isUndirectedSpectral
        (completeGraph_isUndirectedSpectral
          (Seed (Fin 2) (extLab L (extendDeg L r1 (prop64BaseDeg r1 s q))) (r1.1 - 1) × Cube (s - q)))
        (noLoopCompleteGraph_isUndirectedSpectral (2 ^ q) hw2)
      have h2q : (2 : ℝ) ≤ ((2 ^ q : ℕ) : ℝ) := by exact_mod_cast hw2
      have h0 : 0 ≤ 1 / (((2 ^ q : ℕ) : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
      rw [max_eq_right h0] at htens
      exact (((htens.transport _).relabelEdges _).relabelEdges _).mono
        (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hKw)
    · simp only [hjlt, hjeq, ↓reduceDIte]
      exact ((completeGraph_isUndirectedSpectral _).relabelEdges _).mono hlam0

private theorem finXorWord_succ_pair {t k : ℕ} (fL fR : Fin t → Word (Fin 2) k) :
    finXorWord (k := k + 1) (fun i => ((fL i, fR i) : Word (Fin 2) k × Word (Fin 2) k)) =
      ((finXorWord fL, finXorWord fR) : Word (Fin 2) k × Word (Fin 2) k) := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [finXorWord]; rw [ih (fun i => fL i.castSucc) (fun i => fR i.castSucc)]; rfl

private theorem prop64Tower_genAt_pair_sub {k_m : ℕ} (hk_m : 3 ≤ k_m) {L t : ℕ}
    (T : Fin t → INWGraphTower 2 L) :
    ∀ (k_ℓ : ℕ) (hk : k_m + 1 + k_ℓ ≤ L)
      (z : ∀ i : Fin t, Seed (Fin 2) (extLab L (T i).deg) (k_m + 1 + k_ℓ))
      (idx : Fin (2 ^ k_ℓ)),
      ∃ u : ∀ i : Fin t, Seed (Fin 2) (extLab L (T i).deg) (k_m + 1),
        wordToPairs k_m k_ℓ (inwXorGenAt T (k_m + 1 + k_ℓ) hk z) idx =
          wordToPairs k_m 0 (inwXorGenAt T (k_m + 1) (by omega) u) ⟨0, by decide⟩
  | 0, _, z, idx => by fin_cases idx; exact ⟨z, rfl⟩
  | k_ℓ + 1, hk, z, idx => by
    let zL : ∀ i : Fin t, Seed (Fin 2) (extLab L (T i).deg) (k_m + 1 + k_ℓ) := fun i => (z i).1
    let zR : ∀ i : Fin t, Seed (Fin 2) (extLab L (T i).deg) (k_m + 1 + k_ℓ) := fun i =>
      ((T i).graph ⟨k_m + 1 + k_ℓ, by omega⟩).nbr (z i).1
        (extLabEquiv (T i).deg ⟨k_m + 1 + k_ℓ, by omega⟩ (z i).2)
    have hsplit : inwXorGenAt T (k_m + 1 + (k_ℓ + 1)) hk z =
        ((inwXorGenAt T (k_m + 1 + k_ℓ) (by omega) zL,
          inwXorGenAt T (k_m + 1 + k_ℓ) (by omega) zR) :
          Word (Fin 2) (k_m + 1 + k_ℓ) × Word (Fin 2) (k_m + 1 + k_ℓ)) :=
      finXorWord_succ_pair (fun i => (T i).genAt (k_m + 1 + k_ℓ) (by omega) (zL i))
        (fun i => (T i).genAt (k_m + 1 + k_ℓ) (by omega) (zR i))
    rw [hsplit]; dsimp only [wordToPairs]
    by_cases hidx : idx.1 < 2 ^ k_ℓ
    · simp only [hidx, ↓reduceDIte]; exact prop64Tower_genAt_pair_sub hk_m T k_ℓ (by omega) zL ⟨idx.1, hidx⟩
    · simp only [hidx, ↓reduceDIte]; exact prop64Tower_genAt_pair_sub hk_m T k_ℓ (by omega) zR _

private theorem cast_cube_sum {a b : ℕ} (hab : a = b) {ι : Type} [Fintype ι] (f : ι → Cube a) :
    Equiv.cast (congrArg Cube hab) (∑ i : ι, f i) = ∑ i : ι, Equiv.cast (congrArg Cube hab) (f i) := by
  subst hab; rfl

private theorem cubeLeft_sum {k : ℕ} {ι : Type} [Fintype ι] (f : ι → Cube (2 ^ (k + 1))) :
    cubeLeft (∑ i : ι, f i) = ∑ i : ι, cubeLeft (f i) :=
  funext fun j => by simp [cubeLeft]

private theorem cubeRight_sum {k : ℕ} {ι : Type} [Fintype ι] (f : ι → Cube (2 ^ (k + 1))) :
    cubeRight (∑ i : ι, f i) = ∑ i : ι, cubeRight (f i) :=
  funext fun j => by simp [cubeRight]

private theorem wordToCube_genAt_cast_split {L r0 k : ℕ} (hr0_eq : r0 + 1 = k) (hk : k ≤ L)
    (hm_eq : 2 ^ k = 2 ^ (r0 + 1)) (T : INWGraphTower 2 L)
    (z : Seed (Fin 2) (extLab L T.deg) k) :
    let z' : Seed (Fin 2) (extLab L T.deg) r0 × extLab L T.deg r0 :=
      Equiv.cast (congrArg (Seed (Fin 2) (extLab L T.deg)) hr0_eq.symm) z
    let Lword := T.genAt r0 (by omega) z'.1
    let Rword := T.genAt r0 (by omega)
      ((T.graph ⟨r0, by omega⟩).nbr z'.1 (extLabEquiv T.deg ⟨r0, by omega⟩ z'.2))
    cubeLeft (Equiv.cast (congrArg Cube hm_eq) (wordToCube (T.genAt k hk z))) = wordToCube Lword ∧
    cubeRight (Equiv.cast (congrArg Cube hm_eq) (wordToCube (T.genAt k hk z))) = wordToCube Rword := by
  subst hr0_eq
  simp only [Equiv.cast_refl, Equiv.refl_apply, INWGraphTower.genAt]
  constructor <;> funext j
  · simp [cubeLeft, wordToCube, wordIdx, j.2]
  · have hnot : ¬ (2 ^ r0 + j.1 < 2 ^ r0) := Nat.not_lt.mpr (Nat.le_add_right _ _)
    simp only [cubeRight, wordToCube, wordIdx, hnot, ↓reduceDIte]
    congr 2; exact Fin.ext (Nat.add_sub_cancel_left _ _)

private theorem prop64Tower_prefix_genAt {L : ℕ} (r1 : Fin L) (hr1 : 1 ≤ r1.1)
    {s q : ℕ} (hq1 : 1 ≤ q) (hq : q ≤ s) (Gi : Cube s → Cube (2 ^ (r1.1 - 1)))
    (w : Seed (Fin 2) (extLab L (extendDeg L r1 (prop64BaseDeg r1 s q))) (r1.1 - 1)) :
    (prop64Tower r1 hr1 hq1 hq Gi).genAt (r1.1 - 1) (by omega) w =
      prop64LevelRWordEquiv r1 hr1 s q w := by
  let r0 : Fin L := ⟨r1.1 - 1, by omega⟩
  let deg := extendDeg L r1 (prop64BaseDeg r1 s q)
  let Gpref : ∀ j : Fin r0.1, LabelledGraph (Seed (Fin 2) (extLab L deg) j.1)
      (Fin (deg ⟨j.1, by have hjr : j.1 < r1.1 - 1 := j.2; omega⟩)) := fun j =>
    have hjr : j.1 < r1.1 - 1 := j.2
    have hdeg_eq : deg ⟨j.1, by omega⟩ = prop64BaseDeg r1 s q ⟨j.1, by omega⟩ := by
      have hj_le : j.1 ≤ r1.1 := by omega
      simp [deg, extendDeg, hj_le]
    relabelEdges (prop64PrefixCompleteGraph r1 hr1 s q ⟨j.1, hjr⟩) (finCongr hdeg_eq)
  have hG : ∀ j : Fin r0.1, (prop64Tower r1 hr1 hq1 hq Gi).graph ⟨j.1, by omega⟩ = Gpref j := fun j => by
    have hjr : j.1 < r1.1 - 1 := j.2
    have hj1 : j.1 < r1.1 := by omega
    simp only [prop64Tower, extendTowerAtR, hj1, ↓reduceDIte, hjr, Gpref]
  exact (genAtPrefix_eq_genAt r0 (prop64Tower r1 hr1 hq1 hq Gi) Gpref hG (r1.1 - 1) le_rfl w).symm

private noncomputable def prop64ExtractX {L : ℕ} (r1 : Fin L) (hr1 : 1 ≤ r1.1) (s q : ℕ)
    (v : Seed (Fin 2) (extLab L (extendDeg L r1 (prop64BaseDeg r1 s q))) r1.1) : Cube s :=
  let deg := extendDeg L r1 (prop64BaseDeg r1 s q)
  have hr_eq : r1.1 - 1 + 1 = r1.1 := by omega
  have hdeg_r : deg ⟨r1.1 - 1, by omega⟩ = 2 ^ s := by
    have h1 : ¬ ((r1.1 - 1) + 1 < r1.1) := by omega
    have h2 : r1.1 - 1 < r1.1 := by omega
    simp [deg, extendDeg, show r1.1 - 1 ≤ r1.1 by omega, prop64BaseDeg, h1, h2]
  let v' : Seed (Fin 2) (extLab L deg) (r1.1 - 1) × extLab L deg (r1.1 - 1) :=
    Equiv.cast (congrArg (Seed (Fin 2) (extLab L deg)) hr_eq.symm) v
  (prop64CubeToFinEquiv s).symm (finCongr hdeg_r (extLabEquiv deg ⟨r1.1 - 1, by omega⟩ v'.2))

private theorem prop64Tower_single_xor {L : ℕ} (r1 : Fin L) (hr1 : 1 ≤ r1.1)
    {s q : ℕ} (hq1 : 1 ≤ q) (hq : q ≤ s) (Gi : Cube s → Cube (2 ^ (r1.1 - 1)))
    (hm_eq : 2 ^ r1.1 = 2 ^ ((r1.1 - 1) + 1))
    (v : Seed (Fin 2) (extLab L (extendDeg L r1 (prop64BaseDeg r1 s q))) r1.1) :
    let u' := Equiv.cast (congrArg Cube hm_eq)
      (wordToCube ((prop64Tower r1 hr1 hq1 hq Gi).genAt r1.1 r1.2.le v))
    cubeLeft u' + cubeRight u' = Gi (prop64ExtractX r1 hr1 s q v) := by
  let T := prop64Tower r1 hr1 hq1 hq Gi
  let deg := extendDeg L r1 (prop64BaseDeg r1 s q)
  have hr_eq : r1.1 - 1 + 1 = r1.1 := by omega
  let v' : Seed (Fin 2) (extLab L deg) (r1.1 - 1) × extLab L deg (r1.1 - 1) :=
    Equiv.cast (congrArg (Seed (Fin 2) (extLab L deg)) hr_eq.symm) v
  let u' := Equiv.cast (congrArg Cube hm_eq) (wordToCube (T.genAt r1.1 r1.2.le v))
  have hsp : cubeLeft u' = wordToCube (T.genAt (r1.1 - 1) (by omega) v'.1) ∧
      cubeRight u' = wordToCube (T.genAt (r1.1 - 1) (by omega)
        ((T.graph ⟨r1.1 - 1, by omega⟩).nbr v'.1 (extLabEquiv deg ⟨r1.1 - 1, by omega⟩ v'.2))) :=
    wordToCube_genAt_cast_split hr_eq r1.2.le hm_eq T v
  change cubeLeft u' + cubeRight u' = Gi (prop64ExtractX r1 hr1 s q v)
  rw [hsp.1, hsp.2]
  let eV : Seed (Fin 2) (extLab L deg) (r1.1 - 1) ≃ Cube (2 ^ (r1.1 - 1)) :=
    (prop64LevelRWordEquiv r1 hr1 s q).trans (wordToCubeEquiv (r1.1 - 1))
  have hL : wordToCube (T.genAt (r1.1 - 1) (by omega) v'.1) = eV v'.1 := by
    dsimp only [T]; rw [prop64Tower_prefix_genAt]; rfl
  have hnbr : (T.graph ⟨r1.1 - 1, by omega⟩).nbr v'.1
        (extLabEquiv deg ⟨r1.1 - 1, by omega⟩ v'.2) =
      eV.symm (eV v'.1 + Gi (prop64ExtractX r1 hr1 s q v)) := by
    have hjlt : r1.1 - 1 < r1.1 := by omega
    have hj0 : ¬ (r1.1 - 1 < r1.1 - 1) := by omega
    dsimp only [T]
    simp only [prop64Tower, extendTowerAtR, hjlt, ↓reduceDIte, hj0, relabelEdges]
    dsimp only [prop64LevelRCayleyGraph, relabelEdges, LabelledGraph.transport, cayley]
    rfl
  have hR : wordToCube (T.genAt (r1.1 - 1) (by omega)
      ((T.graph ⟨r1.1 - 1, by omega⟩).nbr v'.1 (extLabEquiv deg ⟨r1.1 - 1, by omega⟩ v'.2))) =
      eV v'.1 + Gi (prop64ExtractX r1 hr1 s q v) := by
    rw [hnbr]; dsimp only [T]; rw [prop64Tower_prefix_genAt]
    exact eV.apply_symm_apply _
  rw [hL, hR, ← add_assoc, cube_add_self, zero_add]

private theorem prop64Tower_levelR1_q_ne {L : ℕ} (r1 : Fin L) (hr1 : 1 ≤ r1.1)
    {s q : ℕ} (hq1 : 1 ≤ q) (hq : q ≤ s) (Gi : Cube s → Cube (2 ^ (r1.1 - 1)))
    (vL : Seed (Fin 2) (extLab L (extendDeg L r1 (prop64BaseDeg r1 s q))) r1.1)
    (eR : extLab L (extendDeg L r1 (prop64BaseDeg r1 s q)) r1.1) :
    prop64CubeToFinEquiv q (cubeTakeLast hq (prop64ExtractX r1 hr1 s q
        (((prop64Tower r1 hr1 hq1 hq Gi).graph r1).nbr vL
          (extLabEquiv (prop64Tower r1 hr1 hq1 hq Gi).deg r1 eR)))) ≠
      prop64CubeToFinEquiv q (cubeTakeLast hq (prop64ExtractX r1 hr1 s q vL)) := by
  let eV := prop64LevelR1Equiv r1 hr1 hq
  have hv : ∀ w : Seed (Fin 2) (extLab L (extendDeg L r1 (prop64BaseDeg r1 s q))) r1.1,
      prop64CubeToFinEquiv q (cubeTakeLast hq (prop64ExtractX r1 hr1 s q w)) = (eV w).2 :=
    fun _ => rfl
  have h1 : ¬ (r1.1 < r1.1) := lt_irrefl _
  have hw2 : 2 ≤ 2 ^ q := le_trans (by decide : 2 ≤ 2 ^ 1) (two_pow_le_two_pow hq1)
  simp only [prop64Tower, extendTowerAtR, h1, ↓reduceDIte, relabelEdges]
  dsimp only [prop64LevelR1NoLoopGraph, relabelEdges, LabelledGraph.transport, tensorGraph]
  rw [hv, hv, Equiv.apply_symm_apply eV, Equiv.symm_symm]
  exact noLoopCompleteGraph_nbr_ne hw2 _ _

private theorem fFmwl_eq_one_of_forall {m w ℓ : ℕ} (h : Cube m → Fin w)
    (x : Fin ℓ → Cube m × Cube m) (hx : ∀ k : Fin ℓ, h (x k).1 ≠ h (x k).2) : fFmwl h x = 1 := by
  unfold fFmwl; simp [hx]

private theorem prop64_construct_from_inj (k_m k_ℓ s t q : ℕ) (hk_m : 3 ≤ k_m) (ht1 : 1 ≤ t)
    (hq1 : 1 ≤ q) (hq_le_s : q ≤ s) {lam : ℝ} (hlam0 : 0 ≤ lam) (hKw : 1 / ((2 ^ q : ℝ) - 1) ≤ lam)
    (G : Fin t → Cube s → Cube (2 ^ (k_m - 1)))
    (hG_bias : ∀ (i : Fin t) (a : Cube (2 ^ (k_m - 1))), a ≠ 0 → |bias (G i) a| ≤ lam)
    (hG_inj : Function.Injective (fun x : Fin t → Cube s => ∑ i : Fin t, G i (x i))) :
    ∃ (T : Fin t → INWGraphTower 2 (k_m + 1 + k_ℓ)) (h : Cube (2 ^ k_m) → Fin (2 ^ q)),
      (∀ i : Fin t, SatisfiesConstraint (T i) (fun _ => lam)) ∧
      ∀ z : ∀ i : Fin t, Seed (Fin 2) (extLab (k_m + 1 + k_ℓ) (T i).deg) (k_m + 1 + k_ℓ),
        fFmwl h (wordToPairs k_m k_ℓ (inwXorGen T z)) = 1 := by
  let L := k_m + 1 + k_ℓ
  let r1 : Fin L := ⟨k_m, by omega⟩
  have hr1 : 1 ≤ r1.1 := by dsimp only [r1]; omega
  let T : Fin t → INWGraphTower 2 L := fun i => prop64Tower r1 hr1 hq1 hq_le_s (G i)
  let R : Cube (2 ^ (r1.1 - 1)) → Fin (2 ^ q) := fun y =>
    if hy : ∃ x : Fin t → Cube s, (∑ i : Fin t, G i (x i)) = y then
      prop64CubeToFinEquiv q (cubeTakeLast hq_le_s ((Classical.choose hy) ⟨0, ht1⟩))
    else ⟨0, Nat.two_pow_pos q⟩
  have hR_spec : ∀ x : Fin t → Cube s,
      R (∑ i : Fin t, G i (x i)) = prop64CubeToFinEquiv q (cubeTakeLast hq_le_s (x ⟨0, ht1⟩)) := by
    intro x; have hy : ∃ x' : Fin t → Cube s, (∑ i : Fin t, G i (x' i)) = ∑ i : Fin t, G i (x i) := ⟨x, rfl⟩
    dsimp only [R]; simp only [hy, ↓reduceDIte]; congr 2; exact congrFun (hG_inj (Classical.choose_spec hy)) ⟨0, ht1⟩
  have hm_eq : 2 ^ k_m = 2 ^ ((k_m - 1) + 1) := by congr 1; omega
  let h : Cube (2 ^ k_m) → Fin (2 ^ q) := fun u =>
    let u' := Equiv.cast (congrArg Cube hm_eq) u; R (cubeLeft u' + cubeRight u')
  refine ⟨T, h, fun i => prop64Tower_sat r1 hr1 hq1 hq_le_s (G i) hlam0 (hG_bias i) hKw, fun z => ?_⟩
  apply fFmwl_eq_one_of_forall; intro idx
  obtain ⟨u, hpair⟩ := prop64Tower_genAt_pair_sub hk_m T k_ℓ le_rfl z idx
  change h (wordToPairs k_m k_ℓ (inwXorGenAt T L le_rfl z) idx).1 ≠
    h (wordToPairs k_m k_ℓ (inwXorGenAt T L le_rfl z) idx).2
  rw [hpair]
  have hsum_eq : ∀ v : ∀ i : Fin t, Seed (Fin 2) (extLab L (T i).deg) r1.1,
      h (wordToCube (inwXorGenAt T r1.1 r1.2.le v)) =
        prop64CubeToFinEquiv q (cubeTakeLast hq_le_s (prop64ExtractX r1 hr1 s q (v ⟨0, ht1⟩))) := by
    intro v; dsimp only [h, inwXorGenAt]
    rw [wordToCube_finXorWord, cast_cube_sum hm_eq, cubeLeft_sum, cubeRight_sum, ← Finset.sum_add_distrib]
    have hterm : ∀ i : Fin t,
        cubeLeft (Equiv.cast (congrArg Cube hm_eq) (wordToCube ((T i).genAt r1.1 r1.2.le (v i)))) +
          cubeRight (Equiv.cast (congrArg Cube hm_eq) (wordToCube ((T i).genAt r1.1 r1.2.le (v i)))) =
        G i (prop64ExtractX r1 hr1 s q (v i)) := fun i =>
      prop64Tower_single_xor r1 hr1 hq1 hq_le_s (G i) hm_eq (v i)
    rw [Finset.sum_congr rfl fun i _ => hterm i]; exact hR_spec (fun i => prop64ExtractX r1 hr1 s q (v i))
  have hsplit_u := inwXorGenAt_succ T r1.1 r1.2 u
  change h (wordToCube (inwXorGenAt T (r1.1 + 1) r1.2 u : Word (Fin 2) r1.1 × Word (Fin 2) r1.1).1) ≠
    h (wordToCube (inwXorGenAt T (r1.1 + 1) r1.2 u : Word (Fin 2) r1.1 × Word (Fin 2) r1.1).2)
  rw [hsplit_u, hsum_eq, hsum_eq]
  exact (prop64Tower_levelR1_q_ne r1 hr1 hq1 hq_le_s (G ⟨0, ht1⟩) (u ⟨0, ht1⟩).1 (u ⟨0, ht1⟩).2).symm

/-- **`Proposition 6.4` (`Hoza–Lv '25`, `INW^{⊕ t}(λ)` Defeats `F_{m,w,ℓ}`):**
for `λ ∈ (0, 1)`, powers of two `m = 2 ^ k_m ≥ 8` (`k_m ≥ 3`), `ℓ = 2 ^ k_ℓ`, under the non-vacuous
regime `4 * s ≤ m / 2` where `s = Nat.floor (2 * Real.logb 2 (1 / λ) + Real.logb 2 (m / 2)) + 10`,
there exist `t = (m / 2) / (4 * s) ≥ 1`, `w = 2 ^ q ≤ 4 / λ`, `T : Fin t → INWGraphTower 2 (k_m + 1 + k_ℓ)`
satisfying `λ`, and `h : Cube m → Fin w` such that `fFmwl h` accepts EVERY output of `inwXorGen T`. -/
theorem hozaLv25_prop6_4 {k_m k_ℓ : ℕ} (hk_m : 3 ≤ k_m) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hs_fit : 4 * (Nat.floor (2 * Real.logb 2 (1 / lam) +
      Real.logb 2 (((2 ^ (k_m - 1) : ℕ) : ℝ))) + 10) ≤ 2 ^ (k_m - 1)) :
    let m : ℕ := 2 ^ k_m
    let s := Nat.floor (2 * Real.logb 2 (1 / lam) +
      Real.logb 2 (((2 ^ (k_m - 1) : ℕ) : ℝ))) + 10
    let t := (2 ^ (k_m - 1)) / (4 * s)
    let q := Nat.clog 2 (Nat.ceil (2 / lam))
    let w : ℕ := 2 ^ q
    1 ≤ t ∧ 1 ≤ q ∧ 2 / lam ≤ (w : ℝ) ∧ (w : ℝ) ≤ 4 / lam ∧
    ∃ (T : Fin t → INWGraphTower 2 (k_m + 1 + k_ℓ)) (h : Cube m → Fin w),
      (∀ i : Fin t, SatisfiesConstraint (T i) (fun _ => lam)) ∧
      ∀ z : ∀ i : Fin t, Seed (Fin 2) (extLab (k_m + 1 + k_ℓ) (T i).deg) (k_m + 1 + k_ℓ),
        fFmwl h (wordToPairs k_m k_ℓ (inwXorGen T z)) = 1 := by
  intro m s t q w
  let n_half := 2 ^ (k_m - 1)
  obtain ⟨hs1, ht1, hs_gt, G, hG_bias, hG_inj⟩ := hozaLv25_lemma6_3 hlam0 hlam1 hs_fit
  have h2lam_gt : 2 < 2 / lam := (lt_div_iff₀ hlam0).mpr (by linarith)
  have hceil_ge3 : 3 ≤ Nat.ceil (2 / lam) := by
    have : 2 < Nat.ceil (2 / lam) := (by exact_mod_cast (h2lam_gt.trans_le (Nat.le_ceil _))); omega
  have hq_ge2 : 2 ≤ q := by
    dsimp only [q]; by_contra h; push Not at h
    have hpow := Nat.le_pow_clog (by decide : 1 < 2) (Nat.ceil (2 / lam))
    have h1 : 2 ^ Nat.clog 2 (Nat.ceil (2 / lam)) ≤ 2 ^ 1 := two_pow_le_two_pow (by omega)
    omega
  have hw_lo : 2 / lam ≤ (w : ℝ) := (Nat.le_ceil _).trans (by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (Nat.ceil (2 / lam)))
  have hw_hi : (w : ℝ) ≤ 4 / lam := by
    have hqm1 : 2 ^ (q - 1) < Nat.ceil (2 / lam) :=
      Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) (by omega)
    have h1 : (2 ^ (q - 1) : ℝ) ≤ (Nat.ceil (2 / lam) - 1 : ℕ) := by
      exact_mod_cast (by omega : 2 ^ (q - 1) ≤ Nat.ceil (2 / lam) - 1)
    have h2 : ((Nat.ceil (2 / lam) - 1 : ℕ) : ℝ) < 2 / lam := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 / lam)]
    have hpow : (w : ℝ) = 2 * (2 ^ (q - 1) : ℝ) := by
      have h2q : w = 2 * 2 ^ (q - 1) := by
        dsimp only [w]; conv_lhs => rw [show q = (q - 1) + 1 by omega, pow_succ, mul_comm]
      have h2r : (w : ℝ) = ((2 * 2 ^ (q - 1) : ℕ) : ℝ) := by exact_mod_cast h2q
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h2r
    have h4div : 2 * (2 / lam) = 4 / lam := by ring
    linarith
  have hq_le_s : q ≤ s := by
    have hlog_4 : (w : ℝ) < ((2 ^ s : ℕ) : ℝ) := by
      have hnh4 : (4 : ℝ) ≤ (n_half : ℝ) := by
        exact_mod_cast le_trans (by decide : 4 ≤ 2 ^ 2) (two_pow_le_two_pow (by omega : 2 ≤ k_m - 1))
      have h4_lt : 4 / lam < (n_half : ℝ) / lam ^ 2 := by
        have h1 : 1 < 1 / lam := (one_lt_div hlam0).mpr hlam1
        have hsq : 1 / lam < 1 / lam ^ 2 := by rw [div_lt_div_iff₀ hlam0 (sq_pos_of_pos hlam0)]; nlinarith
        nlinarith [show 4 / lam = 4 * (1 / lam) by ring,
          show (n_half : ℝ) / lam ^ 2 = (n_half : ℝ) * (1 / lam ^ 2) by ring]
      have hpow_gt : (n_half : ℝ) / lam ^ 2 < ((2 ^ s : ℕ) : ℝ) := by
        have h2exp : (n_half : ℝ) / lam ^ 2 = (2 : ℝ) ^ (2 * Real.logb 2 (1 / lam) + Real.logb 2 (n_half : ℝ)) := by
          rw [Real.rpow_add (by norm_num), mul_comm 2 (Real.logb 2 (1 / lam)), Real.rpow_mul (by norm_num),
            Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
            Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
          have hsq_eq : (1 / lam) ^ (2 : ℝ) = (1 / lam) ^ (2 : ℕ) := by
            rw [← Real.rpow_natCast (1 / lam) 2, Nat.cast_ofNat]
          rw [hsq_eq]; field_simp [hlam0.ne']
        have hs_r : ((2 ^ s : ℕ) : ℝ) = (2 : ℝ) ^ (s : ℝ) := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
        rw [h2exp, hs_r]
        exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by simpa only [n_half] using hs_gt)
      linarith
    have hw_nat_lt : 2 ^ q < 2 ^ s := by
      change (w : ℝ) < ((2 ^ s : ℕ) : ℝ) at hlog_4
      exact_mod_cast hlog_4
    by_contra hlt; push Not at hlt
    exact absurd (two_pow_le_two_pow hlt.le) (not_le_of_gt hw_nat_lt)
  have hKw : 1 / ((2 ^ q : ℝ) - 1) ≤ lam := by
    have h1le : 1 ≤ 1 / lam := (one_le_div hlam0).mpr hlam1.le
    have hw_m1 : 1 / lam ≤ (w : ℝ) - 1 := by
      have h2div : (2 : ℝ) / lam = 1 / lam + 1 / lam := by ring
      linarith
    have hwm : (1 : ℝ) / ((2 : ℝ) ^ q - 1) = 1 / ((w : ℝ) - 1) := by dsimp only [w]; push_cast; rfl
    rw [hwm, div_le_iff₀ (by linarith)]
    calc (1 : ℝ) = lam * (1 / lam) := (mul_one_div_cancel hlam0.ne').symm
      _ ≤ lam * ((w : ℝ) - 1) := mul_le_mul_of_nonneg_left hw_m1 hlam0.le
  exact ⟨ht1, by omega, hw_lo, hw_hi,
    prop64_construct_from_inj k_m k_ℓ s t q hk_m ht1 (by omega) hq_le_s hlam0.le hKw G hG_bias hG_inj⟩

/-- **`Lemma 6.5` (`Hoza–Lv '25`, Seed Length Lower Bound for `INW(λ)`):**
for every `n = 2 ^ ℓ` (`6 ≤ ℓ`) and every `lam ∈ (2 ^ (-n / 32), 1 / 2)`, every `T : INWGraphTower 2 ℓ`
satisfying `lam` has
`Real.logb 2 (1 / lam) * Real.logb 2 (((2 ^ ℓ : ℕ) : ℝ) / (16 * Real.logb 2 (1 / lam))) ≤ T.seedLen`. -/
theorem hozaLv25_lemma6_5 {ℓ : ℕ} (hℓ : 6 ≤ ℓ) (T : INWGraphTower 2 ℓ) {lam : ℝ}
    (hlam_lo : (2 : ℝ) ^ (-((2 ^ ℓ : ℕ) : ℝ) / 32) < lam) (hlam_hi : lam < 1 / 2)
    (hT : SatisfiesConstraint T (fun _ => lam)) :
    Real.logb 2 (1 / lam) *
      Real.logb 2 (((2 ^ ℓ : ℕ) : ℝ) / (16 * Real.logb 2 (1 / lam))) ≤ T.seedLen := by
  classical
  have hlam0 : 0 < lam := (Real.rpow_pos_of_pos (by norm_num) _).trans hlam_lo
  have hlam_sq_pos : 0 < lam ^ 2 := sq_pos_of_pos hlam0
  have hinv_gt4 : 4 < 1 / lam ^ 2 := by rw [lt_div_iff₀ hlam_sq_pos]; nlinarith
  have hgrow : ∀ j : ℕ, j ≤ ℓ →
      (∀ k : ℕ, k < j → (T.seedCardAt k : ℝ) + 1 ≤ 1 / lam ^ 2) → 1 ≤ j →
      2 ^ (2 ^ (j - 1) + 1) ≤ T.seedCardAt j := by
    intro j hjℓ hless hj1
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases hj1' : j = 0
      · subst hj1'
        have hlt : 0 < ℓ := by omega
        have hV2 : 2 ≤ T.seedCardAt 0 := by simp [INWGraphTower.seedCardAt_zero]
        have hne : Nonempty (Fin (T.deg ⟨0, hlt⟩)) := ⟨⟨0, T.deg_pos ⟨0, hlt⟩⟩⟩
        have hdeg2 : 2 ≤ T.deg ⟨0, hlt⟩ := by
          simpa only [Fintype.card_fin] using (hozaLv25_prop2_7 (hT ⟨0, hlt⟩) hV2).2.2 (by linarith)
        rw [T.seedCardAt_succ ⟨0, hlt⟩, T.seedCardAt_zero]; norm_num; omega
      · have hih := ih (by omega) (fun k hk => hless k (by omega)) (by omega)
        have hlt : j < ℓ := by omega
        have hV2 : 2 ≤ T.seedCardAt j := (by decide : 2 ≤ 2).trans (T.d0_le_seedCardAt hlt.le)
        have hne : Nonempty (Fin (T.deg ⟨j, hlt⟩)) := ⟨⟨0, T.deg_pos ⟨j, hlt⟩⟩⟩
        have hbd := (hozaLv25_prop2_7 (hT ⟨j, hlt⟩) hV2).1 hlam0
        rw [Fintype.card_fin] at hbd
        have hcard_eq : Fintype.card (Seed (Fin 2) (extLab ℓ T.deg) (⟨j, hlt⟩ : Fin ℓ).1) =
            T.seedCardAt j := rfl
        rw [hcard_eq] at hbd
        have hle_j := hless j (Nat.lt_succ_self j)
        have hmin_r : ((T.seedCardAt j : ℝ) + 1) / 2 ≤ 1 / (2 * lam ^ 2) := by
          have : 1 / (2 * lam ^ 2) = (1 / lam ^ 2) / 2 := by ring
          linarith
        rw [min_eq_right hmin_r] at hbd
        have h2d : T.seedCardAt j + 1 ≤ 2 * T.deg ⟨j, hlt⟩ := by
          exact_mod_cast (by linarith : (T.seedCardAt j : ℝ) + 1 ≤ 2 * (T.deg ⟨j, hlt⟩ : ℝ))
        have hmul_nat : (2 ^ (2 ^ (j - 1) + 1)) ^ 2 ≤ 2 * T.seedCardAt (j + 1) := by
          rw [T.seedCardAt_succ ⟨j, hlt⟩]
          have h1 : T.seedCardAt j ^ 2 < T.seedCardAt j * (T.seedCardAt j + 1) := by nlinarith
          have h2 : T.seedCardAt j * (T.seedCardAt j + 1) ≤ T.seedCardAt j * (2 * T.deg ⟨j, hlt⟩) :=
            Nat.mul_le_mul_left _ h2d
          have h3 : (2 ^ (2 ^ (j - 1) + 1)) ^ 2 ≤ T.seedCardAt j ^ 2 := Nat.pow_le_pow_left hih 2
          linarith
        have hpow_id : (2 ^ (2 ^ (j - 1) + 1)) ^ 2 = 2 * 2 ^ (2 ^ j + 1) := by
          have hp : 2 ^ j = 2 * 2 ^ (j - 1) := by
            conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ, mul_comm]
          rw [← pow_mul, hp]
          calc 2 ^ ((2 ^ (j - 1) + 1) * 2) = 2 ^ (1 + (2 * 2 ^ (j - 1) + 1)) := by congr 1; ring
            _ = 2 * 2 ^ (2 * 2 ^ (j - 1) + 1) := by rw [pow_add, pow_one]
        rw [hpow_id] at hmul_nat
        simpa [Nat.add_sub_cancel] using (by omega : 2 ^ (2 ^ j + 1) ≤ T.seedCardAt (j + 1))
  have hex_jStar : ∃ j : ℕ, j < ℓ ∧ 1 / lam ^ 2 < (T.seedCardAt j : ℝ) + 1 := by
    by_contra hnone; push Not at hnone
    have hlm1 : (T.seedCardAt (ℓ - 1) : ℝ) + 1 ≤ 1 / lam ^ 2 := hnone (ℓ - 1) (by omega)
    have hcard_lm1 : 2 ^ (2 ^ (ℓ - 2) + 1) ≤ T.seedCardAt (ℓ - 1) :=
      hgrow (ℓ - 1) (by omega) (fun k hk => hnone k (by omega)) (by omega)
    have h1' : (2 : ℝ) ^ (((2 ^ ℓ : ℕ) : ℝ) / 16) < ((2 ^ (2 ^ (ℓ - 2) + 1) : ℕ) : ℝ) := by
      have hpow_l : 2 ^ ℓ = 16 * 2 ^ (ℓ - 4) := by
        conv_lhs => rw [show ℓ = 4 + (ℓ - 4) by omega, pow_add]; norm_num
      have hcmp : 2 ^ (ℓ - 4) < 2 ^ (ℓ - 2) + 1 := by
        have := two_pow_le_two_pow (by omega : ℓ - 4 ≤ ℓ - 2); omega
      have hexp_eq : ((2 ^ ℓ : ℕ) : ℝ) / 16 = ((2 ^ (ℓ - 4) : ℕ) : ℝ) := by
        rw [hpow_l, Nat.cast_mul]; norm_num
      rw [hexp_eq, Real.rpow_natCast]
      exact_mod_cast Nat.pow_lt_pow_right (by norm_num) hcmp
    have hinv_upper : 1 / lam ^ 2 < (2 : ℝ) ^ (((2 ^ ℓ : ℕ) : ℝ) / 16) := by
      have hsq : (2 : ℝ) ^ (-((2 ^ ℓ : ℕ) : ℝ) / 16) < lam ^ 2 := by
        have hp := pow_lt_pow_left₀ hlam_lo (Real.rpow_pos_of_pos (by norm_num) _).le (by decide : 2 ≠ 0)
        have heq : ((2 : ℝ) ^ (-((2 ^ ℓ : ℕ) : ℝ) / 32)) ^ 2 = (2 : ℝ) ^ (-((2 ^ ℓ : ℕ) : ℝ) / 16) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
        linarith
      have h1 := one_div_lt_one_div_of_lt (Real.rpow_pos_of_pos (by norm_num) _) hsq
      have hpow_inv : 1 / (2 : ℝ) ^ (-((2 ^ ℓ : ℕ) : ℝ) / 16) = (2 : ℝ) ^ (((2 ^ ℓ : ℕ) : ℝ) / 16) := by
        rw [one_div, ← Real.rpow_neg (by norm_num)]; congr 1; ring
      exact h1.trans_eq hpow_inv
    have hcard_lm1_r : ((2 ^ (2 ^ (ℓ - 2) + 1) : ℕ) : ℝ) ≤ (T.seedCardAt (ℓ - 1) : ℝ) := by
      exact_mod_cast hcard_lm1
    linarith
  let jStar := Nat.find hex_jStar
  have hjStar_spec := Nat.find_spec hex_jStar
  have hjStar_min : ∀ k < jStar, (T.seedCardAt k : ℝ) + 1 ≤ 1 / lam ^ 2 := fun k hk => by
    have hnot := Nat.find_min hex_jStar hk; push Not at hnot; exact hnot (hk.trans hjStar_spec.1)
  have hjStar_pos : 1 ≤ jStar := by
    by_contra h0; have hzj : jStar = 0 := by omega
    have hs0 : 1 / lam ^ 2 < (T.seedCardAt jStar : ℝ) + 1 := hjStar_spec.2
    rw [hzj, T.seedCardAt_zero] at hs0; linarith
  have hlog1 : 1 < Real.logb 2 (1 / lam) := by
    have h2 : 2 < 1 / lam := (lt_div_iff₀ hlam0).mpr (by linarith)
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ < Real.logb 2 (1 / lam) := Real.logb_lt_logb (by norm_num) (by norm_num) h2
  have hjStar_ub : (jStar : ℝ) ≤ Real.logb 2 (Real.logb 2 (1 / lam)) + 3 := by
    by_cases hj1 : jStar = 1
    · have hpos := Real.logb_pos (by norm_num : (1 : ℝ) < 2) hlog1; rw [hj1]; push_cast; linarith
    · have hj2 : 2 ≤ jStar := by omega
      have hcard_m1 := hgrow (jStar - 1) (by omega) (fun k hk => hjStar_min k (by omega)) (by omega)
      have hle_m1 := hjStar_min (jStar - 1) (by omega)
      have hpow_lt : (2 : ℝ) ^ ((2 ^ (jStar - 2) + 1 : ℕ) : ℝ) < 1 / lam ^ 2 := by
        have h1 : ((2 ^ (2 ^ (jStar - 2) + 1) : ℕ) : ℝ) ≤ (T.seedCardAt (jStar - 1) : ℝ) := by
          exact_mod_cast hcard_m1
        rw [Real.rpow_natCast]; push_cast at h1 ⊢; linarith
      have hlog_sq : ((2 ^ (jStar - 2) + 1 : ℕ) : ℝ) < 2 * Real.logb 2 (1 / lam) := by
        have h2 : ((2 ^ (jStar - 2) + 1 : ℕ) : ℝ) < Real.logb 2 (1 / lam ^ 2) := by
          calc ((2 ^ (jStar - 2) + 1 : ℕ) : ℝ)
              = Real.logb 2 ((2 : ℝ) ^ ((2 ^ (jStar - 2) + 1 : ℕ) : ℝ)) := by
                  rw [Real.logb_rpow (by norm_num) (by norm_num)]
            _ < Real.logb 2 (1 / lam ^ 2) := Real.logb_lt_logb (by norm_num) (by positivity) hpow_lt
        have heq : Real.logb 2 (1 / lam ^ 2) = 2 * Real.logb 2 (1 / lam) := by
          rw [show (1 : ℝ) / lam ^ 2 = (1 / lam) ^ 2 by ring, Real.logb_pow]; simp
        linarith
      have hpow_lt2 : (2 : ℝ) ^ (jStar - 2) < 2 * Real.logb 2 (1 / lam) := by push_cast at hlog_sq; linarith
      have hj_log : (jStar - 2 : ℝ) < 1 + Real.logb 2 (Real.logb 2 (1 / lam)) := by
        calc (jStar - 2 : ℝ) = ((jStar - 2 : ℕ) : ℝ) := by rw [Nat.cast_sub hj2]; norm_num
          _ = Real.logb 2 ((2 : ℝ) ^ ((jStar - 2 : ℕ) : ℝ)) := by
              rw [Real.logb_rpow (by norm_num) (by norm_num)]
          _ < Real.logb 2 (2 * Real.logb 2 (1 / lam)) := by
              rw [Real.rpow_natCast]; exact Real.logb_lt_logb (by norm_num) (by positivity) hpow_lt2
          _ = 1 + Real.logb 2 (Real.logb 2 (1 / lam)) := by
              rw [Real.logb_mul (by norm_num) (by linarith), Real.logb_self_eq_one (by norm_num)]
      linarith
  have hmono_seed : ∀ a b : ℕ, a ≤ b → b ≤ ℓ → T.seedCardAt a ≤ T.seedCardAt b := by
    intro a b hab hbℓ
    induction b with
    | zero => have ha0 : a = 0 := (by omega); subst ha0; rfl
    | succ b ih =>
      by_cases heq : a = b + 1
      · subst heq; rfl
      · have hb_lt : b < ℓ := by omega
        rw [T.seedCardAt_succ ⟨b, hb_lt⟩]
        exact (ih (by omega) hb_lt.le).trans (Nat.le_mul_of_pos_right _ (T.deg_pos ⟨b, hb_lt⟩))
  have hdeg_tail : ∀ j : Fin ℓ, jStar ≤ j.1 →
      2 * Real.logb 2 (1 / lam) - 1 ≤ Real.logb 2 (T.deg j : ℝ) := fun j hj => by
    have hV2 : 2 ≤ T.seedCardAt j.1 := (by decide : 2 ≤ 2).trans (T.d0_le_seedCardAt j.2.le)
    have hne : Nonempty (Fin (T.deg j)) := ⟨⟨0, T.deg_pos j⟩⟩
    have hbd := (hozaLv25_prop2_7 (hT j) hV2).1 hlam0
    rw [Fintype.card_fin] at hbd
    have hcard_eq : Fintype.card (Seed (Fin 2) (extLab ℓ T.deg) j.1) = T.seedCardAt j.1 := rfl
    rw [hcard_eq] at hbd
    have hlt_inv : 1 / lam ^ 2 < (T.seedCardAt j.1 : ℝ) + 1 := by
      have : (T.seedCardAt jStar : ℝ) ≤ (T.seedCardAt j.1 : ℝ) := by exact_mod_cast hmono_seed jStar j.1 hj j.2.le
      linarith [hjStar_spec.2]
    have hmin_l : 1 / (2 * lam ^ 2) ≤ ((T.seedCardAt j.1 : ℝ) + 1) / 2 := by
      have : 1 / (2 * lam ^ 2) = (1 / lam ^ 2) / 2 := by ring
      linarith
    rw [min_eq_left hmin_l] at hbd
    have hlog_inv : 2 * Real.logb 2 (1 / lam) - 1 = Real.logb 2 (1 / (2 * lam ^ 2)) := by
      rw [show (1 : ℝ) / (2 * lam ^ 2) = (1 / lam) ^ 2 / 2 by ring,
        Real.logb_div (ne_of_gt (by positivity) : (1 / lam) ^ 2 ≠ 0) (by norm_num),
        Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
      simp
    rw [hlog_inv]; exact Real.logb_le_logb_of_le (by norm_num) (by positivity) hbd
  have hseed_tail : ((ℓ - jStar : ℕ) : ℝ) * (2 * Real.logb 2 (1 / lam) - 1) ≤ T.seedLen := by
    let S : Finset (Fin ℓ) := Finset.univ.filter fun j : Fin ℓ => jStar ≤ j.1
    have hS_card : S.card = ℓ - jStar := by
      let eS : { j : Fin ℓ // jStar ≤ j.1 } ≃ Fin (ℓ - jStar) :=
        { toFun := fun j => ⟨j.1.1 - jStar, by have := j.1.2; omega⟩
          invFun := fun k => ⟨⟨jStar + k.1, by have := k.2; omega⟩, Nat.le_add_right _ _⟩
          left_inv := fun j => Subtype.ext (Fin.ext (by have := j.2; simp; omega))
          right_inv := fun k => Fin.ext (by simp) }
      simpa [S, Fintype.card_subtype] using Fintype.card_congr eS
    have hsum_tail : ∑ _j ∈ S, (2 * Real.logb 2 (1 / lam) - 1) ≤ ∑ j : Fin ℓ, Real.logb 2 (T.deg j : ℝ) :=
      (Finset.sum_le_sum fun j hj => hdeg_tail j (Finset.mem_filter.mp hj).2).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun j _ _ =>
          Real.logb_nonneg (by norm_num) (by exact_mod_cast T.deg_pos j))
    rw [Finset.sum_const, hS_card, nsmul_eq_mul] at hsum_tail
    rw [T.seedLen_eq_sum (by norm_num : 0 < 2)]
    linarith [Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by norm_num : (1 : ℝ) ≤ 2)]
  have h16log_lt : 16 * Real.logb 2 (1 / lam) < ((2 ^ ℓ : ℕ) : ℝ) := by
    have h1 : 1 / lam < (2 : ℝ) ^ (((2 ^ ℓ : ℕ) : ℝ) / 32) := by
      have h := one_div_lt_one_div_of_lt (Real.rpow_pos_of_pos (by norm_num) _) hlam_lo
      have hpow_inv : 1 / (2 : ℝ) ^ (-((2 ^ ℓ : ℕ) : ℝ) / 32) = (2 : ℝ) ^ (((2 ^ ℓ : ℕ) : ℝ) / 32) := by
        rw [one_div, ← Real.rpow_neg (by norm_num)]; congr 1; ring
      exact h.trans_eq hpow_inv
    have hlog_lt : Real.logb 2 (1 / lam) < ((2 ^ ℓ : ℕ) : ℝ) / 32 := by
      calc Real.logb 2 (1 / lam)
          < Real.logb 2 ((2 : ℝ) ^ (((2 ^ ℓ : ℕ) : ℝ) / 32)) :=
            Real.logb_lt_logb (by norm_num) (by positivity) h1
        _ = ((2 ^ ℓ : ℕ) : ℝ) / 32 := Real.logb_rpow (by norm_num) (by norm_num)
    linarith
  have hlog_ratio : Real.logb 2 (((2 ^ ℓ : ℕ) : ℝ) / (16 * Real.logb 2 (1 / lam))) ≤
      ((ℓ - jStar : ℕ) : ℝ) := by
    have hdiv_eq : Real.logb 2 (((2 ^ ℓ : ℕ) : ℝ) / (16 * Real.logb 2 (1 / lam))) =
        (ℓ : ℝ) - Real.logb 2 (Real.logb 2 (1 / lam)) - 4 := by
      rw [Real.logb_div (by positivity) (by positivity),
        show ((2 ^ ℓ : ℕ) : ℝ) = (2 : ℝ) ^ ℓ by push_cast; rfl, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num), mul_one, Real.logb_mul (by norm_num) (by linarith),
        show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      ring
    rw [hdiv_eq, Nat.cast_sub hjStar_spec.1.le]; linarith
  have hlog_ratio_nn : 0 ≤ Real.logb 2 (((2 ^ ℓ : ℕ) : ℝ) / (16 * Real.logb 2 (1 / lam))) :=
    Real.logb_nonneg (by norm_num) ((one_le_div (by positivity)).mpr h16log_lt.le)
  calc Real.logb 2 (1 / lam) * Real.logb 2 (((2 ^ ℓ : ℕ) : ℝ) / (16 * Real.logb 2 (1 / lam)))
      ≤ (2 * Real.logb 2 (1 / lam) - 1) *
          Real.logb 2 (((2 ^ ℓ : ℕ) : ℝ) / (16 * Real.logb 2 (1 / lam))) :=
          mul_le_mul_of_nonneg_right (by linarith) hlog_ratio_nn
    _ ≤ (2 * Real.logb 2 (1 / lam) - 1) * ((ℓ - jStar : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hlog_ratio (by linarith)
    _ = ((ℓ - jStar : ℕ) : ℝ) * (2 * Real.logb 2 (1 / lam) - 1) := by ring
    _ ≤ T.seedLen := hseed_tail

private theorem exp_neg_five_lt_one_div_130 : Real.exp (-5 : ℝ) < 1 / 130 := by
  have hpow : (21 / 20 : ℝ) ^ 100 ≤ Real.exp (1 / 20 : ℝ) ^ 100 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 / 20 : ℝ)]) 100
  rw [← Real.exp_nat_mul, show ((100 : ℕ) : ℝ) * (1 / 20 : ℝ) = 5 by norm_num] at hpow
  have hexp5 : (130 : ℝ) < Real.exp 5 := by linarith [show (130 : ℝ) < (21 / 20 : ℝ) ^ 100 by norm_num]
  rw [Real.exp_neg, ← one_div]; exact (div_lt_div_iff₀ (Real.exp_pos 5) (by norm_num)).mpr (by linarith)

private theorem tower_cast_congr {n1 n2 : ℕ} (hn : n1 = n2) :
    (∀ (T : INWGraphTower 2 n1) (lam : ℝ),
      SatisfiesConstraint T (fun _ => lam) →
      SatisfiesConstraint (Equiv.cast (congrArg (INWGraphTower 2) hn) T) (fun _ => lam)) ∧
    (∀ (t : ℕ) (T : Fin t → INWGraphTower 2 n1)
      (z : ∀ i : Fin t, Seed (Fin 2) (extLab n2 (Equiv.cast (congrArg (INWGraphTower 2) hn) (T i)).deg) n2),
      ∃ z0 : ∀ i : Fin t, Seed (Fin 2) (extLab n1 (T i).deg) n1,
        cast (congrArg (Word (Fin 2)) hn.symm)
          (inwXorGen (fun i => Equiv.cast (congrArg (INWGraphTower 2) hn) (T i)) z) =
        inwXorGen T z0) ∧
    (∀ (T' : INWGraphTower 2 n2) (g : Word (Fin 2) n1 → ℝ),
      avg (fun z : Seed (Fin 2) (extLab n2 T'.deg) n2 =>
        g (cast (congrArg (Word (Fin 2)) hn.symm) (T'.gen z))) =
      avg (fun z : Seed (Fin 2) (extLab n1 (Equiv.cast (congrArg (INWGraphTower 2) hn.symm) T').deg) n1 =>
        g ((Equiv.cast (congrArg (INWGraphTower 2) hn.symm) T').gen z))) := by
  subst hn; exact ⟨fun _ _ h => h, fun _ _ z => ⟨z, rfl⟩, fun _ _ => rfl⟩

/-- **`Theorem 1.10` (`Hoza–Lv '25`, Repaired at `λ ∈ (10000 (log₂ n) / n, 1 / 2)` per
`[F-HOZALV25-1]`):**
For every `e_n ≥ 20` (`n = 2 ^ e_n`) and every `λ ∈ (10000 · e_n / n, 1 / 2)`:
1. Setting `c = 1 / 200000` (`λ' = c λ²`), there exist powers of two `m = 2 ^ k_m ≥ 8`, `ℓ = 2 ^ k_ℓ`
   with `2 * m * ℓ = n` (`k_m + 1 + k_ℓ = e_n`), `w = 2 ^ q ≤ 4 / λ`, `t = Ω(λ n / log n) ≥ 1`,
   `T : Fin t → INWGraphTower 2 e_n` satisfying `λ`, and `h : Cube m → Fin w` such that
   - `fFmwl h` accepts EVERY output of `inwXorGen T` (error `> 0.99` against uniform `≤ 0.01`);
   - EVERY `T' ∈ INW(c λ²)` fools `fFmwl h` within `0.01` (`< 1 / 100`), while having
     seed length `≥ log₂(1 / (c λ²)) * log₂(n / (16 log₂(1 / (c λ²))))`. -/
theorem hozaLv25_thm1_10 {e_n : ℕ} (he_n : 20 ≤ e_n) {lam : ℝ}
    (hlam_lo : 10000 * (e_n : ℝ) / ((2 ^ e_n : ℕ) : ℝ) < lam) (hlam_hi : lam < 1 / 2) :
    let c : ℝ := 1 / 200000
    let lam' : ℝ := c * lam ^ 2
    ∃ (k_m k_ℓ q t : ℕ) (he_eq : k_m + 1 + k_ℓ = e_n),
      let m : ℕ := 2 ^ k_m
      let ℓ : ℕ := 2 ^ k_ℓ
      let w : ℕ := 2 ^ q
      3 ≤ k_m ∧ 1 ≤ t ∧ 1 ≤ q ∧ 2 / lam ≤ (w : ℝ) ∧ (w : ℝ) ≤ 4 / lam ∧
      ∃ (T : Fin t → INWGraphTower 2 e_n) (h : Cube m → Fin w),
        (∀ i : Fin t, SatisfiesConstraint (T i) (fun _ => lam)) ∧
        (∀ z : ∀ i : Fin t, Seed (Fin 2) (extLab e_n (T i).deg) e_n,
          fFmwl h (wordToPairs k_m k_ℓ (cast (congrArg (Word (Fin 2)) he_eq.symm)
            (inwXorGen T z))) = 1) ∧
        (∀ T' : INWGraphTower 2 e_n, SatisfiesConstraint T' (fun _ => lam') →
          |avg (fun z : Seed (Fin 2) (extLab e_n T'.deg) e_n =>
              fFmwl h (wordToPairs k_m k_ℓ (cast (congrArg (Word (Fin 2))
                he_eq.symm) (T'.gen z)))) -
            avg (fun x : Fin ℓ → Cube m × Cube m => fFmwl h x)| ≤ 1 / 100 ∧
          Real.logb 2 (1 / lam') *
            Real.logb 2 (((2 ^ e_n : ℕ) : ℝ) / (16 * Real.logb 2 (1 / lam'))) ≤ T'.seedLen) := by
  intro c lam'
  have hlam0 : 0 < lam := lt_trans (by positivity) hlam_lo
  let k_ℓ := Nat.clog 2 (Nat.ceil (20 / lam))
  let ℓ := 2 ^ k_ℓ
  have h20lam : 40 < 20 / lam := (lt_div_iff₀ hlam0).mpr (by linarith)
  have hceil41 : 41 ≤ Nat.ceil (20 / lam) := by
    exact_mod_cast (show (40 : ℝ) < (Nat.ceil (20 / lam) : ℝ) from h20lam.trans_le (Nat.le_ceil _))
  have hk_ℓ_ge6 : 6 ≤ k_ℓ := by
    by_contra h; push Not at h
    have hpow : 2 ^ k_ℓ ≤ 32 := (two_pow_le_two_pow (by omega : k_ℓ ≤ 5)).trans_eq (by decide)
    have hc : 41 ≤ 2 ^ k_ℓ := hceil41.trans (Nat.le_pow_clog (by decide : 1 < 2) (Nat.ceil (20 / lam)))
    omega
  have hℓ_lo : 20 / lam ≤ (ℓ : ℝ) := (Nat.le_ceil _).trans (by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (Nat.ceil (20 / lam)))
  have hℓ_hi : (ℓ : ℝ) ≤ 40 / lam := by
    have hlt := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) (by omega : 1 < Nat.ceil (20 / lam))
    have h1Nat : 2 ^ (k_ℓ - 1) ≤ Nat.ceil (20 / lam) - 1 := by
      change 2 ^ ((Nat.clog 2 (Nat.ceil (20 / lam))).pred) ≤ _; omega
    have h1 : (2 ^ (k_ℓ - 1) : ℝ) ≤ (Nat.ceil (20 / lam) - 1 : ℕ) := by exact_mod_cast h1Nat
    have h2 : ((Nat.ceil (20 / lam) - 1 : ℕ) : ℝ) < 20 / lam := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 20 / lam)]
    have hpow : (ℓ : ℝ) = 2 * (2 ^ (k_ℓ - 1) : ℝ) := by
      have : 2 ^ k_ℓ = 2 * 2 ^ (k_ℓ - 1) := by
        conv_lhs => rw [show k_ℓ = (k_ℓ - 1) + 1 by omega, pow_succ, mul_comm]
      dsimp only [ℓ]; rw [this]; push_cast; ring
    have h40eq : 2 * (20 / lam) = 40 / lam := by ring
    linarith
  have hkℓ_lt : k_ℓ + 4 ≤ e_n := by
    have hpow_lt : 2 ^ (k_ℓ + 4) < 2 ^ e_n := by
      have h640eq : (40 / lam) * 16 = 640 / lam := by ring
      have h40 : (ℓ : ℝ) * 16 ≤ 640 / lam := by linarith
      have hlam_inv : 640 / lam < ((2 ^ e_n : ℕ) : ℝ) := (div_lt_iff₀ hlam0).mpr (by
        have he20 : (20 : ℝ) ≤ (e_n : ℝ) := by exact_mod_cast he_n
        have h2 := (div_lt_iff₀ (by positivity : 0 < ((2 ^ e_n : ℕ) : ℝ))).mp hlam_lo
        linarith)
      have hpow_r : ((2 ^ (k_ℓ + 4) : ℕ) : ℝ) < ((2 ^ e_n : ℕ) : ℝ) := by
        have hnat : ((2 ^ (k_ℓ + 4) : ℕ) : ℝ) = (ℓ : ℝ) * 16 := by
          rw [pow_add, Nat.cast_mul]; dsimp only [ℓ]; norm_num
        linarith
      exact_mod_cast hpow_r
    by_contra h; push Not at h; exact absurd (two_pow_le_two_pow (by omega : e_n ≤ k_ℓ + 4)) (not_le_of_gt hpow_lt)
  let k_m := e_n - 1 - k_ℓ
  have hk_m : 3 ≤ k_m := by omega
  have he_eq : k_m + 1 + k_ℓ = e_n := by omega
  have hs_fit : 4 * (Nat.floor (2 * Real.logb 2 (1 / lam) +
      Real.logb 2 (((2 ^ (k_m - 1) : ℕ) : ℝ))) + 10) ≤ 2 ^ (k_m - 1) := by
    have hn_half_gt : 62 * (e_n : ℝ) ≤ ((2 ^ (k_m - 1) : ℕ) : ℝ) := by
      have hm_eq : 2 ^ e_n = 4 * ℓ * 2 ^ (k_m - 1) := by
        rw [show e_n = 2 + k_ℓ + (k_m - 1) by omega, pow_add, pow_add]; dsimp only [ℓ]; norm_num
      have h2e := (div_lt_iff₀ (by positivity : 0 < ((2 ^ e_n : ℕ) : ℝ))).mp hlam_lo
      have h2e_r : ((2 ^ e_n : ℕ) : ℝ) = 4 * (ℓ : ℝ) * ((2 ^ (k_m - 1) : ℕ) : ℝ) := by exact_mod_cast hm_eq
      rw [h2e_r] at h2e
      have hlam_l : lam * (ℓ : ℝ) ≤ 40 := by rw [← le_div_iff₀' hlam0]; exact hℓ_hi
      have h4l : lam * (4 * (ℓ : ℝ)) ≤ 160 := by linarith
      have h160_lt : 10000 * (e_n : ℝ) < 160 * ((2 ^ (k_m - 1) : ℕ) : ℝ) :=
        lt_of_lt_of_le (by linarith) (mul_le_mul_of_nonneg_right h4l (by positivity))
      linarith
    have h1lam_lt : 1 / lam < ((2 ^ e_n : ℕ) : ℝ) := (div_lt_iff₀ hlam0).mpr (by
      have he2 : (1 : ℝ) < 10000 * (e_n : ℝ) := by have : (20 : ℝ) ≤ (e_n : ℝ) := (by exact_mod_cast he_n); linarith
      linarith [(div_lt_iff₀ (by positivity : 0 < ((2 ^ e_n : ℕ) : ℝ))).mp hlam_lo])
    have hm_lt : ((2 ^ (k_m - 1) : ℕ) : ℝ) ≤ ((2 ^ e_n : ℕ) : ℝ) := by exact_mod_cast two_pow_le_two_pow (by omega)
    have hlog1 : Real.logb 2 (1 / lam) ≤ (e_n : ℝ) := by
      calc Real.logb 2 (1 / lam) ≤ Real.logb 2 ((2 : ℝ) ^ e_n) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) (by simpa using h1lam_lt.le)
        _ = (e_n : ℝ) := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    have hlog2 : Real.logb 2 (((2 ^ (k_m - 1) : ℕ) : ℝ)) ≤ (e_n : ℝ) := by
      calc Real.logb 2 (((2 ^ (k_m - 1) : ℕ) : ℝ)) ≤ Real.logb 2 ((2 : ℝ) ^ e_n) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) (by simpa using hm_lt)
        _ = (e_n : ℝ) := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    have hfloor_le : (Nat.floor (2 * Real.logb 2 (1 / lam) +
        Real.logb 2 (((2 ^ (k_m - 1) : ℕ) : ℝ))) : ℝ) ≤ 3 * (e_n : ℝ) := by
      have harg_nn : 0 ≤ 2 * Real.logb 2 (1 / lam) + Real.logb 2 (((2 ^ (k_m - 1) : ℕ) : ℝ)) :=
        add_nonneg (mul_nonneg (by norm_num) (Real.logb_nonneg (by norm_num)
          ((one_le_div hlam0).mpr (by linarith : lam ≤ 1))))
          (Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.one_le_two_pow))
      exact (Nat.floor_le harg_nn).trans (by linarith)
    have he_20 : (20 : ℝ) ≤ (e_n : ℝ) := by exact_mod_cast he_n
    have hfloor_add : ((Nat.floor (2 * Real.logb 2 (1 / lam) +
        Real.logb 2 (((2 ^ (k_m - 1) : ℕ) : ℝ))) + 10 : ℕ) : ℝ) ≤ 3 * (e_n : ℝ) + 10 := by
      rw [Nat.cast_add, Nat.cast_ofNat]; linarith
    have hbd_r : ((4 * (Nat.floor (2 * Real.logb 2 (1 / lam) +
        Real.logb 2 (((2 ^ (k_m - 1) : ℕ) : ℝ))) + 10) : ℕ) : ℝ) ≤ ((2 ^ (k_m - 1) : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]; linarith
    exact_mod_cast hbd_r
  obtain ⟨ht1, hq1, hw_lo, hw_hi, T_raw, h, hT_sat, hT_hit⟩ :=
    hozaLv25_prop6_4 (k_ℓ := k_ℓ) hk_m hlam0 (by linarith : lam < 1) hs_fit
  let T : Fin _ → INWGraphTower 2 e_n := fun i => Equiv.cast (congrArg (INWGraphTower 2) he_eq) (T_raw i)
  refine ⟨k_m, k_ℓ, Nat.clog 2 (Nat.ceil (2 / lam)), (2 ^ (k_m - 1)) /
      (4 * (Nat.floor (2 * Real.logb 2 (1 / lam) +
        Real.logb 2 (((2 ^ (k_m - 1) : ℕ) : ℝ))) + 10)),
    he_eq, hk_m, ht1, hq1, hw_lo, hw_hi, T, h, fun i => ?_, fun z => ?_, fun T' hT' => ?_⟩
  · exact (tower_cast_congr he_eq).1 (T_raw i) lam (hT_sat i)
  · obtain ⟨z0, hz0⟩ := (tower_cast_congr he_eq).2.1 _ T_raw z
    rw [hz0]; exact hT_hit z0
  · let T'_raw : INWGraphTower 2 (k_m + 1 + k_ℓ) := Equiv.cast (congrArg (INWGraphTower 2) he_eq.symm) T'
    have hT'_raw : SatisfiesConstraint T'_raw (fun _ => lam') := (tower_cast_congr he_eq.symm).1 T' lam' hT'
    have hlam'_nn : 0 ≤ lam' := by positivity
    have havg_eq :
        avg (fun z : Seed (Fin 2) (extLab e_n T'.deg) e_n =>
          fFmwl h (wordToPairs k_m k_ℓ (cast (congrArg (Word (Fin 2)) he_eq.symm) (T'.gen z)))) =
        avg (fun z : Seed (Fin 2) (extLab (k_m + 1 + k_ℓ) T'_raw.deg) (k_m + 1 + k_ℓ) =>
          fFmwl h (wordToPairs k_m k_ℓ (T'_raw.gen z))) :=
      (tower_cast_congr he_eq).2.2 T' (fun w => fFmwl h (wordToPairs k_m k_ℓ w))
    have hlem62 := hozaLv25_lemma6_2 h T'_raw hlam'_nn hT'_raw
    have hw_r : (1 : ℝ) - 1 / ((2 ^ Nat.clog 2 (Nat.ceil (2 / lam)) : ℕ) : ℝ) ≤ 1 - lam / 4 := by
      have h4w : lam * ((2 ^ Nat.clog 2 (Nat.ceil (2 / lam)) : ℕ) : ℝ) ≤ 4 := by
        rw [← le_div_iff₀' hlam0]; exact hw_hi
      have hdiv : lam / 4 ≤ 1 / ((2 ^ Nat.clog 2 (Nat.ceil (2 / lam)) : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
      linarith
    have hp1 : (1 - lam / 4) ^ ℓ ≤ Real.exp (-5 : ℝ) := by
      have h1e : 1 - lam / 4 ≤ Real.exp (- (lam / 4)) := by linarith [Real.add_one_le_exp (- (lam / 4))]
      calc (1 - lam / 4) ^ ℓ ≤ (Real.exp (- (lam / 4))) ^ ℓ := pow_le_pow_left₀ (by linarith) h1e ℓ
        _ = Real.exp ((ℓ : ℝ) * (- (lam / 4))) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp (-5 : ℝ) := Real.exp_le_exp.mpr (by
            have := mul_le_mul_of_nonneg_right hℓ_lo (by linarith : 0 ≤ lam / 4)
            have hid : 20 / lam * (lam / 4) = 5 := by field_simp [hlam0.ne']; norm_num
            linarith)
    have hpow_bd : (1 - 1 / ((2 ^ Nat.clog 2 (Nat.ceil (2 / lam)) : ℕ) : ℝ)) ^ ℓ ≤ Real.exp (-5 : ℝ) := by
      have hnn : 0 ≤ 1 - 1 / ((2 ^ Nat.clog 2 (Nat.ceil (2 / lam)) : ℕ) : ℝ) := by
        have h1 : (1 : ℝ) ≤ ((2 ^ Nat.clog 2 (Nat.ceil (2 / lam)) : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
        linarith [div_le_one_of_le₀ h1 (by positivity : (0 : ℝ) ≤ _)]
      exact (pow_le_pow_left₀ hnn hw_r ℓ).trans hp1
    have hlam_term : lam' * (((2 ^ Nat.clog 2 (Nat.ceil (2 / lam)) : ℕ) : ℝ) * (ℓ : ℝ) + (ℓ : ℝ) - 1) ≤
        1 / 1000 := by
      have hw1_le : ((2 ^ Nat.clog 2 (Nat.ceil (2 / lam)) : ℕ) : ℝ) + 1 ≤ 5 / lam := by
        have h5eq : (5 : ℝ) / lam = 4 / lam + 1 / lam := by ring
        have h1le : 1 ≤ 1 / lam := (one_le_div hlam0).mpr (by linarith : lam ≤ 1)
        linarith [hw_hi]
      have hmul : (((2 ^ Nat.clog 2 (Nat.ceil (2 / lam)) : ℕ) : ℝ) + 1) * (ℓ : ℝ) ≤ 200 / lam ^ 2 := by
        calc _ ≤ (5 / lam) * (40 / lam) := mul_le_mul hw1_le hℓ_hi (by positivity) (by positivity)
          _ = 200 / lam ^ 2 := by ring
      calc lam' * (((2 ^ Nat.clog 2 (Nat.ceil (2 / lam)) : ℕ) : ℝ) * (ℓ : ℝ) + (ℓ : ℝ) - 1)
          ≤ lam' * (200 / lam ^ 2) := mul_le_mul_of_nonneg_left (by linarith) hlam'_nn
        _ = 1 / 1000 := by dsimp only [lam', c]; field_simp [hlam0.ne']; norm_num
    have hgen_lt : avg (fun z : Seed (Fin 2) (extLab e_n T'.deg) e_n =>
          fFmwl h (wordToPairs k_m k_ℓ (cast (congrArg (Word (Fin 2)) he_eq.symm) (T'.gen z)))) < 1 / 100 := by
      rw [havg_eq]
      calc avg _ ≤ (1 - 1 / ((2 ^ Nat.clog 2 (Nat.ceil (2 / lam)) : ℕ) : ℝ)) ^ ℓ +
              lam' * (((2 ^ Nat.clog 2 (Nat.ceil (2 / lam)) : ℕ) : ℝ) * (ℓ : ℝ) + (ℓ : ℝ) - 1) := hlem62
        _ ≤ Real.exp (-5 : ℝ) + 1 / 1000 := add_le_add hpow_bd hlam_term
        _ < 1 / 130 + 1 / 1000 := by linarith [exp_neg_five_lt_one_div_130]
        _ < 1 / 100 := by norm_num
    have huni_lt : avg (fun x : Fin ℓ → Cube (2 ^ k_m) × Cube (2 ^ k_m) => fFmwl h x) < 1 / 100 := by
      have hprod_eq : ∀ x : Fin ℓ → Cube (2 ^ k_m) × Cube (2 ^ k_m),
          fFmwl h x = ∏ idx : Fin ℓ, if h (x idx).1 ≠ h (x idx).2 then (1 : ℝ) else 0 := by
        intro x; unfold fFmwl; split_ifs with h1
        · exact (Finset.prod_eq_one fun idx _ => by simp [h1 idx]).symm
        · push Not at h1; obtain ⟨idx₀, hidx₀⟩ := h1
          exact (Finset.prod_eq_zero (Finset.mem_univ idx₀) (by simp [hidx₀])).symm
      simp_rw [hprod_eq]
      rw [avg_fin_pi_prod (B := Cube (2 ^ k_m) × Cube (2 ^ k_m)) ℓ
          (fun _ p => if h p.1 ≠ h p.2 then (1 : ℝ) else 0), Finset.prod_const, Finset.card_fin]
      let p_u : Fin (2 ^ Nat.clog 2 (Nat.ceil (2 / lam))) → ℝ := fun u =>
        avg (fun x : Cube (2 ^ k_m) => if h x = u then (1 : ℝ) else 0)
      have hsum1 : ∑ u, p_u u = 1 := by
        dsimp only [p_u]; rw [← avg_sum]
        have hpt : (fun x : Cube (2 ^ k_m) => ∑ u, if h x = u then (1 : ℝ) else 0) = fun _ => 1 :=
          funext fun x => by simp
        rw [hpt, avg_const]
      have hcs_w : 1 / ((2 ^ Nat.clog 2 (Nat.ceil (2 / lam)) : ℕ) : ℝ) ≤ ∑ u, p_u u ^ 2 := by
        have hcs := finset_sq_sum_le_card_mul_sum_sq Finset.univ p_u
        rw [hsum1, one_pow, Finset.card_univ, Fintype.card_fin] at hcs
        rwa [div_le_iff₀ (by positivity : 0 < ((2 ^ Nat.clog 2 (Nat.ceil (2 / lam)) : ℕ) : ℝ)), mul_comm]
      have hone_step : avg (fun p : Cube (2 ^ k_m) × Cube (2 ^ k_m) =>
          if h p.1 ≠ h p.2 then (1 : ℝ) else 0) = 1 - ∑ u, p_u u ^ 2 := by
        have hind : ∀ p : Cube (2 ^ k_m) × Cube (2 ^ k_m), (if h p.1 ≠ h p.2 then (1 : ℝ) else 0) =
            1 - ∑ u, (if h p.1 = u then (1 : ℝ) else 0) * (if h p.2 = u then (1 : ℝ) else 0) := fun p => by
          have hterm : ∀ u, (if h p.1 = u then (1 : ℝ) else 0) * (if h p.2 = u then (1 : ℝ) else 0) =
              if u = h p.1 then (if h p.1 = h p.2 then (1 : ℝ) else 0) else 0 := fun u => by
            by_cases hu : u = h p.1
            · subst hu
              by_cases hp : h p.1 = h p.2
              · simp [hp]
              · simp [hp, Ne.symm hp]
            · have hne : h p.1 ≠ u := fun h' => hu h'.symm
              simp [hu, hne]
          rw [Finset.sum_congr rfl fun u _ => hterm u, Finset.sum_ite_eq' Finset.univ (h p.1)]
          simp only [Finset.mem_univ, ite_true]
          by_cases hp : h p.1 = h p.2 <;> simp [hp]
        simp_rw [hind]; rw [avg_sub, avg_const, avg_sum]; congr 1
        refine Finset.sum_congr rfl fun u _ => ?_; rw [avg_prod]
        have hin : ∀ x : Cube (2 ^ k_m), avg (fun y : Cube (2 ^ k_m) =>
            (if h x = u then (1 : ℝ) else 0) * (if h y = u then (1 : ℝ) else 0)) =
            (if h x = u then (1 : ℝ) else 0) * p_u u := fun x => avg_const_mul _ _
        simp_rw [hin, avg_mul_const]; dsimp only [p_u]; ring
      have hs_nn : 0 ≤ avg (fun p : Cube (2 ^ k_m) × Cube (2 ^ k_m) => if h p.1 ≠ h p.2 then (1 : ℝ) else 0) :=
        avg_nonneg fun _ => by split_ifs <;> norm_num
      have hs_le : avg (fun p : Cube (2 ^ k_m) × Cube (2 ^ k_m) => if h p.1 ≠ h p.2 then (1 : ℝ) else 0) ≤
          1 - 1 / ((2 ^ Nat.clog 2 (Nat.ceil (2 / lam)) : ℕ) : ℝ) := by rw [hone_step]; linarith
      calc (avg _) ^ ℓ ≤ (1 - 1 / ((2 ^ Nat.clog 2 (Nat.ceil (2 / lam)) : ℕ) : ℝ)) ^ ℓ :=
            pow_le_pow_left₀ hs_nn hs_le ℓ
        _ ≤ Real.exp (-5 : ℝ) := hpow_bd
        _ < 1 / 130 := exp_neg_five_lt_one_div_130
        _ < 1 / 100 := by norm_num
    have hgen_nn : 0 ≤ avg (fun z : Seed (Fin 2) (extLab e_n T'.deg) e_n => fFmwl h (wordToPairs k_m k_ℓ
        (cast (congrArg (Word (Fin 2)) he_eq.symm) (T'.gen z)))) :=
      avg_nonneg fun _ => by unfold fFmwl; split_ifs <;> norm_num
    have huni_nn : 0 ≤ avg (fun x : Fin ℓ → Cube (2 ^ k_m) × Cube (2 ^ k_m) => fFmwl h x) :=
      avg_nonneg fun _ => by unfold fFmwl; split_ifs <;> norm_num
    refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
    have hlam'_lo : (2 : ℝ) ^ (-((2 ^ e_n : ℕ) : ℝ) / 32) < lam' := by
      have h32_all : ∀ m : ℕ, 20 ≤ m → 32 * (2 * m + 18) ≤ 2 ^ m := fun m hm => by
        induction m with
        | zero => omega
        | succ k ih =>
          by_cases hk : k < 20
          · have hk19 : k = 19 := (by omega); subst hk19; decide
          · have ih' := ih (by omega); rw [pow_succ', two_mul]; omega
      have h32_r : (32 : ℝ) * (2 * (e_n : ℝ) + 18) ≤ ((2 ^ e_n : ℕ) : ℝ) := by exact_mod_cast h32_all e_n he_n
      have h2pow : (2 : ℝ) ^ (-((2 ^ e_n : ℕ) : ℝ) / 32) ≤ (2 : ℝ) ^ (-(2 * (e_n : ℝ) + 18)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h2_1 : (1 : ℝ) < 10000 * (e_n : ℝ) := by have : (20 : ℝ) ≤ (e_n : ℝ) := (by exact_mod_cast he_n); linarith
      have hlam_big : (1 : ℝ) / ((2 ^ e_n : ℕ) : ℝ) < lam :=
        lt_of_le_of_lt (div_le_div_of_nonneg_right h2_1.le (by positivity)) hlam_lo
      have hsq : 1 / ((2 ^ (2 * e_n) : ℕ) : ℝ) < lam ^ 2 := by
        have hp := pow_lt_pow_left₀ hlam_big (by positivity) (by decide : 2 ≠ 0)
        simpa [one_div_pow, ← pow_mul, mul_comm e_n 2] using hp
      have hid : (2 : ℝ) ^ (-(2 * (e_n : ℝ) + 18)) =
          (1 / (2 ^ 18 : ℝ)) * (1 / ((2 ^ (2 * e_n) : ℕ) : ℝ)) := by
        rw [show -(2 * (e_n : ℝ) + 18) = -((2 * e_n : ℕ) : ℝ) - ((18 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_sub (by norm_num), Real.rpow_neg (by norm_num), Real.rpow_natCast, Real.rpow_natCast]
        push_cast; ring
      have hinv_c : (1 / (2 ^ 18 : ℝ)) < 1 / 200000 := one_div_lt_one_div_of_lt (by norm_num) (by norm_num)
      dsimp only [lam', c]
      calc (2 : ℝ) ^ (-((2 ^ e_n : ℕ) : ℝ) / 32) ≤ (2 : ℝ) ^ (-(2 * (e_n : ℝ) + 18)) := h2pow
        _ = (1 / (2 ^ 18 : ℝ)) * (1 / ((2 ^ (2 * e_n) : ℕ) : ℝ)) := hid
        _ < (1 / 200000 : ℝ) * (1 / ((2 ^ (2 * e_n) : ℕ) : ℝ)) := mul_lt_mul_of_pos_right hinv_c (by positivity)
        _ < (1 / 200000 : ℝ) * lam ^ 2 := mul_lt_mul_of_pos_left hsq (by norm_num)
    exact hozaLv25_lemma6_5 (by omega) T' hlam'_lo (by dsimp only [lam', c]; nlinarith [hlam_hi]) hT'

/-- **`[F-HOZALV25-1]` Pigeonhole Refutation of Printed `Theorem 1.10` (`λ ≥ 1000 / n`) vs. Repaired Regime:**
at `n = 2 ^ 30` and `λ = 1001 / 2 ^ 30 > 1000 / n`, picking `ℓ = 2 ^ 25 ∈ [19 / λ, 38 / λ]` yields
`m = 16` (`m / 2 = 8`), forcing `2 log₂(1 / λ) + log₂(m / 2) > 43 > 8` (`λ < 2 ^ (-8)`), so NO
injective `G_1 ⊕ ... ⊕ G_t : Cube s ^ t → Cube 8` exists (`t ≥ 1`), whereas `n = 2 ^ 30, λ = 1 / 2 ^ 10`
satisfies the repaired regime `10000 * 30 / 2 ^ 30 < 1 / 2 ^ 10 < 1 / 2`. -/
theorem hozalv25_f1_thm1_10_pigeonhole_refutation :
    let n : ℕ := 2 ^ 30
    let lam : ℝ := 1001 / (n : ℝ)
    let k_ℓ : ℕ := 25
    let m : ℕ := n / (2 * 2 ^ k_ℓ)
    (1000 / (n : ℝ) < lam ∧ lam < 1 / 2) ∧
    (19 / lam ≤ ((2 ^ k_ℓ : ℕ) : ℝ) ∧ ((2 ^ k_ℓ : ℕ) : ℝ) ≤ 38 / lam) ∧
    (m / 2 = 8 ∧ lam ≤ (2 : ℝ) ^ (-((m / 2 : ℕ) : ℝ))) ∧
    (∀ (s t : ℕ), 1 ≤ t →
      2 * Real.logb 2 (1 / lam) + Real.logb 2 ((m / 2 : ℕ) : ℝ) < (s : ℝ) →
      ∀ G : Fin t → Cube s → Cube (m / 2),
        ¬ Function.Injective (fun x : Fin t → Cube s => ∑ i : Fin t, G i (x i))) ∧
    (10000 * (30 : ℝ) / ((2 ^ 30 : ℕ) : ℝ) < (1 : ℝ) / (2 ^ 10 : ℕ) ∧
      (1 : ℝ) / ((2 ^ 10 : ℕ) : ℝ) < 1 / 2) := by
  intro n lam k_ℓ m
  have hm8 : m / 2 = 8 := by decide
  have htiny : lam ≤ (2 : ℝ) ^ (-((m / 2 : ℕ) : ℝ)) := by rw [hm8]; dsimp only [lam, n]; norm_num
  refine ⟨by dsimp only [lam, n]; norm_num, by dsimp only [lam, n, k_ℓ]; norm_num,
    ⟨hm8, htiny⟩, fun s t ht hs G => ?_, by norm_num⟩
  exact hozalv25_f1_lemma6_3_pigeonhole_refutation (hm8 ▸ by omega) ht (by dsimp only [lam, n]; norm_num) htiny hs G

end CollisionDistinguisherAndThm110

end PNP.HozaLv25INWIncomparabilityCore
