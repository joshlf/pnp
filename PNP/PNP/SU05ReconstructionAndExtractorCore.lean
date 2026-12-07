/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.SU05ReedMullerCurvePRGCore

/-!
# Shaltiel–Umans (`2005`) Next-Element Reconstruction & Seeded Extractors (`SU05ReconstructionAndExtractorCore`)

This module formalizes the core pseudorandomness, algebraic reconstruction, and seeded
randomness-extractor theorems of Ronen Shaltiel and Christopher Umans, *Simple extractors for
all min-entropies and a new pseudorandom generator* (*Journal of the ACM* 52(2):172–216, 2005,
`doi:10.1145/1059513.1059516`; FOCS '01, `doi:10.1109/sfcs.2001.959941`):

1. **Flagship Theorem 1 — Exact Yao Hybrid Next-Element Predictor (`su05_yao_hybrid_next_element`):**
   - Over finite domains using exact rational (`ℚ`) finite sums, defines the `m + 1` hybrid
     distributions `hybridProb f A D i`: the first `i` symbols are taken from `suPRG f A m x`
     and the remaining `m - i` symbols are uniform in `𝔽_p`.
   - Proves the exact telescoping identity
     `prgAcceptProb f A m D - unifAcceptProb m D = ∑ i : Fin m, (hybridProb ... (i+1) - hybridProb ... i)`.
   - Extracts an index `i : Fin m`, a fixed suffix `suf : Fin (m - i.val - 1) → ZMod p`, and an
     explicit next-element predictor `P` (using `D` as a single oracle call with a fixed suffix
     and a random guess `r ∈ 𝔽_p`) whose prediction advantage over random guessing `1 / p` is
     at least `ε / m` (for one-sided `D`, `adv(P) ≥ ε / m`, and symmetrically for `|Δ| ≥ ε` via
     `D` or `!D`).
   - Also proves the **orbit-shift uniformity theorem (`predictor_shift_invariant_success`)**:
     because `x ↦ orbitPoint A x k` is a bijection on `𝔽_p^d`, a next-element predictor that
     predicts `f(A^i x)` from `(f(x), ..., f(A^{i-1} x))` with probability `γ` over uniform
     `x ∈ 𝔽_p^d` predicts `f(A^{k+i} x)` from `(f(A^k x), ..., f(A^{k+i-1} x))` with the exact
     same probability `γ` for every shift `k`.
2. **Flagship Theorem 2 — Small-Advice Orbit & Error-Correcting Curve Reconstruction
   (`su05_predictor_to_small_advice_reconstruction`, `su05_hardness_implies_prg`):**
   - Formalizes **iterative orbit reconstruction (`iterOrbitReconstruct`)**: given a predictor
     `P : (Fin i → ZMod p) → ZMod p` and just `i` anchor values
     `(f(x₀), f(A x₀), ..., f(A^{i-1} x₀))` (advice of only `i` field elements), recursively
     recovers `f(A^k x₀)` for every `k < L` whenever `P` is accurate along the orbit.
   - Formalizes **exact Reed–Solomon unique curve decoding**:
     - `univariate_eq_of_card_agree_gt_deg`: if two univariate polynomials `g, h ∈ 𝔽_p[T]` of
       degree `≤ r` agree on `> r` points of `𝔽_p`, then `g = h`.
     - `reedSolomon_unique_decoding`: if `2 * r + 2 * e < p`, any received word `y : ZMod p → ZMod p`
       within Hamming distance `≤ e` of a degree-`≤ r` polynomial `g` uniquely determines `g`
       (no distinct degree-`≤ r` polynomial `h` lies within Hamming distance `≤ e` of `y`).
     - `su05_curve_reconstruction_unique`: combining `restrictCurve_natDegree_le` with
       Reed–Solomon unique decoding, whenever a predictor-supplied curve oracle makes at most
       `e` errors along a degree-`≤ t` curve `C` with `2 * (r * t) + 2 * e < p`, the unique
       degree-`≤ r * t` polynomial within Hamming distance `≤ e` recovers `evalPoly P (evalCurve C a)`
       at EVERY parameter `a ∈ 𝔽_p` — including points where the predictor erred!
   - Deduces the contrapositive **Hardness-to-PRG Theorem (`su05_hardness_implies_prg`)**: if no
     small-advice `(D, suffix)` next-element predictor achieves advantage `≥ ε / m` against
     `suPRG f A m`, then `D` cannot distinguish `suPRG f A m` from uniform with advantage `≥ ε`.
3. **Flagship Theorem 3 — Min-Entropy Distributions & Reconstruction-to-Extractor Paradigm
   (`su05_min_entropy_extractor_bridge`, `su05_reconstruction_implies_extractor`):**
   - Defines concrete finite probability distributions `FinDist α` over `ℚ`, min-entropy sources
     `MinEntropySource X k` (`∀ x, X.prob x ≤ 1 / (2 ^ k : ℚ)`), statistical distance
     `statDist μ ν`, and seeded `(k, ε)`-extractors `IsSeededExtractor Ext k ε`.
   - Proves the exact **Markov bad-source decomposition** and **short-advice counting lemma**
     (`prob_subset_le_card_div_two_pow`, `bad_outcomes_prob_lt_of_short_advice`): if every
     `ε / 2`-distinguished source outcome `x` admits an injective reconstruction description of
     at most `b` bits (so at most `2 ^ b` bad outcomes exist), then for every min-entropy-`k`
     source `X` with `2 ^ b / 2 ^ k < ε / 2` (equivalently `2 ^ (k - b) > 2 / ε`, i.e.,
     `k ≥ b + ⌈log₂(2 / ε)⌉ + 1`), the extractor output is `ε`-close to uniform in total
     variation distance!
-/

set_option autoImplicit false

namespace PNP.SU05ReconstructionAndExtractorCore

open scoped BigOperators Polynomial
open Finset PNP.SU05ReedMullerCurvePRGCore

/-! ## Section 1: Exact Finite-Sum Probabilities & Yao Hybrid Next-Element Predictor -/

/-- Uniform expectation of a rational-valued observable `g : α → ℚ` over a nonempty finite type `α`. -/
def unifExpect {α : Type*} [Fintype α] (g : α → ℚ) : ℚ :=
  (∑ a : α, g a) / (Fintype.card α : ℚ)

/-- Indicator conversion `Bool → ℚ` mapping `true ↦ 1` and `false ↦ 0`. -/
def boolToRat (b : Bool) : ℚ :=
  if b then 1 else 0

/-- `boolToRat b` lies in `[0, 1]`. -/
theorem boolToRat_nonneg (b : Bool) : 0 ≤ boolToRat b := by
  cases b <;> norm_num [boolToRat]

/-- `boolToRat b ≤ 1`. -/
theorem boolToRat_le_one (b : Bool) : boolToRat b ≤ 1 := by
  cases b <;> norm_num [boolToRat]

/-- Complement identity `boolToRat (!b) = 1 - boolToRat b`. -/
theorem boolToRat_not (b : Bool) : boolToRat (!b) = 1 - boolToRat b := by
  cases b <;> norm_num [boolToRat]

/-- Acceptance probability of a distinguisher `D : (Fin m → ZMod p) → Bool` on the
Shaltiel–Umans PRG `suPRG f A m` over a uniform seed `x ∈ 𝔽_p^d`. -/
def prgAcceptProb {p d m : ℕ} [NeZero p]
    (f : (Fin d → ZMod p) → ZMod p) (A : CyclicLinearGen p d)
    (D : (Fin m → ZMod p) → Bool) : ℚ :=
  unifExpect (fun x : Fin d → ZMod p => boolToRat (D (suPRG f A m x)))

/-- Acceptance probability of `D : (Fin m → ZMod p) → Bool` on the uniform distribution over
`Fin m → ZMod p`. -/
def unifAcceptProb {p m : ℕ} [NeZero p] (D : (Fin m → ZMod p) → Bool) : ℚ :=
  unifExpect (fun u : Fin m → ZMod p => boolToRat (D u))

/-- Hybrid vector splicing the first `k` coordinates of `suPRG f A m x` with the remaining
coordinates of `u : Fin m → ZMod p`: coordinate `j` takes `suPRG f A m x j` if `j.val < k`,
and `u j` otherwise. -/
def hybridVec {p d m : ℕ} (f : (Fin d → ZMod p) → ZMod p) (A : CyclicLinearGen p d)
    (k : ℕ) (x : Fin d → ZMod p) (u : Fin m → ZMod p) : Fin m → ZMod p :=
  fun j => if j.val < k then suPRG f A m x j else u j

/-- Hybrid `0` is identically the uniform vector `u`. -/
@[simp] theorem hybridVec_zero {p d m : ℕ} (f : (Fin d → ZMod p) → ZMod p)
    (A : CyclicLinearGen p d) (x : Fin d → ZMod p) (u : Fin m → ZMod p) :
    hybridVec f A 0 x u = u := by
  funext j
  simp [hybridVec]

/-- Hybrid `m` is identically the PRG output `suPRG f A m x`. -/
@[simp] theorem hybridVec_full {p d m : ℕ} (f : (Fin d → ZMod p) → ZMod p)
    (A : CyclicLinearGen p d) (x : Fin d → ZMod p) (u : Fin m → ZMod p) :
    hybridVec f A m x u = suPRG f A m x := by
  funext j
  simp [hybridVec, j.isLt]

/-- Acceptance probability of `D` on the `k`-th Yao hybrid distribution (`0 ≤ k ≤ m`). -/
def hybridAcceptProb {p d m : ℕ} [NeZero p]
    (f : (Fin d → ZMod p) → ZMod p) (A : CyclicLinearGen p d)
    (D : (Fin m → ZMod p) → Bool) (k : ℕ) : ℚ :=
  unifExpect (fun xu : (Fin d → ZMod p) × (Fin m → ZMod p) =>
    boolToRat (D (hybridVec f A k xu.1 xu.2)))

/-- Hybrid `0` acceptance probability equals `unifAcceptProb D`. -/
theorem hybridAcceptProb_zero {p d m : ℕ} [hp : Fact p.Prime]
    (f : (Fin d → ZMod p) → ZMod p) (A : CyclicLinearGen p d)
    (D : (Fin m → ZMod p) → Bool) :
    hybridAcceptProb f A D 0 = unifAcceptProb D := by
  unfold hybridAcceptProb unifAcceptProb unifExpect
  simp only [hybridVec_zero, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
  have hpos : (Fintype.card (Fin d → ZMod p) : ℚ) ≠ 0 := by
    have hp0 : 0 < p := hp.out.pos
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    exact_mod_cast (pow_pos hp0 d).ne'
  rw [mul_div_mul_left _ _ hpos]

/-- Hybrid `m` acceptance probability equals `prgAcceptProb f A D`. -/
theorem hybridAcceptProb_full {p d m : ℕ} [hp : Fact p.Prime]
    (f : (Fin d → ZMod p) → ZMod p) (A : CyclicLinearGen p d)
    (D : (Fin m → ZMod p) → Bool) :
    hybridAcceptProb f A D m = prgAcceptProb f A D := by
  unfold hybridAcceptProb prgAcceptProb unifExpect
  simp only [hybridVec_full, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
  have hpos : (Fintype.card (Fin m → ZMod p) : ℚ) ≠ 0 := by
    have hp0 : 0 < p := hp.out.pos
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    exact_mod_cast (pow_pos hp0 m).ne'
  rw [← Finset.mul_sum, mul_comm (Fintype.card (Fin d → ZMod p) : ℚ), mul_div_mul_left _ _ hpos]

/-- **Exact hybrid telescoping identity:** the distinguishing gap `prgAcceptProb - unifAcceptProb`
equals the exact sum of the `m` adjacent hybrid differences. -/
theorem prg_sub_unif_eq_sum_hybrids {p d m : ℕ} [Fact p.Prime]
    (f : (Fin d → ZMod p) → ZMod p) (A : CyclicLinearGen p d)
    (D : (Fin m → ZMod p) → Bool) :
    prgAcceptProb f A D - unifAcceptProb D =
      ∑ i : Fin m, (hybridAcceptProb f A D (i.val + 1) - hybridAcceptProb f A D i.val) := by
  rw [← hybridAcceptProb_full f A D, ← hybridAcceptProb_zero f A D]
  rw [Fin.sum_univ_eq_sum_range (fun k => hybridAcceptProb f A D (k + 1) - hybridAcceptProb f A D k)]
  exact (Finset.sum_range_sub (fun k => hybridAcceptProb f A D k) m).symm

/-- Given a distinguisher `D : (Fin m → ZMod p) → Bool`, index `i : Fin m`, a prefix
`pref : Fin i.val → ZMod p`, a candidate `i`-th symbol `y : ZMod p`, and a fixed suffix
vector `u : Fin m → ZMod p` (only coordinates `j > i` are read), assemble the full `m`-vector
`(pref, y, u_{>i})`. -/
def spliceAt {p m : ℕ} (i : Fin m) (pref : Fin i.val → ZMod p) (y : ZMod p)
    (u : Fin m → ZMod p) : Fin m → ZMod p :=
  fun j =>
    if hlt : j.val < i.val then pref ⟨j.val, hlt⟩
    else if j = i then y
    else u j

/-- The `i`-symbol prefix of `suPRG f A m x` as a vector in `Fin i.val → ZMod p`. -/
def prgPrefix {p d m : ℕ} (f : (Fin d → ZMod p) → ZMod p) (A : CyclicLinearGen p d)
    (i : Fin m) (x : Fin d → ZMod p) : Fin i.val → ZMod p :=
  fun j => f (orbitPoint A x j.val)

/-- Splicing `prgPrefix f A i x`, the true next value `f (orbitPoint A x i.val)`, and `u`
reproduces `hybridVec f A (i.val + 1) x u` identically. -/
theorem spliceAt_true_eq_hybrid_succ {p d m : ℕ} (f : (Fin d → ZMod p) → ZMod p)
    (A : CyclicLinearGen p d) (i : Fin m) (x : Fin d → ZMod p) (u : Fin m → ZMod p) :
    spliceAt i (prgPrefix f A i x) (f (orbitPoint A x i.val)) u =
      hybridVec f A (i.val + 1) x u := by
  funext j
  unfold spliceAt prgPrefix hybridVec suPRG
  by_cases hlt : j.val < i.val
  · have hlt1 : j.val < i.val + 1 := Nat.lt_succ_of_lt hlt
    simp [hlt, hlt1]
  · by_cases heq : j = i
    · subst heq
      simp
    · have hneq : j.val ≠ i.val := fun h => heq (Fin.ext h)
      have hnot : ¬ j.val < i.val + 1 := by omega
      simp [hlt, heq, hnot]

/-- Splicing `prgPrefix f A i x`, the random symbol `u i`, and `u` reproduces
`hybridVec f A i.val x u` identically. -/
theorem spliceAt_rand_eq_hybrid {p d m : ℕ} (f : (Fin d → ZMod p) → ZMod p)
    (A : CyclicLinearGen p d) (i : Fin m) (x : Fin d → ZMod p) (u : Fin m → ZMod p) :
    spliceAt i (prgPrefix f A i x) (u i) u = hybridVec f A i.val x u := by
  funext j
  unfold spliceAt prgPrefix hybridVec suPRG
  by_cases hlt : j.val < i.val
  · simp [hlt]
  · by_cases heq : j = i
    · subst heq
      simp
    · simp [hlt, heq]

/-- **Yao randomized next-element predictor** built from a distinguisher `D : (Fin m → ZMod p) → Bool`,
an index `i : Fin m`, a fixed suffix `u : Fin m → ZMod p`, and a fresh coin pair `(y, z) ∈ 𝔽_p × 𝔽_p`:
it queries `D` on `(pref, y, u_{>i})`; if `D` accepts it outputs `y`, otherwise it outputs `z`
(or an independent random symbol in `𝔽_p`). -/
def yaoNextPredictor {p m : ℕ} (D : (Fin m → ZMod p) → Bool) (i : Fin m)
    (u : Fin m → ZMod p) (y z : ZMod p) (pref : Fin i.val → ZMod p) : ZMod p :=
  if D (spliceAt i pref y u) then y else z

/-- Exact success probability of `yaoNextPredictor D i u` (averaged over random coins
`(y, z) ∈ 𝔽_p × 𝔽_p` and uniform seed `x ∈ 𝔽_p^d`) in predicting `f (orbitPoint A x i.val)`
from `prgPrefix f A i x`. -/
def yaoPredictorSuccessProb {p d m : ℕ} [NeZero p]
    (f : (Fin d → ZMod p) → ZMod p) (A : CyclicLinearGen p d)
    (D : (Fin m → ZMod p) → Bool) (i : Fin m) (u : Fin m → ZMod p) : ℚ :=
  unifExpect (fun xyz : (Fin d → ZMod p) × ZMod p × ZMod p =>
    boolToRat (decide (yaoNextPredictor D i u xyz.2.1 xyz.2.2 (prgPrefix f A i xyz.1) =
      f (orbitPoint A xyz.1 i.val))))

/-- Exact fixed-suffix hybrid distinguishing gap at index `i` for suffix `u`:
`Pr_x[D(pref_i(x), f(A^i x), u_{>i}) = 1] - Pr_{x, y}[D(pref_i(x), y, u_{>i}) = 1]`. -/
def suffixHybridGap {p d m : ℕ} [NeZero p]
    (f : (Fin d → ZMod p) → ZMod p) (A : CyclicLinearGen p d)
    (D : (Fin m → ZMod p) → Bool) (i : Fin m) (u : Fin m → ZMod p) : ℚ :=
  unifExpect (fun x : Fin d → ZMod p =>
    boolToRat (D (spliceAt i (prgPrefix f A i x) (f (orbitPoint A x i.val)) u))) -
  unifExpect (fun xy : (Fin d → ZMod p) × ZMod p =>
    boolToRat (D (spliceAt i (prgPrefix f A i xy.1) xy.2 u)))

/-- **Exact Yao next-element identity (per fixed suffix `u`):**
averaging over `(y, z) ∈ 𝔽_p × 𝔽_p`, the randomized predictor `yaoNextPredictor D i u` predicts
`f(A^i x)` with probability **exactly** `1 / p + (1 / p) * suffixHybridGap f A D i u`! -/
theorem yaoPredictorSuccessProb_eq {p d m : ℕ} [hp : Fact p.Prime]
    (f : (Fin d → ZMod p) → ZMod p) (A : CyclicLinearGen p d)
    (D : (Fin m → ZMod p) → Bool) (i : Fin m) (u : Fin m → ZMod p) :
    yaoPredictorSuccessProb f A D i u =
      (1 : ℚ) / p + ((1 : ℚ) / p) * suffixHybridGap f A D i u := by
  have hp_pos : (0 : ℚ) < p := by exact_mod_cast hp.out.pos
  have hp_ne : (p : ℚ) ≠ 0 := hp_pos.ne'
  have hcardX : (Fintype.card (Fin d → ZMod p) : ℚ) ≠ 0 := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    exact_mod_cast (pow_pos hp.out.pos d).ne'
  -- Inner sum over `z : ZMod p` for fixed `x, y`:
  have hinner_z : ∀ (x : Fin d → ZMod p) (y : ZMod p),
      (∑ z : ZMod p,
        boolToRat (decide (yaoNextPredictor D i u y z (prgPrefix f A i x) =
          f (orbitPoint A x i.val)))) =
      (p : ℚ) * boolToRat (D (spliceAt i (prgPrefix f A i x) y u)) *
          boolToRat (decide (y = f (orbitPoint A x i.val))) +
        (1 - boolToRat (D (spliceAt i (prgPrefix f A i x) y u))) := by
    intro x y
    unfold yaoNextPredictor
    cases hD : D (spliceAt i (prgPrefix f A i x) y u)
    · -- `D = false`: returns `z`, which equals `f(A^i x)` for exactly `1` choice of `z ∈ ZMod p`.
      simp only [Bool.false_eq_true, ↓reduceIte, boolToRat, mul_zero, zero_mul, sub_zero, zero_add]
      simp
    · -- `D = true`: returns `y`, independent of `z`, summing `p` copies of `1[y = f(A^i x)]`.
      simp only [↓reduceIte, boolToRat, mul_one, sub_self, add_zero]
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  -- Now sum over `y : ZMod p` for fixed `x`:
  have hinner_y : ∀ x : Fin d → ZMod p,
      (∑ y : ZMod p, ∑ z : ZMod p,
        boolToRat (decide (yaoNextPredictor D i u y z (prgPrefix f A i x) =
          f (orbitPoint A x i.val)))) =
      (p : ℚ) + (p : ℚ) * boolToRat (D (spliceAt i (prgPrefix f A i x) (f (orbitPoint A x i.val)) u)) -
        ∑ y : ZMod p, boolToRat (D (spliceAt i (prgPrefix f A i x) y u)) := by
    intro x
    simp_rw [hinner_z x]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hsum1 :
        (∑ y : ZMod p, (p : ℚ) * boolToRat (D (spliceAt i (prgPrefix f A i x) y u)) *
          boolToRat (decide (y = f (orbitPoint A x i.val)))) =
        (p : ℚ) * boolToRat (D (spliceAt i (prgPrefix f A i x) (f (orbitPoint A x i.val)) u)) := by
      have hite : ∀ y : ZMod p,
          (p : ℚ) * boolToRat (D (spliceAt i (prgPrefix f A i x) y u)) *
            boolToRat (decide (y = f (orbitPoint A x i.val))) =
          if y = f (orbitPoint A x i.val) then
            (p : ℚ) * boolToRat (D (spliceAt i (prgPrefix f A i x) y u))
          else 0 := by
        intro y
        by_cases hy : y = f (orbitPoint A x i.val) <;> simp [hy, boolToRat]
      simp_rw [hite]
      simp
    have hsum2 : (∑ _y : ZMod p, (1 : ℚ)) = (p : ℚ) := by
      simp [ZMod.card]
    rw [hsum1, hsum2]
    ring
  -- Assemble the full sum over `x, y, z`:
  unfold yaoPredictorSuccessProb suffixHybridGap unifExpect
  simp only [Fintype.sum_prod_type, Fintype.card_prod, ZMod.card, Nat.cast_mul]
  simp_rw [hinner_y]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum]
  field_simp [hcardX, hp_ne]
  ring

/-- Averaging `suffixHybridGap f A D i u` over uniform `u : Fin m → ZMod p` equals the exact
adjacent hybrid difference `hybridAcceptProb f A D (i.val + 1) - hybridAcceptProb f A D i.val`. -/
theorem unifExpect_suffixHybridGap_eq {p d m : ℕ} [hp : Fact p.Prime]
    (f : (Fin d → ZMod p) → ZMod p) (A : CyclicLinearGen p d)
    (D : (Fin m → ZMod p) → Bool) (i : Fin m) :
    unifExpect (fun u : Fin m → ZMod p => suffixHybridGap f A D i u) =
      hybridAcceptProb f A D (i.val + 1) - hybridAcceptProb f A D i.val := by
  have hp_pos : 0 < p := hp.out.pos
  have hcardX : (Fintype.card (Fin d → ZMod p) : ℚ) ≠ 0 := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    exact_mod_cast (pow_pos hp_pos d).ne'
  have hcardU : (Fintype.card (Fin m → ZMod p) : ℚ) ≠ 0 := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    exact_mod_cast (pow_pos hp_pos m).ne'
  have hp_ne : (p : ℚ) ≠ 0 := by exact_mod_cast hp_pos.ne'
  -- First, show `∑ u, ∑ y, g (spliceAt i pref y u) = p * ∑ u, g (hybridVec f A i.val x u)`
  -- by reindexing `(u, y) ↦ (Function.update u i y, u i)`.
  have hswap : ∀ x : Fin d → ZMod p,
      (∑ u : Fin m → ZMod p, ∑ y : ZMod p,
        boolToRat (D (spliceAt i (prgPrefix f A i x) y u))) =
      (p : ℚ) * ∑ u : Fin m → ZMod p,
        boolToRat (D (hybridVec f A i.val x u)) := by
    intro x
    let e : (Fin m → ZMod p) × ZMod p ≃ (Fin m → ZMod p) × ZMod p :=
      { toFun := fun uy => (Function.update uy.1 i uy.2, uy.1 i)
        invFun := fun vy => (Function.update vy.1 i vy.2, vy.1 i)
        left_inv := fun ⟨u, y⟩ => by
          ext j
          · by_cases hj : j = i <;> simp [hj]
          · simp
        right_inv := fun ⟨v, y⟩ => by
          ext j
          · by_cases hj : j = i <;> simp [hj]
          · simp }
    have hbi :
        (∑ uy : (Fin m → ZMod p) × ZMod p,
          boolToRat (D (spliceAt i (prgPrefix f A i x) uy.2 uy.1))) =
        (∑ vy : (Fin m → ZMod p) × ZMod p,
          boolToRat (D (hybridVec f A i.val x vy.1))) := by
      refine Fintype.sum_equiv e _ _ fun ⟨u, y⟩ => ?_
      change boolToRat (D (spliceAt i (prgPrefix f A i x) y u)) =
        boolToRat (D (hybridVec f A i.val x (Function.update u i y)))
      congr 2
      rw [← spliceAt_rand_eq_hybrid f A i x (Function.update u i y)]
      funext j
      unfold spliceAt
      by_cases hlt : j.val < i.val
      · simp [hlt]
      · by_cases hj : j = i
        · subst hj
          simp
        · simp [hlt, hj]
    have hstep1 :
        (∑ u : Fin m → ZMod p, ∑ y : ZMod p,
          boolToRat (D (spliceAt i (prgPrefix f A i x) y u))) =
        ∑ uy : (Fin m → ZMod p) × ZMod p,
          boolToRat (D (spliceAt i (prgPrefix f A i x) uy.2 uy.1)) :=
      (Fintype.sum_prod_type (fun uy : (Fin m → ZMod p) × ZMod p =>
        boolToRat (D (spliceAt i (prgPrefix f A i x) uy.2 uy.1)))).symm
    have hstep2 :
        (∑ vy : (Fin m → ZMod p) × ZMod p,
          boolToRat (D (hybridVec f A i.val x vy.1))) =
        ∑ v : Fin m → ZMod p, ∑ _y : ZMod p,
          boolToRat (D (hybridVec f A i.val x v)) :=
      Fintype.sum_prod_type (fun vy : (Fin m → ZMod p) × ZMod p =>
        boolToRat (D (hybridVec f A i.val x vy.1)))
    rw [hstep1, hbi, hstep2]
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← Finset.mul_sum]
  -- Expand both sides and apply `spliceAt_true_eq_hybrid_succ` and `hswap`:
  unfold suffixHybridGap hybridAcceptProb unifExpect
  simp only [Fintype.sum_prod_type, Fintype.card_prod, ZMod.card, Nat.cast_mul]
  rw [Finset.sum_sub_distrib, sub_div]
  have h1 :
      (∑ u : Fin m → ZMod p,
        (∑ x : Fin d → ZMod p,
          boolToRat (D (spliceAt i (prgPrefix f A i x) (f (orbitPoint A x i.val)) u))) /
        (Fintype.card (Fin d → ZMod p) : ℚ)) / (Fintype.card (Fin m → ZMod p) : ℚ) =
      (∑ x : Fin d → ZMod p, ∑ u : Fin m → ZMod p,
        boolToRat (D (hybridVec f A (i.val + 1) x u))) /
      ((Fintype.card (Fin d → ZMod p) : ℚ) * (Fintype.card (Fin m → ZMod p) : ℚ)) := by
    simp_rw [spliceAt_true_eq_hybrid_succ]
    rw [← Finset.sum_div, Finset.sum_comm, div_div]
  have h2 :
      (∑ u : Fin m → ZMod p,
        (∑ x : Fin d → ZMod p, ∑ y : ZMod p,
          boolToRat (D (spliceAt i (prgPrefix f A i x) y u))) /
        ((Fintype.card (Fin d → ZMod p) : ℚ) * (p : ℚ))) / (Fintype.card (Fin m → ZMod p) : ℚ) =
      (∑ x : Fin d → ZMod p, ∑ u : Fin m → ZMod p,
        boolToRat (D (hybridVec f A i.val x u))) /
      ((Fintype.card (Fin d → ZMod p) : ℚ) * (Fintype.card (Fin m → ZMod p) : ℚ)) := by
    rw [← Finset.sum_div, Finset.sum_comm]
    have hsum_swap :
        (∑ x : Fin d → ZMod p, ∑ u : Fin m → ZMod p, ∑ y : ZMod p,
          boolToRat (D (spliceAt i (prgPrefix f A i x) y u))) =
        (p : ℚ) * ∑ x : Fin d → ZMod p, ∑ u : Fin m → ZMod p,
          boolToRat (D (hybridVec f A i.val x u)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => hswap x
    rw [hsum_swap]
    set S : ℚ := ∑ x : Fin d → ZMod p, ∑ u : Fin m → ZMod p,
      boolToRat (D (hybridVec f A i.val x u))
    set cX : ℚ := (Fintype.card (Fin d → ZMod p) : ℚ)
    set cU : ℚ := (Fintype.card (Fin m → ZMod p) : ℚ)
    field_simp [hcardX, hcardU, hp_ne]
  rw [h1, h2]

/-- Standard averaging principle on a nonempty finite type: there exists an element achieving at
least the uniform expectation. -/
theorem exists_ge_unifExpect {α : Type*} [Fintype α] [Nonempty α] (g : α → ℚ) :
    ∃ a : α, unifExpect g ≤ g a := by
  by_contra h
  push Not at h
  have hcard_pos : (0 : ℚ) < (Fintype.card α : ℚ) := by exact_mod_cast Fintype.card_pos (α := α)
  have hlt : (∑ a : α, g a) < ∑ _a : α, unifExpect g :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun a _ => h a)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, unifExpect,
    mul_div_cancel₀ _ hcard_pos.ne'] at hlt
  exact lt_irrefl _ hlt

/-- **Flagship Theorem 1 (Shaltiel–Umans / Yao Hybrid Next-Element Predictor):**
If a distinguisher `D : (Fin m → ZMod p) → Bool` distinguishes `suPRG f A m` from the uniform
distribution with one-sided advantage `prgAcceptProb f A D - unifAcceptProb D ≥ ε` (`m ≥ 1`),
then there exist an index `i : Fin m`, a fixed suffix `u : Fin m → ZMod p`, and a deterministic
coin pair `(y, z) ∈ 𝔽_p × 𝔽_p` such that:
1. the fixed-suffix hybrid gap satisfies `suffixHybridGap f A D i u ≥ ε / m`;
2. the randomized next-element predictor `yaoNextPredictor D i u` predicts `f(A^i x)` from
   `(f(x), ..., f(A^{i-1} x))` with probability at least `1 / p + ε / (p * m)`; and
3. the derandomized single-oracle predictor `pref ↦ yaoNextPredictor D i u y z pref` predicts
   `f(A^i x)` on at least a `1 / p + ε / (p * m)` fraction of seeds `x ∈ 𝔽_p^d`! -/
theorem su05_yao_hybrid_next_element {p d m : ℕ} [hp : Fact p.Prime] (hm : 0 < m)
    (f : (Fin d → ZMod p) → ZMod p) (A : CyclicLinearGen p d)
    (D : (Fin m → ZMod p) → Bool) {ε : ℚ}
    (hadv : ε ≤ prgAcceptProb f A D - unifAcceptProb D) :
    ∃ (i : Fin m) (u : Fin m → ZMod p) (y z : ZMod p),
      ε / (m : ℚ) ≤ suffixHybridGap f A D i u ∧
      (1 : ℚ) / p + ε / ((p : ℚ) * (m : ℚ)) ≤ yaoPredictorSuccessProb f A D i u ∧
      (1 : ℚ) / p + ε / ((p : ℚ) * (m : ℚ)) ≤
        unifExpect (fun x : Fin d → ZMod p =>
          boolToRat (decide (yaoNextPredictor D i u y z (prgPrefix f A i x) =
            f (orbitPoint A x i.val)))) := by
  have _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.pos
  -- Step 1: Pick hybrid index `i : Fin m` with gap `≥ ε / m`.
  have hsum := prg_sub_unif_eq_sum_hybrids f A D
  have havg_i : ε / (m : ℚ) ≤
      unifExpect (fun i : Fin m => hybridAcceptProb f A D (i.val + 1) - hybridAcceptProb f A D i.val) := by
    unfold unifExpect
    rw [Fintype.card_fin, ← hsum]
    exact div_le_div_of_nonneg_right hadv hm_pos.le
  obtain ⟨i, hi⟩ := exists_ge_unifExpect
    (fun i : Fin m => hybridAcceptProb f A D (i.val + 1) - hybridAcceptProb f A D i.val)
  have hi_gap : ε / (m : ℚ) ≤ hybridAcceptProb f A D (i.val + 1) - hybridAcceptProb f A D i.val :=
    havg_i.trans hi
  -- Step 2: Fix suffix `u : Fin m → ZMod p` achieving `suffixHybridGap ≥ ε / m`.
  rw [← unifExpect_suffixHybridGap_eq f A D i] at hi_gap
  obtain ⟨u, hu⟩ := exists_ge_unifExpect (fun u : Fin m → ZMod p => suffixHybridGap f A D i u)
  have hu_gap : ε / (m : ℚ) ≤ suffixHybridGap f A D i u := hi_gap.trans hu
  -- Step 3: Evaluate randomized Yao predictor success probability.
  have hpred : (1 : ℚ) / p + ε / ((p : ℚ) * (m : ℚ)) ≤ yaoPredictorSuccessProb f A D i u := by
    rw [yaoPredictorSuccessProb_eq]
    have hmul : ((1 : ℚ) / p) * (ε / (m : ℚ)) ≤ ((1 : ℚ) / p) * suffixHybridGap f A D i u :=
      mul_le_mul_of_nonneg_left hu_gap (by positivity)
    have hrew : ((1 : ℚ) / p) * (ε / (m : ℚ)) = ε / ((p : ℚ) * (m : ℚ)) := by ring
    linarith
  -- Step 4: Fix coins `(y, z) ∈ ZMod p × ZMod p` by averaging over `(y, z)`.
  have hfactor :
      yaoPredictorSuccessProb f A D i u =
        unifExpect (fun yz : ZMod p × ZMod p =>
          unifExpect (fun x : Fin d → ZMod p =>
            boolToRat (decide (yaoNextPredictor D i u yz.1 yz.2 (prgPrefix f A i x) =
              f (orbitPoint A x i.val))))) := by
    unfold yaoPredictorSuccessProb unifExpect
    simp only [Fintype.card_prod, Nat.cast_mul]
    rw [← Finset.sum_div, div_div, Fintype.sum_prod_type]
    conv_rhs => rw [Finset.sum_comm]
  obtain ⟨⟨y, z⟩, hyz⟩ := exists_ge_unifExpect (fun yz : ZMod p × ZMod p =>
    unifExpect (fun x : Fin d → ZMod p =>
      boolToRat (decide (yaoNextPredictor D i u yz.1 yz.2 (prgPrefix f A i x) =
        f (orbitPoint A x i.val)))))
  refine ⟨i, u, y, z, hu_gap, hpred, ?_⟩
  exact hpred.trans (hfactor ▸ hyz)

/-- **Two-sided distinguishing corollary:** if `|prgAcceptProb f A D - unifAcceptProb D| ≥ ε`,
then either `D` or its negation `!D` yields a single-oracle next-element predictor with
prediction success at least `1 / p + ε / (p * m)`. -/
theorem su05_yao_hybrid_next_element_abs {p d m : ℕ} [Fact p.Prime] (hm : 0 < m)
    (f : (Fin d → ZMod p) → ZMod p) (A : CyclicLinearGen p d)
    (D : (Fin m → ZMod p) → Bool) {ε : ℚ}
    (hadv : ε ≤ |prgAcceptProb f A D - unifAcceptProb D|) :
    ∃ (flip : Bool) (i : Fin m) (u : Fin m → ZMod p) (y z : ZMod p),
      let D' : (Fin m → ZMod p) → Bool := fun v => xor flip (D v)
      (1 : ℚ) / p + ε / ((p : ℚ) * (m : ℚ)) ≤
        unifExpect (fun x : Fin d → ZMod p =>
          boolToRat (decide (yaoNextPredictor D' i u y z (prgPrefix f A i x) =
            f (orbitPoint A x i.val)))) := by
  rcases le_or_gt 0 (prgAcceptProb f A D - unifAcceptProb D) with hge | hlt
  · rw [abs_of_nonneg hge] at hadv
    obtain ⟨i, u, y, z, _, _, hdet⟩ := su05_yao_hybrid_next_element hm f A D hadv
    refine ⟨false, i, u, y, z, ?_⟩
    simpa using hdet
  · rw [abs_of_neg hlt] at hadv
    let Dnot : (Fin m → ZMod p) → Bool := fun v => !D v
    have hnot_prg : prgAcceptProb f A Dnot = 1 - prgAcceptProb f A D := by
      unfold prgAcceptProb unifExpect Dnot
      have hcard : (Fintype.card (Fin d → ZMod p) : ℚ) ≠ 0 := by
        rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
        exact_mod_cast (pow_pos (Fact.out : Nat.Prime p).pos d).ne'
      simp_rw [boolToRat_not]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        sub_div, div_self hcard]
    have hnot_unif : unifAcceptProb Dnot = 1 - unifAcceptProb D := by
      unfold unifAcceptProb unifExpect Dnot
      have hcard : (Fintype.card (Fin m → ZMod p) : ℚ) ≠ 0 := by
        rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
        exact_mod_cast (pow_pos (Fact.out : Nat.Prime p).pos m).ne'
      simp_rw [boolToRat_not]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        sub_div, div_self hcard]
    have hadv' : ε ≤ prgAcceptProb f A Dnot - unifAcceptProb Dnot := by
      rw [hnot_prg, hnot_unif]
      linarith
    obtain ⟨i, u, y, z, _, _, hdet⟩ := su05_yao_hybrid_next_element hm f A Dnot hadv'
    refine ⟨true, i, u, y, z, ?_⟩
    simpa [Dnot] using hdet

/-- **Orbit-shift uniformity of a next-element predictor:**
because `x ↦ orbitPoint A x k` is bijective on `𝔽_p^d`, any next-element predictor
`P : (Fin i → ZMod p) → ZMod p` achieves the exact same prediction rate at shifted window
`(f(A^k x), ..., f(A^{k+i-1} x)) ↦ f(A^{k+i} x)` as at the base window
`(f(x), ..., f(A^{i-1} x)) ↦ f(A^i x)`. -/
theorem predictor_shift_invariant_success {p d i : ℕ} [NeZero p]
    (f : (Fin d → ZMod p) → ZMod p) (A : CyclicLinearGen p d)
    (P : (Fin i → ZMod p) → ZMod p) (k : ℕ) :
    unifExpect (fun x : Fin d → ZMod p =>
      boolToRat (decide (P (fun j : Fin i => f (orbitPoint A x (k + j.val))) =
        f (orbitPoint A x (k + i))))) =
    unifExpect (fun x : Fin d → ZMod p =>
      boolToRat (decide (P (fun j : Fin i => f (orbitPoint A x j.val)) =
        f (orbitPoint A x i)))) := by
  unfold unifExpect
  congr 1
  refine Fintype.sum_equiv (powEquiv A k) _ _ fun x => ?_
  have h1 : ∀ j : ℕ, orbitPoint A (powEquiv A k x) j = orbitPoint A x (k + j) := by
    intro j
    exact orbitPoint_add A x k j
  simp only [h1]

/-! ## Section 2: Iterative Orbit Reconstruction & Reed–Solomon Unique Curve Decoding -/

/-- **Shaltiel–Umans Iterative Orbit Reconstruction Algorithm:**
given a next-element predictor `P : (Fin i → ZMod p) → ZMod p` and an `i`-symbol initial anchor
`anchor : Fin i → ZMod p`, deterministically reconstructs the `k`-th symbol along the orbit
using only `P` and `anchor` (storing only `i` field elements of advice!). -/
def iterOrbitReconstruct {p i : ℕ} (P : (Fin i → ZMod p) → ZMod p)
    (anchor : Fin i → ZMod p) : ℕ → ZMod p
  | k =>
    if hk : k < i then anchor ⟨k, hk⟩
    else
      P (fun j : Fin i => iterOrbitReconstruct P anchor (k - i + j.val))
termination_by k => k
decreasing_by
  have hj : j.val < i := j.isLt
  omega

/-- **Exact noiseless orbit reconstruction theorem:**
if a next-element predictor `P : (Fin i → ZMod p) → ZMod p` predicts `f(A^{t+i} x₀)` correctly
from `(f(A^t x₀), ..., f(A^{t+i-1} x₀))` for all `t + i < L`, then supplying ONLY the `i`
initial anchor values `anchor j := f (orbitPoint A x₀ j.val)` causes `iterOrbitReconstruct`
to recover `f (orbitPoint A x₀ k)` **exactly** for EVERY `k < L`! -/
theorem iterOrbitReconstruct_correct {p d i L : ℕ}
    (f : (Fin d → ZMod p) → ZMod p) (A : CyclicLinearGen p d)
    (P : (Fin i → ZMod p) → ZMod p) (x₀ : Fin d → ZMod p)
    (hP : ∀ t : ℕ, t + i < L →
      P (fun j : Fin i => f (orbitPoint A x₀ (t + j.val))) = f (orbitPoint A x₀ (t + i))) :
    ∀ k : ℕ, k < L →
      iterOrbitReconstruct P (fun j : Fin i => f (orbitPoint A x₀ j.val)) k =
        f (orbitPoint A x₀ k) := by
  intro k hk
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rw [iterOrbitReconstruct]
    by_cases hlt : k < i
    · simp [hlt]
    · simp only [hlt, ↓reduceDIte]
      have harg :
          (fun j : Fin i =>
            iterOrbitReconstruct P (fun j' : Fin i => f (orbitPoint A x₀ j'.val)) (k - i + j.val)) =
          (fun j : Fin i => f (orbitPoint A x₀ ((k - i) + j.val))) := by
        funext j
        have hlt_k : k - i + j.val < k := by
          have hj : j.val < i := j.isLt
          omega
        exact ih (k - i + j.val) hlt_k (lt_trans hlt_k hk)
      rw [harg]
      have hti : (k - i) + i = k := Nat.sub_add_cancel (Nat.le_of_not_lt hlt)
      have hti_lt : (k - i) + i < L := by omega
      rw [hP (k - i) hti_lt, hti]

/-- **Full-space orbit reconstruction corollary:**
if `P` is accurate on the entire nonzero space `𝔽_p^d \ {0}` and `x₀ ≠ 0`, then supplying just
`i` field elements `(f(x₀), ..., f(A^{i-1} x₀))` determines `f(y)` for **EVERY** nonzero
`y ∈ 𝔽_p^d \ {0}` (via its cyclic orbit index `k < p^d - 1`). -/
theorem iterOrbitReconstruct_all_nonzero {p d i : ℕ}
    (f : (Fin d → ZMod p) → ZMod p) (A : CyclicLinearGen p d)
    (P : (Fin i → ZMod p) → ZMod p) (x₀ : Fin d → ZMod p) (hx₀ : x₀ ≠ 0)
    (hP : ∀ x : Fin d → ZMod p, x ≠ 0 →
      P (fun j : Fin i => f (orbitPoint A x j.val)) = f (orbitPoint A x i)) :
    ∀ y : Fin d → ZMod p, y ≠ 0 →
      ∃ k : ℕ, k < p ^ d - 1 ∧
        orbitPoint A x₀ k = y ∧
        iterOrbitReconstruct P (fun j : Fin i => f (orbitPoint A x₀ j.val)) k = f y := by
  intro y hy
  obtain ⟨k, hk_lt, hk_eq⟩ := A.transitive_nonzero x₀ y hx₀ hy
  refine ⟨k, hk_lt, hk_eq, ?_⟩
  have hrec := iterOrbitReconstruct_correct (L := p ^ d - 1) f A P x₀ (fun t _ => by
    have hxt : orbitPoint A x₀ t ≠ 0 := (orbitPoint_ne_zero_iff A x₀ t).mpr hx₀
    have h := hP (orbitPoint A x₀ t) hxt
    simpa only [orbitPoint_add] using h) k hk_lt
  rw [hrec]
  exact congrArg f hk_eq

/-- Number of points in `𝔽_p` where two univariate functions `g, h : ZMod p → ZMod p` disagree
(Hamming distance over `𝔽_p`). -/
def hammingDistField {p : ℕ} [NeZero p] (g h : ZMod p → ZMod p) : ℕ :=
  (Finset.univ.filter fun a : ZMod p => g a ≠ h a).card

/-- Number of points in `𝔽_p` where two univariate polynomials agree. -/
def polyAgreeCard {p : ℕ} [NeZero p] (g h : Polynomial (ZMod p)) : ℕ :=
  (Finset.univ.filter fun a : ZMod p => g.eval a = h.eval a).card

/-- **Reed–Solomon unique determination:** over a prime field `𝔽_p`, if two univariate
polynomials `g, h ∈ 𝔽_p[T]` of degree at most `r` agree on strictly more than `r` points of
`𝔽_p`, then `g = h`. -/
theorem univariate_eq_of_card_agree_gt_deg {p r : ℕ} [Fact p.Prime]
    {g h : Polynomial (ZMod p)} (hg : g.natDegree ≤ r) (hh : h.natDegree ≤ r)
    (hagree : r < polyAgreeCard g h) :
    g = h := by
  by_contra hne
  have hsub_ne : g - h ≠ 0 := sub_ne_zero.mpr hne
  have hsub_deg : (g - h).natDegree ≤ r :=
    (Polynomial.natDegree_sub_le g h).trans (max_le hg hh)
  have hsub_subset :
      (Finset.univ.filter fun a : ZMod p => g.eval a = h.eval a) ⊆ (g - h).roots.toFinset := by
    intro a ha
    rw [Finset.mem_filter] at ha
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne]
    simp [Polynomial.IsRoot, ha.2]
  have hcard_le : polyAgreeCard g h ≤ r := by
    calc polyAgreeCard g h
        ≤ (g - h).roots.toFinset.card := Finset.card_le_card hsub_subset
      _ ≤ Multiset.card (g - h).roots := Multiset.toFinset_card_le _
      _ ≤ (g - h).natDegree := Polynomial.card_roots' (g - h)
      _ ≤ r := hsub_deg
  omega

/-- **Exact Reed–Solomon Unique Decoding Theorem (Berlekamp–Welch distance radius):**
over `𝔽_p`, if `2 * r + 2 * e < p` and a received word `y : ZMod p → ZMod p` lies within
Hamming distance `≤ e` of two degree-`≤ r` polynomials `g` and `h`, then `g = h`! -/
theorem reedSolomon_unique_decoding {p r e : ℕ} [Fact p.Prime]
    (hdist : 2 * r + 2 * e < p)
    (y : ZMod p → ZMod p)
    {g h : Polynomial (ZMod p)} (hg : g.natDegree ≤ r) (hh : h.natDegree ≤ r)
    (hgy : hammingDistField (fun a => g.eval a) y ≤ e)
    (hhy : hammingDistField (fun a => h.eval a) y ≤ e) :
    g = h := by
  apply univariate_eq_of_card_agree_gt_deg hg hh
  -- Every point outside `(errors of g) ∪ (errors of h)` is an agreement point of `g` and `h`.
  let errG := Finset.univ.filter fun a : ZMod p => g.eval a ≠ y a
  let errH := Finset.univ.filter fun a : ZMod p => h.eval a ≠ y a
  let agr := Finset.univ.filter fun a : ZMod p => g.eval a = h.eval a
  have hcover : (Finset.univ : Finset (ZMod p)) ⊆ agr ∪ (errG ∪ errH) := by
    intro a _
    by_cases h1 : g.eval a = y a
    · by_cases h2 : h.eval a = y a
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h1.trans h2.symm⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h2⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h1⟩))
  have hcard_univ : p ≤ agr.card + errG.card + errH.card := by
    have h1 : (Finset.univ : Finset (ZMod p)).card ≤ (agr ∪ (errG ∪ errH)).card :=
      Finset.card_le_card hcover
    rw [Finset.card_univ, ZMod.card] at h1
    have h2 : (agr ∪ (errG ∪ errH)).card ≤ agr.card + (errG ∪ errH).card :=
      Finset.card_union_le _ _
    have h3 : (errG ∪ errH).card ≤ errG.card + errH.card := Finset.card_union_le _ _
    omega
  change r < agr.card
  change errG.card ≤ e at hgy
  change errH.card ≤ e at hhy
  omega

/-- **Flagship Theorem 2 (Shaltiel–Umans Error-Correcting Curve Reconstruction):**
Let `P : MvPolyDeg p d r` be a degree-`≤ r` multivariate polynomial and `C : PolyCurve p d t`
be a degree-`≤ t` parametric curve with `2 * (r * t) + 2 * e < p`. Suppose an oracle/predictor
produces evaluations `y : ZMod p → ZMod p` along `C` that err on at most `e` parameters
`a ∈ 𝔽_p`. Then:
1. the true restriction `g := restrictCurve P C` satisfies `g.natDegree ≤ r * t` and
   `hammingDistField (fun a => g.eval a) y ≤ e`;
2. `g` is the **UNIQUE** degree-`≤ r * t` polynomial within Hamming distance `≤ e` of `y`; and
3. consequently, unique Reed–Solomon decoding of `y` recovers `evalPoly P (evalCurve C a)` at
   **EVERY** parameter `a ∈ 𝔽_p` (even at the `≤ e` parameters where `y` erred!). -/
theorem su05_predictor_to_small_advice_reconstruction {p d r t e : ℕ} [Fact p.Prime]
    (hdist : 2 * (r * t) + 2 * e < p)
    (P : MvPolyDeg p d r) (C : PolyCurve p d t)
    (y : ZMod p → ZMod p)
    (herr : hammingDistField (fun a => evalPoly P (evalCurve C a)) y ≤ e) :
    ∃! g : Polynomial (ZMod p),
      g.natDegree ≤ r * t ∧
      hammingDistField (fun a => g.eval a) y ≤ e ∧
      ∀ a : ZMod p, g.eval a = evalPoly P (evalCurve C a) := by
  refine ⟨restrictCurve P C, ?_, ?_⟩
  · refine ⟨restrictCurve_natDegree_le P C, ?_, eval_restrictCurve P C⟩
    have heq : (fun a => (restrictCurve P C).eval a) = (fun a => evalPoly P (evalCurve C a)) := by
      funext a; exact eval_restrictCurve P C a
    simpa only [heq] using herr
  · intro h ⟨hh_deg, hh_err, _⟩
    have hg_err : hammingDistField (fun a => (restrictCurve P C).eval a) y ≤ e := by
      have heq : (fun a => (restrictCurve P C).eval a) = (fun a => evalPoly P (evalCurve C a)) := by
        funext a; exact eval_restrictCurve P C a
      simpa only [heq] using herr
    exact reedSolomon_unique_decoding hdist y hh_deg (restrictCurve_natDegree_le P C) hh_err hg_err

/-- **Contrapositive Hardness-to-PRG Theorem (`su05_hardness_implies_prg`):**
If `f : (Fin d → ZMod p) → ZMod p` is hard against next-element prediction by single-oracle
`D`-predictors (specifically, for every `flip ∈ Bool`, index `i < m`, suffix `u`, and coins
`(y, z)`, the Yao predictor built from `xor flip ∘ D` predicts `f(A^i x)` with probability
strictly below `1 / p + ε / (p * m)`), then `suPRG f A m` fools `D` with distinguishing
advantage strictly below `ε`! -/
theorem su05_hardness_implies_prg {p d m : ℕ} [Fact p.Prime] (hm : 0 < m)
    (f : (Fin d → ZMod p) → ZMod p) (A : CyclicLinearGen p d)
    (D : (Fin m → ZMod p) → Bool) {ε : ℚ}
    (hhard : ∀ (flip : Bool) (i : Fin m) (u : Fin m → ZMod p) (y z : ZMod p),
      unifExpect (fun x : Fin d → ZMod p =>
        boolToRat (decide (yaoNextPredictor (fun v => xor flip (D v)) i u y z
          (prgPrefix f A i x) = f (orbitPoint A x i.val)))) <
        (1 : ℚ) / p + ε / ((p : ℚ) * (m : ℚ))) :
    |prgAcceptProb f A D - unifAcceptProb D| < ε := by
  by_contra hnot
  push Not at hnot
  obtain ⟨flip, i, u, y, z, hpred⟩ := su05_yao_hybrid_next_element_abs hm f A D hnot
  exact not_lt_of_ge hpred (hhard flip i u y z)

/-! ## Section 3: Min-Entropy Sources & Reconstruction-to-Extractor Paradigm -/

/-- A concrete finite rational probability distribution on a finite type `α`. -/
structure FinDist (α : Type*) [Fintype α] where
  -- Point-mass probability `Pr[X = a] ∈ ℚ`.
  prob : α → ℚ
  -- Nonnegativity `0 ≤ prob a`.
  nonneg : ∀ a : α, 0 ≤ prob a
  -- Total probability normalization `∑ a, prob a = 1`.
  sum_eq_one : ∑ a : α, prob a = 1

/-- The uniform distribution on a nonempty finite type `α`. -/
def unifDist (α : Type*) [Fintype α] [Nonempty α] : FinDist α where
  prob _ := (1 : ℚ) / (Fintype.card α : ℚ)
  nonneg _ := by positivity
  sum_eq_one := by
    have hpos : (Fintype.card α : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
    simp [Finset.sum_const, Finset.card_univ, hpos]

/-- Pushforward distribution `f(X)` along a deterministic map `f : α → β`. -/
def pushforwardDist {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (X : FinDist α) (f : α → β) : FinDist β where
  prob b := ∑ a ∈ Finset.univ.filter (fun a => f a = b), X.prob a
  nonneg b := Finset.sum_nonneg fun a _ => X.nonneg a
  sum_eq_one := by
    rw [Finset.sum_fiberwise_of_maps_to (g := f) (fun _ _ => Finset.mem_univ _)]
    exact X.sum_eq_one

/-- Product distribution `(X, Y)` of two independent finite distributions. -/
def prodDist {α β : Type*} [Fintype α] [Fintype β] (X : FinDist α) (Y : FinDist β) :
    FinDist (α × β) where
  prob ab := X.prob ab.1 * Y.prob ab.2
  nonneg ab := mul_nonneg (X.nonneg ab.1) (Y.nonneg ab.2)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, Y.sum_eq_one, mul_one]
    exact X.sum_eq_one

/-- Acceptance probability of a Boolean test `D : α → Bool` under a finite distribution `μ`. -/
def distAcceptProb {α : Type*} [Fintype α] (μ : FinDist α) (D : α → Bool) : ℚ :=
  ∑ a : α, μ.prob a * boolToRat (D a)

/-- Acceptance probability under `unifDist α` equals `unifExpect (boolToRat ∘ D)`. -/
theorem distAcceptProb_unifDist {α : Type*} [Fintype α] [Nonempty α] (D : α → Bool) :
    distAcceptProb (unifDist α) D = unifExpect (fun a => boolToRat (D a)) := by
  unfold distAcceptProb unifDist unifExpect
  rw [← Finset.mul_sum]
  ring

/-- Acceptance probability under a pushforward distribution `pushforwardDist X f` equals the
expectation under `X` of `D ∘ f`. -/
theorem distAcceptProb_pushforward {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (X : FinDist α) (f : α → β) (D : β → Bool) :
    distAcceptProb (pushforwardDist X f) D = ∑ a : α, X.prob a * boolToRat (D (f a)) := by
  unfold distAcceptProb pushforwardDist
  simp_rw [Finset.sum_mul]
  have hrew : ∀ b : β,
      (∑ a ∈ Finset.univ.filter (fun a => f a = b), X.prob a * boolToRat (D b)) =
      (∑ a ∈ Finset.univ.filter (fun a => f a = b), X.prob a * boolToRat (D (f a))) := by
    intro b
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [(Finset.mem_filter.mp ha).2]
  simp_rw [hrew]
  exact Finset.sum_fiberwise_of_maps_to (g := f) (fun _ _ => Finset.mem_univ _) _

/-- **Min-entropy source (`MinEntropySource X k`):** every outcome `x` has probability at most
`2^(-k)`, i.e. `X.prob x ≤ 1 / (2 ^ k : ℚ)`. -/
def MinEntropySource {α : Type*} [Fintype α] (X : FinDist α) (k : ℕ) : Prop :=
  ∀ x : α, X.prob x ≤ (1 : ℚ) / (2 ^ k : ℚ)

/-- **Total variation / statistical distance** `Δ(μ, ν) = (1/2) * ∑ a, |μ(a) - ν(a)|`. -/
def statDist {α : Type*} [Fintype α] (μ ν : FinDist α) : ℚ :=
  ((1 : ℚ) / 2) * ∑ a : α, |μ.prob a - ν.prob a|

/-- **Variational characterization of statistical distance (`dist_diff_le_statDist`):**
for every Boolean test `D : α → Bool`, `|Pr[D(μ)=1] - Pr[D(ν)=1]| ≤ statDist μ ν`. -/
theorem abs_distAcceptProb_sub_le_statDist {α : Type*} [Fintype α]
    (μ ν : FinDist α) (D : α → Bool) :
    |distAcceptProb μ D - distAcceptProb ν D| ≤ statDist μ ν := by
  have hsum0 : ∑ a : α, (μ.prob a - ν.prob a) = 0 := by
    rw [Finset.sum_sub_distrib, μ.sum_eq_one, ν.sum_eq_one, sub_self]
  let S := Finset.univ.filter fun a : α => D a = true
  have hdiff_S : distAcceptProb μ D - distAcceptProb ν D =
      ∑ a ∈ S, (μ.prob a - ν.prob a) := by
    unfold distAcceptProb
    rw [← Finset.sum_sub_distrib]
    simp_rw [← sub_mul]
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun a => D a = true)]
    have h1 : (∑ a ∈ Finset.univ.filter (fun a => D a = true),
        (μ.prob a - ν.prob a) * boolToRat (D a)) = ∑ a ∈ S, (μ.prob a - ν.prob a) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      simp [(Finset.mem_filter.mp ha).2, boolToRat]
    have h2 : (∑ a ∈ Finset.univ.filter (fun a => ¬ D a = true),
        (μ.prob a - ν.prob a) * boolToRat (D a)) = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      have hf : D a = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp ha).2
      simp [hf, boolToRat]
    rw [h1, h2, add_zero]
  have hdiff_Sc : -(distAcceptProb μ D - distAcceptProb ν D) =
      ∑ a ∈ Finset.univ.filter (fun a => ¬ D a = true), (μ.prob a - ν.prob a) := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun a => D a = true) (f := fun a => μ.prob a - ν.prob a)
    rw [hsum0, ← hdiff_S] at hsplit
    linarith
  have habs1 : |distAcceptProb μ D - distAcceptProb ν D| ≤
      ∑ a ∈ S, |μ.prob a - ν.prob a| := by
    rw [hdiff_S]
    exact Finset.abs_sum_le_sum_abs _ _
  have habs2 : |distAcceptProb μ D - distAcceptProb ν D| ≤
      ∑ a ∈ Finset.univ.filter (fun a => ¬ D a = true), |μ.prob a - ν.prob a| := by
    rw [← abs_neg, hdiff_Sc]
    exact Finset.abs_sum_le_sum_abs _ _
  have htot :
      (∑ a ∈ S, |μ.prob a - ν.prob a|) +
        (∑ a ∈ Finset.univ.filter (fun a => ¬ D a = true), |μ.prob a - ν.prob a|) =
      ∑ a : α, |μ.prob a - ν.prob a| :=
    Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => D a = true) _
  unfold statDist
  linarith

/-- **Exact attaining test for statistical distance:** choosing the optimal Bayes distinguisher
`D*(a) := decide (ν.prob a ≤ μ.prob a)` achieves `distAcceptProb μ D* - distAcceptProb ν D* = statDist μ ν`! -/
theorem exists_test_eq_statDist {α : Type*} [Fintype α] (μ ν : FinDist α) :
    ∃ D : α → Bool, distAcceptProb μ D - distAcceptProb ν D = statDist μ ν := by
  let D : α → Bool := fun a => decide (ν.prob a ≤ μ.prob a)
  refine ⟨D, ?_⟩
  have hsum0 : ∑ a : α, (μ.prob a - ν.prob a) = 0 := by
    rw [Finset.sum_sub_distrib, μ.sum_eq_one, ν.sum_eq_one, sub_self]
  have hpt : ∀ a : α,
      2 * ((μ.prob a - ν.prob a) * boolToRat (D a)) =
        |μ.prob a - ν.prob a| + (μ.prob a - ν.prob a) := by
    intro a
    by_cases h : ν.prob a ≤ μ.prob a
    · have hD : D a = true := decide_eq_true h
      rw [hD]
      simp only [boolToRat, ↓reduceIte, mul_one]
      rw [abs_of_nonneg (sub_nonneg.mpr h)]
      ring
    · have hD : D a = false := decide_eq_false h
      have hlt : μ.prob a < ν.prob a := lt_of_not_ge h
      rw [hD]
      simp only [boolToRat, Bool.false_eq_true, ↓reduceIte, mul_zero]
      rw [abs_of_neg (sub_neg.mpr hlt)]
      ring
  have hsum : 2 * (distAcceptProb μ D - distAcceptProb ν D) =
      ∑ a : α, |μ.prob a - ν.prob a| := by
    unfold distAcceptProb
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    have hrew : ∀ a : α,
        2 * (μ.prob a * boolToRat (D a) - ν.prob a * boolToRat (D a)) =
          |μ.prob a - ν.prob a| + (μ.prob a - ν.prob a) := by
      intro a
      rw [← sub_mul]
      exact hpt a
    simp_rw [hrew]
    rw [Finset.sum_add_distrib, hsum0, add_zero]
  unfold statDist
  linarith

/-- **Seeded `(k, ε)`-extractor:** `Ext : Src → Seed → Out` is a `(k, ε)`-extractor if for
every min-entropy-`k` distribution `X` on `Src`, pushing `(X, U_Seed)` through `Ext` has
statistical distance at most `ε` from `U_Out`. -/
def IsSeededExtractor {Src Seed Out : Type*} [Fintype Src] [Fintype Seed] [Fintype Out]
    [Nonempty Seed] [Nonempty Out] [DecidableEq Out]
    (Ext : Src → Seed → Out) (k : ℕ) (ε : ℚ) : Prop :=
  ∀ X : FinDist Src, MinEntropySource X k →
    statDist (pushforwardDist (prodDist X (unifDist Seed)) (fun xs => Ext xs.1 xs.2))
      (unifDist Out) ≤ ε

/-- **Min-entropy subset counting bound:** for any min-entropy-`k` source `X` and any finite
subset `S : Finset Src`, `Pr[X ∈ S] ≤ |S| / 2^k`. -/
theorem prob_subset_le_card_div_two_pow {Src : Type*} [Fintype Src]
    {X : FinDist Src} {k : ℕ} (hX : MinEntropySource X k) (S : Finset Src) :
    (∑ x ∈ S, X.prob x) ≤ (S.card : ℚ) / (2 ^ k : ℚ) := by
  calc (∑ x ∈ S, X.prob x)
      ≤ ∑ _x ∈ S, ((1 : ℚ) / (2 ^ k : ℚ)) := Finset.sum_le_sum fun x _ => hX x
    _ = (S.card : ℚ) * ((1 : ℚ) / (2 ^ k : ℚ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = (S.card : ℚ) / (2 ^ k : ℚ) := by ring

/-- **Short-advice reconstruction property (Trevisan / Shaltiel–Umans paradigm):**
a seeded construction `Ext : Src → Seed → Out` has **`b`-bit reconstruction at error `δ`** if
for every Boolean test `D : Out → Bool`, the set of source outcomes `x : Src` for which `D`
distinguishes `Ext x (U_Seed)` from `U_Out` by strictly more than `δ` can be injectively
encoded into `b`-bit descriptions `Fin b → Bool` (hence has cardinality at most `2 ^ b`). -/
def HasShortAdviceReconstruction {Src Seed Out : Type*} [Fintype Src] [Fintype Seed]
    [Fintype Out] [Nonempty Seed] [Nonempty Out]
    (Ext : Src → Seed → Out) (b : ℕ) (δ : ℚ) : Prop :=
  ∀ D : Out → Bool,
    ∃ (enc : Src → Fin b → Bool),
      ∀ x₁ x₂ : Src,
        δ < unifExpect (fun s : Seed => boolToRat (D (Ext x₁ s))) -
            unifExpect (fun o : Out => boolToRat (D o)) →
        δ < unifExpect (fun s : Seed => boolToRat (D (Ext x₂ s))) -
            unifExpect (fun o : Out => boolToRat (D o)) →
        enc x₁ = enc x₂ → x₁ = x₂

/-- **Flagship Theorem 3 (`su05_reconstruction_implies_extractor` — Shaltiel–Umans / Trevisan
Reconstruction-to-Extractor Theorem):**
If `Ext : Src → Seed → Out` admits `b`-bit reconstruction at threshold `ε / 2`
(`HasShortAdviceReconstruction Ext b (ε / 2)`), then for EVERY min-entropy `k` satisfying
`(2 ^ b : ℚ) / (2 ^ k : ℚ) ≤ ε / 2` (equivalently `2 ^ (k - b) ≥ 2 / ε`, e.g.,
`k ≥ b + ⌈log₂(2 / ε)⌉`), `Ext` is unconditionally a `(k, ε)`-seeded randomness extractor! -/
theorem su05_reconstruction_implies_extractor {Src Seed Out : Type*}
    [Fintype Src] [Fintype Seed] [Fintype Out] [Nonempty Seed] [Nonempty Out]
    [DecidableEq Src] [DecidableEq Out]
    (Ext : Src → Seed → Out) {b k : ℕ} {ε : ℚ}
    (hrecon : HasShortAdviceReconstruction Ext b (ε / 2))
    (hent : (2 ^ b : ℚ) / (2 ^ k : ℚ) ≤ ε / 2) :
    IsSeededExtractor Ext k ε := by
  intro X hX
  let μ := pushforwardDist (prodDist X (unifDist Seed)) (fun xs => Ext xs.1 xs.2)
  obtain ⟨D, hD⟩ := exists_test_eq_statDist μ (unifDist Out)
  rw [← hD]
  -- Express `distAcceptProb μ D - distAcceptProb (unifDist Out) D` as an `X`-expectation of
  -- per-outcome biases `bias x := Pr_s[D(Ext x s)=1] - Pr_o[D(o)=1]`.
  let bias : Src → ℚ := fun x =>
    unifExpect (fun s : Seed => boolToRat (D (Ext x s))) -
      unifExpect (fun o : Out => boolToRat (D o))
  have hexpand : distAcceptProb μ D - distAcceptProb (unifDist Out) D =
      ∑ x : Src, X.prob x * bias x := by
    have hμ : distAcceptProb μ D =
        ∑ x : Src, X.prob x * unifExpect (fun s : Seed => boolToRat (D (Ext x s))) := by
      unfold μ
      rw [distAcceptProb_pushforward, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold prodDist unifDist unifExpect
      simp only [mul_assoc, ← Finset.mul_sum]
      ring
    have hν : distAcceptProb (unifDist Out) D =
        ∑ x : Src, X.prob x * unifExpect (fun o : Out => boolToRat (D o)) := by
      rw [distAcceptProb_unifDist, ← Finset.sum_mul, X.sum_eq_one, one_mul]
    rw [hμ, hν, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [bias, mul_sub]
  rw [hexpand]
  -- Split `Src` into `Bad := {x | ε / 2 < bias x}` and `Good := {x | bias x ≤ ε / 2}`.
  let Bad := Finset.univ.filter fun x : Src => ε / 2 < bias x
  have hbias_le_one : ∀ x : Src, bias x ≤ 1 := by
    intro x
    have h1 : unifExpect (fun s : Seed => boolToRat (D (Ext x s))) ≤ 1 := by
      unfold unifExpect
      have hcard_pos : (0 : ℚ) < (Fintype.card Seed : ℚ) := by exact_mod_cast Fintype.card_pos
      rw [div_le_one hcard_pos]
      calc (∑ s : Seed, boolToRat (D (Ext x s)))
          ≤ ∑ _s : Seed, (1 : ℚ) := Finset.sum_le_sum fun s _ => boolToRat_le_one _
        _ = (Fintype.card Seed : ℚ) := by simp
    have h2 : 0 ≤ unifExpect (fun o : Out => boolToRat (D o)) := by
      unfold unifExpect
      exact div_nonneg (Finset.sum_nonneg fun o _ => boolToRat_nonneg _) (by positivity)
    dsimp [bias]
    linarith
  -- Bound `Bad.card ≤ 2 ^ b` via the injective `b`-bit reconstruction encoding `enc`.
  obtain ⟨enc, henc⟩ := hrecon D
  have hBad_card : Bad.card ≤ 2 ^ b := by
    have hinj : Set.InjOn enc (Bad : Set Src) := by
      intro x₁ hx₁ x₂ hx₂ heq
      exact henc x₁ x₂ (Finset.mem_filter.mp hx₁).2 (Finset.mem_filter.mp hx₂).2 heq
    calc Bad.card
        = (Bad.image enc).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin b → Bool)).card := Finset.card_le_univ _
      _ = 2 ^ b := by simp
  -- Bound the total bias by `Pr[X ∈ Bad] * 1 + (1 - Pr[X ∈ Bad]) * (ε / 2) ≤ Pr[X ∈ Bad] + ε / 2`.
  have hsplit := (Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun x : Src => ε / 2 < bias x) (f := fun x : Src => X.prob x * bias x)).symm
  rw [hsplit]
  have hbad_sum : (∑ x ∈ Bad, X.prob x * bias x) ≤ (2 ^ b : ℚ) / (2 ^ k : ℚ) := by
    calc (∑ x ∈ Bad, X.prob x * bias x)
        ≤ ∑ x ∈ Bad, X.prob x := Finset.sum_le_sum fun x _ => by
          have := mul_le_mul_of_nonneg_left (hbias_le_one x) (X.nonneg x)
          simpa using this
      _ ≤ (Bad.card : ℚ) / (2 ^ k : ℚ) := prob_subset_le_card_div_two_pow hX Bad
      _ ≤ (2 ^ b : ℚ) / (2 ^ k : ℚ) := by
          gcongr
          exact_mod_cast hBad_card
  have hgood_sum :
      (∑ x ∈ Finset.univ.filter (fun x : Src => ¬ ε / 2 < bias x), X.prob x * bias x) ≤
        ε / 2 := by
    have hle :
        (∑ x ∈ Finset.univ.filter (fun x : Src => ¬ ε / 2 < bias x), X.prob x * bias x) ≤
        (∑ x ∈ Finset.univ.filter (fun x : Src => ¬ ε / 2 < bias x), X.prob x * (ε / 2)) := by
      refine Finset.sum_le_sum fun x hx => ?_
      have hnot : bias x ≤ ε / 2 := le_of_not_gt (Finset.mem_filter.mp hx).2
      exact mul_le_mul_of_nonneg_left hnot (X.nonneg x)
    have hprob_le_one :
        (∑ x ∈ Finset.univ.filter (fun x : Src => ¬ ε / 2 < bias x), X.prob x) ≤ 1 := by
      rw [← X.sum_eq_one]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun x _ _ => X.nonneg x)
    have hε_nonneg : 0 ≤ ε / 2 := by
      have hpos : (0 : ℚ) ≤ (2 ^ b : ℚ) / (2 ^ k : ℚ) := by positivity
      exact hpos.trans hent
    calc (∑ x ∈ Finset.univ.filter (fun x : Src => ¬ ε / 2 < bias x), X.prob x * bias x)
        ≤ (∑ x ∈ Finset.univ.filter (fun x : Src => ¬ ε / 2 < bias x), X.prob x) * (ε / 2) := by
          rw [Finset.sum_mul]
          exact hle
      _ ≤ 1 * (ε / 2) := mul_le_mul_of_nonneg_right hprob_le_one hε_nonneg
      _ = ε / 2 := one_mul _
  linarith

/-- **Shaltiel–Umans Algebraic Curve Extractor (`su05Extractor`):**
views a source outcome `x : Src` as defining a low-degree polynomial `encode x : MvPolyDeg p d r`,
and evaluates the Shaltiel–Umans PRG `suPolyPRG (encode x) A m` at the seed `s ∈ 𝔽_p^d`. -/
noncomputable def su05Extractor {Src : Type*} {p d r m : ℕ}
    (encode : Src → MvPolyDeg p d r) (A : CyclicLinearGen p d)
    (x : Src) (s : Fin d → ZMod p) : Fin m → ZMod p :=
  suPolyPRG (encode x) A m s

/-- **Bridge Theorem (`su05_min_entropy_extractor_bridge`):**
Instantiates `su05_reconstruction_implies_extractor` directly on the Shaltiel–Umans algebraic
curve extractor `su05Extractor encode A`: whenever every `ε / 2`-distinguished source polynomial
`encode x` is uniquely reconstructed from a `b`-bit advice string (anchor evaluations plus
distinguisher/curve metadata), `su05Extractor encode A` is a `(k, ε)`-seeded extractor for
every min-entropy `k` with `(2 ^ b : ℚ) / (2 ^ k : ℚ) ≤ ε / 2`! -/
theorem su05_min_entropy_extractor_bridge {Src : Type*} [Fintype Src] [DecidableEq Src]
    {p d r m b k : ℕ} [Fact p.Prime] {ε : ℚ}
    (encode : Src → MvPolyDeg p d r) (A : CyclicLinearGen p d)
    (hrecon : HasShortAdviceReconstruction (su05Extractor (m := m) encode A) b (ε / 2))
    (hent : (2 ^ b : ℚ) / (2 ^ k : ℚ) ≤ ε / 2) :
    IsSeededExtractor (su05Extractor (m := m) encode A) k ε :=
  su05_reconstruction_implies_extractor (su05Extractor (m := m) encode A) hrecon hent

/-- **Explicit integer min-entropy sufficiency criterion:** if `0 < ε` and
`k ≥ b + Nat.clog 2 (Nat.ceil ((2 : ℚ) / ε))` (or concretely `(2 : ℚ) / ε ≤ (2 ^ (k - b) : ℚ)`
with `b ≤ k`), then `(2 ^ b : ℚ) / (2 ^ k : ℚ) ≤ ε / 2`. -/
theorem min_entropy_threshold_sufficient {b k : ℕ} {ε : ℚ} (hε : 0 < ε)
    (hbk : b ≤ k) (hgap : (2 : ℚ) / ε ≤ (2 ^ (k - b) : ℚ)) :
    (2 ^ b : ℚ) / (2 ^ k : ℚ) ≤ ε / 2 := by
  have hk_eq : (2 ^ k : ℚ) = (2 ^ b : ℚ) * (2 ^ (k - b) : ℚ) := by
    rw [← pow_add, Nat.add_sub_cancel' hbk]
  have h2b_pos : (0 : ℚ) < (2 ^ b : ℚ) := by positivity
  have h2kb_pos : (0 : ℚ) < (2 ^ (k - b) : ℚ) := by positivity
  rw [hk_eq, div_mul_eq_div_div, div_self h2b_pos.ne']
  rw [div_le_iff₀ h2kb_pos]
  have hmul := (div_le_iff₀ hε).mp hgap
  linarith

end PNP.SU05ReconstructionAndExtractorCore
