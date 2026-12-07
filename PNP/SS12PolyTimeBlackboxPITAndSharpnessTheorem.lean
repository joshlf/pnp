/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import PNP.SS12RankPreservingMapAndInductionCore
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Black-Box PIT for Bounded Top-Fanin Depth-3 Circuits and Sharpness

This module establishes the main black-box polynomial identity testing (PIT) theorems,
asymptotic complexity bounds, sharpness witnesses, and concrete decidable evaluations for
the field-independent theorem of Nitin Saxena and C. Seshadhri (2012),
*"Blackbox Identity Testing for Bounded Top-Fanin Depth-3 Circuits: The Field Doesn't
Matter"*, *SIAM Journal on Computing* **41**(5):1285–1298, `doi:10.1137/10848232`.

## Main Results

- **Section 1 (Computable Black-Box Hitting Sets):**
  - `ss12CurveEvalPoint`, `ss12HomogHittingSet`, `ss12HomogBlackboxPIT`: explicit finite
    hitting set and executable black-box PIT procedure for homogeneous `ΣΠΣ(k, d)` circuits,
    with cardinality at most `|S_y|^k · |S_t|^k`.
  - `ss12AffCurveEvalPoint`, `ss12AffHittingSet`, `ss12AffBlackboxPIT`: explicit finite
    hitting set and executable black-box PIT procedure for affine `ΣΠΣ(k, d)` circuits via
    homogenization and dehomogenization on `{y | ∑ j, y j ≠ 0}`.
- **Section 2 (Flagship Theorem 1 — Field-Independent Variable Reduction):**
  - `ss12_field_independent_var_reduction`: packages arbitrary-field non-vanishing and
    exact individual degree bounds under the `2k`-variable Vandermonde curve map for both
    homogeneous and affine `ΣΠΣ(k, d)` circuits, completely independent of `n`, `d`, and
    the characteristic of `𝔽`.
  - `ss12_homog_hits_over_extension`: extension-field transfer showing that over small base
    fields (such as `ZMod 2`), evaluating the hitting set over any extension field `𝔼` with
    `|𝔼| > d · (n - 1)` hits every nonzero homogeneous `ΣΠΣ(k, d)` circuit.
- **Section 3 (Flagship Theorem 2 — Polynomial-Time Black-Box Depth-3 PIT):**
  - `ss12_polytime_blackbox_depth3_pit` and `ss12_aff_polytime_blackbox_depth3_pit`:
    complete soundness, completeness, and polynomial cardinality bounds
    `(d + 1)^k · (d · (n - 1) + 1)^k ≤ (n · d + 1)^(2k)` (homogeneous) and
    `(d + 2)^k · (d · n + 1)^k` (affine), eliminating `log d` from the exponent.
  - `ss12_beats_quasipoly_exponent`: unconditional asymptotic proof that for every fixed
    `k ≥ 2` and polynomial variable regime `n ≤ d^c`, the polynomial hitting-set bound
    strictly dominates the quasipolynomial `d^{k^3 · ⌊log₂ d⌋}` bound for all sufficiently
    large `d`.
- **Section 4 (Flagship Theorem 3 — Sharpness, Characteristic-2 Witnesses, and `decide`):**
  - `ss12_single_var_fails_k2`: `x₀ - x₁` shows diagonal 1-variable specialization fails.
  - `ss12_single_curve_fails_k2`: `x₀ x₂ - x₁²` is a nonzero `ΣΠΣ(2, 2)` circuit that
    vanishes identically under `1` Vandermonde curve (`ss12CurveMap 𝔽 3 1`) yet stays
    nonzero under `2` curves (`ss12CurveMap 𝔽 3 2`), proving the curve count `k` is sharp.
  - `ss12_grid_size_sharp`: `∏_{a ∈ S} (x₀ - a)` vanishes on all of `S`, proving
    `|S_y| > d` is sharp.
  - `ss12_char2_witness`: explicit family of nonzero `ΣΠΣ(3, 2^m)` circuits over `ZMod 2`
    perturbing the Frobenius identity `(x₀ + x₁)^(2^m) + x₀^(2^m) + x₁^(2^m) = 0`, whose
    non-vanishing is preserved in `6` variables independent of `m`.
  - Executable `decide`-verified black-box PIT evaluations over `ZMod 7` and `ZMod 11`.
-/

namespace PNP.SS12BlackboxPIT

/-! ## Section 1: Explicit Computable Black-Box Hitting Sets and PIT Procedures -/

/-- Evaluation point in `𝔽ⁿ` obtained by specializing the `2k`-variable Vandermonde curve map
`ss12CurveVal 𝔽 n k` at weights `y : Fin k → 𝔽` and curve nodes `t : Fin k → 𝔽`:
coordinate `i` equals `∑ j : Fin k, y j * t j ^ i.val`. -/
def ss12CurveEvalPoint {𝔽 : Type*} [Semiring 𝔽] (n k : ℕ)
    (y t : Fin k → 𝔽) : Fin n → 𝔽 :=
  fun i => ∑ j : Fin k, y j * t j ^ i.val

/-- Evaluating the curve image `ss12CurveMap 𝔽 n k P` at `(y, t)` equals evaluating `P` directly at
the black-box query point `ss12CurveEvalPoint n k y t`. -/
theorem eval_ss12CurveMap {𝔽 : Type*} [Field 𝔽] {n k : ℕ}
    (y t : Fin k → 𝔽) (P : MvPolynomial (Fin n) 𝔽) :
    MvPolynomial.eval (Sum.elim y t) (ss12CurveMap 𝔽 n k P) =
      MvPolynomial.eval (ss12CurveEvalPoint n k y t) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    unfold ss12CurveMap
    rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C, MvPolynomial.eval_C]
  | add p q ihp ihq =>
    rw [map_add, map_add, map_add, ihp, ihq]
  | mul_X p i ihp =>
    rw [map_mul, map_mul, map_mul, ihp, ss12CurveMap_X, MvPolynomial.eval_X]
    congr 1
    unfold ss12CurveVal ss12CurveEvalPoint
    rw [map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp [map_mul, map_pow]

/-- Explicit finite black-box hitting set for homogeneous `ΣΠΣ(k, d)` circuits in `n` variables
generated from coordinate grids `S_y, S_t : Finset 𝔽`. -/
def ss12HomogHittingSet {𝔽 : Type*} [Semiring 𝔽] [DecidableEq 𝔽]
    (n k : ℕ) (S_y S_t : Finset 𝔽) : Finset (Fin n → 𝔽) :=
  ((Fintype.piFinset (fun _ : Fin k => S_y)) ×ˢ
      (Fintype.piFinset (fun _ : Fin k => S_t))).image
    (fun yt => ss12CurveEvalPoint n k yt.1 yt.2)

/-- Membership characterization for `ss12HomogHittingSet`. -/
theorem mem_ss12HomogHittingSet_iff {𝔽 : Type*} [Semiring 𝔽] [DecidableEq 𝔽]
    {n k : ℕ} {S_y S_t : Finset 𝔽} {a : Fin n → 𝔽} :
    a ∈ ss12HomogHittingSet n k S_y S_t ↔
      ∃ y t : Fin k → 𝔽,
        (∀ j : Fin k, y j ∈ S_y) ∧ (∀ j : Fin k, t j ∈ S_t) ∧
          ss12CurveEvalPoint n k y t = a := by
  unfold ss12HomogHittingSet
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨y, t⟩, hmem, rfl⟩
    rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset] at hmem
    exact ⟨y, t, hmem.1, hmem.2, rfl⟩
  · rintro ⟨y, t, hy, ht, rfl⟩
    refine ⟨(y, t), ?_, rfl⟩
    rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset]
    exact ⟨hy, ht⟩

/-- Exact cardinality upper bound for `ss12HomogHittingSet`:
`|ss12HomogHittingSet n k S_y S_t| ≤ |S_y|^k · |S_t|^k`. -/
theorem ss12HomogHittingSet_card_le {𝔽 : Type*} [Semiring 𝔽] [DecidableEq 𝔽]
    (n k : ℕ) (S_y S_t : Finset 𝔽) :
    (ss12HomogHittingSet n k S_y S_t).card ≤ S_y.card ^ k * S_t.card ^ k := by
  unfold ss12HomogHittingSet
  refine le_trans Finset.card_image_le ?_
  rw [Finset.card_product, Fintype.card_piFinset, Fintype.card_piFinset]
  simp

/-- Computable black-box polynomial identity tester for homogeneous `ΣΠΣ(k, d)` circuits: returns
`true` if and only if the black-box `oracle` evaluates to `0` at every point in
`ss12HomogHittingSet n k S_y S_t`. -/
def ss12HomogBlackboxPIT {𝔽 : Type*} [Semiring 𝔽] [DecidableEq 𝔽]
    (n k : ℕ) (S_y S_t : Finset 𝔽) (oracle : (Fin n → 𝔽) → 𝔽) : Bool :=
  decide (∀ a ∈ ss12HomogHittingSet n k S_y S_t, oracle a = 0)

/-- `ss12HomogBlackboxPIT` accepts if and only if the oracle vanishes on the entire hitting set. -/
theorem ss12HomogBlackboxPIT_eq_true_iff {𝔽 : Type*} [Semiring 𝔽] [DecidableEq 𝔽]
    (n k : ℕ) (S_y S_t : Finset 𝔽) (oracle : (Fin n → 𝔽) → 𝔽) :
    ss12HomogBlackboxPIT n k S_y S_t oracle = true ↔
      ∀ a ∈ ss12HomogHittingSet n k S_y S_t, oracle a = 0 := by
  unfold ss12HomogBlackboxPIT
  exact decide_eq_true_iff

/-- Dehomogenized black-box evaluation point in `𝔽ⁿ` for affine `ΣΠΣ(k, d)` circuits:
coordinate `i` equals `(∑ j, y j * t j ^ (i + 1)) / (∑ j, y j)`. -/
def ss12AffCurveEvalPoint {𝔽 : Type*} [Field 𝔽] (n k : ℕ)
    (y t : Fin k → 𝔽) : Fin n → 𝔽 :=
  fun i => (∑ j : Fin k, y j * t j ^ (i.val + 1)) / (∑ j : Fin k, y j)

/-- Explicit finite black-box hitting set for affine `ΣΠΣ(k, d)` circuits in `n` variables,
obtained by filtering the weight grid to `{y | ∑ j, y j ≠ 0}` and dehomogenizing the
`(n + 1)`-variable curve map. -/
def ss12AffHittingSet {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽]
    (n k : ℕ) (S_y S_t : Finset 𝔽) : Finset (Fin n → 𝔽) :=
  (((Fintype.piFinset (fun _ : Fin k => S_y)).filter (fun y => ∑ j : Fin k, y j ≠ 0)) ×ˢ
      (Fintype.piFinset (fun _ : Fin k => S_t))).image
    (fun yt => ss12AffCurveEvalPoint n k yt.1 yt.2)

/-- Membership characterization for `ss12AffHittingSet`. -/
theorem mem_ss12AffHittingSet_iff {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽]
    {n k : ℕ} {S_y S_t : Finset 𝔽} {a : Fin n → 𝔽} :
    a ∈ ss12AffHittingSet n k S_y S_t ↔
      ∃ y t : Fin k → 𝔽,
        (∀ j : Fin k, y j ∈ S_y) ∧ (∑ j : Fin k, y j ≠ 0) ∧
          (∀ j : Fin k, t j ∈ S_t) ∧ ss12AffCurveEvalPoint n k y t = a := by
  unfold ss12AffHittingSet
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨y, t⟩, hmem, rfl⟩
    rw [Finset.mem_product, Finset.mem_filter, Fintype.mem_piFinset, Fintype.mem_piFinset] at hmem
    exact ⟨y, t, hmem.1.1, hmem.1.2, hmem.2, rfl⟩
  · rintro ⟨y, t, hy, hsum, ht, rfl⟩
    refine ⟨(y, t), ?_, rfl⟩
    rw [Finset.mem_product, Finset.mem_filter, Fintype.mem_piFinset, Fintype.mem_piFinset]
    exact ⟨⟨hy, hsum⟩, ht⟩

/-- Exact cardinality upper bound for `ss12AffHittingSet`:
`|ss12AffHittingSet n k S_y S_t| ≤ |S_y|^k · |S_t|^k`. -/
theorem ss12AffHittingSet_card_le {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽]
    (n k : ℕ) (S_y S_t : Finset 𝔽) :
    (ss12AffHittingSet n k S_y S_t).card ≤ S_y.card ^ k * S_t.card ^ k := by
  unfold ss12AffHittingSet
  refine le_trans Finset.card_image_le ?_
  rw [Finset.card_product]
  have hfilt : ((Fintype.piFinset (fun _ : Fin k => S_y)).filter
      (fun y => ∑ j : Fin k, y j ≠ 0)).card ≤
      (Fintype.piFinset (fun _ : Fin k => S_y)).card :=
    Finset.card_filter_le _ _
  have hmul := Nat.mul_le_mul_right (Fintype.piFinset (fun _ : Fin k => S_t)).card hfilt
  refine le_trans hmul ?_
  rw [Fintype.card_piFinset, Fintype.card_piFinset]
  simp

/-- Computable black-box polynomial identity tester for affine `ΣΠΣ(k, d)` circuits: returns
`true` if and only if `oracle` evaluates to `0` at every point in
`ss12AffHittingSet n k S_y S_t`. -/
def ss12AffBlackboxPIT {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽]
    (n k : ℕ) (S_y S_t : Finset 𝔽) (oracle : (Fin n → 𝔽) → 𝔽) : Bool :=
  decide (∀ a ∈ ss12AffHittingSet n k S_y S_t, oracle a = 0)

/-- `ss12AffBlackboxPIT` accepts if and only if the oracle vanishes on `ss12AffHittingSet`. -/
theorem ss12AffBlackboxPIT_eq_true_iff {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽]
    (n k : ℕ) (S_y S_t : Finset 𝔽) (oracle : (Fin n → 𝔽) → 𝔽) :
    ss12AffBlackboxPIT n k S_y S_t oracle = true ↔
      ∀ a ∈ ss12AffHittingSet n k S_y S_t, oracle a = 0 := by
  unfold ss12AffBlackboxPIT
  exact decide_eq_true_iff

/-- Relating evaluation of `C.homogenize.evalPoly` at the `(n + 1)`-variable curve point
`ss12CurveEvalPoint (n + 1) k y t` to evaluation of `C.evalPoly` at the dehomogenized point
`ss12AffCurveEvalPoint n k y t` when `∑ j, y j ≠ 0`. -/
theorem eval_homogenize_curve_eq {𝔽 : Type*} [Field 𝔽] {n k d : ℕ}
    (C : AffSPSCircuit 𝔽 n k d) (y t : Fin k → 𝔽) (hsum : ∑ j : Fin k, y j ≠ 0) :
    MvPolynomial.eval (ss12CurveEvalPoint (n + 1) k y t) C.homogenize.evalPoly =
      (∑ j : Fin k, y j) ^ d * MvPolynomial.eval (ss12AffCurveEvalPoint n k y t) C.evalPoly := by
  let x0 : 𝔽 := ∑ j : Fin k, y j
  let xTail : Fin n → 𝔽 := fun i => ∑ j : Fin k, y j * t j ^ (i.val + 1)
  have hpoint : ss12CurveEvalPoint (n + 1) k y t = Fin.cons x0 xTail := by
    funext q
    refine Fin.cases ?_ ?_ q
    · simp [ss12CurveEvalPoint, x0]
    · intro i
      simp [Fin.cons_succ, ss12CurveEvalPoint, xTail, Fin.val_succ]
  rw [hpoint, SPSCircuit.eval_evalPoly, AffSPSCircuit.eval_homogenize_scale C hsum xTail,
    ← AffSPSCircuit.eval_evalPoly]
  rfl

/-- Recursively enumerate all `k`-tuples `Fin k → α` whose coordinates lie in a list `L`. -/
def ss12FinTupleList {α : Type*} (L : List α) : (k : ℕ) → List (Fin k → α)
  | 0 => [Fin.elim0]
  | k + 1 => (L.flatMap fun a => (ss12FinTupleList L k).map (Fin.cons a))

/-- Membership characterization for `ss12FinTupleList`: a tuple `v` lies in `ss12FinTupleList L k`
if and only if every coordinate `v j` belongs to `L`. -/
theorem mem_ss12FinTupleList_iff {α : Type*} {L : List α} :
    ∀ {k : ℕ} {v : Fin k → α}, v ∈ ss12FinTupleList L k ↔ ∀ j : Fin k, v j ∈ L
  | 0, v => by
    simp only [ss12FinTupleList, List.mem_singleton]
    constructor
    · intro _ j; exact Fin.elim0 j
    · intro _; funext j; exact Fin.elim0 j
  | k + 1, v => by
    simp only [ss12FinTupleList, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨a, ha, tail, htail, rfl⟩ j
      have htail' := (mem_ss12FinTupleList_iff (L := L) (k := k)).mp htail
      exact Fin.cases ha htail' j
    · intro hv
      refine ⟨v 0, hv 0, fun j => v j.succ, ?_, ?_⟩
      · exact (mem_ss12FinTupleList_iff (L := L) (k := k)).mpr (fun j => hv j.succ)
      · funext j; exact Fin.cases rfl (fun _ => rfl) j

/-- Executable list-based black-box PIT for homogeneous `ΣΠΣ(k, d)` circuits using explicit
coordinate lists `L_y, L_t : List 𝔽`. Avoids `Finset` deduplication overhead during kernel
evaluation (`decide`). -/
def ss12HomogBlackboxPITList {𝔽 : Type*} [Semiring 𝔽] [DecidableEq 𝔽]
    (n k : ℕ) (L_y L_t : List 𝔽) (oracle : (Fin n → 𝔽) → 𝔽) : Bool :=
  (ss12FinTupleList L_y k).all fun y =>
    (ss12FinTupleList L_t k).all fun t =>
      decide (oracle (ss12CurveEvalPoint n k y t) = 0)

/-- Exact equivalence between the fast list-based homogeneous black-box PIT and the `Finset`-based
black-box PIT on `L_y.toFinset` and `L_t.toFinset`. -/
theorem ss12HomogBlackboxPITList_eq_finset {𝔽 : Type*} [Semiring 𝔽] [DecidableEq 𝔽]
    (n k : ℕ) (L_y L_t : List 𝔽) (oracle : (Fin n → 𝔽) → 𝔽) :
    ss12HomogBlackboxPITList n k L_y L_t oracle =
      ss12HomogBlackboxPIT n k L_y.toFinset L_t.toFinset oracle := by
  apply Bool.eq_iff_iff.mpr
  rw [ss12HomogBlackboxPIT_eq_true_iff]
  unfold ss12HomogBlackboxPITList
  simp only [List.all_eq_true, decide_eq_true_eq, mem_ss12FinTupleList_iff]
  constructor
  · intro h a ha
    obtain ⟨y, t, hy, ht, rfl⟩ := mem_ss12HomogHittingSet_iff.mp ha
    exact h y (fun j => List.mem_toFinset.mp (hy j)) t (fun j => List.mem_toFinset.mp (ht j))
  · intro h y hy t ht
    exact h _ (mem_ss12HomogHittingSet_iff.mpr
      ⟨y, t, fun j => List.mem_toFinset.mpr (hy j), fun j => List.mem_toFinset.mpr (ht j), rfl⟩)

/-- Executable list-based black-box PIT for affine `ΣΠΣ(k, d)` circuits using explicit coordinate
lists `L_y, L_t : List 𝔽`. -/
def ss12AffBlackboxPITList {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽]
    (n k : ℕ) (L_y L_t : List 𝔽) (oracle : (Fin n → 𝔽) → 𝔽) : Bool :=
  (ss12FinTupleList L_y k).all fun y =>
    if ∑ j : Fin k, y j = 0 then true
    else (ss12FinTupleList L_t k).all fun t =>
      decide (oracle (ss12AffCurveEvalPoint n k y t) = 0)

/-- Exact equivalence between the fast list-based affine black-box PIT and the `Finset`-based
affine black-box PIT on `L_y.toFinset` and `L_t.toFinset`. -/
theorem ss12AffBlackboxPITList_eq_finset {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽]
    (n k : ℕ) (L_y L_t : List 𝔽) (oracle : (Fin n → 𝔽) → 𝔽) :
    ss12AffBlackboxPITList n k L_y L_t oracle =
      ss12AffBlackboxPIT n k L_y.toFinset L_t.toFinset oracle := by
  apply Bool.eq_iff_iff.mpr
  rw [ss12AffBlackboxPIT_eq_true_iff]
  unfold ss12AffBlackboxPITList
  simp only [List.all_eq_true, mem_ss12FinTupleList_iff]
  constructor
  · intro h a ha
    obtain ⟨y, t, hy, hsum, ht, rfl⟩ := mem_ss12AffHittingSet_iff.mp ha
    have hy' := h y (fun j => List.mem_toFinset.mp (hy j))
    simp only [hsum, ↓reduceIte, List.all_eq_true, decide_eq_true_eq,
      mem_ss12FinTupleList_iff] at hy'
    exact hy' t (fun j => List.mem_toFinset.mp (ht j))
  · intro h y hy
    split_ifs with hsum
    · rfl
    · simp only [List.all_eq_true, decide_eq_true_eq, mem_ss12FinTupleList_iff]
      intro t ht
      exact h _ (mem_ss12AffHittingSet_iff.mpr
        ⟨y, t, fun j => List.mem_toFinset.mpr (hy j), hsum,
          fun j => List.mem_toFinset.mpr (ht j), rfl⟩)

/-! ## Section 2: Flagship Theorem 1 — Field-Independent `n → 2k` Variable Reduction -/

/-- **Flagship Theorem 1 (Saxena–Seshadhri 2012 Field-Independent Variable Reduction):**
Over EVERY field `𝔽` (of characteristic `0` or `p > 0`), the explicit `2k`-variable Vandermonde
curve map `ss12CurveMap 𝔽 n k` reduces `n`-variate `ΣΠΣ(k, d)` identity testing to `2k` variables
with zero dependence on `n`, `d`, or `char(𝔽)` in the variable count:
1. Every nonzero homogeneous `ΣΠΣ(k, d)` circuit `C` maps to a nonzero polynomial of individual
   degree at most `d` in each `y_j` and at most `d * (n - 1)` in each `t_j`.
2. Every nonzero affine `ΣΠΣ(k, d)` circuit `C` (with `k ≥ 1`) maps under homogenization and
   multiplication by `∑ j, y_j` to a nonzero polynomial of individual degree at most `d + 1` in
   each `y_j` and at most `d * n` in each `t_j`. -/
theorem ss12_field_independent_var_reduction {𝔽 : Type*} [Field 𝔽] {n k d : ℕ} :
    (∀ C : SPSCircuit 𝔽 n k d, ¬ C.IsZero →
      ss12CurveMap 𝔽 n k C.evalPoly ≠ 0 ∧
      (∀ j : Fin k, (ss12CurveMap 𝔽 n k C.evalPoly).degreeOf (Sum.inl j) ≤ d) ∧
      (∀ j : Fin k, (ss12CurveMap 𝔽 n k C.evalPoly).degreeOf (Sum.inr j) ≤ d * (n - 1))) ∧
    (1 ≤ k → ∀ C : AffSPSCircuit 𝔽 n k d, ¬ C.IsZero →
      (∑ j : Fin k, MvPolynomial.X (Sum.inl j)) *
        ss12CurveMap 𝔽 (n + 1) k C.homogenize.evalPoly ≠ 0 ∧
      (∀ j : Fin k,
        ((∑ j' : Fin k, MvPolynomial.X (Sum.inl j')) *
          ss12CurveMap 𝔽 (n + 1) k C.homogenize.evalPoly).degreeOf (Sum.inl j) ≤ d + 1) ∧
      (∀ j : Fin k,
        ((∑ j' : Fin k, MvPolynomial.X (Sum.inl j')) *
          ss12CurveMap 𝔽 (n + 1) k C.homogenize.evalPoly).degreeOf (Sum.inr j) ≤ d * n)) := by
  refine ⟨fun C hC => ⟨ss12_homog_curve_preserves_nonzero C hC,
      degreeOf_ss12CurveMap_homog_inl_le C,
      degreeOf_ss12CurveMap_homog_inr_le C⟩,
    fun hk C hC => ⟨ss12_aff_curve_preserves_nonzero hk C hC,
      fun j => (degreeOf_ss12CurveMap_aff_bounds C j).1,
      fun j => (degreeOf_ss12CurveMap_aff_bounds C j).2⟩⟩

/-- Lifting a homogeneous `SPSCircuit 𝔽 n k d` along a field homomorphism `ι : 𝔽 →+* 𝔼` preserves
coefficients and yields a homogeneous `SPSCircuit 𝔼 n k d`. -/
def SPSCircuit.mapField {𝔽 𝔼 : Type*} [Field 𝔽] [Field 𝔼] {n k d : ℕ}
    (ι : 𝔽 →+* 𝔼) (C : SPSCircuit 𝔽 n k d) : SPSCircuit 𝔼 n k d where
  gates := fun i =>
    { scalar := ι (C.gates i).scalar
      factors := fun j => { coeffs := fun q => ι (((C.gates i).factors j).coeffs q) } }

/-- The polynomial computed by `C.mapField ι` equals `MvPolynomial.map ι C.evalPoly`. -/
theorem SPSCircuit.evalPoly_mapField {𝔽 𝔼 : Type*} [Field 𝔽] [Field 𝔼] {n k d : ℕ}
    (ι : 𝔽 →+* 𝔼) (C : SPSCircuit 𝔽 n k d) :
    (C.mapField ι).evalPoly = MvPolynomial.map ι C.evalPoly := by
  unfold SPSCircuit.evalPoly SPSCircuit.mapField ProdGate.toPoly
  rw [map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_mul, MvPolynomial.map_C, map_prod]
  congr 1
  refine Finset.prod_congr rfl (fun j _ => ?_)
  unfold LinForm.toPoly
  rw [map_sum]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [map_mul, MvPolynomial.map_C, MvPolynomial.map_X]

/-- **Extension-Field Hitting Transfer:**
For any field `𝔽` (even a small finite field such as `ZMod 2`), any field extension `ι : 𝔽 →+* 𝔼`,
and any grids `S_y, S_t : Finset 𝔼` with `d < S_y.card` and `d * (n - 1) < S_t.card`, every
nonzero homogeneous `ΣΠΣ(k, d)` circuit `C` over `𝔽` evaluates to a nonzero element of `𝔼` at
some point of `ss12HomogHittingSet n k S_y S_t`. -/
theorem ss12_homog_hits_over_extension {𝔽 𝔼 : Type*} [Field 𝔽] [Field 𝔼] [DecidableEq 𝔼]
    {n k d : ℕ} (ι : 𝔽 →+* 𝔼) (C : SPSCircuit 𝔽 n k d) (hC : ¬ C.IsZero)
    (S_y S_t : Finset 𝔼) (hSy : d < S_y.card) (hSt : d * (n - 1) < S_t.card) :
    ∃ a ∈ ss12HomogHittingSet n k S_y S_t,
      MvPolynomial.eval a (MvPolynomial.map ι C.evalPoly) ≠ 0 := by
  have hC' : ¬ (C.mapField ι).IsZero := by
    intro h0
    apply hC
    rw [SPSCircuit.IsZero, SPSCircuit.evalPoly_mapField] at h0
    exact MvPolynomial.map_injective ι ι.injective (by rwa [map_zero])
  have hcurve_ne : ss12CurveMap 𝔼 n k (C.mapField ι).evalPoly ≠ 0 :=
    ss12_homog_curve_preserves_nonzero (C.mapField ι) hC'
  obtain ⟨y, t, hy, ht, heval⟩ := mvPoly_ne_zero_exists_grid_point
    (ss12CurveMap 𝔼 n k (C.mapField ι).evalPoly) d (d * (n - 1)) S_y S_t hcurve_ne
    (degreeOf_ss12CurveMap_homog_inl_le (C.mapField ι))
    (degreeOf_ss12CurveMap_homog_inr_le (C.mapField ι)) hSy hSt
  rw [eval_ss12CurveMap, SPSCircuit.evalPoly_mapField] at heval
  exact ⟨ss12CurveEvalPoint n k y t,
    mem_ss12HomogHittingSet_iff.mpr ⟨y, t, hy, ht, rfl⟩, heval⟩

/-! ## Section 3: Flagship Theorem 2 — Polynomial-Time Black-Box Depth-3 PIT -/

/-- **Homogeneous Hitting-Set Completeness:**
For any field `𝔽`, any nonzero homogeneous `ΣΠΣ(k, d)` circuit `C`, and any coordinate grids
`S_y, S_t : Finset 𝔽` with `d < S_y.card` and `d * (n - 1) < S_t.card`, there exists a query
point `a ∈ ss12HomogHittingSet n k S_y S_t` where `C` evaluates to a nonzero value. -/
theorem ss12_homog_hitting_set_complete {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽]
    {n k d : ℕ} (C : SPSCircuit 𝔽 n k d) (hC : ¬ C.IsZero)
    (S_y S_t : Finset 𝔽) (hSy : d < S_y.card) (hSt : d * (n - 1) < S_t.card) :
    ∃ a ∈ ss12HomogHittingSet n k S_y S_t, MvPolynomial.eval a C.evalPoly ≠ 0 := by
  have h := ss12_homog_hits_over_extension (RingHom.id 𝔽) C hC S_y S_t hSy hSt
  simpa [MvPolynomial.map_id] using h

/-- **Flagship Theorem 2 (Homogeneous Polynomial-Time Black-Box Depth-3 PIT):**
Over EVERY field `𝔽` with decidable equality and any coordinate grids `S_y, S_t : Finset 𝔽`
satisfying `d < S_y.card` and `d * (n - 1) < S_t.card`:
1. `ss12HomogBlackboxPIT n k S_y S_t (fun a => MvPolynomial.eval a C.evalPoly) = true` if and
   only if `C` computes the zero polynomial (`C.IsZero`).
2. The black-box hitting set has cardinality at most `|S_y|^k · |S_t|^k`.
In particular, choosing `|S_y| = d + 1` and `|S_t| = d * (n - 1) + 1` yields a deterministic
black-box hitting set of size at most `(d + 1)^k · (d · (n - 1) + 1)^k`, which is polynomial in
`n` and `d` for every fixed `k` with no `log d` factor in the exponent. -/
theorem ss12_polytime_blackbox_depth3_pit {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽]
    {n k d : ℕ} (C : SPSCircuit 𝔽 n k d)
    (S_y S_t : Finset 𝔽) (hSy : d < S_y.card) (hSt : d * (n - 1) < S_t.card) :
    (ss12HomogBlackboxPIT n k S_y S_t (fun a => MvPolynomial.eval a C.evalPoly) = true ↔
      C.IsZero) ∧
    (ss12HomogHittingSet n k S_y S_t).card ≤ S_y.card ^ k * S_t.card ^ k := by
  refine ⟨?_, ss12HomogHittingSet_card_le n k S_y S_t⟩
  rw [ss12HomogBlackboxPIT_eq_true_iff]
  constructor
  · intro hall
    by_contra hne
    obtain ⟨a, ha, heval⟩ := ss12_homog_hitting_set_complete C hne S_y S_t hSy hSt
    exact heval (hall a ha)
  · intro hzero a _
    rw [hzero, map_zero]

/-- **Affine Hitting-Set Completeness:**
For any field `𝔽`, any `k ≥ 1`, any nonzero affine `ΣΠΣ(k, d)` circuit `C`, and any grids
`S_y, S_t : Finset 𝔽` with `d + 1 < S_y.card` and `d * n < S_t.card`, there exists a query point
`a ∈ ss12AffHittingSet n k S_y S_t` where `C` evaluates to a nonzero value. -/
theorem ss12_aff_hitting_set_complete {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽]
    {n k d : ℕ} (hk : 1 ≤ k) (C : AffSPSCircuit 𝔽 n k d) (hC : ¬ C.IsZero)
    (S_y S_t : Finset 𝔽) (hSy : d + 1 < S_y.card) (hSt : d * n < S_t.card) :
    ∃ a ∈ ss12AffHittingSet n k S_y S_t, MvPolynomial.eval a C.evalPoly ≠ 0 := by
  let P : MvPolynomial (Fin k ⊕ Fin k) 𝔽 :=
    (∑ j : Fin k, MvPolynomial.X (Sum.inl j)) * ss12CurveMap 𝔽 (n + 1) k C.homogenize.evalPoly
  have hP : P ≠ 0 := ss12_aff_curve_preserves_nonzero hk C hC
  obtain ⟨y, t, hy, ht, heval⟩ := mvPoly_ne_zero_exists_grid_point P (d + 1) (d * n) S_y S_t hP
    (fun j => (degreeOf_ss12CurveMap_aff_bounds C j).1)
    (fun j => (degreeOf_ss12CurveMap_aff_bounds C j).2) hSy hSt
  have hP_eval : MvPolynomial.eval (Sum.elim y t) P =
      (∑ j : Fin k, y j) * MvPolynomial.eval (ss12CurveEvalPoint (n + 1) k y t)
        C.homogenize.evalPoly := by
    unfold P
    rw [map_mul, eval_ss12CurveMap]
    congr 1
    rw [map_sum]
    refine Finset.sum_congr rfl (fun j _ => by simp)
  rw [hP_eval] at heval
  have hsum_ne : ∑ j : Fin k, y j ≠ 0 := left_ne_zero_of_mul heval
  have hhom_ne : MvPolynomial.eval (ss12CurveEvalPoint (n + 1) k y t)
      C.homogenize.evalPoly ≠ 0 := right_ne_zero_of_mul heval
  rw [eval_homogenize_curve_eq C y t hsum_ne] at hhom_ne
  exact ⟨ss12AffCurveEvalPoint n k y t,
    mem_ss12AffHittingSet_iff.mpr ⟨y, t, hy, hsum_ne, ht, rfl⟩,
    right_ne_zero_of_mul hhom_ne⟩

/-- **Flagship Theorem 2 (Affine Polynomial-Time Black-Box Depth-3 PIT):**
Over EVERY field `𝔽` with decidable equality, for every `k ≥ 1`, every affine `ΣΠΣ(k, d)`
circuit `C`, and any coordinate grids `S_y, S_t : Finset 𝔽` with `d + 1 < S_y.card` and
`d * n < S_t.card`:
1. `ss12AffBlackboxPIT n k S_y S_t (fun a => MvPolynomial.eval a C.evalPoly) = true` if and only
   if `C.IsZero`.
2. The black-box hitting set has cardinality at most `|S_y|^k · |S_t|^k`.
Choosing `|S_y| = d + 2` and `|S_t| = d * n + 1` gives size at most `(d + 2)^k · (d · n + 1)^k`,
polynomial in `n` and `d` for every fixed `k`. -/
theorem ss12_aff_polytime_blackbox_depth3_pit {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽]
    {n k d : ℕ} (hk : 1 ≤ k) (C : AffSPSCircuit 𝔽 n k d)
    (S_y S_t : Finset 𝔽) (hSy : d + 1 < S_y.card) (hSt : d * n < S_t.card) :
    (ss12AffBlackboxPIT n k S_y S_t (fun a => MvPolynomial.eval a C.evalPoly) = true ↔
      C.IsZero) ∧
    (ss12AffHittingSet n k S_y S_t).card ≤ S_y.card ^ k * S_t.card ^ k := by
  refine ⟨?_, ss12AffHittingSet_card_le n k S_y S_t⟩
  rw [ss12AffBlackboxPIT_eq_true_iff]
  constructor
  · intro hall
    by_contra hne
    obtain ⟨a, ha, heval⟩ := ss12_aff_hitting_set_complete hk C hne S_y S_t hSy hSt
    exact heval (hall a ha)
  · intro hzero a _
    rw [hzero, map_zero]

/-- Closed-form polynomial upper bound for the canonical homogeneous hitting-set size:
for `n ≥ 1`, `(d + 1)^k · (d · (n - 1) + 1)^k ≤ (n · d + 1)^(2k)`. -/
theorem ss12_homog_hitting_set_poly_bound {n k d : ℕ} (hn : 1 ≤ n) :
    (d + 1) ^ k * (d * (n - 1) + 1) ^ k ≤ (n * d + 1) ^ (2 * k) := by
  have h1 : d + 1 ≤ n * d + 1 := by
    have : 1 * d ≤ n * d := Nat.mul_le_mul_right d hn
    omega
  have h2 : d * (n - 1) + 1 ≤ n * d + 1 := by
    have : d * (n - 1) ≤ d * n := Nat.mul_le_mul_left d (Nat.sub_le n 1)
    rw [Nat.mul_comm d n] at this
    omega
  have hp1 : (d + 1) ^ k ≤ (n * d + 1) ^ k := Nat.pow_le_pow_left h1 k
  have hp2 : (d * (n - 1) + 1) ^ k ≤ (n * d + 1) ^ k := Nat.pow_le_pow_left h2 k
  calc
    (d + 1) ^ k * (d * (n - 1) + 1) ^ k
        ≤ (n * d + 1) ^ k * (n * d + 1) ^ k := Nat.mul_le_mul hp1 hp2
    _ = (n * d + 1) ^ (k + k) := (pow_add (n * d + 1) k k).symm
    _ = (n * d + 1) ^ (2 * k) := by rw [two_mul]

/-- Closed-form polynomial upper bound for the canonical affine hitting-set size:
for `n ≥ 1`, `(d + 2)^k · (d · n + 1)^k ≤ (n · d + 2)^(2k)`. -/
theorem ss12_aff_hitting_set_poly_bound {n k d : ℕ} (hn : 1 ≤ n) :
    (d + 2) ^ k * (d * n + 1) ^ k ≤ (n * d + 2) ^ (2 * k) := by
  have h1 : d + 2 ≤ n * d + 2 := by
    have : 1 * d ≤ n * d := Nat.mul_le_mul_right d hn
    omega
  have h2 : d * n + 1 ≤ n * d + 2 := by
    rw [Nat.mul_comm]; omega
  have hp1 : (d + 2) ^ k ≤ (n * d + 2) ^ k := Nat.pow_le_pow_left h1 k
  have hp2 : (d * n + 1) ^ k ≤ (n * d + 2) ^ k := Nat.pow_le_pow_left h2 k
  calc
    (d + 2) ^ k * (d * n + 1) ^ k
        ≤ (n * d + 2) ^ k * (n * d + 2) ^ k := Nat.mul_le_mul hp1 hp2
    _ = (n * d + 2) ^ (k + k) := (pow_add (n * d + 2) k k).symm
    _ = (n * d + 2) ^ (2 * k) := by rw [two_mul]

/-- **Strict Asymptotic Domination Over Quasipolynomial Rank-Bound PIT:**
For every fixed top fan-in `k ≥ 2`, every polynomial variable exponent `c ≥ 1`, and every
degree `d ≥ 2 ^ (c + 2)` with `1 ≤ n ≤ d ^ c`, the Saxena–Seshadhri (2012) polynomial
hitting-set bound `(d + 1)^k · (d · (n - 1) + 1)^k` is strictly smaller than the
quasipolynomial rank-bound cost `(d + 1)^{k^3 · ⌊log₂ d⌋}`. -/
theorem ss12_beats_quasipoly_exponent {n k d c : ℕ}
    (hk : 2 ≤ k) (hc : 1 ≤ c) (hn1 : 1 ≤ n) (hnc : n ≤ d ^ c)
    (hd : 2 ^ (c + 2) ≤ d) :
    (d + 1) ^ k * (d * (n - 1) + 1) ^ k < (d + 1) ^ (k ^ 3 * Nat.log 2 d) := by
  have hd_pos : 1 ≤ d := by
    have hpow : 1 ≤ 2 ^ (c + 2) := Nat.one_le_pow _ _ (by omega)
    omega
  have hdn_le : d * (n - 1) + 1 ≤ (d + 1) ^ (c + 1) := by
    have h1 : d * (n - 1) + 1 ≤ d * n := by
      have hmul : d * (n - 1) + d = d * n := by
        rw [← Nat.mul_add_one, Nat.sub_add_cancel hn1]
      omega
    have h2 : d * n ≤ d * d ^ c := Nat.mul_le_mul_left d hnc
    have h3 : d * d ^ c = d ^ (c + 1) := by rw [pow_succ']
    have h4 : d ^ (c + 1) ≤ (d + 1) ^ (c + 1) := Nat.pow_le_pow_left (Nat.le_succ d) (c + 1)
    exact le_trans h1 (le_trans h2 (h3 ▸ h4))
  have hlhs : (d + 1) ^ k * (d * (n - 1) + 1) ^ k ≤ (d + 1) ^ ((c + 2) * k) := by
    have hp : (d * (n - 1) + 1) ^ k ≤ ((d + 1) ^ (c + 1)) ^ k :=
      Nat.pow_le_pow_left hdn_le k
    calc
      (d + 1) ^ k * (d * (n - 1) + 1) ^ k
          ≤ (d + 1) ^ k * ((d + 1) ^ (c + 1)) ^ k := Nat.mul_le_mul_left _ hp
      _ = (d + 1) ^ k * (d + 1) ^ ((c + 1) * k) := by rw [← pow_mul]
      _ = (d + 1) ^ (k + (c + 1) * k) := (pow_add (d + 1) _ _).symm
      _ = (d + 1) ^ ((c + 2) * k) := by congr 1; ring
  have hlog : c + 2 ≤ Nat.log 2 d := (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr hd
  have hexp_lt : (c + 2) * k < k ^ 3 * Nat.log 2 d := by
    have hk2 : 4 ≤ k * k := by nlinarith
    have hk_cube : k < k ^ 3 := by
      have : k ^ 3 = k * (k * k) := by ring
      nlinarith
    have hmul1 : (c + 2) * k < (c + 2) * k ^ 3 := Nat.mul_lt_mul_of_pos_left hk_cube (by omega)
    have hmul2 : (c + 2) * k ^ 3 ≤ Nat.log 2 d * k ^ 3 := Nat.mul_le_mul_right (k ^ 3) hlog
    rw [Nat.mul_comm (Nat.log 2 d) (k ^ 3)] at hmul2
    exact lt_of_lt_of_le hmul1 hmul2
  have hbase : 1 < d + 1 := by omega
  exact lt_of_le_of_lt hlhs (Nat.pow_lt_pow_right hbase hexp_lt)

/-! ## Section 4: Flagship Theorem 3 — Sharpness, Characteristic-2 Witnesses, and `decide` -/

/-- Helper: concrete homogeneous `ΣΠΣ(2, 1)` circuit `x₀ - x₁` in `2` variables over any field `𝔽`. -/
def diffCircuit2 (𝔽 : Type*) [Field 𝔽] : SPSCircuit 𝔽 2 2 1 where
  gates := ![
    { scalar := 1, factors := ![⟨![1, 0]⟩] },
    { scalar := -1, factors := ![⟨![0, 1]⟩] }
  ]

/-- Explicit polynomial computed by `diffCircuit2 𝔽`: `X 0 - X 1`. -/
theorem diffCircuit2_evalPoly (𝔽 : Type*) [Field 𝔽] :
    (diffCircuit2 𝔽).evalPoly = MvPolynomial.X (0 : Fin 2) - MvPolynomial.X 1 := by
  unfold diffCircuit2 SPSCircuit.evalPoly ProdGate.toPoly LinForm.toPoly
  rw [Fin.sum_univ_two, Fin.prod_univ_one, Fin.prod_univ_one,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp [sub_eq_add_neg]

/-- **Sharpness Witness 1 (Diagonal 1-Variable Specialization Fails for `k = 2`):**
Over every field `𝔽`, `diffCircuit2 𝔽` computes the nonzero polynomial `x₀ - x₁` (`¬ IsZero`),
yet under the diagonal 1-variable map `xᵢ ↦ y`, its image vanishes identically. -/
theorem ss12_single_var_fails_k2 (𝔽 : Type*) [Field 𝔽] :
    ¬ (diffCircuit2 𝔽).IsZero ∧
    MvPolynomial.aeval (fun _ : Fin 2 => (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) 𝔽))
      (diffCircuit2 𝔽).evalPoly = 0 := by
  rw [SPSCircuit.IsZero, diffCircuit2_evalPoly]
  constructor
  · intro h0
    have hev := congr_arg (MvPolynomial.eval (![1, 0] : Fin 2 → 𝔽)) h0
    simp at hev
  · simp

/-- Helper: concrete homogeneous `ΣΠΣ(2, 2)` circuit `x₀ x₂ - x₁²` in `3` variables over any
field `𝔽`. -/
def detCircuit2 (𝔽 : Type*) [Field 𝔽] : SPSCircuit 𝔽 3 2 2 where
  gates := ![
    { scalar := 1, factors := ![⟨![1, 0, 0]⟩, ⟨![0, 0, 1]⟩] },
    { scalar := -1, factors := ![⟨![0, 1, 0]⟩, ⟨![0, 1, 0]⟩] }
  ]

/-- Explicit polynomial computed by `detCircuit2 𝔽`: `X 0 * X 2 - X 1 ^ 2`. -/
theorem detCircuit2_evalPoly (𝔽 : Type*) [Field 𝔽] :
    (detCircuit2 𝔽).evalPoly =
      MvPolynomial.X (0 : Fin 3) * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2 := by
  unfold detCircuit2 SPSCircuit.evalPoly ProdGate.toPoly LinForm.toPoly
  rw [Fin.sum_univ_two, Fin.prod_univ_two, Fin.prod_univ_two,
    Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
    map_one, map_zero, map_neg, one_mul, zero_mul, add_zero, zero_add]
  ring

/-- **Sharpness Witness 2 (Exact Curve-Count Sharpness: `k = 1` Fails for `ΣΠΣ(2, 2)`, `k = 2` Succeeds):**
Over every field `𝔽`, `detCircuit2 𝔽` computes the nonzero homogeneous `ΣΠΣ(2, 2)` polynomial
`x₀ x₂ - x₁²`:
1. `¬ (detCircuit2 𝔽).IsZero`.
2. Under the `1`-curve Vandermonde map `ss12CurveMap 𝔽 3 1` (`xᵢ ↦ y₀ t₀^i`), its image vanishes
   identically: `(y₀)(y₀ t₀²) - (y₀ t₀)² = 0`.
3. Under the `2`-curve Vandermonde map `ss12CurveMap 𝔽 3 2`, its image is
   `y₀ y₁ (t₀ - t₁)² ≠ 0`.
Thus `k` Vandermonde curves cannot be reduced to `k - 1` curves even for `k = 2, d = 2, n = 3`. -/
theorem ss12_single_curve_fails_k2 (𝔽 : Type*) [Field 𝔽] :
    ¬ (detCircuit2 𝔽).IsZero ∧
    ss12CurveMap 𝔽 3 1 (detCircuit2 𝔽).evalPoly = 0 ∧
    ss12CurveMap 𝔽 3 2 (detCircuit2 𝔽).evalPoly ≠ 0 := by
  have hne : ¬ (detCircuit2 𝔽).IsZero := by
    rw [SPSCircuit.IsZero, detCircuit2_evalPoly]
    intro h0
    have hev := congr_arg (MvPolynomial.eval (![1, 0, 1] : Fin 3 → 𝔽)) h0
    simp at hev
  refine ⟨hne, ?_, ss12_homog_curve_preserves_nonzero (detCircuit2 𝔽) hne⟩
  rw [detCircuit2_evalPoly, map_sub, map_mul, map_pow,
    ss12CurveMap_X, ss12CurveMap_X, ss12CurveMap_X]
  unfold ss12CurveVal
  rw [Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one]
  ring

/-- Helper: concrete affine `ΣΠΣ(1, S.card)` circuit `∏_{a ∈ S} (x₀ - a)` in `1` variable over
any field `𝔽`. -/
noncomputable def vanishingGridCircuit {𝔽 : Type*} [Field 𝔽] (S : Finset 𝔽) :
    AffSPSCircuit 𝔽 1 1 S.card where
  gates := fun _ =>
    { scalar := 1
      factors := S.toList.map (fun a => ({ const := -a, coeffs := ![1] } : AffLinForm 𝔽 1))
      length_le := by simp }

/-- The polynomial computed by `vanishingGridCircuit S` equals `∏ a ∈ S, (X 0 - C a)`. -/
theorem vanishingGridCircuit_evalPoly {𝔽 : Type*} [Field 𝔽] (S : Finset 𝔽) :
    (vanishingGridCircuit S).evalPoly =
      ∏ a ∈ S, (MvPolynomial.X (0 : Fin 1) - MvPolynomial.C a) := by
  unfold vanishingGridCircuit AffSPSCircuit.evalPoly AffProdGate.toPoly AffLinForm.toPoly
  rw [Fin.sum_univ_one, map_one, one_mul, List.map_map]
  have hfn : ((fun ℓ : AffLinForm 𝔽 1 =>
      MvPolynomial.C ℓ.const + ∑ i : Fin 1, MvPolynomial.C (ℓ.coeffs i) * MvPolynomial.X i) ∘
      fun a => ({ const := -a, coeffs := ![1] } : AffLinForm 𝔽 1)) =
      fun a => MvPolynomial.X (0 : Fin 1) - MvPolynomial.C a := by
    funext a
    simp only [Function.comp_apply, Fin.sum_univ_one, Matrix.cons_val_zero, map_one, one_mul,
      map_neg]
    ring
  rw [hfn, ← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

/-- **Sharpness Witness 3 (Grid Size `|S| > d` Is Sharp):**
For every field `𝔽` and every finite subset `S : Finset 𝔽` of size `d = S.card`, the affine
`ΣΠΣ(1, d)` circuit `vanishingGridCircuit S` is nonzero (`¬ IsZero`), yet vanishes at every
point `x : Fin 1 → 𝔽` with `x 0 ∈ S`. Thus any black-box hitting grid of size `≤ d` fails. -/
theorem ss12_grid_size_sharp {𝔽 : Type*} [Field 𝔽] (S : Finset 𝔽) :
    ¬ (vanishingGridCircuit S).IsZero ∧
    ∀ x : Fin 1 → 𝔽, x 0 ∈ S → MvPolynomial.eval x (vanishingGridCircuit S).evalPoly = 0 := by
  rw [AffSPSCircuit.IsZero, vanishingGridCircuit_evalPoly]
  constructor
  · intro h0
    have hprod_ne : (∏ a ∈ S, (MvPolynomial.X (0 : Fin 1) - MvPolynomial.C a)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro a _ hlin
      have hev := congr_arg (MvPolynomial.eval (fun _ : Fin 1 => a + 1)) hlin
      simp at hev
    exact hprod_ne h0
  · intro x hx
    rw [map_prod]
    refine Finset.prod_eq_zero hx ?_
    simp

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
private instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Helper: concrete homogeneous `ΣΠΣ(3, 2^m)` circuit over `ZMod 2` obtained by perturbing the
characteristic-2 Frobenius identity `x₀^(2^m) + x₁^(2^m) + (x₀ + x₁)^(2^m) = 0` in one factor of
the third gate: `C_m = x₀^(2^m) + x₁^(2^m) + (x₀ + x₁)^(2^m - 1) · x₂`. -/
def char2FrobeniusPerturbCircuit (m : ℕ) : SPSCircuit (ZMod 2) 3 3 (2 ^ m) where
  gates := ![
    { scalar := 1, factors := fun _ => ⟨![1, 0, 0]⟩ },
    { scalar := 1, factors := fun _ => ⟨![0, 1, 0]⟩ },
    { scalar := 1
      factors := fun j =>
        if j.val = 0 then ⟨![0, 0, 1]⟩ else ⟨![1, 1, 0]⟩ }
  ]

/-- Explicit polynomial computed by `char2FrobeniusPerturbCircuit m` over `ZMod 2`:
`X 0 ^ (2^m) + X 1 ^ (2^m) + X 2 * (X 0 + X 1) ^ (2^m - 1)`. -/
theorem char2FrobeniusPerturbCircuit_evalPoly (m : ℕ) :
    (char2FrobeniusPerturbCircuit m).evalPoly =
      MvPolynomial.X (0 : Fin 3) ^ (2 ^ m) +
      MvPolynomial.X 1 ^ (2 ^ m) +
      MvPolynomial.X 2 * (MvPolynomial.X 0 + MvPolynomial.X 1) ^ (2 ^ m - 1) := by
  unfold char2FrobeniusPerturbCircuit SPSCircuit.evalPoly ProdGate.toPoly LinForm.toPoly
  rw [Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
    map_one, one_mul]
  have hf0 : ∀ _j : Fin (2 ^ m),
      (∑ i : Fin 3, MvPolynomial.C ((![(1 : ZMod 2), 0, 0] : Fin 3 → ZMod 2) i) *
        MvPolynomial.X i) = MvPolynomial.X (0 : Fin 3) := by
    intro _; rw [Fin.sum_univ_three]; simp
  have hf1 : ∀ _j : Fin (2 ^ m),
      (∑ i : Fin 3, MvPolynomial.C ((![(0 : ZMod 2), 1, 0] : Fin 3 → ZMod 2) i) *
        MvPolynomial.X i) = MvPolynomial.X (1 : Fin 3) := by
    intro _; rw [Fin.sum_univ_three]; simp
  have hf2 : ∀ j : Fin (2 ^ m),
      (∑ i : Fin 3, MvPolynomial.C
        ((if j.val = 0 then ({ coeffs := ![0, 0, 1] } : LinForm (ZMod 2) 3)
          else { coeffs := ![1, 1, 0] }).coeffs i) * MvPolynomial.X i) =
        if j.val = 0 then MvPolynomial.X (2 : Fin 3)
        else MvPolynomial.X 0 + MvPolynomial.X 1 := by
    intro j
    split_ifs with hj
    · rw [Fin.sum_univ_three]; simp
    · rw [Fin.sum_univ_three]; simp
  rw [Finset.prod_congr rfl (fun j _ => hf0 j), Finset.prod_congr rfl (fun j _ => hf1 j),
    Finset.prod_congr rfl (fun j _ => hf2 j)]
  have hp0 : (∏ _j : Fin (2 ^ m), (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) (ZMod 2))) =
      MvPolynomial.X 0 ^ (2 ^ m) := by simp
  have hp1 : (∏ _j : Fin (2 ^ m), (MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) (ZMod 2))) =
      MvPolynomial.X 1 ^ (2 ^ m) := by simp
  have hpos : 0 < 2 ^ m := Nat.pos_of_ne_zero (by positivity)
  let j0 : Fin (2 ^ m) := ⟨0, hpos⟩
  have hp2 : (∏ j : Fin (2 ^ m),
      (if j.val = 0 then (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) (ZMod 2))
        else MvPolynomial.X 0 + MvPolynomial.X 1)) =
      MvPolynomial.X 2 * (MvPolynomial.X 0 + MvPolynomial.X 1) ^ (2 ^ m - 1) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0)]
    have hj0 : (if j0.val = 0 then (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) (ZMod 2))
        else MvPolynomial.X 0 + MvPolynomial.X 1) = MvPolynomial.X 2 := by
      simp [j0]
    rw [hj0]
    congr 1
    have hrest : ∀ j ∈ Finset.univ.erase j0,
        (if j.val = 0 then (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) (ZMod 2))
          else MvPolynomial.X 0 + MvPolynomial.X 1) =
        MvPolynomial.X 0 + MvPolynomial.X 1 := by
      intro j hj
      have hne : j ≠ j0 := (Finset.mem_erase.mp hj).1
      have hval : j.val ≠ 0 := by
        intro h0; apply hne; exact Fin.ext h0
      simp [hval]
    rw [Finset.prod_congr rfl hrest, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ j0), Finset.card_univ, Fintype.card_fin]
  rw [hp0, hp1, hp2]

/-- **Characteristic-2 Witness (`ss12_char2_witness`):**
For every `m : ℕ`, the degree-`2^m` homogeneous `ΣΠΣ(3, 2^m)` circuit
`char2FrobeniusPerturbCircuit m` over `ZMod 2` is nonzero, and the constant-dimension
`6`-variable Vandermonde map `ss12CurveMap (ZMod 2) 3 3` preserves its non-vanishing for ALL `m`
(completely independent of `m` and `log d`), and hits over EVERY extension field `𝔼` of `ZMod 2`
with grids `|S_y| > 2^m` and `|S_t| > 2^(m + 1)`. -/
theorem ss12_char2_witness (m : ℕ) :
    ¬ (char2FrobeniusPerturbCircuit m).IsZero ∧
    ss12CurveMap (ZMod 2) 3 3 (char2FrobeniusPerturbCircuit m).evalPoly ≠ 0 ∧
    ∀ {𝔼 : Type*} [Field 𝔼] [DecidableEq 𝔼] (ι : ZMod 2 →+* 𝔼) (S_y S_t : Finset 𝔼),
      2 ^ m < S_y.card → 2 ^ m * 2 < S_t.card →
      ∃ a ∈ ss12HomogHittingSet 3 3 S_y S_t,
        MvPolynomial.eval a (MvPolynomial.map ι (char2FrobeniusPerturbCircuit m).evalPoly) ≠ 0 := by
  have hne : ¬ (char2FrobeniusPerturbCircuit m).IsZero := by
    rw [SPSCircuit.IsZero, char2FrobeniusPerturbCircuit_evalPoly]
    intro h0
    have hev := congr_arg (MvPolynomial.eval (![(1 : ZMod 2), 0, 0] : Fin 3 → ZMod 2)) h0
    have hpow0 : (0 : ZMod 2) ^ (2 ^ m) = 0 := zero_pow (by positivity)
    simp [hpow0] at hev
  refine ⟨hne, ss12_homog_curve_preserves_nonzero (char2FrobeniusPerturbCircuit m) hne, ?_⟩
  intro 𝔼 _ _ ι S_y S_t hSy hSt
  exact ss12_homog_hits_over_extension ι (char2FrobeniusPerturbCircuit m) hne S_y S_t hSy
    (by simpa using hSt)

/-- Concrete `decide`-verified black-box PIT evaluation over `ZMod 7`: the list-based hitting set
on `L_y = [0, 1, 2]`, `L_t = [0, 1, 2, 3, 4]` detects that `x₀ x₂ - x₁²` is nonzero. -/
theorem ss12_decide_witness_det_zmod7 :
    ss12HomogBlackboxPITList 3 2 ([0, 1, 2] : List (ZMod 7)) ([0, 1, 2, 3, 4] : List (ZMod 7))
      (fun a => a 0 * a 2 - a 1 ^ 2) = false := by
  decide

/-- Concrete `decide`-verified black-box PIT evaluation over `ZMod 7`: the same hitting set
accepts the identically zero oracle `x₀ x₂ - x₀ x₂`. -/
theorem ss12_decide_witness_zero_zmod7 :
    ss12HomogBlackboxPITList 3 2 ([0, 1, 2] : List (ZMod 7)) ([0, 1, 2, 3, 4] : List (ZMod 7))
      (fun a => a 0 * a 2 - a 0 * a 2) = true := by
  decide

/-- Concrete affine black-box PIT witness over `ZMod 7`: the affine hitting set on
`L_y = [0, 1, 2]`, `L_t = [0, 1, 2]` detects that `(x₀ + 1) - x₁` is nonzero. -/
theorem ss12_witness_aff_zmod7 :
    ss12AffBlackboxPITList 2 2 ([0, 1, 2] : List (ZMod 7)) ([0, 1, 2] : List (ZMod 7))
      (fun a => (a 0 + 1) - a 1) = false := by
  rw [Bool.eq_false_iff, ss12AffBlackboxPITList_eq_finset]
  intro htrue
  have hall := (ss12AffBlackboxPIT_eq_true_iff _ _ _ _ _).mp htrue
  let y : Fin 2 → ZMod 7 := ![1, 0]
  let t : Fin 2 → ZMod 7 := ![0, 0]
  have hmem : ss12AffCurveEvalPoint 2 2 y t ∈
      ss12AffHittingSet 2 2 ([0, 1, 2] : List (ZMod 7)).toFinset
        ([0, 1, 2] : List (ZMod 7)).toFinset := by
    rw [mem_ss12AffHittingSet_iff]
    refine ⟨y, t, ?_, ?_, ?_, rfl⟩
    · intro j; fin_cases j <;> decide
    · decide
    · intro j; fin_cases j <;> decide
  have h0 := hall _ hmem
  have hval : ss12AffCurveEvalPoint 2 2 y t 0 + 1 - ss12AffCurveEvalPoint 2 2 y t 1 = (1 : ZMod 7) := by
    unfold ss12AffCurveEvalPoint y t
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num
  rw [hval] at h0
  exact one_ne_zero h0

/-- Concrete `decide`-verified black-box PIT evaluation over `ZMod 11`: the hitting set on
`L_y = [0, 1, 2]`, `L_t = [0, 1, 2, 3, 4]` detects that `x₀ x₂ - x₁²` is nonzero over
`ZMod 11`. -/
theorem ss12_decide_witness_det_zmod11 :
    ss12HomogBlackboxPITList 3 2 ([0, 1, 2] : List (ZMod 11)) ([0, 1, 2, 3, 4] : List (ZMod 11))
      (fun a => a 0 * a 2 - a 1 ^ 2) = false := by
  decide

end PNP.SS12BlackboxPIT
