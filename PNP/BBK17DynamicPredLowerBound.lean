/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import PNP.BBK17NonAdapCellProbeCore

/-!
# Non-Adaptive Dynamic Predecessor Lower Bounds (Boninger–Brody–Kephart, 2017)

This module formalizes Section 2 of:
- Joseph Boninger, Joshua Brody, and Owen Kephart, *Non-Adaptive Data Structure Bounds for Dynamic
  Predecessor Search*, FSTTCS 2017, LIPIcs Vol. 93, Art. 20, pp. 20:1–20:12 (2018),
  `doi:10.4230/LIPIcs.FSTTCS.2017.20`.

All theorems are proved purely in natural-number arithmetic (`ℕ`), with zero real numbers, zero
rationals, zero measure theory, and zero black-box assumptions.

## Contents

1. **Order-Embedding Spread-Out Family (`Section 1`, Claim 11 repaired):**
   - For any subset `A ⊆ Fin m` and `α = min n (w / 2)`, maps tuples `x : Fin α → Fin (|A| / w)`
     directly into `A` via `A.orderEmbOfFin rfl` at ranks `y_r = 2 * r * b + x_r` (`b = |A| / w`).
   - Operating directly in sorted ranks of `A` repairs the printed raw-value formula (which can
     fall outside sparse `A` and omits `j ≠ j'`), while shifting to `2 * r * b + x_r` guarantees at
     least `b + 1` **standard** predecessor queries in `A` for every `j ∈ T` (eliminating the
     wrap-around reduction's `2×` query-time loss) and gives an unconditional strict separation
     `2 * w * ((b + 1) - E) ≥ |A| + 3 > |A| > 2 * w * E` with zero floor-rounding ties.
2. **Main Technical Lemma (`Section 2`, Lemma 9):**
   - Proves `lemma9_main_technical` under the exact natural-number coding guard
     `2 ^ (w * |C|) < (|A| / w) ^ α`, plus the paper-style `5w`-cap corollary under `m ≤ b ^ 4`.
3. **Iterative Pigeonhole Induction & Main Lower Bounds (`Section 3`, Claim 10, Theorems 1/7,
   Corollaries 2/8):**
   - Base case `k = 1` via `Insert(0)` directly on standard `predStd`, iterative step via
     `lemma9_main_technical` and cell pigeonhole (`claim10_iterated_pigeonhole`), and the
     `w * t_u ≥ 6` bridge to the printed `5w` cap.
   - Exact exponential lower bound `m ^ α < (w * t_u) ^ (2 * w * t_q)` and logarithmic forms
     `α * Nat.log 2 m < 2 * w * t_q * Nat.clog 2 (w * t_u)` (Theorems 1 & 7, holding already for
     insert-only non-adaptive data structures without assuming `t_u = O(log m)`).
   - `max(t_q, t_u)` tradeoffs for both `n ≥ w / 2` and `n < w / 2` (Corollaries 2 & 8).
4. **Formal Counterexamples for Subtle Proof Gaps (`Section 4`):**
   - Concrete machine-checked counterexamples witnessing: raw-value formula landing outside sparse
     `A`, floor-rounding decoding tie at `|A| = 9, w = 2, E = 2`, failure of the printed `5w` cap
     at `w = 4, t_u = 1`, standard-query shortfall of the `(2r + 1) b + x_r` shift, and failure of
     `w ≤ m^{1/4} ∧ |A| ≥ √m` to imply `⌊|A| / w⌋ ≥ m^{1/4}` at `m = 10406, w = 10, |A| = 103`.
-/

set_option autoImplicit false

namespace PNP.BBK17DynamicPredLowerBound

open scoped BigOperators
open PNP.BBK17NonAdapCellProbeCore

/-! ### Section 1: Order-Embedding Spread-Out Family (Claim 11) -/

/-- Capacity-capped spread parameter `α := min n (w / 2)` from Boninger–Brody–Kephart (2017). -/
def alphaParam (n w : ℕ) : ℕ := min n (w / 2)

/-- `alphaParam n w` is at most `n`. -/
theorem alphaParam_le_n (n w : ℕ) : alphaParam n w ≤ n :=
  Nat.min_le_left n (w / 2)

/-- Twice `alphaParam n w` is at most `w`. -/
theorem two_mul_alphaParam_le_w (n w : ℕ) : 2 * alphaParam n w ≤ w := by
  have h : alphaParam n w ≤ w / 2 := Nat.min_le_right n (w / 2)
  omega

/-- If `1 ≤ n` and `2 ≤ w`, then `1 ≤ alphaParam n w`. -/
theorem one_le_alphaParam {n w : ℕ} (hn : 1 ≤ n) (hw : 2 ≤ w) : 1 ≤ alphaParam n w := by
  unfold alphaParam
  omega

/-- Block size `b := A.card / w` for partitioning sorted ranks of `A`. -/
def blockSize {m : ℕ} (A : Finset (Fin m)) (w : ℕ) : ℕ := A.card / w

/-- Direct standard-`Pred` rank encoding `y_r(x) = 2 * r * b + x_r` for `r : Fin α` and
`x : Fin α → Fin b`. Placing each chosen element in the lower half `[2rb, (2r+1)b - 1]` leaves at
least `b + 1` consecutive sorted elements of `A` (including `y_r` itself) before the next chosen
element and before the end of `A`, even for `r = α - 1`. -/
def spreadRank {α b : ℕ} (x : Fin α → Fin b) (r : Fin α) : ℕ :=
  2 * r.1 * b + (x r).1

/-- Every query offset `d ∈ {0, ..., b}` above `spreadRank x r` stays strictly within `A.card`. -/
theorem spreadRank_add_lt {m w α : ℕ} {A : Finset (Fin m)} (hα : 2 * α ≤ w)
    (x : Fin α → Fin (A.card / w)) (r : Fin α) (d : Fin (A.card / w + 1)) :
    spreadRank x r + d.1 < A.card := by
  let b := A.card / w
  have hwb : w * b ≤ A.card := Nat.mul_div_le A.card w
  have hr : r.1 + 1 ≤ α := r.2
  have hx : (x r).1 + 1 ≤ b := (x r).2
  have hd : d.1 ≤ b := Nat.lt_succ_iff.1 d.2
  have h1 : spreadRank x r + d.1 + 1 ≤ (2 * r.1 + 2) * b := by
    change 2 * r.1 * b + (x r).1 + d.1 + 1 ≤ (2 * r.1 + 2) * b
    have hring : (2 * r.1 + 2) * b = 2 * r.1 * b + b + b := by ring
    omega
  have h2 : (2 * r.1 + 2) * b ≤ w * b :=
    Nat.mul_le_mul_right b (by omega)
  exact Nat.lt_of_succ_le (Nat.le_trans h1 (Nat.le_trans h2 hwb))

/-- Every `spreadRank x r` lies strictly within `A.card`. -/
theorem spreadRank_lt {m w α : ℕ} {A : Finset (Fin m)} (hα : 2 * α ≤ w)
    (x : Fin α → Fin (A.card / w)) (r : Fin α) :
    spreadRank x r < A.card := by
  simpa using spreadRank_add_lt hα x r ⟨0, Nat.zero_lt_succ _⟩

/-- Strictly increasing rank indices have ranks separated by more than `b` (i.e., by at least
`b + 1`). -/
theorem spreadRank_add_lt_next {α b : ℕ} (x : Fin α → Fin b) {r₁ r₂ : Fin α} (hlt : r₁ < r₂) :
    spreadRank x r₁ + b < spreadRank x r₂ := by
  unfold spreadRank
  have hr : r₁.1 + 1 ≤ r₂.1 := hlt
  have hx1 : (x r₁).1 < b := (x r₁).2
  have h1 : 2 * r₁.1 * b + 2 * b ≤ 2 * r₂.1 * b := by
    have : 2 * r₁.1 * b + 2 * b = 2 * (r₁.1 + 1) * b := by ring
    rw [this]
    exact Nat.mul_le_mul_right b (Nat.mul_le_mul_left 2 hr)
  omega

/-- The spread-out subset `T(x) ⊆ A` of size `α` constructed via `A.orderEmbOfFin rfl`. -/
def spreadSubset {m : ℕ} (A : Finset (Fin m)) (w α : ℕ) (hα : 2 * α ≤ w)
    (x : Fin α → Fin (A.card / w)) : Finset (Fin m) :=
  Finset.univ.image (fun r : Fin α => A.orderEmbOfFin rfl ⟨spreadRank x r, spreadRank_lt hα x r⟩)

/-- Every spread-out subset `spreadSubset A w α hα x` is contained in `A`. -/
theorem spreadSubset_subset {m : ℕ} (A : Finset (Fin m)) (w α : ℕ) (hα : 2 * α ≤ w)
    (x : Fin α → Fin (A.card / w)) :
    spreadSubset A w α hα x ⊆ A := by
  intro y hy
  simp only [spreadSubset, Finset.mem_image, Finset.mem_univ, true_and] at hy
  obtain ⟨r, rfl⟩ := hy
  exact Finset.orderEmbOfFin_mem A rfl _

/-- The map `r ↦ spreadRank x r` is strictly monotone, hence injective. -/
theorem spreadRank_strictMono {α b : ℕ} (x : Fin α → Fin b) :
    StrictMono (spreadRank x) := by
  intro r₁ r₂ hlt
  exact Nat.lt_of_le_of_lt (Nat.le_add_right _ b) (spreadRank_add_lt_next x hlt)

/-- Every spread-out subset `spreadSubset A w α hα x` has exact cardinality `α`. -/
theorem spreadSubset_card {m : ℕ} (A : Finset (Fin m)) (w α : ℕ) (hα : 2 * α ≤ w)
    (x : Fin α → Fin (A.card / w)) :
    (spreadSubset A w α hα x).card = α := by
  unfold spreadSubset
  rw [Finset.card_image_of_injective]
  · simp
  · intro r₁ r₂ heq
    have hfin := (A.orderEmbOfFin rfl).injective heq
    exact (spreadRank_strictMono x).injective (congrArg Fin.val hfin)

/-- Distinct tuples `x₁ ≠ x₂ : Fin α → Fin (A.card / w)` produce distinct spread-out subsets. -/
theorem spreadSubset_injective {m : ℕ} (A : Finset (Fin m)) (w α : ℕ) (hα : 2 * α ≤ w) :
    Function.Injective (spreadSubset A w α hα) := by
  intro x₁ x₂ heq
  funext r
  let b := A.card / w
  have hbpos : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le _) (x₁ r).2
  have hmem :
      A.orderEmbOfFin rfl ⟨spreadRank x₁ r, spreadRank_lt hα x₁ r⟩ ∈
        spreadSubset A w α hα x₂ := by
    rw [← heq]
    exact Finset.mem_image.2 ⟨r, Finset.mem_univ r, rfl⟩
  simp only [spreadSubset, Finset.mem_image, Finset.mem_univ, true_and] at hmem
  obtain ⟨r', hr'⟩ := hmem
  have hrank : spreadRank x₂ r' = spreadRank x₁ r :=
    congrArg Fin.val ((A.orderEmbOfFin rfl).injective hr')
  have h2b : 0 < 2 * b := by omega
  have hdiv1 : spreadRank x₁ r / (2 * b) = r.1 := by
    unfold spreadRank
    change (2 * r.1 * b + (x₁ r).1) / (2 * b) = r.1
    rw [show 2 * r.1 * b = 2 * b * r.1 by ring]
    rw [Nat.mul_add_div h2b, Nat.div_eq_of_lt (by have := (x₁ r).2; omega), Nat.add_zero]
  have hdiv2 : spreadRank x₂ r' / (2 * b) = r'.1 := by
    unfold spreadRank
    change (2 * r'.1 * b + (x₂ r').1) / (2 * b) = r'.1
    rw [show 2 * r'.1 * b = 2 * b * r'.1 by ring]
    rw [Nat.mul_add_div h2b, Nat.div_eq_of_lt (by have := (x₂ r').2; omega), Nat.add_zero]
  have hrEq : r' = r := Fin.ext (by rw [← hdiv2, hrank, hdiv1])
  subst hrEq
  unfold spreadRank at hrank
  exact Fin.ext (by omega)

/-- The finite family of spread-out subsets of `A` of cardinality `α`. -/
def spreadFamily {m : ℕ} (A : Finset (Fin m)) (w α : ℕ) (hα : 2 * α ≤ w) :
    Finset (Finset (Fin m)) :=
  Finset.univ.image (spreadSubset A w α hα)

/-- **Claim 11 (Repaired Spread-Out Family Cardinality):** `spreadFamily A w α hα` has exact
cardinality `(A.card / w) ^ α`, and every `T ∈ spreadFamily A w α hα` satisfies `T ⊆ A` and
`T.card = α`. -/
theorem claim11_spread_family_card {m : ℕ} (A : Finset (Fin m)) (w α : ℕ) (hα : 2 * α ≤ w) :
    (spreadFamily A w α hα).card = (A.card / w) ^ α ∧
      ∀ T ∈ spreadFamily A w α hα, T ⊆ A ∧ T.card = α := by
  refine ⟨?_, ?_⟩
  · unfold spreadFamily
    rw [Finset.card_image_of_injective _ (spreadSubset_injective A w α hα)]
    simp [Fintype.card_pi, Fintype.card_fin]
  · intro T hT
    simp only [spreadFamily, Finset.mem_image, Finset.mem_univ, true_and] at hT
    obtain ⟨x, rfl⟩ := hT
    exact ⟨spreadSubset_subset A w α hα x, spreadSubset_card A w α hα x⟩

/-- Direct standard-`Pred` window property: for every `r : Fin α` and every offset
`d : Fin (A.card / w + 1)`, the standard predecessor query at sorted rank `spreadRank x r + d`
in `A` returns the `r`-th element of `spreadSubset A w α hα x`. -/
theorem predStd_spreadSubset_window {m : ℕ} (A : Finset (Fin m)) (w α : ℕ) (hα : 2 * α ≤ w)
    (x : Fin α → Fin (A.card / w)) (r : Fin α) (d : Fin (A.card / w + 1)) :
    predStd (spreadSubset A w α hα x)
      (A.orderEmbOfFin rfl ⟨spreadRank x r + d.1, spreadRank_add_lt hα x r d⟩) =
      some (A.orderEmbOfFin rfl ⟨spreadRank x r, spreadRank_lt hα x r⟩) := by
  set emb := A.orderEmbOfFin rfl
  refine (predStd_eq_some_iff _ _ _).2 ⟨?_, ?_, ?_⟩
  · exact Finset.mem_image.2 ⟨r, Finset.mem_univ r, rfl⟩
  · exact emb.le_iff_le.2 (Nat.le_add_right _ _)
  · intro z hz hzle
    simp only [spreadSubset, Finset.mem_image, Finset.mem_univ, true_and] at hz
    obtain ⟨r', rfl⟩ := hz
    have hleRank : spreadRank x r' ≤ spreadRank x r + d.1 := emb.le_iff_le.1 hzle
    have hr'le : r' ≤ r := by
      by_contra hnot
      have hlt : r < r' := lt_of_not_ge hnot
      have hsep := spreadRank_add_lt_next x hlt
      have hd : d.1 ≤ A.card / w := Nat.lt_succ_iff.1 d.2
      omega
    exact emb.le_iff_le.2 ((spreadRank_strictMono x).monotone hr'le)

/-- Every element `j ∈ spreadSubset A w α hα x` is the exact standard predecessor answer for at
least `A.card / w + 1` distinct queries in `A`. -/
theorem card_predStd_eq_ge_blockSize_succ {m : ℕ} (A : Finset (Fin m)) (w α : ℕ) (hα : 2 * α ≤ w)
    (x : Fin α → Fin (A.card / w)) {j : Fin m} (hj : j ∈ spreadSubset A w α hα x) :
    A.card / w + 1 ≤
      (A.filter (fun i => predStd (spreadSubset A w α hα x) i = some j)).card := by
  simp only [spreadSubset, Finset.mem_image, Finset.mem_univ, true_and] at hj
  obtain ⟨r, rfl⟩ := hj
  let f : Fin (A.card / w + 1) → Fin m :=
    fun d => A.orderEmbOfFin rfl ⟨spreadRank x r + d.1, spreadRank_add_lt hα x r d⟩
  have hinj : Function.Injective f := by
    intro d₁ d₂ heq
    have hval : spreadRank x r + d₁.1 = spreadRank x r + d₂.1 :=
      congrArg Fin.val ((A.orderEmbOfFin rfl).injective heq)
    exact Fin.ext (by omega)
  have hsub :
      Finset.univ.image f ⊆
        A.filter (fun i => predStd (spreadSubset A w α hα x) i =
          some (A.orderEmbOfFin rfl ⟨spreadRank x r, spreadRank_lt hα x r⟩)) := by
    intro i hi
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hi
    obtain ⟨d, rfl⟩ := hi
    refine Finset.mem_filter.2 ⟨Finset.orderEmbOfFin_mem A rfl _, ?_⟩
    exact predStd_spreadSubset_window A w α hα x r d
  have hcard : (Finset.univ.image f).card = A.card / w + 1 := by
    rw [Finset.card_image_of_injective _ hinj]
    simp
  rw [← hcard]
  exact Finset.card_le_card hsub

/-- **Unconditional Strict Decoding Separation:** Because `A.card < w * (A.card / w + 1)`, whenever
the error count `E` satisfies `2 * w * E < A.card`, we automatically obtain `E < A.card / w + 1`,
`E < (A.card / w + 1) - E`, and `A.card + 3 ≤ 2 * w * ((A.card / w + 1) - E)`, ruling out every
floor-rounding tie at threshold `A.card ≤ 2 * w * count`. -/
theorem decoding_threshold_separation {A_card w E : ℕ} (hw : 0 < w) (hE : 2 * w * E < A_card) :
    E < A_card / w + 1 ∧
      E < (A_card / w + 1) - E ∧
      A_card + 3 ≤ 2 * w * ((A_card / w + 1) - E) := by
  let b := A_card / w
  have hlt : A_card < w * (b + 1) := by
    have hdm : w * b + A_card % w = A_card := Nat.div_add_mod A_card w
    have hmod := Nat.mod_lt A_card hw
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have h2w_gt : 2 * A_card + 2 ≤ 2 * w * (b + 1) := by
    have : 2 * w * (b + 1) = 2 * (w * (b + 1)) := by rw [Nat.mul_assoc]
    omega
  have hE_lt : 2 * E < b + 1 := by
    have hmul : 2 * w * E < w * (b + 1) := Nat.lt_trans hE hlt
    have hmul' : w * (2 * E) < w * (b + 1) := by
      have : w * (2 * E) = 2 * w * E := by
        rw [← Nat.mul_assoc, Nat.mul_comm w 2]
      rwa [this]
    exact Nat.lt_of_mul_lt_mul_left hmul'
  have hsub_mul : 2 * w * ((b + 1) - E) = 2 * w * (b + 1) - 2 * w * E := by
    rw [Nat.mul_sub]
  refine ⟨by omega, by omega, ?_⟩
  rw [hsub_mul]
  omega

/-! ### Section 2: Main Technical Lemma (Lemma 9) -/

/-- **Lemma 9 (Main Technical Lemma, Boninger–Brody–Kephart 2017, exact `ℕ` form):**
Let `ds` solve insert-only dynamic standard predecessor search on `Fin m` with capacity `n` and
word size `w`. Given a set of cells `C` and a subset of queries `A ⊆ Fin m` such that
`2 ^ (w * C.card) < (A.card / w) ^ (min n (w / 2))`, there exists `j ∈ A` and a subset `A' ⊆ A`
with `A.card ≤ w ^ 2 * A'.card` such that for every `i ∈ A'`, `C` fails to satisfy
`(.insert j, i)` (equivalently, `U_j ∩ Q_i` contains a cell outside `C`).

Note: the hypothesis `∀ i ∈ A, C ⊆ ds.queryCells i` is not even needed inside Lemma 9 itself
(it is maintained across Claim 10's induction); we state it cleanly in the stronger form without
unused hypotheses and also provide a wrapper matching the paper's signature. -/
theorem lemma9_main_technical {m s w t_u t_q n : ℕ}
    (ds : NonAdapDynDS (UpdateOp m) (Fin m) (Option (Fin m)) s w t_u t_q)
    (hsolve : ds.SolvesInsertOnlyPredecessor n)
    (C : Finset (Fin s)) (A : Finset (Fin m))
    (hguard : 2 ^ (w * C.card) < (A.card / w) ^ (alphaParam n w)) :
    ∃ j ∈ A, ∃ A' ⊆ A,
      A.card ≤ w ^ 2 * A'.card ∧
      ∀ i ∈ A', ¬ ds.CellSetSatisfies C (.insert j) i := by
  classical
  set α := alphaParam n w
  let b := A.card / w
  have hαpos : 1 ≤ α := by
    by_contra h0
    have hα0 : α = 0 := by omega
    rw [hα0, pow_zero] at hguard
    have h1 : 1 ≤ 2 ^ (w * C.card) := Nat.one_le_pow _ 2 (by decide)
    omega
  have hαw : 2 * α ≤ w := two_mul_alphaParam_le_w n w
  have hwpos : 0 < w := by omega
  have hαn : α ≤ n := alphaParam_le_n n w
  -- Proceed by contradiction: assume every `j ∈ A` has `< |A| / w²` unsatisfied queries in `A`.
  by_contra hno
  let badOf : Fin m → Finset (Fin m) :=
    fun j => A.filter (fun i => ¬ ds.CellSetSatisfies C (.insert j) i)
  have hbad_lt : ∀ j ∈ A, w ^ 2 * (badOf j).card < A.card := by
    intro j hj
    by_contra hge
    apply hno
    refine ⟨j, hj, badOf j, Finset.filter_subset _ A, Nat.le_of_not_lt hge, ?_⟩
    intro i hi
    exact (Finset.mem_filter.1 hi).2
  -- Encoder: insert `T = spreadSubset A w α hαw x` and emit the contents of `C`.
  let enc : (Fin α → Fin b) → (C → Fin (2 ^ w)) :=
    fun x => restrictCells C (ds.runOps (insertListOfFinset (spreadSubset A w α hαw x)))
  -- Decoder: overwrite `initMem` on `C`, run `evalQuery i` for `i ∈ A`, threshold at `2 w · cnt ≥ |A|`.
  let decSet : (C → Fin (2 ^ w)) → Finset (Fin m) :=
    fun msg =>
      let memDec := overwriteCells C ds.initMem msg
      A.filter (fun j =>
        A.card ≤ 2 * w * (A.filter (fun i => ds.evalQuery i memDec = some j)).card)
  -- Recover the tuple `x` from `decSet msg` by left-inverting injective `spreadSubset`.
  have hbpos : 0 < b := by
    by_contra h0
    have hb0 : b = 0 := Nat.eq_zero_of_not_pos h0
    have hguard' : 2 ^ (w * C.card) < b ^ α := hguard
    rw [hb0, zero_pow (by omega)] at hguard'
    exact Nat.not_lt_zero _ hguard'
  let defaultX : Fin α → Fin b := fun _ => ⟨0, hbpos⟩
  let dec : (C → Fin (2 ^ w)) → (Fin α → Fin b) :=
    fun msg =>
      if h : ∃ x : Fin α → Fin b, spreadSubset A w α hαw x = decSet msg then
        Classical.choose h
      else
        defaultX
  -- Core recovery lemma: `decSet (enc x) = spreadSubset A w α hαw x`.
  have hdecSet : ∀ x : Fin α → Fin b, decSet (enc x) = spreadSubset A w α hαw x := by
    intro x
    set T := spreadSubset A w α hαw x
    set ops := insertListOfFinset T
    let memDec := overwriteCells C ds.initMem (enc x)
    have hTsub : T ⊆ A := spreadSubset_subset A w α hαw x
    have hTcard : T.card = α := spreadSubset_card A w α hαw x
    have hcap : RespectsCapacity n ∅ ops :=
      respectsCapacity_insertListOfFinset T (hTcard.symm ▸ hαn)
    have hins : IsInsertOnly ops := isInsertOnly_insertListOfFinset T
    have happly : applyOps ops = T := applyOps_insertListOfFinset T
    -- Define the set of queries in `A` on which `C` fails to satisfy `(T, i)`.
    set badT : Finset (Fin m) := T.biUnion badOf
    have hbadT_bound : 2 * w * badT.card < A.card := by
      have hcard_le : badT.card ≤ ∑ j ∈ T, (badOf j).card := Finset.card_biUnion_le
      have hmul_le : w ^ 2 * badT.card ≤ ∑ j ∈ T, w ^ 2 * (badOf j).card := by
        rw [← Finset.mul_sum]
        exact Nat.mul_le_mul_left (w ^ 2) hcard_le
      have hTne : T.Nonempty := Finset.card_pos.1 (by omega)
      have hsum_lt : ∑ j ∈ T, w ^ 2 * (badOf j).card < ∑ _j ∈ T, A.card :=
        Finset.sum_lt_sum_of_nonempty hTne (fun j hj => hbad_lt j (hTsub hj))
      have hsum_eq : (∑ _j ∈ T, A.card) = α * A.card := by
        rw [Finset.sum_const, smul_eq_mul, hTcard]
      have hlt1 : w ^ 2 * badT.card < α * A.card :=
        Nat.lt_of_le_of_lt hmul_le (hsum_eq ▸ hsum_lt)
      have hlt2 : 2 * (w ^ 2 * badT.card) < 2 * (α * A.card) :=
        Nat.mul_lt_mul_of_pos_left hlt1 (by decide)
      have h2α : 2 * (α * A.card) ≤ w * A.card := by
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right A.card hαw
      have hlt3 : w * (2 * w * badT.card) < w * A.card := by
        have heq : w * (2 * w * badT.card) = 2 * (w ^ 2 * badT.card) := by ring
        rw [heq]
        exact Nat.lt_of_lt_of_le hlt2 h2α
      exact Nat.lt_of_mul_lt_mul_left hlt3
    -- On every query `i ∈ A \ badT`, `evalQuery i memDec = predStd T i`.
    have hgood_eval : ∀ i ∈ A, i ∉ badT → ds.evalQuery i memDec = predStd T i := by
      intro i hiA hiNotBad
      have hsat : ∀ u ∈ ops, ds.CellSetSatisfies C u i := by
        intro u hu
        simp only [ops, insertListOfFinset, List.mem_map] at hu
        obtain ⟨j, hjSort, rfl⟩ := hu
        have hjT : j ∈ T := (Finset.mem_sort (· ≤ ·)).1 hjSort
        by_contra hnsat
        apply hiNotBad
        exact Finset.mem_biUnion.2 ⟨j, hjT, Finset.mem_filter.2 ⟨hiA, hnsat⟩⟩
      have heq := ds.evalQuery_overwrite_eq_of_satisfies C ops i hsat
      change ds.evalQuery i (overwriteCells C ds.initMem (restrictCells C (ds.runOps ops))) = _
      rw [heq, hsolve ops hins hcap i, happly]
    -- Show `decSet (enc x) = T` by extensionality.
    ext j
    simp only [decSet, Finset.mem_filter]
    constructor
    · rintro ⟨hjA, hcnt⟩
      change A.card ≤ 2 * w * (A.filter (fun i => ds.evalQuery i memDec = some j)).card at hcnt
      by_contra hjNotT
      -- Every `i ∈ A` with `evalQuery i memDec = some j` must belong to `badT`.
      have hsubBad : A.filter (fun i => ds.evalQuery i memDec = some j) ⊆ badT := by
        intro i hi
        have hi' := Finset.mem_filter.1 hi
        by_contra hiNotBad
        have hev := hgood_eval i hi'.1 hiNotBad
        rw [hi'.2] at hev
        exact hjNotT (mem_of_predStd_eq_some hev.symm)
      have hle : (A.filter (fun i => ds.evalQuery i memDec = some j)).card ≤ badT.card :=
        Finset.card_le_card hsubBad
      have hmul : 2 * w * (A.filter (fun i => ds.evalQuery i memDec = some j)).card ≤
          2 * w * badT.card := Nat.mul_le_mul_left (2 * w) hle
      omega
    · intro hjT
      refine ⟨hTsub hjT, ?_⟩
      change A.card ≤ 2 * w * (A.filter (fun i => ds.evalQuery i memDec = some j)).card
      -- Every good query `i ∈ A \ badT` whose true `predStd T i = some j` is computed correctly.
      set trueSet := A.filter (fun i => predStd T i = some j)
      have htrue_ge : b + 1 ≤ trueSet.card :=
        card_predStd_eq_ge_blockSize_succ A w α hαw x hjT
      have hsub : trueSet \ badT ⊆ A.filter (fun i => ds.evalQuery i memDec = some j) := by
        intro i hi
        have hs := Finset.mem_sdiff.1 hi
        have ht := Finset.mem_filter.1 hs.1
        refine Finset.mem_filter.2 ⟨ht.1, ?_⟩
        rw [hgood_eval i ht.1 hs.2, ht.2]
      have hsdiff_ge : (b + 1) - badT.card ≤ (trueSet \ badT).card := by
        have h1 : trueSet.card - badT.card ≤ (trueSet \ badT).card := by
          have h2 : trueSet.card ≤ (trueSet \ badT).card + badT.card := by
            calc trueSet.card
                = (trueSet \ badT).card + (trueSet ∩ badT).card :=
                  (Finset.card_sdiff_add_card_inter trueSet badT).symm
              _ ≤ (trueSet \ badT).card + badT.card :=
                  Nat.add_le_add_left (Finset.card_le_card Finset.inter_subset_right) _
          omega
        exact Nat.le_trans (Nat.sub_le_sub_right htrue_ge badT.card) h1
      have hcnt_ge : (b + 1) - badT.card ≤
          (A.filter (fun i => ds.evalQuery i memDec = some j)).card :=
        Nat.le_trans hsdiff_ge (Finset.card_le_card hsub)
      have hsep := decoding_threshold_separation hwpos hbadT_bound
      have hmul : 2 * w * ((b + 1) - badT.card) ≤
          2 * w * (A.filter (fun i => ds.evalQuery i memDec = some j)).card :=
        Nat.mul_le_mul_left (2 * w) hcnt_ge
      have hsep3 : A.card + 3 ≤ 2 * w * ((b + 1) - badT.card) := hsep.2.2
      omega
  -- Verify `dec (enc x) = x` and apply Fact 6 (`card_le_pow_of_cell_coding`).
  have hdec_enc : ∀ x : Fin α → Fin b, dec (enc x) = x := by
    intro x
    have hex : ∃ x' : Fin α → Fin b, spreadSubset A w α hαw x' = decSet (enc x) :=
      ⟨x, (hdecSet x).symm⟩
    simp only [dec, hex, dite_true]
    exact spreadSubset_injective A w α hαw ((Classical.choose_spec hex).trans (hdecSet x))
  have hcard := card_le_pow_of_cell_coding C enc dec hdec_enc
  simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ] at hcard
  exact absurd hguard (not_lt.2 hcard)

/-- Paper-style wrapper of Lemma 9: under the exact integer hypotheses `m ≤ (A.card / w) ^ 4` and
`2 ^ (5 * w * C.card) ≤ m ^ (min n (w / 2))` (with `2 ≤ m` and `1 ≤ min n (w / 2)`), the exact
coding guard `2 ^ (w * C.card) < (A.card / w) ^ (min n (w / 2))` holds and Lemma 9 applies. -/
theorem lemma9_of_b4_and_5w_cap {m s w t_u t_q n : ℕ}
    (ds : NonAdapDynDS (UpdateOp m) (Fin m) (Option (Fin m)) s w t_u t_q)
    (hsolve : ds.SolvesInsertOnlyPredecessor n)
    (C : Finset (Fin s)) (A : Finset (Fin m))
    (hm : 2 ≤ m) (hα : 1 ≤ alphaParam n w)
    (hb4 : m ≤ (A.card / w) ^ 4)
    (hcap5 : 2 ^ (5 * w * C.card) ≤ m ^ alphaParam n w) :
    ∃ j ∈ A, ∃ A' ⊆ A,
      A.card ≤ w ^ 2 * A'.card ∧
      ∀ i ∈ A', ¬ ds.CellSetSatisfies C (.insert j) i := by
  set α := alphaParam n w
  set b := A.card / w
  have hguard : 2 ^ (w * C.card) < b ^ α := by
    have h4 : m ^ α ≤ (b ^ α) ^ 4 := by
      calc m ^ α
          ≤ (b ^ 4) ^ α := Nat.pow_le_pow_left hb4 α
        _ = b ^ (4 * α) := (pow_mul b 4 α).symm
        _ = b ^ (α * 4) := by rw [Nat.mul_comm]
        _ = (b ^ α) ^ 4 := pow_mul b α 4
    have hlt4 : (2 ^ (w * C.card)) ^ 4 < (b ^ α) ^ 4 := by
      by_cases hC0 : C.card = 0
      · simp only [hC0, Nat.mul_zero, pow_zero, one_pow]
        have hm2 : 2 ≤ m ^ α :=
          Nat.le_trans hm (Nat.le_self_pow (by omega) m)
        exact Nat.lt_of_lt_of_le (by omega) (Nat.le_trans hm2 h4)
      · have hw : 2 ≤ w := by
          have := two_mul_alphaParam_le_w n w
          omega
        have hexp_lt : 4 * (w * C.card) < 5 * w * C.card := by
          have hpos : 0 < w * C.card := Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hC0)
          have h5 : 5 * w * C.card = 5 * (w * C.card) := by ring
          omega
        have hpow_lt : 2 ^ (4 * (w * C.card)) < 2 ^ (5 * w * C.card) :=
          Nat.pow_lt_pow_right (by decide) hexp_lt
        rw [← pow_mul, Nat.mul_comm (w * C.card) 4]
        exact Nat.lt_of_lt_of_le hpow_lt (Nat.le_trans hcap5 h4)
    by_contra hnot
    have hle := Nat.pow_le_pow_left (Nat.le_of_not_lt hnot) 4
    omega
  exact lemma9_main_technical ds hsolve C A hguard

/-! ### Section 3: Claim 10, Theorems 1 & 7, and Corollaries 2 & 8 -/

/-- Finite cell-pigeonhole principle: if every query `i ∈ S` probes at least one cell in `U`
(with `U.card ≤ t`), then some single cell `c ∈ U` is probed by at least `|S| / t` queries
(`S.card ≤ t * (S.filter (fun i => c ∈ Q i)).card`). -/
theorem pigeonhole_cell_probed {m s t : ℕ} (S : Finset (Fin m)) (U : Finset (Fin s))
    (Q : Fin m → Finset (Fin s)) (hU : U.card ≤ t)
    (hcover : ∀ i ∈ S, ∃ c ∈ U, c ∈ Q i) (hSne : S.Nonempty) :
    ∃ c ∈ U, S.card ≤ t * (S.filter (fun i => c ∈ Q i)).card := by
  have hUne : U.Nonempty := by
    obtain ⟨i, hi⟩ := hSne
    obtain ⟨c, hcU, _⟩ := hcover i hi
    exact ⟨c, hcU⟩
  have hsub : S ⊆ U.biUnion (fun c => S.filter (fun i => c ∈ Q i)) := by
    intro i hi
    obtain ⟨c, hcU, hcQ⟩ := hcover i hi
    exact Finset.mem_biUnion.2 ⟨c, hcU, Finset.mem_filter.2 ⟨hi, hcQ⟩⟩
  obtain ⟨cMax, hcMaxU, hcMax⟩ :=
    Finset.exists_max_image U (fun c => (S.filter (fun i => c ∈ Q i)).card) hUne
  refine ⟨cMax, hcMaxU, ?_⟩
  calc S.card
      ≤ (U.biUnion (fun c => S.filter (fun i => c ∈ Q i))).card := Finset.card_le_card hsub
    _ ≤ ∑ c ∈ U, (S.filter (fun i => c ∈ Q i)).card := Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ U, (S.filter (fun i => cMax ∈ Q i)).card := Finset.sum_le_sum hcMax
    _ = U.card * (S.filter (fun i => cMax ∈ Q i)).card := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ t * (S.filter (fun i => cMax ∈ Q i)).card :=
        Nat.mul_le_mul_right _ hU

/-- Any non-adaptive insert-only predecessor data structure on a nonempty universe (`m ≥ 1`, `n ≥ 1`)
must have `t_u ≥ 1` and `t_q ≥ 1`. -/
theorem probe_times_pos {m s w t_u t_q n : ℕ}
    (ds : NonAdapDynDS (UpdateOp m) (Fin m) (Option (Fin m)) s w t_u t_q)
    (hsolve : ds.SolvesInsertOnlyPredecessor n) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    1 ≤ t_u ∧ 1 ≤ t_q := by
  let z : Fin m := ⟨0, hm⟩
  have hcap0 : RespectsCapacity n ∅ ([] : List (UpdateOp m)) := Nat.zero_le n
  have hcap1 : RespectsCapacity n ∅ [.insert z] :=
    ⟨Nat.zero_le n, by simpa [RespectsCapacity, applyUpdateOp] using hn⟩
  have hins0 : IsInsertOnly ([] : List (UpdateOp m)) := fun _ h => (List.not_mem_nil h).elim
  have hins1 : IsInsertOnly ([.insert z] : List (UpdateOp m)) := by
    intro op hop
    simp only [List.mem_singleton] at hop
    exact ⟨z, hop⟩
  have h0 : ds.evalQuery z ds.initMem = none := by
    have := hsolve [] hins0 hcap0 z
    simpa [NonAdapDynDS.runOps, NonAdapDynDS.runOpsFrom, applyOps, applyOpsFrom, predStd_empty]
      using this
  have h1 : ds.evalQuery z (ds.stepUpdate (.insert z) ds.initMem) = some z := by
    have := hsolve [.insert z] hins1 hcap1 z
    simpa [NonAdapDynDS.runOps, NonAdapDynDS.runOpsFrom, applyOps, applyOpsFrom, applyUpdateOp,
      predStd_singleton_le (le_refl z)] using this
  have hinter : ∃ c, c ∈ ds.updateCells (.insert z) ∧ c ∈ ds.queryCells z := by
    by_contra hdisj
    have hagree : ∀ c ∈ ds.queryCells z, ds.stepUpdate (.insert z) ds.initMem c = ds.initMem c := by
      intro c hcQ
      apply ds.stepUpdate_eq_of_not_mem
      intro hcU
      exact hdisj ⟨c, hcU, hcQ⟩
    have heq := ds.evalQuery_eq_of_agrees_on z hagree
    rw [h0, h1] at heq
    cases heq
  obtain ⟨c, hcU, hcQ⟩ := hinter
  have htu : 1 ≤ t_u :=
    Nat.le_trans (Finset.card_pos.2 ⟨c, hcU⟩) (ds.updateCells_card_le (.insert z))
  have htq : 1 ≤ t_q :=
    Nat.le_trans (Finset.card_pos.2 ⟨c, hcQ⟩) (ds.queryCells_card_le z)
  exact ⟨htu, htq⟩

/-- **Claim 10 Base Case (`k = 1`, direct on standard `predStd`):** Executing `Insert(0)` changes
every query `Pred(i)` (`i : Fin m`) from `none` to `some 0`, so `U_0` intersects every `Q_i`.
By pigeonhole over `U_0`, there exists a cell `c` probed by at least `m / t_u` queries. -/
theorem claim10_base {m s w t_u t_q n : ℕ}
    (ds : NonAdapDynDS (UpdateOp m) (Fin m) (Option (Fin m)) s w t_u t_q)
    (hsolve : ds.SolvesInsertOnlyPredecessor n) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∃ (C : Finset (Fin s)) (A : Finset (Fin m)),
      C.card = 1 ∧
      m ≤ t_u * A.card ∧
      ∀ i ∈ A, C ⊆ ds.queryCells i := by
  let z : Fin m := ⟨0, hm⟩
  have hcap0 : RespectsCapacity n ∅ ([] : List (UpdateOp m)) := Nat.zero_le n
  have hcap1 : RespectsCapacity n ∅ [.insert z] :=
    ⟨Nat.zero_le n, by simpa [RespectsCapacity, applyUpdateOp] using hn⟩
  have hins0 : IsInsertOnly ([] : List (UpdateOp m)) := fun _ h => (List.not_mem_nil h).elim
  have hins1 : IsInsertOnly ([.insert z] : List (UpdateOp m)) := by
    intro op hop
    simp only [List.mem_singleton] at hop
    exact ⟨z, hop⟩
  have hcover : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      ∃ c ∈ ds.updateCells (.insert z), c ∈ ds.queryCells i := by
    intro i _
    by_contra hdisj
    have hagree : ∀ c ∈ ds.queryCells i, ds.stepUpdate (.insert z) ds.initMem c = ds.initMem c := by
      intro c hcQ
      apply ds.stepUpdate_eq_of_not_mem
      intro hcU
      exact hdisj ⟨c, hcU, hcQ⟩
    have h0 : ds.evalQuery i ds.initMem = none := by
      simpa [NonAdapDynDS.runOps, NonAdapDynDS.runOpsFrom, applyOps, applyOpsFrom, predStd_empty]
        using hsolve [] hins0 hcap0 i
    have h1 : ds.evalQuery i (ds.stepUpdate (.insert z) ds.initMem) = some z := by
      have hzi : z ≤ i := Nat.zero_le i.1
      simpa [NonAdapDynDS.runOps, NonAdapDynDS.runOpsFrom, applyOps, applyOpsFrom, applyUpdateOp,
        predStd_singleton_le hzi] using hsolve [.insert z] hins1 hcap1 i
    have heq := ds.evalQuery_eq_of_agrees_on i hagree
    rw [h0, h1] at heq
    cases heq
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨z, Finset.mem_univ z⟩
  obtain ⟨c, _, hcard⟩ :=
    pigeonhole_cell_probed (Finset.univ : Finset (Fin m)) (ds.updateCells (.insert z))
      ds.queryCells (ds.updateCells_card_le (.insert z)) hcover hne
  refine ⟨{c}, Finset.univ.filter (fun i => c ∈ ds.queryCells i), Finset.card_singleton c, ?_, ?_⟩
  · simpa [Finset.card_univ, Fintype.card_fin] using hcard
  · intro i hi
    exact Finset.singleton_subset_iff.2 (Finset.mem_filter.1 hi).2

/-- Pure-`ℕ` inductive step guard: whenever `(w * t_u) ^ (2 * w * k) ≤ m ^ α` and
`m ≤ A_card * (w ^ (2 * (k - 1)) * t_u ^ k)`, the exact coding guard
`2 ^ (w * k) < (A_card / w) ^ α` required by Lemma 9 holds automatically — without any extra
assumptions such as `w ≤ m^{1/4}`, `w * t_u ≥ 6`, or `t_u = O(log m)`. -/
theorem step_guard_of_exp_bound {m w t_u α k A_card : ℕ}
    (hαpos : 1 ≤ α) (hαw : 2 * α ≤ w) (htu : 1 ≤ t_u) (hk : 1 ≤ k)
    (hA : m ≤ A_card * (w ^ (2 * (k - 1)) * t_u ^ k))
    (hexp : (w * t_u) ^ (2 * w * k) ≤ m ^ α) :
    2 ^ (w * k) < (A_card / w) ^ α := by
  have hw2 : 2 ≤ w := by omega
  have hwtu2 : 2 ≤ w * t_u := by
    calc 2 ≤ w := hw2
      _ = w * 1 := (Nat.mul_one w).symm
      _ ≤ w * t_u := Nat.mul_le_mul_left w htu
  -- Step 1: `w ^ 2 * (w ^ (2 * (k - 1)) * t_u ^ k) ≤ (w * t_u) ^ (2 * k)`.
  have hD : w ^ 2 * (w ^ (2 * (k - 1)) * t_u ^ k) ≤ (w * t_u) ^ (2 * k) := by
    have hpow : w ^ 2 * w ^ (2 * (k - 1)) = w ^ (2 * k) := by
      rw [← pow_add]
      congr 1
      omega
    calc w ^ 2 * (w ^ (2 * (k - 1)) * t_u ^ k)
        = (w ^ 2 * w ^ (2 * (k - 1))) * t_u ^ k := (Nat.mul_assoc _ _ _).symm
      _ = w ^ (2 * k) * t_u ^ k := by rw [hpow]
      _ ≤ w ^ (2 * k) * t_u ^ (2 * k) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right htu (by omega))
      _ = (w * t_u) ^ (2 * k) := (Nat.mul_pow w t_u (2 * k)).symm
  -- Step 2: `w ^ 2 * m ≤ A_card * (w * t_u) ^ (2 * k)`.
  have hAw : w ^ 2 * m ≤ A_card * (w * t_u) ^ (2 * k) := by
    calc w ^ 2 * m
        ≤ w ^ 2 * (A_card * (w ^ (2 * (k - 1)) * t_u ^ k)) := Nat.mul_le_mul_left _ hA
      _ = A_card * (w ^ 2 * (w ^ (2 * (k - 1)) * t_u ^ k)) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (w ^ 2) A_card, Nat.mul_assoc]
      _ ≤ A_card * (w * t_u) ^ (2 * k) := Nat.mul_le_mul_left A_card hD
  -- Step 3: `(w * t_u) ^ (2 * k) ≤ m`.
  have hwtu_le_m : (w * t_u) ^ (2 * k) ≤ m := by
    have hα_le_w : α ≤ w := by omega
    have hpow_le : ((w * t_u) ^ (2 * k)) ^ α ≤ m ^ α := by
      rw [← pow_mul]
      have hexp_le : 2 * k * α ≤ 2 * w * k := by
        have h1 : 2 * k * α ≤ 2 * k * w := Nat.mul_le_mul_left (2 * k) hα_le_w
        have h2 : 2 * k * w = 2 * w * k := by rw [Nat.mul_right_comm]
        omega
      exact Nat.le_trans (Nat.pow_le_pow_right (by omega) hexp_le) hexp
    by_contra hnot
    have hlt := Nat.pow_lt_pow_left (lt_of_not_ge hnot) (by omega : α ≠ 0)
    omega
  -- Step 4: `b := A_card / w ≥ w ≥ 2`.
  let b := A_card / w
  have hpos_pow : 0 < (w * t_u) ^ (2 * k) := Nat.pow_pos (by omega)
  have hA_ge_w2 : w * w ≤ A_card := by
    have h1 : w ^ 2 * (w * t_u) ^ (2 * k) ≤ A_card * (w * t_u) ^ (2 * k) :=
      Nat.le_trans (Nat.mul_le_mul_left (w ^ 2) hwtu_le_m) hAw
    have h2 : w ^ 2 ≤ A_card := Nat.le_of_mul_le_mul_right h1 hpos_pow
    simpa [sq] using h2
  have hb_ge_w : w ≤ b := (Nat.le_div_iff_mul_le (by omega)).2 hA_ge_w2
  -- Step 5: `m < b * (w * t_u) ^ (2 * k)`.
  have hA_lt : A_card < w * (b + 1) := by
    have hdm : w * b + A_card % w = A_card := Nat.div_add_mod A_card w
    have hmod := Nat.mod_lt A_card (by omega : 0 < w)
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hm_lt : m < b * (w * t_u) ^ (2 * k) := by
    have h1 : w ^ 2 * m < w * (b + 1) * (w * t_u) ^ (2 * k) :=
      Nat.lt_of_le_of_lt hAw (Nat.mul_lt_mul_of_pos_right hA_lt hpos_pow)
    have h2 : w * (b + 1) * (w * t_u) ^ (2 * k) ≤ w * (2 * b) * (w * t_u) ^ (2 * k) := by
      have hb1 : b + 1 ≤ 2 * b := by omega
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left w hb1)
    have h3 : w * (w * m) < w * (2 * b * (w * t_u) ^ (2 * k)) := by
      have hl : w * (w * m) = w ^ 2 * m := by ring
      have hr : w * (2 * b * (w * t_u) ^ (2 * k)) = w * (2 * b) * (w * t_u) ^ (2 * k) := by ring
      rw [hl, hr]
      exact Nat.lt_of_lt_of_le h1 h2
    have h4 : w * m < 2 * b * (w * t_u) ^ (2 * k) := Nat.lt_of_mul_lt_mul_left h3
    have h5 : 2 * m ≤ w * m := Nat.mul_le_mul_right m hw2
    have h6 : 2 * m < 2 * (b * (w * t_u) ^ (2 * k)) := by
      rw [← Nat.mul_assoc]
      exact Nat.lt_of_le_of_lt h5 h4
    exact Nat.lt_of_mul_lt_mul_left h6
  -- Step 6: Raise to `α` and compare `2 ^ (w * k) * (w * t_u) ^ (2 * k * α) ≤ (w * t_u) ^ (2 * w * k)`.
  have hpow_lt : m ^ α < b ^ α * (w * t_u) ^ (2 * k * α) := by
    have h := Nat.pow_lt_pow_left hm_lt (by omega : α ≠ 0)
    rwa [Nat.mul_pow, ← pow_mul] at h
  have h2kα_le : 2 * k * α ≤ w * k := by
    have h1 : 2 * k * α = (2 * α) * k := by ring
    rw [h1]
    exact Nat.mul_le_mul_right k hαw
  have hchain :
      2 ^ (w * k) * (w * t_u) ^ (2 * k * α) < b ^ α * (w * t_u) ^ (2 * k * α) := by
    calc 2 ^ (w * k) * (w * t_u) ^ (2 * k * α)
        ≤ (w * t_u) ^ (w * k) * (w * t_u) ^ (w * k) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hwtu2 (w * k))
            (Nat.pow_le_pow_right (by omega) h2kα_le)
      _ = (w * t_u) ^ (w * k + w * k) := (pow_add _ _ _).symm
      _ = (w * t_u) ^ (2 * w * k) := by
          congr 1
          ring
      _ ≤ m ^ α := hexp
      _ < b ^ α * (w * t_u) ^ (2 * k * α) := hpow_lt
  exact Nat.lt_of_mul_lt_mul_right hchain

/-- Bridge to the printed `5w` cap in Lemma 9 / Claim 10: whenever `w * t_u ≥ 6`, we have
`2 ^ 5 = 32 < 36 ≤ (w * t_u) ^ 2`, so `(w * t_u) ^ (2 * w * k) ≤ m ^ α` implies
`2 ^ (5 * w * k) ≤ m ^ α`. -/
theorem five_w_cap_of_wtu_ge_six {m w t_u α k : ℕ} (h6 : 6 ≤ w * t_u)
    (hexp : (w * t_u) ^ (2 * w * k) ≤ m ^ α) :
    2 ^ (5 * w * k) ≤ m ^ α := by
  have h32 : 2 ^ 5 ≤ (w * t_u) ^ 2 := by
    calc 2 ^ 5 = 32 := by decide
      _ ≤ 6 ^ 2 := by decide
      _ ≤ (w * t_u) ^ 2 := Nat.pow_le_pow_left h6 2
  calc 2 ^ (5 * w * k)
      = (2 ^ 5) ^ (w * k) := by rw [← pow_mul, Nat.mul_assoc]
    _ ≤ ((w * t_u) ^ 2) ^ (w * k) := Nat.pow_le_pow_left h32 (w * k)
    _ = (w * t_u) ^ (2 * w * k) := by rw [← pow_mul, Nat.mul_assoc]
    _ ≤ m ^ α := hexp

/-- **Claim 10 (Iterative Pigeonhole Induction, Boninger–Brody–Kephart 2017):**
For every `k ≥ 1` satisfying `(w * t_u) ^ (2 * w * (k - 1)) ≤ m ^ (min n (w / 2))`, there exist a
set of `k` cells `C` and a set of queries `A ⊆ Fin m` such that
`m ≤ w ^ (2 * (k - 1)) * t_u ^ k * A.card` and every query `i ∈ A` probes every cell in `C`. -/
theorem claim10_iterated_pigeonhole {m s w t_u t_q n : ℕ}
    (ds : NonAdapDynDS (UpdateOp m) (Fin m) (Option (Fin m)) s w t_u t_q)
    (hsolve : ds.SolvesInsertOnlyPredecessor n) (hm : 1 ≤ m) (hn : 1 ≤ n) (hw : 2 ≤ w) :
    ∀ k : ℕ, 1 ≤ k → (w * t_u) ^ (2 * w * (k - 1)) ≤ m ^ (alphaParam n w) →
      ∃ (C : Finset (Fin s)) (A : Finset (Fin m)),
        C.card = k ∧
        m ≤ w ^ (2 * (k - 1)) * t_u ^ k * A.card ∧
        ∀ i ∈ A, C ⊆ ds.queryCells i := by
  have htu : 1 ≤ t_u := (probe_times_pos ds hsolve hm hn).1
  have hαpos : 1 ≤ alphaParam n w := one_le_alphaParam hn hw
  have hαw : 2 * alphaParam n w ≤ w := two_mul_alphaParam_le_w n w
  intro k
  induction k with
  | zero => intro hk0; omega
  | succ k ih =>
      intro _ hexp
      cases k with
      | zero =>
          obtain ⟨C, A, hC, hA, hsub⟩ := claim10_base ds hsolve hm hn
          refine ⟨C, A, hC, ?_, hsub⟩
          simpa using hA
      | succ k' =>
          set k0 := k' + 1
          have hk0 : 1 ≤ k0 := Nat.succ_pos k'
          have hwtu_pos : 1 ≤ w * t_u := Nat.mul_pos (by omega) htu
          have hexp_prev : (w * t_u) ^ (2 * w * (k0 - 1)) ≤ m ^ (alphaParam n w) := by
            have hle : 2 * w * (k0 - 1) ≤ 2 * w * k0 := Nat.mul_le_mul_left (2 * w) (by omega)
            exact Nat.le_trans (Nat.pow_le_pow_right hwtu_pos hle) hexp
          obtain ⟨Ck, Ak, hCk, hAk, hsubk⟩ := ih hk0 hexp_prev
          -- Verify Lemma 9's exact `ℕ` coding guard via `step_guard_of_exp_bound`.
          have hAk' : m ≤ Ak.card * (w ^ (2 * (k0 - 1)) * t_u ^ k0) := by
            simpa [Nat.mul_comm] using hAk
          have hguard : 2 ^ (w * Ck.card) < (Ak.card / w) ^ (alphaParam n w) := by
            rw [hCk]
            exact step_guard_of_exp_bound hαpos hαw htu hk0 hAk' hexp
          -- Invoke Lemma 9 to obtain `j ∈ Ak` and `A' ⊆ Ak` intersecting `U_j \ Ck`.
          obtain ⟨j, _, A', hA'sub, hA'card, hA'unsat⟩ :=
            lemma9_main_technical ds hsolve Ck Ak hguard
          have hAk_pos : 0 < Ak.card := by
            by_contra h0
            have hAk0 : Ak.card = 0 := by omega
            rw [hAk0, Nat.mul_zero] at hAk
            omega
          have hA'ne : A'.Nonempty := by
            apply Finset.card_pos.1
            by_contra h0
            have hA'0 : A'.card = 0 := by omega
            rw [hA'0, Nat.mul_zero] at hA'card
            omega
          -- Apply pigeonhole over `U_j \ Ck` (of cardinality `≤ t_u`).
          have hcover : ∀ i ∈ A',
              ∃ c ∈ ds.updateCells (.insert j) \ Ck, c ∈ ds.queryCells i := by
            intro i hi
            have hnsat := hA'unsat i hi
            unfold NonAdapDynDS.CellSetSatisfies at hnsat
            rw [Finset.subset_iff] at hnsat
            push Not at hnsat
            obtain ⟨c, hcInter, hcNotC⟩ := hnsat
            have hc' := Finset.mem_inter.1 hcInter
            exact ⟨c, Finset.mem_sdiff.2 ⟨hc'.1, hcNotC⟩, hc'.2⟩
          have hUcard : (ds.updateCells (.insert j) \ Ck).card ≤ t_u :=
            Nat.le_trans (Finset.card_le_card Finset.sdiff_subset)
              (ds.updateCells_card_le (.insert j))
          obtain ⟨c, hcSdiff, hA''card⟩ :=
            pigeonhole_cell_probed A' (ds.updateCells (.insert j) \ Ck) ds.queryCells hUcard
              hcover hA'ne
          have hcNotCk : c ∉ Ck := (Finset.mem_sdiff.1 hcSdiff).2
          let Cnext := insert c Ck
          let Anext := A'.filter (fun i => c ∈ ds.queryCells i)
          refine ⟨Cnext, Anext, ?_, ?_, ?_⟩
          · rw [Finset.card_insert_of_notMem hcNotCk, hCk]
          · have hstep : Ak.card ≤ w ^ 2 * t_u * Anext.card := by
              calc Ak.card
                  ≤ w ^ 2 * A'.card := hA'card
                _ ≤ w ^ 2 * (t_u * Anext.card) := Nat.mul_le_mul_left (w ^ 2) hA''card
                _ = w ^ 2 * t_u * Anext.card := (Nat.mul_assoc _ _ _).symm
            have hmul :
                w ^ (2 * (k0 - 1)) * t_u ^ k0 * (w ^ 2 * t_u) =
                  w ^ (2 * k0) * t_u ^ (k0 + 1) := by
              have hwexp : w ^ (2 * (k0 - 1)) * w ^ 2 = w ^ (2 * k0) := by
                rw [← pow_add]
                congr 1
              have htexp : t_u ^ k0 * t_u = t_u ^ (k0 + 1) := (pow_succ t_u k0).symm
              calc w ^ (2 * (k0 - 1)) * t_u ^ k0 * (w ^ 2 * t_u)
                  = (w ^ (2 * (k0 - 1)) * w ^ 2) * (t_u ^ k0 * t_u) := by ring
                _ = w ^ (2 * k0) * t_u ^ (k0 + 1) := by rw [hwexp, htexp]
            calc m
                ≤ w ^ (2 * (k0 - 1)) * t_u ^ k0 * Ak.card := hAk
              _ ≤ w ^ (2 * (k0 - 1)) * t_u ^ k0 * (w ^ 2 * t_u * Anext.card) :=
                  Nat.mul_le_mul_left _ hstep
              _ = (w ^ (2 * (k0 - 1)) * t_u ^ k0 * (w ^ 2 * t_u)) * Anext.card :=
                  (Nat.mul_assoc _ _ _).symm
              _ = w ^ (2 * k0) * t_u ^ (k0 + 1) * Anext.card := by rw [hmul]
          · intro i hi
            have hi' := Finset.mem_filter.1 hi
            exact Finset.insert_subset_iff.2 ⟨hi'.2, hsubk i (hA'sub hi'.1)⟩

/-- **Theorem 1 / Theorem 7 (Exact Exponential Form, Boninger–Brody–Kephart 2017):**
For any non-adaptive insert-only (or full dynamic) predecessor data structure on `Fin m` with
capacity `n ≥ 1` and word size `w ≥ 2`, letting `α = min n (w / 2)`:
`m ^ α < (w * t_u) ^ (2 * w * t_q)`. -/
theorem theorem1_nonadap_pred_exp {m s w t_u t_q n : ℕ}
    (ds : NonAdapDynDS (UpdateOp m) (Fin m) (Option (Fin m)) s w t_u t_q)
    (hsolve : ds.SolvesInsertOnlyPredecessor n) (hm : 1 ≤ m) (hn : 1 ≤ n) (hw : 2 ≤ w) :
    m ^ (alphaParam n w) < (w * t_u) ^ (2 * w * t_q) := by
  by_contra hnot
  have hexp : (w * t_u) ^ (2 * w * t_q) ≤ m ^ (alphaParam n w) := Nat.le_of_not_lt hnot
  obtain ⟨C, A, hC, hA, hsub⟩ :=
    claim10_iterated_pigeonhole ds hsolve hm hn hw (t_q + 1) (Nat.succ_pos t_q)
      (by simpa using hexp)
  have hAne : A.Nonempty := by
    apply Finset.card_pos.1
    by_contra h0
    have hA0 : A.card = 0 := by omega
    rw [hA0, Nat.mul_zero] at hA
    omega
  obtain ⟨i, hi⟩ := hAne
  have hle : t_q + 1 ≤ t_q := by
    calc t_q + 1 = C.card := hC.symm
      _ ≤ (ds.queryCells i).card := Finset.card_le_card (hsub i hi)
      _ ≤ t_q := ds.queryCells_card_le i
  omega

/-- **Theorem 1 (Logarithmic Form, Boninger–Brody–Kephart 2017):**
For any non-adaptive insert-only (or full dynamic) predecessor data structure on `Fin m` (`m ≥ 1`,
`n ≥ 1`, `w ≥ 2`) with `α = min n (w / 2)`:
`α * Nat.log 2 m < 2 * w * t_q * Nat.clog 2 (w * t_u)`, and equivalently
`(α * Nat.log 2 m) / (2 * w * Nat.clog 2 (w * t_u)) < t_q`. -/
theorem theorem1_nonadap_pred_lower_bound {m s w t_u t_q n : ℕ}
    (ds : NonAdapDynDS (UpdateOp m) (Fin m) (Option (Fin m)) s w t_u t_q)
    (hsolve : ds.SolvesInsertOnlyPredecessor n) (hm : 1 ≤ m) (hn : 1 ≤ n) (hw : 2 ≤ w) :
    alphaParam n w * Nat.log 2 m < 2 * w * t_q * Nat.clog 2 (w * t_u) ∧
      (alphaParam n w * Nat.log 2 m) / (2 * w * Nat.clog 2 (w * t_u)) < t_q := by
  have htu : 1 ≤ t_u := (probe_times_pos ds hsolve hm hn).1
  have hexp := theorem1_nonadap_pred_exp ds hsolve hm hn hw
  have h1 : 2 ^ (alphaParam n w * Nat.log 2 m) ≤ m ^ (alphaParam n w) := by
    rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) _
  have h2 : (w * t_u) ^ (2 * w * t_q) ≤ 2 ^ (2 * w * t_q * Nat.clog 2 (w * t_u)) := by
    calc (w * t_u) ^ (2 * w * t_q)
        ≤ (2 ^ Nat.clog 2 (w * t_u)) ^ (2 * w * t_q) :=
          Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) (w * t_u)) _
      _ = 2 ^ (2 * w * t_q * Nat.clog 2 (w * t_u)) := by
          rw [← pow_mul, Nat.mul_comm]
  have hpow : 2 ^ (alphaParam n w * Nat.log 2 m) < 2 ^ (2 * w * t_q * Nat.clog 2 (w * t_u)) :=
    Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le hexp h2)
  have hlt : alphaParam n w * Nat.log 2 m < 2 * w * t_q * Nat.clog 2 (w * t_u) := by
    by_contra hnot
    have hge := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_of_not_lt hnot)
    omega
  refine ⟨hlt, ?_⟩
  have hwtu2 : 2 ≤ w * t_u := by
    calc 2 ≤ w := hw
      _ = w * 1 := (Nat.mul_one w).symm
      _ ≤ w * t_u := Nat.mul_le_mul_left w htu
  have hclog_pos : 0 < Nat.clog 2 (w * t_u) := Nat.clog_pos (by decide) (by omega)
  have hden_pos : 0 < 2 * w * Nat.clog 2 (w * t_u) :=
    Nat.mul_pos (by omega) hclog_pos
  have hrew : 2 * w * t_q * Nat.clog 2 (w * t_u) = t_q * (2 * w * Nat.clog 2 (w * t_u)) := by
    rw [Nat.mul_right_comm (2 * w) t_q, Nat.mul_comm _ t_q]
  rw [Nat.div_lt_iff_lt_mul hden_pos, ← hrew]
  exact hlt

/-- **Theorem 7 (Restatement of Theorem 1 for full dynamic `Predecessor`):**
Every non-adaptive data structure solving full dynamic standard predecessor search (`Insert`,
`Delete`, `Pred`) satisfies both the exact exponential bound and the logarithmic lower bound. -/
theorem theorem7_nonadap_pred_lower_bound {m s w t_u t_q n : ℕ}
    (ds : NonAdapDynDS (UpdateOp m) (Fin m) (Option (Fin m)) s w t_u t_q)
    (hsolve : ds.SolvesPredecessor n) (hm : 1 ≤ m) (hn : 1 ≤ n) (hw : 2 ≤ w) :
    m ^ (alphaParam n w) < (w * t_u) ^ (2 * w * t_q) ∧
      alphaParam n w * Nat.log 2 m < 2 * w * t_q * Nat.clog 2 (w * t_u) :=
  ⟨theorem1_nonadap_pred_exp ds hsolve.toInsertOnly hm hn hw,
   (theorem1_nonadap_pred_lower_bound ds hsolve.toInsertOnly hm hn hw).1⟩

/-- Unified `max(t_q, t_u)` cell-probe tradeoff underlying Corollaries 2 and 8: whenever
`Nat.log 2 m ≤ w` (the standard word-size assumption `w ≥ log m`), every non-adaptive predecessor
data structure satisfies `alphaParam n w * Nat.log 2 m ≤ 4 * w * max t_q t_u * Nat.clog 2 w`. -/
theorem corollary2_unified {m s w t_u t_q n : ℕ}
    (ds : NonAdapDynDS (UpdateOp m) (Fin m) (Option (Fin m)) s w t_u t_q)
    (hsolve : ds.SolvesInsertOnlyPredecessor n)
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hw : 2 ≤ w) (hwm : Nat.log 2 m ≤ w) :
    alphaParam n w * Nat.log 2 m ≤ 4 * w * max t_q t_u * Nat.clog 2 w := by
  set T := max t_q t_u
  have hclog_pos : 1 ≤ Nat.clog 2 w := Nat.clog_pos (by decide) (by omega)
  by_cases htu_large : Nat.log 2 m ≤ t_u
  · have hlog_le_T : Nat.log 2 m ≤ T := Nat.le_trans htu_large (le_max_right t_q t_u)
    have hαw : alphaParam n w ≤ w := by
      have := two_mul_alphaParam_le_w n w
      omega
    calc alphaParam n w * Nat.log 2 m
        ≤ w * T := Nat.mul_le_mul hαw hlog_le_T
      _ ≤ 4 * w * T := by
          rw [Nat.mul_assoc]
          exact Nat.le_mul_of_pos_left _ (by decide)
      _ = 4 * w * T * 1 := (Nat.mul_one _).symm
      _ ≤ 4 * w * T * Nat.clog 2 w := Nat.mul_le_mul_left _ hclog_pos
  · have htu_lt_w : t_u < w := Nat.lt_of_lt_of_le (lt_of_not_ge htu_large) hwm
    have hwtu_le_w2 : w * t_u ≤ w ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul_left w (Nat.le_of_lt htu_lt_w)
    have hexp := theorem1_nonadap_pred_exp ds hsolve hm hn hw
    have h1 : 2 ^ (alphaParam n w * Nat.log 2 m) ≤ m ^ (alphaParam n w) := by
      rw [Nat.mul_comm, pow_mul]
      exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) _
    have h2 : (w * t_u) ^ (2 * w * t_q) ≤ (w ^ 2) ^ (2 * w * T) := by
      calc (w * t_u) ^ (2 * w * t_q)
          ≤ (w ^ 2) ^ (2 * w * t_q) := Nat.pow_le_pow_left hwtu_le_w2 _
        _ ≤ (w ^ 2) ^ (2 * w * T) :=
            Nat.pow_le_pow_right (Nat.pow_pos (by omega))
              (Nat.mul_le_mul_left (2 * w) (le_max_left t_q t_u))
    have h3 : (w ^ 2) ^ (2 * w * T) ≤ 2 ^ (4 * w * T * Nat.clog 2 w) := by
      have hexp4 : 2 * (2 * w * T) = 4 * w * T := by ring
      calc (w ^ 2) ^ (2 * w * T)
          = w ^ (4 * w * T) := by rw [← pow_mul, hexp4]
        _ ≤ (2 ^ Nat.clog 2 w) ^ (4 * w * T) :=
            Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) w) _
        _ = 2 ^ (4 * w * T * Nat.clog 2 w) := by
            rw [← pow_mul, Nat.mul_comm]
    have hpow : 2 ^ (alphaParam n w * Nat.log 2 m) < 2 ^ (4 * w * T * Nat.clog 2 w) :=
      Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le hexp (Nat.le_trans h2 h3))
    by_contra hnot
    have hge := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_of_lt (lt_of_not_ge hnot))
    omega

/-- **Corollary 2 / Corollary 8 (Large Capacity `n ≥ w / 2`):**
Any non-adaptive predecessor data structure with `n ≥ w / 2` and `w ≥ max 2 (Nat.log 2 m)`
satisfies `Nat.log 2 m ≤ 12 * max t_q t_u * Nat.clog 2 w` (i.e., `max(t_q, t_u) = Ω(log m / log w)`),
and `Nat.log 2 m ≤ 8 * max t_q t_u * Nat.clog 2 w` whenever `w` is even. -/
theorem corollary2_large_n {m s w t_u t_q n : ℕ}
    (ds : NonAdapDynDS (UpdateOp m) (Fin m) (Option (Fin m)) s w t_u t_q)
    (hsolve : ds.SolvesInsertOnlyPredecessor n)
    (hm : 1 ≤ m) (hw : 2 ≤ w) (hwm : Nat.log 2 m ≤ w) (hn : w / 2 ≤ n) :
    Nat.log 2 m ≤ 12 * max t_q t_u * Nat.clog 2 w ∧
      (w % 2 = 0 → Nat.log 2 m ≤ 8 * max t_q t_u * Nat.clog 2 w) := by
  have hn1 : 1 ≤ n := by omega
  have hunif := corollary2_unified ds hsolve hm hn1 hw hwm
  have hα : alphaParam n w = w / 2 := Nat.min_eq_right hn
  rw [hα] at hunif
  refine ⟨?_, ?_⟩
  · have hw3 : w ≤ 3 * (w / 2) := by omega
    have hmul : w * Nat.log 2 m ≤ w * (12 * max t_q t_u * Nat.clog 2 w) := by
      calc w * Nat.log 2 m
          ≤ 3 * (w / 2) * Nat.log 2 m := Nat.mul_le_mul_right _ hw3
        _ = 3 * ((w / 2) * Nat.log 2 m) := Nat.mul_assoc 3 _ _
        _ ≤ 3 * (4 * w * max t_q t_u * Nat.clog 2 w) := Nat.mul_le_mul_left 3 hunif
        _ = w * (12 * max t_q t_u * Nat.clog 2 w) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  · intro heven
    have hw2 : w = 2 * (w / 2) := by omega
    have hmul : w * Nat.log 2 m ≤ w * (8 * max t_q t_u * Nat.clog 2 w) := by
      calc w * Nat.log 2 m
          = 2 * ((w / 2) * Nat.log 2 m) := by rw [← Nat.mul_assoc, ← hw2]
        _ ≤ 2 * (4 * w * max t_q t_u * Nat.clog 2 w) := Nat.mul_le_mul_left 2 hunif
        _ = w * (8 * max t_q t_u * Nat.clog 2 w) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by omega)

/-- **Corollary 2 / Corollary 8 (Small Capacity `n < w / 2`):**
Any non-adaptive predecessor data structure with `1 ≤ n < w / 2` and `w ≥ max 2 (Nat.log 2 m)`
satisfies `n * Nat.log 2 m ≤ 4 * w * max t_q t_u * Nat.clog 2 w`
(i.e., `max(t_q, t_u) = Ω(n log m / (w log w))`). -/
theorem corollary2_small_n {m s w t_u t_q n : ℕ}
    (ds : NonAdapDynDS (UpdateOp m) (Fin m) (Option (Fin m)) s w t_u t_q)
    (hsolve : ds.SolvesInsertOnlyPredecessor n)
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hw : 2 ≤ w) (hwm : Nat.log 2 m ≤ w) (hsmall : n < w / 2) :
    n * Nat.log 2 m ≤ 4 * w * max t_q t_u * Nat.clog 2 w := by
  have hunif := corollary2_unified ds hsolve hm hn hw hwm
  have hα : alphaParam n w = n := Nat.min_eq_left (Nat.le_of_lt hsmall)
  rwa [hα] at hunif

/-- **Corollary 8 (Combined Two-Regime Tradeoff for Full Dynamic `Predecessor`):**
Combines the large-capacity (`n ≥ w / 2`) and small-capacity (`n < w / 2`) lower bounds into one
statement for full dynamic predecessor data structures. -/
theorem corollary8_max_tradeoff {m s w t_u t_q n : ℕ}
    (ds : NonAdapDynDS (UpdateOp m) (Fin m) (Option (Fin m)) s w t_u t_q)
    (hsolve : ds.SolvesPredecessor n)
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hw : 2 ≤ w) (hwm : Nat.log 2 m ≤ w) :
    (w / 2 ≤ n → Nat.log 2 m ≤ 12 * max t_q t_u * Nat.clog 2 w) ∧
      (n < w / 2 → n * Nat.log 2 m ≤ 4 * w * max t_q t_u * Nat.clog 2 w) :=
  ⟨fun hge => (corollary2_large_n ds hsolve.toInsertOnly hm hw hwm hge).1,
   fun hlt => corollary2_small_n ds hsolve.toInsertOnly hm hn hw hwm hlt⟩

/-! ### Section 4: Formal Counterexamples for Audited Proof Subtlety Cases -/

/-- Counterexample showing that the raw-value formula `y_1 = (2 * 1 - 1) * (|A| / w) + x_1` from
Claim 11 can land outside a sparse subset `A ⊆ Fin 100`: for `A = {1, 20, 40, 60, 80, 99}`, `w = 2`,
and `x_1 = 1`, the raw value `4` is not in `A`, whereas `spreadSubset` always stays inside `A`. -/
theorem counterexample_raw_value_outside_sparse_A :
    let A : Finset (Fin 100) := {⟨1, by decide⟩, ⟨20, by decide⟩, ⟨40, by decide⟩,
      ⟨60, by decide⟩, ⟨80, by decide⟩, ⟨99, by decide⟩}
    let rawVal : Fin 100 := ⟨(2 * 1 - 1) * (A.card / 2) + 1, by decide⟩
    A.card = 6 ∧ rawVal.1 = 4 ∧ rawVal ∉ A := by
  decide

/-- Counterexample showing that floor-rounded block size `b = |A| / w` admits a tie `b - E = E`
at `|A| = 9, w = 2, E = 2` despite `2 * w * E < |A|`, whereas our `(b + 1)` window yields strict
separation `(b + 1) - E > E` and `2 * w * ((b + 1) - E) ≥ |A| + 3`. -/
theorem counterexample_floor_decoding_tie :
    let A_card := 9
    let w := 2
    let b := A_card / w
    let E := 2
    2 * w * E < A_card ∧ b - E = E ∧ E < (b + 1) - E ∧ A_card + 3 ≤ 2 * w * ((b + 1) - E) := by
  decide

/-- Counterexample showing that the printed `5w` cap in Claim 10 fails at `w = 4, t_u = 1`
(`2 * w * log₂(w * t_u) = 16 < 20 = 5 * w`, i.e., `(w * t_u)^2 = 16 < 32 = 2^5`), while holding
unconditionally for all `w * t_u ≥ 6`. -/
theorem counterexample_five_w_cap_threshold :
    ((4 * 1) ^ 2 < 2 ^ 5 ∧ 2 * 4 * Nat.log 2 (4 * 1) < 5 * 4) ∧
      ∀ wt : ℕ, 6 ≤ wt → 2 ^ 5 < wt ^ 2 := by
  refine ⟨by decide, fun wt h6 => ?_⟩
  calc 2 ^ 5 = 32 := by decide
    _ < 6 ^ 2 := by decide
    _ ≤ wt ^ 2 := Nat.pow_le_pow_left h6 2

/-- Counterexample showing that the shifted rank formula `y_r = (2r + 1) b + x_r` leaves fewer than
`b + 1` standard predecessor queries in `A` at the last element `r = α - 1` (`|A| = 6, w = 2,
α = 1, b = 3, x_0 = 2` leaves only `6 - 5 = 1 < 4` standard queries), whereas the direct encoding
`y_r = 2r * b + x_r` leaves `6 - 2 = 4 = b + 1` standard queries without wrap-around reduction. -/
theorem counterexample_shifted_rank_std_shortfall :
    let A_card := 6
    let b := A_card / 2
    let shiftedRank := (2 * 0 + 1) * b + 2
    let directRank := 2 * 0 * b + 2
    A_card - shiftedRank < b + 1 ∧ b + 1 ≤ A_card - directRank := by
  decide

/-- Counterexample showing that `w ≤ m^{1/4}` (`w ^ 4 ≤ m`) and `|A| ≥ √m` (`m ≤ |A| ^ 2`) do
not imply `⌊|A| / w⌋ ≥ m^{1/4}` (`m ≤ (|A| / w) ^ 4`): at `m = 10406, w = 10, |A| = 103`, both
hypotheses hold yet `(103 / 10) ^ 4 = 10000 < 10406`. This justifies carrying the exact `ℕ` guard
`2 ^ (w * |C|) < (|A| / w) ^ α` in Lemma 9. -/
theorem counterexample_floor_b4_lt_m :
    let m := 10406
    let w := 10
    let A_card := 103
    w ^ 4 ≤ m ∧ m ≤ A_card ^ 2 ∧ (A_card / w) ^ 4 < m := by
  decide

end PNP.BBK17DynamicPredLowerBound
