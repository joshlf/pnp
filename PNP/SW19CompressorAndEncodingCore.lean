/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SW19MassShiftingAndBoundedMPDualCore
import PNP.AC0ParityLowerBound
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sherstov–Wu Encoding Compressor, Symmetrization, and Explicit DNF Realization

This module formalizes Corollary 2.13 and Section 3.5 (Lemmas 3.7–3.8 and Theorem 3.9) of
Alexander A. Sherstov and Pei Wu, *Near-Optimal Lower Bounds on the Threshold Degree and Sign-Rank
of `AC⁰`* (*STOC 2019*, `doi:10.1145/3313276.3316408`; *SIAM J. Comput.* 52(2):367–436, 2023,
`doi:10.1137/20M1312459`), unconditionally using only the standard axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Gilbert–Varshamov Dual-Distance Code & Sherstov Encoding (`Lemma 3.7`):** constructs an
   explicit `ℓ × 6ℓ` binary parity-check matrix (`ℓ = ⌈log₂(n + 1)⌉`) of dual distance `> ℓ` and
   induces a surjection `g : {0, 1}^{6ℓ} → {0ⁿ, e₁, ..., eₙ}` matching all degree-`≤ ℓ` polynomial
   expectations across fibers.
2. **Tensor Degree Compression & Basis-Vector Symmetrization (`Lemma 3.8`, `Corollary 2.13`):**
   lifts single-block fiber agreement to tensor blocks and symmetrizes multilinear polynomials over
   sums of standard basis vectors `{0ⁿ, e₁, ..., eₙ}^θ` into `ℕⁿ|_{≤ θ}` polynomials.
3. **Full Sherstov Compressor with Explicit `AC⁰` DNF Witness (`Theorem 3.9`):** composes the
   encoding and symmetrization into a surjection `G : {0, 1}^{6 θ ⌈log₂(n + 1)⌉} → ℕⁿ|_{≤ θ}`
   compressing polynomial degree by `⌈log₂(n + 1)⌉ + 1` and computing each coordinate threshold
   `1 ≤ G(X)_i` by an explicit `mod3`-free depth-`≤ 2` DNF `AC0Circuit` (`blockDisjDNF`).
4. **Layered Monotone `AC⁰` Circuits & Depth-`+2` Merged Composition (`Section 4`):** defines
   `LayeredCircuit` with compiler `toAC0Circuit_spec`, De Morgan dualization `dual_spec`,
   variable padding `padVars_spec`, and depth-`+2` `AND`-layer-merged monotone composition
   `composeMonotoneAndOrAnd_spec` with `O(log N)` bottom fan-in.
-/

set_option autoImplicit false

namespace PNP.SW19CompressorAndEncodingCore

open scoped BigOperators
open Finset
open PNP.SW19SmoothORDualCore
open PNP.SW19MassShiftingAndBoundedMPDualCore
open PNP.AC0ParityLowerBound

private theorem ite_t {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := ite_eq_left_iff.mpr fun hn => absurd h hn

private theorem ite_f {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : ¬p) :
    (if p then a else b) = b := ite_eq_right_iff.mpr fun hp => absurd hp h

/-! ## Section 1: Sherstov Encoding Compressor (Lemmas 3.7–3.8, Corollary 2.13, Theorem 3.9) -/

/-- Binary ceiling logarithm `⌈log₂ m⌉ = Nat.clog 2 m`. -/
def ceilLog2 (m : ℕ) : ℕ := Nat.clog 2 m

/-- For `1 ≤ n`, `1 ≤ ceilLog2 (n + 1)`. -/
theorem ceilLog2_succ_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ ceilLog2 (n + 1) :=
  Nat.clog_pos (by omega) (by omega)

/-- Upper power bound `n + 1 ≤ 2 ^ ceilLog2 (n + 1)`. -/
theorem succ_le_two_pow_ceilLog2 (n : ℕ) : n + 1 ≤ 2 ^ ceilLog2 (n + 1) :=
  Nat.le_pow_clog (by omega) (n + 1)

/-- Real-valued `{0, 1}` embedding of a Boolean vector `x : Fin L → Bool`. -/
def boolToReal {L : ℕ} (x : Fin L → Bool) (j : Fin L) : ℝ :=
  if x j then 1 else 0

/-- Bitwise Hamming weight of a Boolean vector `x : Fin L → Bool`. -/
def boolWt {L : ℕ} (x : Fin L → Bool) : ℕ :=
  (Finset.univ.filter fun j : Fin L => x j = true).card

/-- Multiplicative Walsh–Hadamard character `(-1)^{⟨a, b⟩}` on `{0, 1}^L`. -/
def boolChar {L : ℕ} (a b : Fin L → Bool) : ℝ :=
  ∏ j : Fin L, if a j && b j then (-1 : ℝ) else 1

/-- Parity of the `GF(2)` dot product of two Boolean vectors. -/
def boolDotBit {L : ℕ} (a b : Fin L → Bool) : Bool :=
  decide ((Finset.univ.filter fun j : Fin L => a j = true ∧ b j = true).card % 2 = 1)

/-- Matrix-vector product `M x` over `GF(2)` for `M : Fin ℓ → Fin L → Bool`. -/
def gf2MatVec {ℓ L : ℕ} (M : Fin ℓ → Fin L → Bool) (x : Fin L → Bool) : Fin ℓ → Bool :=
  fun r => boolDotBit (M r) x

/-- Vector-matrix product `uᵀ M` over `GF(2)` for `M : Fin ℓ → Fin L → Bool`. -/
def gf2VecMat {ℓ L : ℕ} (M : Fin ℓ → Fin L → Bool) (u : Fin ℓ → Bool) : Fin L → Bool :=
  fun c => boolDotBit u (fun r => M r c)

private theorem boolChar_eq_neg_one_pow {L : ℕ} (a b : Fin L → Bool) :
    boolChar a b = (-1 : ℝ) ^ (Finset.univ.filter fun j : Fin L => a j = true ∧ b j = true).card := by
  dsimp only [boolChar]
  have hcon : ∀ j : Fin L,
      (if a j && b j then (-1 : ℝ) else 1) =
        if a j = true ∧ b j = true then (-1 : ℝ) else 1 := fun j => by
    cases a j <;> cases b j <;> simp
  rw [Finset.prod_congr rfl fun j _ => hcon j, Finset.prod_ite, Finset.prod_const_one, mul_one,
    Finset.prod_const]

private theorem boolChar_eq_of_boolDotBit {L : ℕ} (a b : Fin L → Bool) :
    boolChar a b = if boolDotBit a b then (-1 : ℝ) else 1 := by
  rw [boolChar_eq_neg_one_pow, neg_one_pow_eq_pow_mod_two]
  dsimp only [boolDotBit]
  by_cases h : (Finset.univ.filter fun j : Fin L => a j = true ∧ b j = true).card % 2 = 1
  · simp [h]
  · have h0 : (Finset.univ.filter fun j : Fin L => a j = true ∧ b j = true).card % 2 = 0 := by omega
    simp [h0]

private theorem boolChar_mul_xor_left {L : ℕ} (a b c : Fin L → Bool) :
    boolChar (fun j => xor (a j) (b j)) c = boolChar a c * boolChar b c := by
  dsimp only [boolChar]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases ha : a j = true <;> by_cases hb : b j = true <;> by_cases hc : c j = true <;>
    simp [ha, hb, hc]

private theorem boolChar_mul_xor_right {L : ℕ} (a b c : Fin L → Bool) :
    boolChar a (fun j => xor (b j) (c j)) = boolChar a b * boolChar a c := by
  dsimp only [boolChar]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases ha : a j = true <;> by_cases hb : b j = true <;> by_cases hc : c j = true <;>
    simp [ha, hb, hc]

private theorem boolChar_transpose {ℓ L : ℕ} (M : Fin ℓ → Fin L → Bool)
    (u : Fin ℓ → Bool) (x : Fin L → Bool) :
    boolChar u (gf2MatVec M x) = boolChar (gf2VecMat M u) x := by
  have hL : boolChar u (gf2MatVec M x) =
      ∏ r : Fin ℓ, ∏ c : Fin L, if u r && M r c && x c then (-1 : ℝ) else 1 := by
    dsimp only [boolChar, gf2MatVec]
    refine Finset.prod_congr rfl fun r _ => ?_
    cases hu : u r
    · simp
    · simp only [Bool.true_and]
      rw [← boolChar_eq_of_boolDotBit (M r) x]
      rfl
  have hR : boolChar (gf2VecMat M u) x =
      ∏ c : Fin L, ∏ r : Fin ℓ, if u r && M r c && x c then (-1 : ℝ) else 1 := by
    dsimp only [boolChar, gf2VecMat]
    refine Finset.prod_congr rfl fun c _ => ?_
    cases hx : x c
    · simp
    · simp only [Bool.and_true]
      rw [← boolChar_eq_of_boolDotBit u (fun r => M r c)]
      rfl
  rw [hL, hR, Finset.prod_comm]

private theorem sum_boolChar_eq {L : ℕ} (v : Fin L → Bool) :
    (∑ x : Fin L → Bool, boolChar v x) =
      if v = (fun _ => false) then (2 : ℝ) ^ L else 0 := by
  have hprod : (∑ x : Fin L → Bool, boolChar v x) =
      ∏ j : Fin L, ∑ b : Bool, if v j && b then (-1 : ℝ) else 1 := by
    dsimp only [boolChar]
    exact (Fintype.prod_sum (fun (j : Fin L) (b : Bool) =>
      if v j && b then (-1 : ℝ) else 1)).symm
  rw [hprod]
  by_cases hv : v = fun _ => false
  · rw [ite_t hv, hv]
    have hterm : ∀ j : Fin L, (∑ b : Bool, if false && b then (-1 : ℝ) else 1) = 2 := fun _ => by
      simp
    rw [Finset.prod_congr rfl fun j _ => hterm j, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  · rw [ite_f hv]
    have hex : ∃ j : Fin L, v j = true := by
      by_contra h0; push Not at h0
      exact hv (funext fun j => Bool.eq_false_iff.mpr (h0 j))
    obtain ⟨j0, hj0⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ j0) ?_
    simp [hj0]

private theorem binom_tail_6l (ℓ : ℕ) :
    (∑ j ∈ Finset.range (ℓ + 1), ((6 * ℓ).choose j : ℝ)) ≤ (46656 / 3125 : ℝ) ^ ℓ := by
  have hbinom : ((6 : ℝ) / 5) ^ (6 * ℓ) =
      ∑ j ∈ Finset.range (6 * ℓ + 1), (1 / 5 : ℝ) ^ j * ((6 * ℓ).choose j : ℝ) := by
    have h := add_pow (1 / 5 : ℝ) (1 : ℝ) (6 * ℓ)
    rw [show (1 / 5 : ℝ) + 1 = 6 / 5 by norm_num] at h
    rw [h]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hsub : Finset.range (ℓ + 1) ⊆ Finset.range (6 * ℓ + 1) :=
    Finset.range_mono (by omega)
  have h1 : (1 / 5 : ℝ) ^ ℓ * (∑ j ∈ Finset.range (ℓ + 1), ((6 * ℓ).choose j : ℝ)) ≤
      ((6 : ℝ) / 5) ^ (6 * ℓ) := by
    rw [hbinom, Finset.mul_sum]
    calc ∑ j ∈ Finset.range (ℓ + 1), (1 / 5 : ℝ) ^ ℓ * ((6 * ℓ).choose j : ℝ)
        ≤ ∑ j ∈ Finset.range (ℓ + 1), (1 / 5 : ℝ) ^ j * ((6 * ℓ).choose j : ℝ) := by
          refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      _ ≤ ∑ j ∈ Finset.range (6 * ℓ + 1), (1 / 5 : ℝ) ^ j * ((6 * ℓ).choose j : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have hmul := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ (5 : ℝ) ^ ℓ by positivity)
  have hL : (5 : ℝ) ^ ℓ * ((1 / 5 : ℝ) ^ ℓ * ∑ j ∈ Finset.range (ℓ + 1), ((6 * ℓ).choose j : ℝ)) =
      ∑ j ∈ Finset.range (ℓ + 1), ((6 * ℓ).choose j : ℝ) := by
    rw [← mul_assoc, ← mul_pow]; norm_num
  have hR : (5 : ℝ) ^ ℓ * ((6 : ℝ) / 5) ^ (6 * ℓ) = (46656 / 3125 : ℝ) ^ ℓ := by
    rw [pow_mul, ← mul_pow]
    congr 1; norm_num
  linarith

private theorem card_boolWt_le (L ℓ : ℕ) :
    ((Finset.univ : Finset (Fin L → Bool)).filter fun y => boolWt y ≤ ℓ).card =
      ∑ j ∈ Finset.range (ℓ + 1), L.choose j := by
  classical
  have hmaps : ∀ y ∈ (Finset.univ : Finset (Fin L → Bool)).filter (fun y => boolWt y ≤ ℓ),
      boolWt y ∈ Finset.range (ℓ + 1) := fun y hy =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hy).2)
  rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← Finset.card_eq_sum_ones]
  have hfilt : ((Finset.univ : Finset (Fin L → Bool)).filter (fun y => boolWt y ≤ ℓ)).filter
      (fun y => boolWt y = j) = (Finset.univ : Finset (Fin L → Bool)).filter fun y => boolWt y = j := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h ▸ Nat.lt_succ_iff.mp (Finset.mem_range.mp hj), h⟩⟩
  rw [hfilt]
  have hbij : ((Finset.univ : Finset (Fin L → Bool)).filter fun y => boolWt y = j).card =
      (Finset.powersetCard j (Finset.univ : Finset (Fin L))).card := by
    refine Finset.card_bij (fun y _ => Finset.univ.filter fun c => y c = true)
      (fun y hy => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hy).2⟩)
      (fun y₁ _ y₂ _ h => funext fun c => by
        have hm := Finset.ext_iff.mp h c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
        cases h1 : y₁ c <;> cases h2 : y₂ c <;> simp_all)
      (fun S hS => ⟨fun c => decide (c ∈ S),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          dsimp only [boolWt]
          have : (Finset.univ.filter fun c : Fin L => decide (c ∈ S) = true) = S := by ext c; simp
          rw [this]; exact (Finset.mem_powersetCard.mp hS).2⟩,
        by ext c; simp⟩)
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private theorem card_mat_rowComb_eq {ℓ L : ℕ} (u : Fin ℓ → Bool) (hu : u ≠ fun _ => false)
    (y : Fin L → Bool) :
    ((Finset.univ : Finset (Fin ℓ → Fin L → Bool)).filter fun M => gf2VecMat M u = y).card =
      2 ^ ((ℓ - 1) * L) := by
  classical
  have hex : ∃ r0 : Fin ℓ, u r0 = true := by
    by_contra h0; push Not at h0
    exact hu (funext fun r => Bool.eq_false_iff.mpr (h0 r))
  obtain ⟨r0, hr0⟩ := hex
  let Rest := {r : Fin ℓ // r ≠ r0}
  have hcard_rest : Fintype.card Rest = ℓ - 1 := by
    have h1 : Fintype.card Rest = ((Finset.univ : Finset (Fin ℓ)).erase r0).card := by
      rw [Fintype.card_subtype]
      congr 1; ext r; simp [Finset.mem_erase]
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ r0), Finset.card_univ, Fintype.card_fin]
  -- Given the rows `M' : Rest → Fin L → Bool`, row `r0` is uniquely forced so that `gf2VecMat M u = y`.
  let fill (M' : Rest → Fin L → Bool) : Fin ℓ → Fin L → Bool :=
    fun r c => if h : r = r0 then
      xor (y c) (decide ((Finset.univ.filter fun q : Rest => u q.1 = true ∧ M' q c = true).card % 2 = 1))
    else M' ⟨r, h⟩ c
  have hgf2_fill : ∀ M' : Rest → Fin L → Bool, gf2VecMat (fill M') u = y := fun M' => by
    funext c
    have hpar : (Finset.univ.filter fun r : Fin ℓ => u r = true ∧ fill M' r c = true).card =
        (if fill M' r0 c = true then 1 else 0) +
          (Finset.univ.filter fun q : Rest => u q.1 = true ∧ M' q c = true).card := by
      have hsplit : (Finset.univ.filter fun r : Fin ℓ => u r = true ∧ fill M' r c = true) =
          (if fill M' r0 c = true then {r0} else ∅) ∪
            ((Finset.univ.filter fun q : Rest => u q.1 = true ∧ M' q c = true).image Subtype.val) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
        by_cases hr : r = r0
        · rw [hr]
          by_cases hf : fill M' r0 c = true
          · rw [ite_t hf]; simp [hr0, hf]
          · rw [ite_f hf]; simp [hf]
        · have hf_eq : fill M' r c = M' ⟨r, hr⟩ c := by dsimp only [fill]; simp [hr]
          by_cases hf0 : fill M' r0 c = true
          · rw [ite_t hf0]; simp [hr, hf_eq]
          · rw [ite_f hf0]; simp [hr, hf_eq]
      have hdisj : Disjoint (if fill M' r0 c = true then ({r0} : Finset (Fin ℓ)) else ∅)
          ((Finset.univ.filter fun q : Rest => u q.1 = true ∧ M' q c = true).image Subtype.val) := by
        split_ifs
        · simp [Finset.disjoint_singleton_left]
        · exact Finset.disjoint_empty_left _
      rw [hsplit, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ Subtype.val_injective]
      congr 1; split_ifs <;> simp
    dsimp only [gf2VecMat, boolDotBit]
    rw [hpar]
    have hf0 : fill M' r0 c = xor (y c)
        (decide ((Finset.univ.filter fun q : Rest => u q.1 = true ∧ M' q c = true).card % 2 = 1)) := by
      dsimp only [fill]; simp
    rw [hf0]
    set k := (Finset.univ.filter fun q : Rest => u q.1 = true ∧ M' q c = true).card
    cases hyc : y c <;> by_cases hk : k % 2 = 1 <;> simp [hk] <;> omega
  have hcol_split : ∀ (F : Fin ℓ → Bool),
      (Finset.univ.filter fun r : Fin ℓ => u r = true ∧ F r = true).card =
        (if F r0 = true then 1 else 0) +
          (Finset.univ.filter fun q : Rest => u q.1 = true ∧ F q.1 = true).card := fun F => by
    have hs : (Finset.univ.filter fun r : Fin ℓ => u r = true ∧ F r = true) =
        (if F r0 = true then {r0} else ∅) ∪
          ((Finset.univ.filter fun q : Rest => u q.1 = true ∧ F q.1 = true).image Subtype.val) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_image]
      by_cases hrr : r = r0
      · rw [hrr]; by_cases hF : F r0 = true <;> simp [hr0, hF]
      · by_cases hF0 : F r0 = true <;> simp [hrr, hF0]
    have hd : Disjoint (if F r0 = true then ({r0} : Finset (Fin ℓ)) else ∅)
        ((Finset.univ.filter fun q : Rest => u q.1 = true ∧ F q.1 = true).image Subtype.val) := by
      split_ifs
      · refine Finset.disjoint_singleton_left.mpr fun hm => ?_
        obtain ⟨q, _, hq⟩ := Finset.mem_image.mp hm; exact q.2 hq
      · exact Finset.disjoint_empty_left _
    rw [hs, Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ Subtype.val_injective]
    congr 1; split_ifs <;> simp
  have hrow0_eq : ∀ (M : Fin ℓ → Fin L → Bool), gf2VecMat M u = y →
      ∀ c : Fin L, M r0 c = fill (fun q => M q.1) r0 c := fun M hM c => by
    have hc := congrFun hM c
    have hcf := congrFun (hgf2_fill (fun q => M q.1)) c
    have hrest : ∀ q : Rest, fill (fun q => M q.1) q.1 c = M q.1 c := fun q => by
      dsimp only [fill]; simp [q.2]
    by_contra hne
    have hdiff : M r0 c = !(fill (fun q => M q.1) r0 c) := by
      cases hA : M r0 c <;> cases hB : fill (fun q => M q.1) r0 c <;> simp_all
    have hpar1 : (Finset.univ.filter fun r : Fin ℓ => u r = true ∧ M r c = true).card % 2 ≠
        (Finset.univ.filter fun r : Fin ℓ => u r = true ∧ fill (fun q => M q.1) r c = true).card % 2 := by
      rw [hcol_split (fun r => M r c), hcol_split (fun r => fill (fun q => M q.1) r c)]
      have hsame : (Finset.univ.filter fun q : Rest => u q.1 = true ∧ fill (fun q => M q.1) q.1 c = true) =
          (Finset.univ.filter fun q : Rest => u q.1 = true ∧ M q.1 c = true) := by
        ext q; simp [hrest q]
      rw [hsame, hdiff]
      cases fill (fun q => M q.1) r0 c <;> simp <;> omega
    have heq_bit : gf2VecMat M u c = gf2VecMat (fill (fun q => M q.1)) u c := by rw [hc, hcf]
    dsimp only [gf2VecMat, boolDotBit] at heq_bit
    by_cases hp1 : (Finset.univ.filter fun r : Fin ℓ => u r = true ∧ M r c = true).card % 2 = 1
    · rw [decide_eq_true hp1] at heq_bit
      have hp2 := of_decide_eq_true heq_bit.symm; exact hpar1 (by omega)
    · rw [decide_eq_false hp1] at heq_bit
      have hp2 := of_decide_eq_false heq_bit.symm; exact hpar1 (by omega)
  have hbij : ((Finset.univ : Finset (Fin ℓ → Fin L → Bool)).filter fun M => gf2VecMat M u = y).card =
      Fintype.card (Rest → Fin L → Bool) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun M _ q => M q.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro M₁ hM₁ M₂ hM₂ heq
      funext r c
      by_cases hr : r = r0
      · rw [hr, hrow0_eq M₁ (Finset.mem_filter.mp hM₁).2 c,
          hrow0_eq M₂ (Finset.mem_filter.mp hM₂).2 c, heq]
      · exact congrFun (congrFun heq ⟨r, hr⟩) c
    · intro M' _
      refine ⟨fill M', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgf2_fill M'⟩, ?_⟩
      funext q c; dsimp only [fill]; simp [q.2]
  rw [hbij, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, hcard_rest,
    ← pow_mul, mul_comm]

/-- Existence of a binary `ℓ × 6ℓ` parity-check matrix whose nonzero row combinations all have
Hamming weight strictly greater than `ℓ` (Gilbert–Varshamov counting bound for `L = 6ℓ`). -/
theorem exists_gf2_high_dual_dist_matrix {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∃ M : Fin ℓ → Fin (6 * ℓ) → Bool,
      ∀ u : Fin ℓ → Bool, u ≠ (fun _ => false) → ℓ < boolWt (gf2VecMat M u) := by
  classical
  let Bad : Finset (Fin ℓ → Fin (6 * ℓ) → Bool) :=
    Finset.univ.filter fun M => ∃ u : Fin ℓ → Bool, u ≠ (fun _ => false) ∧ boolWt (gf2VecMat M u) ≤ ℓ
  let NonZeroU : Finset (Fin ℓ → Bool) := Finset.univ.filter fun u => u ≠ (fun _ => false)
  let LowY : Finset (Fin (6 * ℓ) → Bool) := Finset.univ.filter fun y => boolWt y ≤ ℓ
  have hBad_sub : Bad ⊆ NonZeroU.biUnion fun u =>
      LowY.biUnion fun y => Finset.univ.filter fun M => gf2VecMat M u = y := by
    intro M hM
    obtain ⟨u, hu, hwt⟩ := (Finset.mem_filter.mp hM).2
    refine Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, ?_⟩
    exact Finset.mem_biUnion.mpr ⟨gf2VecMat M u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hBad_card : (Bad.card : ℝ) ≤
      (2 : ℝ) ^ ℓ * (46656 / 3125 : ℝ) ^ ℓ * (2 : ℝ) ^ ((ℓ - 1) * (6 * ℓ)) := by
    have h1 : Bad.card ≤ ∑ u ∈ NonZeroU, ∑ y ∈ LowY,
        ((Finset.univ : Finset (Fin ℓ → Fin (6 * ℓ) → Bool)).filter fun M => gf2VecMat M u = y).card :=
      (Finset.card_le_card hBad_sub).trans
        ((Finset.card_biUnion_le).trans (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le))
    have h2 : (∑ u ∈ NonZeroU, ∑ y ∈ LowY,
        ((Finset.univ : Finset (Fin ℓ → Fin (6 * ℓ) → Bool)).filter fun M => gf2VecMat M u = y).card) =
        NonZeroU.card * LowY.card * 2 ^ ((ℓ - 1) * (6 * ℓ)) := by
      have hinner : ∀ u ∈ NonZeroU, (∑ y ∈ LowY,
          ((Finset.univ : Finset (Fin ℓ → Fin (6 * ℓ) → Bool)).filter fun M => gf2VecMat M u = y).card) =
          LowY.card * 2 ^ ((ℓ - 1) * (6 * ℓ)) := fun u hu => by
        rw [Finset.sum_congr rfl fun y _ => card_mat_rowComb_eq u (Finset.mem_filter.mp hu).2 y,
          Finset.sum_const, smul_eq_mul]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_assoc]
    have hU : (NonZeroU.card : ℝ) ≤ (2 : ℝ) ^ ℓ := by
      have hn : NonZeroU.card ≤ 2 ^ ℓ := by
        calc NonZeroU.card ≤ (Finset.univ : Finset (Fin ℓ → Bool)).card := Finset.card_filter_le _ _
          _ = 2 ^ ℓ := by simp
      exact_mod_cast hn
    have hY : (LowY.card : ℝ) ≤ (46656 / 3125 : ℝ) ^ ℓ := by
      rw [card_boolWt_le]; push_cast; exact binom_tail_6l ℓ
    calc (Bad.card : ℝ) ≤ (NonZeroU.card : ℝ) * (LowY.card : ℝ) * (2 : ℝ) ^ ((ℓ - 1) * (6 * ℓ)) := by
          have : Bad.card ≤ NonZeroU.card * LowY.card * 2 ^ ((ℓ - 1) * (6 * ℓ)) := h2 ▸ h1
          exact_mod_cast this
      _ ≤ (2 : ℝ) ^ ℓ * (46656 / 3125 : ℝ) ^ ℓ * (2 : ℝ) ^ ((ℓ - 1) * (6 * ℓ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hU hY (Nat.cast_nonneg _) (by positivity)) (by positivity)
  have hBad_lt : Bad.card < Fintype.card (Fin ℓ → Fin (6 * ℓ) → Bool) := by
    have hcard_tot : (Fintype.card (Fin ℓ → Fin (6 * ℓ) → Bool) : ℝ) =
        (64 : ℝ) ^ ℓ * (2 : ℝ) ^ ((ℓ - 1) * (6 * ℓ)) := by
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]
      push_cast
      rw [show (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num, ← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      calc 6 * ℓ * ℓ = (1 + (ℓ - 1)) * (6 * ℓ) := by
            rw [show 1 + (ℓ - 1) = ℓ by omega]; ring
        _ = 6 * ℓ + (ℓ - 1) * (6 * ℓ) := by ring
    have hbase_lt : (2 : ℝ) * (46656 / 3125 : ℝ) < 64 := by norm_num
    have hpow_lt : ((2 : ℝ) * (46656 / 3125 : ℝ)) ^ ℓ < (64 : ℝ) ^ ℓ :=
      pow_lt_pow_left₀ hbase_lt (by positivity) (by omega)
    have hltR : (Bad.card : ℝ) < (Fintype.card (Fin ℓ → Fin (6 * ℓ) → Bool) : ℝ) := by
      rw [hcard_tot]
      calc (Bad.card : ℝ) ≤ (2 : ℝ) ^ ℓ * (46656 / 3125 : ℝ) ^ ℓ * (2 : ℝ) ^ ((ℓ - 1) * (6 * ℓ)) := hBad_card
        _ = ((2 : ℝ) * (46656 / 3125 : ℝ)) ^ ℓ * (2 : ℝ) ^ ((ℓ - 1) * (6 * ℓ)) := by rw [mul_pow]
        _ < (64 : ℝ) ^ ℓ * (2 : ℝ) ^ ((ℓ - 1) * (6 * ℓ)) :=
            mul_lt_mul_of_pos_right hpow_lt (by positivity)
    exact_mod_cast hltR
  have hex : ∃ M : Fin ℓ → Fin (6 * ℓ) → Bool, M ∉ Bad := by
    by_contra hall; push Not at hall
    have heq : Bad = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    rw [heq, Finset.card_univ] at hBad_lt
    exact lt_irrefl _ hBad_lt
  obtain ⟨M, hM⟩ := hex
  refine ⟨M, fun u hu => ?_⟩
  by_contra hle
  exact hM (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu, Nat.le_of_not_lt hle⟩)

private theorem syndrome_fiber_char_sum {ℓ L : ℕ} (M : Fin ℓ → Fin L → Bool)
    (hM : ∀ u : Fin ℓ → Bool, u ≠ (fun _ => false) → ℓ < boolWt (gf2VecMat M u))
    (hℓL : ℓ ≤ L) (s : Fin ℓ → Bool) (v : Fin L → Bool) (hv : boolWt v ≤ ℓ) :
    (∑ x ∈ Finset.univ.filter (fun x : Fin L → Bool => gf2MatVec M x = s), boolChar v x) =
      if v = (fun _ => false) then (2 : ℝ) ^ (L - ℓ) else 0 := by
  classical
  have hind : ∀ x : Fin L → Bool,
      (if gf2MatVec M x = s then (1 : ℝ) else 0) =
        ((2 : ℝ) ^ ℓ)⁻¹ * ∑ u : Fin ℓ → Bool, boolChar u (fun r => xor (gf2MatVec M x r) (s r)) := fun x => by
    have hsum : (∑ u : Fin ℓ → Bool, boolChar u (fun r => xor (gf2MatVec M x r) (s r))) =
        if (fun r => xor (gf2MatVec M x r) (s r)) = (fun _ => false) then (2 : ℝ) ^ ℓ else 0 := by
      have hcomm : ∀ u : Fin ℓ → Bool,
          boolChar u (fun r => xor (gf2MatVec M x r) (s r)) =
            boolChar (fun r => xor (gf2MatVec M x r) (s r)) u := fun u => by
        dsimp only [boolChar]; exact Finset.prod_congr rfl fun r _ => by rw [Bool.and_comm]
      simp_rw [hcomm]; exact sum_boolChar_eq _
    rw [hsum]
    have hiff : ((fun r => xor (gf2MatVec M x r) (s r)) = fun _ => false) ↔ gf2MatVec M x = s := by
      constructor
      · intro h; funext r
        have := congrFun h r
        cases h1 : gf2MatVec M x r <;> cases h2 : s r <;> simp_all
      · intro h; subst h; funext r; simp
    by_cases he : gf2MatVec M x = s
    · rw [ite_t he, ite_t (hiff.mpr he), inv_mul_cancel₀ (by positivity)]
    · rw [ite_f he, ite_f (mt hiff.mp he), mul_zero]
  have h1 : (∑ x ∈ Finset.univ.filter (fun x : Fin L → Bool => gf2MatVec M x = s), boolChar v x) =
      ((2 : ℝ) ^ ℓ)⁻¹ * ∑ u : Fin ℓ → Bool, boolChar u s *
        ∑ x : Fin L → Bool, boolChar (fun c => xor (gf2VecMat M u c) (v c)) x := by
    rw [Finset.sum_filter]
    have hrew : ∀ x : Fin L → Bool,
        (if gf2MatVec M x = s then boolChar v x else 0) =
          ((2 : ℝ) ^ ℓ)⁻¹ * ∑ u : Fin ℓ → Bool,
            boolChar u s * boolChar (fun c => xor (gf2VecMat M u c) (v c)) x := fun x => by
      have hite : (if gf2MatVec M x = s then boolChar v x else 0) =
          (if gf2MatVec M x = s then (1 : ℝ) else 0) * boolChar v x := by split_ifs <;> ring
      rw [hite, hind x, mul_assoc, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun u _ => ?_
      rw [boolChar_mul_xor_right, boolChar_transpose, boolChar_mul_xor_left]; ring
    rw [Finset.sum_congr rfl fun x _ => hrew x, ← Finset.mul_sum, Finset.sum_comm]
    congr 1; refine Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
  rw [h1]
  have hterm : ∀ u : Fin ℓ → Bool,
      boolChar u s * (∑ x : Fin L → Bool, boolChar (fun c => xor (gf2VecMat M u c) (v c)) x) =
        if u = (fun _ => false) ∧ v = (fun _ => false) then (2 : ℝ) ^ L else 0 := fun u => by
    rw [sum_boolChar_eq]
    by_cases hu : u = fun _ => false
    · subst hu
      have hzero : gf2VecMat M (fun _ => false) = fun _ => false := by
        funext c; dsimp only [gf2VecMat, boolDotBit]; simp
      have hxor : (fun c => xor (gf2VecMat M (fun _ => false) c) (v c)) = v := by
        funext c; rw [hzero]; simp
      have hcu : boolChar (fun _ : Fin ℓ => false) s = 1 := by
        dsimp only [boolChar]; simp
      rw [hxor, hcu, one_mul]
      by_cases hv0 : v = fun _ => false
      · rw [ite_t hv0, ite_t ⟨rfl, hv0⟩]
      · rw [ite_f hv0, ite_f fun h => hv0 h.2]
    · have hne : (fun c => xor (gf2VecMat M u c) (v c)) ≠ fun _ => false := fun heq => by
        have hv_eq : gf2VecMat M u = v := funext fun c => by
          have := congrFun heq c
          cases h1 : gf2VecMat M u c <;> cases h2 : v c <;> simp_all
        have hgt := hM u hu
        rw [hv_eq] at hgt; omega
      rw [ite_f hne, mul_zero, ite_f fun h => hu h.1]
  rw [Finset.sum_congr rfl fun u _ => hterm u]
  by_cases hv0 : v = fun _ => false
  · rw [ite_t hv0]
    have hcon : ∀ u : Fin ℓ → Bool,
        (if u = (fun _ => false) ∧ v = (fun _ => false) then (2 : ℝ) ^ L else 0) =
          if u = (fun _ => false) then (2 : ℝ) ^ L else 0 := fun u => by
      by_cases hu : u = fun _ => false
      · rw [ite_t ⟨hu, hv0⟩, ite_t hu]
      · rw [ite_f fun h => hu h.1, ite_f hu]
    rw [Finset.sum_congr rfl fun u _ => hcon u, Finset.sum_ite_eq' Finset.univ (fun _ => false),
      ite_t (Finset.mem_univ _)]
    have hpow : (2 : ℝ) ^ L = (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (L - ℓ) := by
      rw [← pow_add, Nat.add_sub_of_le hℓL]
    rw [hpow, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  · rw [ite_f hv0]
    have h0 : ∀ u : Fin ℓ → Bool,
        (if u = (fun _ => false) ∧ v = (fun _ => false) then (2 : ℝ) ^ L else 0) = 0 := fun u =>
      ite_f fun h => hv0 h.2
    rw [Finset.sum_congr rfl fun u _ => h0 u, Finset.sum_const_zero, mul_zero]

private theorem syndrome_fiber_card {ℓ L : ℕ} (M : Fin ℓ → Fin L → Bool)
    (hM : ∀ u : Fin ℓ → Bool, u ≠ (fun _ => false) → ℓ < boolWt (gf2VecMat M u))
    (hℓL : ℓ ≤ L) (s : Fin ℓ → Bool) :
    ((Finset.univ.filter fun x : Fin L → Bool => gf2MatVec M x = s).card : ℝ) = (2 : ℝ) ^ (L - ℓ) := by
  have h := syndrome_fiber_char_sum M hM hℓL s (fun _ => false) (by simp [boolWt])
  rw [ite_t rfl] at h
  have h1 : ∀ x : Fin L → Bool, boolChar (fun _ => false) x = 1 := fun _ => by
    dsimp only [boolChar]; simp
  rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact h

private theorem syndrome_fiber_poly_avg {ℓ L : ℕ} (M : Fin ℓ → Fin L → Bool)
    (hM : ∀ u : Fin ℓ → Bool, u ≠ (fun _ => false) → ℓ < boolWt (gf2VecMat M u))
    (hℓL : ℓ ≤ L) (s : Fin ℓ → Bool) (P : MvPolynomial (Fin L) ℝ) (hP : P.totalDegree ≤ ℓ) :
    ((2 : ℝ) ^ (L - ℓ))⁻¹ *
      (∑ x ∈ Finset.univ.filter (fun x : Fin L → Bool => gf2MatVec M x = s),
        MvPolynomial.eval (boolToReal x) P) =
    ((2 : ℝ) ^ L)⁻¹ * ∑ x : Fin L → Bool, MvPolynomial.eval (boolToReal x) P := by
  classical
  let Fib := Finset.univ.filter fun x : Fin L → Bool => gf2MatVec M x = s
  have hmono : ∀ T : Finset (Fin L), T.card ≤ ℓ →
      ((2 : ℝ) ^ (L - ℓ))⁻¹ * (∑ x ∈ Fib, ∏ j ∈ T, boolToReal x j) =
        ((2 : ℝ) ^ L)⁻¹ * ∑ x : Fin L → Bool, ∏ j ∈ T, boolToReal x j := fun T hT => by
    have hexp : ∀ x : Fin L → Bool,
        (∏ j ∈ T, boolToReal x j) =
          ((2 : ℝ) ^ T.card)⁻¹ * ∑ U ∈ T.powerset, (-1 : ℝ) ^ U.card *
            boolChar (fun j => decide (j ∈ U)) x := fun x => by
      have hbit : ∀ j ∈ T, boolToReal x j = (1 - (if x j then (-1 : ℝ) else 1)) / 2 := fun j _ => by
        dsimp only [boolToReal]; cases x j <;> norm_num
      rw [Finset.prod_congr rfl hbit, Finset.prod_div_distrib, Finset.prod_const, div_eq_inv_mul]
      congr 1
      have hsub : (∏ j ∈ T, (1 - (if x j then (-1 : ℝ) else 1))) =
          ∏ j ∈ T, (-(if x j then (-1 : ℝ) else 1) + 1) :=
        Finset.prod_congr rfl fun j _ => by ring
      rw [hsub, Finset.prod_add]
      refine Finset.sum_congr rfl fun U hU => ?_
      rw [Finset.prod_const_one, mul_one, Finset.prod_neg]
      congr 1
      dsimp only [boolChar]
      rw [← Finset.prod_subset (Finset.subset_univ U) fun j _ hj => by simp [hj]]
      refine Finset.prod_congr rfl fun j hj => by simp [hj]
    have hFib : ∑ x ∈ Fib, ∏ j ∈ T, boolToReal x j = ((2 : ℝ) ^ T.card)⁻¹ * (2 : ℝ) ^ (L - ℓ) := by
      simp_rw [hexp, ← Finset.mul_sum, Finset.sum_comm (s := Fib)]
      congr 1
      have hinner : ∀ U ∈ T.powerset,
          (∑ x ∈ Fib, (-1 : ℝ) ^ U.card * boolChar (fun j => decide (j ∈ U)) x) =
            if U = ∅ then (2 : ℝ) ^ (L - ℓ) else 0 := fun U hU => by
        rw [← Finset.mul_sum]
        have hwtU : boolWt (fun j : Fin L => decide (j ∈ U)) = U.card := by
          dsimp only [boolWt]; congr 1; ext j; simp
        rw [syndrome_fiber_char_sum M hM hℓL s _
          (hwtU.le.trans ((Finset.card_le_card (Finset.mem_powerset.mp hU)).trans hT))]
        have hiff : ((fun j : Fin L => decide (j ∈ U)) = fun _ => false) ↔ U = ∅ := by
          constructor
          · intro h; ext j; simp only [Finset.notMem_empty, iff_false]
            have := congrFun h j; simpa using this
          · intro h; subst h; funext j; simp
        by_cases hUe : U = ∅
        · rw [ite_t (hiff.mpr hUe), ite_t hUe, hUe]; simp
        · rw [ite_f (mt hiff.mp hUe), ite_f hUe, mul_zero]
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' T.powerset ∅,
        ite_t (Finset.mem_powerset.mpr (Finset.empty_subset T))]
    have hAll : ∑ x : Fin L → Bool, ∏ j ∈ T, boolToReal x j = ((2 : ℝ) ^ T.card)⁻¹ * (2 : ℝ) ^ L := by
      simp_rw [hexp, ← Finset.mul_sum, Finset.sum_comm (s := Finset.univ)]
      congr 1
      have hinner : ∀ U ∈ T.powerset,
          (∑ x : Fin L → Bool, (-1 : ℝ) ^ U.card * boolChar (fun j => decide (j ∈ U)) x) =
            if U = ∅ then (2 : ℝ) ^ L else 0 := fun U _ => by
        rw [← Finset.mul_sum, sum_boolChar_eq]
        have hiff : ((fun j : Fin L => decide (j ∈ U)) = fun _ => false) ↔ U = ∅ := by
          constructor
          · intro h; ext j; simp only [Finset.notMem_empty, iff_false]
            have := congrFun h j; simpa using this
          · intro h; subst h; funext j; simp
        by_cases hUe : U = ∅
        · rw [ite_t (hiff.mpr hUe), ite_t hUe, hUe]; simp
        · rw [ite_f (mt hiff.mp hUe), ite_f hUe, mul_zero]
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' T.powerset ∅,
        ite_t (Finset.mem_powerset.mpr (Finset.empty_subset T))]
    rw [hFib, hAll]
    have hA : ((2 : ℝ) ^ (L - ℓ))⁻¹ * (((2 : ℝ) ^ T.card)⁻¹ * (2 : ℝ) ^ (L - ℓ)) = ((2 : ℝ) ^ T.card)⁻¹ := by
      rw [mul_left_comm, inv_mul_cancel₀ (by positivity), mul_one]
    have hB : ((2 : ℝ) ^ L)⁻¹ * (((2 : ℝ) ^ T.card)⁻¹ * (2 : ℝ) ^ L) = ((2 : ℝ) ^ T.card)⁻¹ := by
      rw [mul_left_comm, inv_mul_cancel₀ (by positivity), mul_one]
    rw [hA, hB]
  -- Expand `P` into monomials; on `{0, 1}^L`, `(x_j)^{m j} = x_j` for `m j ≥ 1`:
  have hPeval : ∀ x : Fin L → Bool, MvPolynomial.eval (boolToReal x) P =
      ∑ m ∈ P.support, P.coeff m * ∏ j ∈ m.support, boolToReal x j := fun x => by
    rw [MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    rw [← Finset.prod_subset (Finset.subset_univ m.support) fun j _ hj => by
      rw [Finsupp.notMem_support_iff.mp hj, pow_zero]]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hpos : 1 ≤ m j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
    dsimp only [boolToReal]; cases x j <;> simp [zero_pow (by omega : m j ≠ 0)]
  simp_rw [hPeval]
  rw [Finset.sum_comm (s := Fib), Finset.sum_comm (s := Finset.univ), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, mul_left_comm, mul_left_comm ((2 : ℝ) ^ L)⁻¹]
  congr 1
  have hm_card : m.support.card ≤ ℓ := by
    calc m.support.card = ∑ _j ∈ m.support, 1 := by simp
      _ ≤ ∑ j ∈ m.support, m j := Finset.sum_le_sum fun j hj => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
      _ = m.sum (fun _ k => k) := rfl
      _ ≤ P.totalDegree := MvPolynomial.le_totalDegree hm
      _ ≤ ℓ := hP
  exact hmono m.support hm_card

/-- **Lemma 3.7 of Sherstov–Wu (Sherstov's encoding map):** for every integer `n ≥ 1` with
`ℓ = ceilLog2 (n + 1)` and `L = 6 * ℓ`, there exists a surjection
`g : (Fin L → Bool) → Option (Fin n)` (encoding `{0ⁿ, e₁, ..., eₙ}` via `none ↦ 0ⁿ`,
`some i ↦ eᵢ`) such that every fiber `g⁻¹(y)` is nonempty, `|g⁻¹(some i)| = 2^(5 ℓ)`,
`|g⁻¹(none)| = (2^ℓ - n) * 2^(5 ℓ)`, and for every polynomial `P : MvPolynomial (Fin L) ℝ` of
total degree at most `ℓ`, the fiber average of `P` over `g⁻¹(y)` equals the uniform average
of `P` over `{0, 1}^L`. -/
theorem sherstov_encoding_lemma {n : ℕ} (hn : 1 ≤ n) :
    let ℓ := ceilLog2 (n + 1)
    let L := 6 * ℓ
    ∃ g : (Fin L → Bool) → Option (Fin n),
      (∀ i : Fin n, ((Finset.univ.filter fun x => g x = some i).card : ℝ) = (2 : ℝ) ^ (5 * ℓ)) ∧
      ((Finset.univ.filter fun x => g x = none).card : ℝ) = ((2 ^ ℓ - n : ℕ) : ℝ) * (2 : ℝ) ^ (5 * ℓ) ∧
      (∀ y : Option (Fin n), (Finset.univ.filter fun x => g x = y).Nonempty) ∧
      ∀ (y : Option (Fin n)) (P : MvPolynomial (Fin L) ℝ), P.totalDegree ≤ ℓ →
        (((Finset.univ.filter fun x => g x = y).card : ℝ)⁻¹ *
          ∑ x ∈ Finset.univ.filter fun x => g x = y, MvPolynomial.eval (boolToReal x) P) =
        ((2 : ℝ) ^ L)⁻¹ * ∑ x : Fin L → Bool, MvPolynomial.eval (boolToReal x) P := by
  classical
  let ℓ := ceilLog2 (n + 1)
  let L := 6 * ℓ
  have hℓ : 1 ≤ ℓ := ceilLog2_succ_pos hn
  have h2ℓ : n + 1 ≤ 2 ^ ℓ := succ_le_two_pow_ceilLog2 n
  obtain ⟨M, hM⟩ := exists_gf2_high_dual_dist_matrix hℓ
  have hcardSyn : Fintype.card (Fin ℓ → Bool) = 2 ^ ℓ := by simp
  let eSyn : (Fin ℓ → Bool) ≃ Fin (2 ^ ℓ) := Fintype.equivFinOfCardEq hcardSyn
  let labelOfSyn (s : Fin ℓ → Bool) : Option (Fin n) :=
    if h : (eSyn s).val < n then some ⟨(eSyn s).val, h⟩ else none
  let g (x : Fin L → Bool) : Option (Fin n) := labelOfSyn (gf2MatVec M x)
  have hLsub : L - ℓ = 5 * ℓ := by dsimp only [L]; omega
  have hfib_some : ∀ i : Fin n,
      (Finset.univ.filter fun x : Fin L → Bool => g x = some i) =
        Finset.univ.filter fun x : Fin L → Bool => gf2MatVec M x = eSyn.symm ⟨i.val, by omega⟩ := fun i => by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, g, labelOfSyn]
    constructor
    · intro h; split_ifs at h with hlt
      · have hi : (eSyn (gf2MatVec M x)).val = i.val := by
          have := Option.some.inj h; exact congrArg Fin.val this
        exact eSyn.injective (Fin.ext (by simpa using hi))
    · intro h; rw [h, Equiv.apply_symm_apply]; simp [i.isLt]
  let hNoneSyns : Finset (Fin ℓ → Bool) := Finset.univ.filter fun s => n ≤ (eSyn s).val
  have hNoneSyns_card : hNoneSyns.card = 2 ^ ℓ - n := by
    have hbij : hNoneSyns.card = ((Finset.univ : Finset (Fin (2 ^ ℓ))).filter fun k => n ≤ k.val).card :=
      Finset.card_bij (fun s _ => eSyn s)
        (fun s hs => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩)
        (fun _ _ _ _ h => eSyn.injective h)
        (fun k hk => ⟨eSyn.symm k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa using (Finset.mem_filter.mp hk).2⟩, Equiv.apply_symm_apply _ _⟩)
    rw [hbij]
    have hcomp : ((Finset.univ : Finset (Fin (2 ^ ℓ))).filter fun k => n ≤ k.val).card +
        ((Finset.univ : Finset (Fin (2 ^ ℓ))).filter fun k => ¬ n ≤ k.val).card = 2 ^ ℓ := by
      rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
    have hlt_card : ((Finset.univ : Finset (Fin (2 ^ ℓ))).filter fun k => ¬ n ≤ k.val).card = n := by
      have hb : ((Finset.univ : Finset (Fin (2 ^ ℓ))).filter fun k => ¬ n ≤ k.val).card =
          (Finset.range n).card :=
        Finset.card_bij (fun k _ => k.val)
          (fun k hk => Finset.mem_range.mpr (Nat.lt_of_not_ge (Finset.mem_filter.mp hk).2))
          (fun _ _ _ _ h => Fin.ext h)
          (fun m hm => ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) (by omega)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.not_le.mpr (Finset.mem_range.mp hm)⟩, rfl⟩)
      rw [hb, Finset.card_range]
    omega
  have hfib_none : (Finset.univ.filter fun x : Fin L → Bool => g x = none) =
      hNoneSyns.biUnion fun s => Finset.univ.filter fun x : Fin L → Bool => gf2MatVec M x = s := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, g, labelOfSyn, hNoneSyns]
    constructor
    · intro h
      have hge : n ≤ (eSyn (gf2MatVec M x)).val := by
        by_contra hlt; push Not at hlt; simp [hlt] at h
      exact ⟨gf2MatVec M x, hge, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      simp [Nat.not_lt.mpr hs]
  have hfib_disj : Set.PairwiseDisjoint (hNoneSyns : Set (Fin ℓ → Bool))
      (fun s => Finset.univ.filter fun x : Fin L → Bool => gf2MatVec M x = s) := fun s₁ _ s₂ _ hne =>
    Finset.disjoint_left.mpr fun x h1 h2 =>
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hcard_some : ∀ i : Fin n,
      ((Finset.univ.filter fun x => g x = some i).card : ℝ) = (2 : ℝ) ^ (5 * ℓ) := fun i => by
    rw [hfib_some i, syndrome_fiber_card M hM (by omega) _, hLsub]
  have hcard_none : ((Finset.univ.filter fun x => g x = none).card : ℝ) =
      ((2 ^ ℓ - n : ℕ) : ℝ) * (2 : ℝ) ^ (5 * ℓ) := by
    rw [hfib_none, Finset.card_biUnion hfib_disj, Nat.cast_sum]
    have hcon : ∀ s ∈ hNoneSyns,
        ((Finset.univ.filter fun x : Fin L → Bool => gf2MatVec M x = s).card : ℝ) = (2 : ℝ) ^ (5 * ℓ) := fun s _ => by
      rw [syndrome_fiber_card M hM (by omega) s, hLsub]
    rw [Finset.sum_congr rfl hcon, Finset.sum_const, nsmul_eq_mul, hNoneSyns_card]
  refine ⟨g, hcard_some, hcard_none, fun y => ?_, fun y P hP => ?_⟩
  · refine Finset.card_pos.mp ?_
    cases y with
    | none =>
        have hpos : (0 : ℝ) < ((Finset.univ.filter fun x => g x = none).card : ℝ) := by
          rw [hcard_none]; exact mul_pos (by exact_mod_cast (by omega : 0 < 2 ^ ℓ - n)) (by positivity)
        exact_mod_cast hpos
    | some i =>
        have hpos : (0 : ℝ) < ((Finset.univ.filter fun x => g x = some i).card : ℝ) := by
          rw [hcard_some i]; positivity
        exact_mod_cast hpos
  · cases y with
    | some i =>
        rw [hcard_some i, hfib_some i, ← hLsub]
        exact syndrome_fiber_poly_avg M hM (by omega) _ P hP
    | none =>
        rw [hcard_none, hfib_none, Finset.sum_biUnion hfib_disj]
        have hterm : ∀ s ∈ hNoneSyns,
            (∑ x ∈ Finset.univ.filter fun x : Fin L → Bool => gf2MatVec M x = s,
              MvPolynomial.eval (boolToReal x) P) =
            (2 : ℝ) ^ (5 * ℓ) *
              (((2 : ℝ) ^ L)⁻¹ * ∑ x : Fin L → Bool, MvPolynomial.eval (boolToReal x) P) := fun s _ => by
          have havg := syndrome_fiber_poly_avg M hM (by omega) s P hP
          rw [hLsub] at havg
          have := congrArg (fun z => (2 : ℝ) ^ (5 * ℓ) * z) havg
          rwa [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at this
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hNoneSyns_card]
        have hne : (((2 ^ ℓ - n : ℕ) : ℝ)) ≠ 0 := by exact_mod_cast (by omega : 2 ^ ℓ - n ≠ 0)
        have h2ne : (2 : ℝ) ^ (5 * ℓ) ≠ 0 := by positivity
        field_simp [hne, h2ne]; dsimp only [L]; ring

/-- Basis-vector representation `optToBasis (none) = 0ⁿ`, `optToBasis (some i) = eᵢ`. -/
def optToBasis {n : ℕ} (y : Option (Fin n)) (i : Fin n) : ℝ :=
  match y with
  | none => 0
  | some j => if i = j then 1 else 0

/-- **Lemma 3.8 of Sherstov–Wu (tensor degree compression):** if `g : (Fin L → Bool) → Option (Fin n)`
matches all degree-`≤ ℓ` expectations across its fibers, then for any `θ ≥ 1` and any polynomial
`P : MvPolynomial (Fin θ × Fin L) ℝ`, the fiber-product average
`y ↦ avg_{∏_t g⁻¹(y t)} P` agrees on `Fin θ → Option (Fin n)` with a polynomial
`Q : MvPolynomial (Fin θ × Fin n) ℝ` (in `optToBasis (y t)`) of total degree at most
`P.totalDegree / (ℓ + 1)`. -/
theorem sherstov_encoding_tensor {n ℓ L θ : ℕ} (g : (Fin L → Bool) → Option (Fin n))
    (_hg_ne : ∀ y : Option (Fin n), (Finset.univ.filter fun x => g x = y).Nonempty)
    (hg_avg : ∀ (y : Option (Fin n)) (P : MvPolynomial (Fin L) ℝ), P.totalDegree ≤ ℓ →
      (((Finset.univ.filter fun x => g x = y).card : ℝ)⁻¹ *
        ∑ x ∈ Finset.univ.filter fun x => g x = y, MvPolynomial.eval (boolToReal x) P) =
      ((2 : ℝ) ^ L)⁻¹ * ∑ x : Fin L → Bool, MvPolynomial.eval (boolToReal x) P)
    (P : MvPolynomial (Fin θ × Fin L) ℝ) :
    ∃ Q : MvPolynomial (Fin θ × Fin n) ℝ,
      Q.totalDegree ≤ P.totalDegree / (ℓ + 1) ∧
      ∀ y : Fin θ → Option (Fin n),
        let FibY : Finset (Fin θ → Fin L → Bool) :=
          Fintype.piFinset fun t => Finset.univ.filter fun x => g x = y t
        ((FibY.card : ℝ)⁻¹ *
          ∑ X ∈ FibY, MvPolynomial.eval (fun p : Fin θ × Fin L => boolToReal (X p.1) p.2) P) =
        MvPolynomial.eval (fun p : Fin θ × Fin n => optToBasis (y p.1) p.2) Q := by
  classical
  let avg1 (f : (Fin L → Bool) → ℝ) (y : Option (Fin n)) : ℝ :=
    ((Finset.univ.filter fun x => g x = y).card : ℝ)⁻¹ *
      ∑ x ∈ Finset.univ.filter fun x => g x = y, f x
  -- For any `f : (Fin L → Bool) → ℝ`, `avg1 f` is a degree-`≤ 1` polynomial in `optToBasis y`:
  let linPoly (t : Fin θ) (f : (Fin L → Bool) → ℝ) : MvPolynomial (Fin θ × Fin n) ℝ :=
    MvPolynomial.C (avg1 f none) * (1 - ∑ i : Fin n, MvPolynomial.X (t, i)) +
      ∑ i : Fin n, MvPolynomial.C (avg1 f (some i)) * MvPolynomial.X (t, i)
  have hlin_eval : ∀ (t : Fin θ) (f : (Fin L → Bool) → ℝ) (y : Fin θ → Option (Fin n)),
      MvPolynomial.eval (fun p : Fin θ × Fin n => optToBasis (y p.1) p.2) (linPoly t f) =
        avg1 f (y t) := fun t f y => by
    dsimp only [linPoly]
    rw [map_add, map_mul, map_sub, map_one, map_sum, map_sum, MvPolynomial.eval_C]
    cases hy : y t with
    | none =>
        have h0 : ∀ i : Fin n, MvPolynomial.eval (fun p => optToBasis (y p.1) p.2)
            (MvPolynomial.X (t, i)) = 0 := fun i => by rw [MvPolynomial.eval_X, hy]; rfl
        have h1 : ∀ i : Fin n, MvPolynomial.eval (fun p => optToBasis (y p.1) p.2)
            (MvPolynomial.C (avg1 f (some i)) * MvPolynomial.X (t, i)) = 0 := fun i => by
          rw [map_mul, h0 i, mul_zero]
        rw [Finset.sum_congr rfl fun i _ => h0 i, Finset.sum_congr rfl fun i _ => h1 i]
        simp
    | some j =>
        have hx : ∀ i : Fin n, MvPolynomial.eval (fun p => optToBasis (y p.1) p.2)
            (MvPolynomial.X (t, i)) = if i = j then 1 else 0 := fun i => by
          rw [MvPolynomial.eval_X, hy]; rfl
        have hsum1 : (∑ i : Fin n, MvPolynomial.eval (fun p => optToBasis (y p.1) p.2)
            (MvPolynomial.X (t, i))) = 1 := by
          rw [Finset.sum_congr rfl fun i _ => hx i, Finset.sum_ite_eq' Finset.univ j,
            ite_t (Finset.mem_univ j)]
        have hsum2 : (∑ i : Fin n, MvPolynomial.eval (fun p => optToBasis (y p.1) p.2)
            (MvPolynomial.C (avg1 f (some i)) * MvPolynomial.X (t, i))) = avg1 f (some j) := by
          have hc : ∀ i : Fin n, MvPolynomial.eval (fun p => optToBasis (y p.1) p.2)
              (MvPolynomial.C (avg1 f (some i)) * MvPolynomial.X (t, i)) =
              if i = j then avg1 f (some i) else 0 := fun i => by
            rw [map_mul, MvPolynomial.eval_C, hx i]; split_ifs <;> ring
          rw [Finset.sum_congr rfl fun i _ => hc i, Finset.sum_ite_eq' Finset.univ j,
            ite_t (Finset.mem_univ j)]
        rw [hsum1, hsum2]; ring
  have hlin_deg : ∀ (t : Fin θ) (f : (Fin L → Bool) → ℝ), (linPoly t f).totalDegree ≤ 1 := fun t f => by
    dsimp only [linPoly]
    have hsumX : ∀ s : Finset (Fin n),
        (∑ i ∈ s, (MvPolynomial.X (t, i) : MvPolynomial (Fin θ × Fin n) ℝ)).totalDegree ≤ 1 := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
          rw [Finset.sum_insert ha]
          exact (MvPolynomial.totalDegree_add _ _).trans
            (max_le (MvPolynomial.totalDegree_X (R := ℝ) (t, a)).le ih)
    have hsumCX : ∀ s : Finset (Fin n),
        (∑ i ∈ s, MvPolynomial.C (avg1 f (some i)) * MvPolynomial.X (t, i)).totalDegree ≤ 1 := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
          rw [Finset.sum_insert ha]
          refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ih)
          refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [MvPolynomial.totalDegree_C, zero_add]
          exact (MvPolynomial.totalDegree_X (R := ℝ) (t, a)).le
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (hsumCX Finset.univ))
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (MvPolynomial.totalDegree_sub _ _).trans
      (max_le (by rw [MvPolynomial.totalDegree_one]; omega) (hsumX Finset.univ))
  -- Build the compressed polynomial `Q` term-by-term over `m ∈ P.support`:
  let mBlock (m : (Fin θ × Fin L) →₀ ℕ) (t : Fin θ) : MvPolynomial (Fin L) ℝ :=
    ∏ j : Fin L, MvPolynomial.X j ^ m (t, j)
  let mDeg (m : (Fin θ × Fin L) →₀ ℕ) (t : Fin θ) : ℕ := ∑ j : Fin L, m (t, j)
  have hmBlock_deg : ∀ m t, (mBlock m t).totalDegree ≤ mDeg m t := fun m t => by
    dsimp only [mBlock, mDeg]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    exact Finset.sum_le_sum fun j _ => (MvPolynomial.totalDegree_pow _ _).trans (by
      have := (MvPolynomial.totalDegree_X (R := ℝ) j).le
      exact (Nat.mul_le_mul_left (m (t, j)) this).trans (by simp))
  let blockQ (m : (Fin θ × Fin L) →₀ ℕ) (t : Fin θ) : MvPolynomial (Fin θ × Fin n) ℝ :=
    if mDeg m t ≤ ℓ then
      MvPolynomial.C (((2 : ℝ) ^ L)⁻¹ * ∑ x : Fin L → Bool, MvPolynomial.eval (boolToReal x) (mBlock m t))
    else
      linPoly t (fun x => MvPolynomial.eval (boolToReal x) (mBlock m t))
  let Q : MvPolynomial (Fin θ × Fin n) ℝ :=
    ∑ m ∈ P.support, MvPolynomial.C (P.coeff m) * ∏ t : Fin θ, blockQ m t
  refine ⟨Q, ?_, fun y => ?_⟩
  · -- Degree bound `Q.totalDegree ≤ P.totalDegree / (ℓ + 1)`:
    have hgen : ∀ s : Finset ((Fin θ × Fin L) →₀ ℕ),
        (∀ m ∈ s, m.sum (fun _ k => k) ≤ P.totalDegree) →
        (∑ m ∈ s, MvPolynomial.C (P.coeff m) * ∏ t : Fin θ, blockQ m t).totalDegree ≤
          P.totalDegree / (ℓ + 1) := fun s hs => by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert m s hm ih =>
          rw [Finset.sum_insert hm]
          refine (MvPolynomial.totalDegree_add _ _).trans
            (max_le ?_ (ih fun m' hm' => hs m' (Finset.mem_insert_of_mem hm')))
          refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [MvPolynomial.totalDegree_C, zero_add]
          refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
          have hhi_sum : (∑ t : Fin θ, (blockQ m t).totalDegree) ≤
              (Finset.univ.filter fun t : Fin θ => ℓ + 1 ≤ mDeg m t).card := by
            rw [Finset.card_eq_sum_ones, Finset.sum_filter]
            refine Finset.sum_le_sum fun t _ => ?_
            dsimp only [blockQ]
            by_cases hle : mDeg m t ≤ ℓ
            · rw [ite_t hle, ite_f (by omega), MvPolynomial.totalDegree_C]
            · rw [ite_f hle, ite_t (by omega)]; exact hlin_deg t _
          have hcount : (Finset.univ.filter fun t : Fin θ => ℓ + 1 ≤ mDeg m t).card * (ℓ + 1) ≤
              P.totalDegree := by
            calc (Finset.univ.filter fun t : Fin θ => ℓ + 1 ≤ mDeg m t).card * (ℓ + 1)
                = ∑ _t ∈ Finset.univ.filter (fun t : Fin θ => ℓ + 1 ≤ mDeg m t), (ℓ + 1) := by simp
              _ ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin θ => ℓ + 1 ≤ mDeg m t), mDeg m t :=
                  Finset.sum_le_sum fun t ht => (Finset.mem_filter.mp ht).2
              _ ≤ ∑ t : Fin θ, mDeg m t := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
              _ = ∑ p : Fin θ × Fin L, m p := by dsimp only [mDeg]; exact (Fintype.sum_prod_type _).symm
              _ = m.sum (fun _ k => k) := (Finsupp.sum_fintype m (fun _ k => k) (fun _ => rfl)).symm
              _ ≤ P.totalDegree := hs m (Finset.mem_insert_self m s)
          exact hhi_sum.trans (Nat.le_div_iff_mul_le (Nat.succ_pos ℓ) |>.mpr hcount)
    exact hgen P.support fun m hm => MvPolynomial.le_totalDegree hm
  · -- Exact evaluation identity on `y : Fin θ → Option (Fin n)`:
    dsimp only
    let fibT (t : Fin θ) : Finset (Fin L → Bool) := Finset.univ.filter fun x => g x = y t
    let FibY : Finset (Fin θ → Fin L → Bool) := Fintype.piFinset fibT
    have hcard_eq : (FibY.card : ℝ) = ∏ t : Fin θ, ((fibT t).card : ℝ) := by
      dsimp only [FibY]; rw [Fintype.card_piFinset, Nat.cast_prod]
    have hprod_sum : ∀ (F : Fin θ → (Fin L → Bool) → ℝ),
        (∑ X ∈ FibY, ∏ t : Fin θ, F t (X t)) = ∏ t : Fin θ, ∑ x ∈ fibT t, F t x := fun F => by
      have h1 : (∑ X ∈ FibY, ∏ t : Fin θ, F t (X t)) =
          ∑ X : (t : Fin θ) → {x // x ∈ fibT t}, ∏ t : Fin θ, F t (X t).1 :=
        Finset.sum_bij (fun X hX t => ⟨X t, Fintype.mem_piFinset.mp hX t⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun X₁ _ X₂ _ h => funext fun t => congrArg Subtype.val (congrFun h t))
          (fun X _ => ⟨fun t => (X t).1, Fintype.mem_piFinset.mpr fun t => (X t).2,
            funext fun t => Subtype.eta _ _⟩)
          fun _ _ => rfl
      rw [h1, (Fintype.prod_sum (fun t (x : {x // x ∈ fibT t}) => F t x.1)).symm]
      exact Finset.prod_congr rfl fun t _ => Finset.sum_coe_sort (fibT t) (F t)
    have hP_eval : ∀ X : Fin θ → Fin L → Bool,
        MvPolynomial.eval (fun p : Fin θ × Fin L => boolToReal (X p.1) p.2) P =
          ∑ m ∈ P.support, P.coeff m * ∏ t : Fin θ, MvPolynomial.eval (boolToReal (X t)) (mBlock m t) := fun X => by
      rw [MvPolynomial.eval_eq']
      refine Finset.sum_congr rfl fun m _ => ?_
      congr 1
      rw [Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun t _ => ?_
      dsimp only [mBlock]; rw [map_prod]
      exact Finset.prod_congr rfl fun j _ => by rw [map_pow, MvPolynomial.eval_X]
    simp_rw [hP_eval]
    rw [Finset.sum_comm (s := FibY), Finset.mul_sum]
    dsimp only [Q]; rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.mul_sum, mul_left_comm, map_mul, MvPolynomial.eval_C, map_prod]
    congr 1
    rw [hcard_eq, ← Finset.prod_inv_distrib, hprod_sum (fun t x => MvPolynomial.eval (boolToReal x) (mBlock m t)),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ => ?_
    dsimp only [blockQ]
    by_cases hle : mDeg m t ≤ ℓ
    · rw [ite_t hle, MvPolynomial.eval_C]
      exact hg_avg (y t) (mBlock m t) ((hmBlock_deg m t).trans hle)
    · rw [ite_f hle, hlin_eval t _ y]

/-- Sum of basis vectors encoded by `y : Fin θ → Option (Fin n)`. -/
def sumOptBasis {n θ : ℕ} (y : Fin θ → Option (Fin n)) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun t : Fin θ => y t = some i).card

private theorem vecWeight_sumOptBasis_le {n θ : ℕ} (y : Fin θ → Option (Fin n)) :
    vecWeight (sumOptBasis y) ≤ θ := by
  classical
  dsimp only [vecWeight, sumOptBasis]
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin n)) : Set (Fin n))
      (fun i => Finset.univ.filter fun t : Fin θ => y t = some i) := fun i _ j _ hne =>
    Finset.disjoint_left.mpr fun t h1 h2 =>
      hne (Option.some.inj ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
  rw [← Finset.card_biUnion hdisj]
  exact (Finset.card_le_univ _).trans (by simp)

private theorem exists_optBasis_with_sum {n θ : ℕ} (v : Fin n → ℕ) (hv : vecWeight v ≤ θ) :
    (Finset.univ.filter fun y : Fin θ → Option (Fin n) => sumOptBasis y = v).Nonempty := by
  classical
  let pref (i : Fin n) : ℕ := ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val), v j
  let y0 (t : Fin θ) : Option (Fin n) :=
    if h : ∃ i : Fin n, pref i ≤ t.val ∧ t.val < pref i + v i then some h.choose else none
  have hdisj_int : ∀ i₁ i₂ : Fin n, i₁ ≠ i₂ →
      ∀ t : ℕ, ¬ (pref i₁ ≤ t ∧ t < pref i₁ + v i₁ ∧ pref i₂ ≤ t ∧ t < pref i₂ + v i₂) := by
    intro i₁ i₂ hne t ⟨h1a, h1b, h2a, h2b⟩
    have hlt_le : ∀ a b : Fin n, a.val < b.val → pref a + v a ≤ pref b := fun a b hab => by
      dsimp only [pref]
      have hsub : insert a (Finset.univ.filter fun j : Fin n => j.val < a.val) ⊆
          Finset.univ.filter fun j : Fin n => j.val < b.val := fun j hj => by
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hj').2 hab⟩
      have hnot : a ∉ Finset.univ.filter fun j : Fin n => j.val < a.val := by simp
      calc (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < a.val), v j) + v a
          = ∑ j ∈ insert a (Finset.univ.filter fun j : Fin n => j.val < a.val), v j := by
            rw [Finset.sum_insert hnot, add_comm]
        _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < b.val), v j :=
            Finset.sum_le_sum_of_subset hsub
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have := hlt_le i₁ i₂ hlt; omega
    · have := hlt_le i₂ i₁ hgt; omega
  refine ⟨y0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun i => ?_⟩⟩
  dsimp only [sumOptBasis]
  have hpref_le : pref i + v i ≤ θ := by
    have hsub : insert i (Finset.univ.filter fun j : Fin n => j.val < i.val) ⊆ Finset.univ :=
      Finset.subset_univ _
    have hnot : i ∉ Finset.univ.filter fun j : Fin n => j.val < i.val := by simp
    calc pref i + v i = ∑ j ∈ insert i (Finset.univ.filter fun j : Fin n => j.val < i.val), v j := by
          dsimp only [pref]; rw [Finset.sum_insert hnot, add_comm]
      _ ≤ vecWeight v := Finset.sum_le_sum_of_subset hsub
      _ ≤ θ := hv
  have hfilt_eq : (Finset.univ.filter fun t : Fin θ => y0 t = some i) =
      Finset.univ.filter fun t : Fin θ => pref i ≤ t.val ∧ t.val < pref i + v i := by
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, y0]
    constructor
    · intro h; split_ifs at h with hex
      · have hi := Option.some.inj h; rw [← hi]; exact hex.choose_spec
    · intro ht
      have hex : ∃ j : Fin n, pref j ≤ t.val ∧ t.val < pref j + v j := ⟨i, ht⟩
      simp only [hex, ↓reduceDIte]
      congr 1
      by_contra hne
      exact hdisj_int hex.choose i hne t ⟨hex.choose_spec.1, hex.choose_spec.2, ht.1, ht.2⟩
  rw [hfilt_eq]
  have hbij : (Finset.univ.filter fun t : Fin θ => pref i ≤ t.val ∧ t.val < pref i + v i).card =
      (Finset.range (v i)).card :=
    Finset.card_bij (fun t _ => t.val - pref i)
      (fun t ht => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp ht).2; omega))
      (fun a ha b hb h => Fin.ext (by
        have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega))
      (fun k hk => ⟨⟨pref i + k, by have := Finset.mem_range.mp hk; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          change pref i ≤ pref i + k ∧ pref i + k < pref i + v i
          have := Finset.mem_range.mp hk; omega⟩,
        by change pref i + k - pref i = k; omega⟩)
  rw [hbij, Finset.card_range]

/-- **Corollary 2.13 of Sherstov–Wu (symmetrization of basis-vector polynomials):**
for any polynomial `Q : MvPolynomial (Fin θ × Fin n) ℝ` and any `v : Fin n → ℕ` with
`vecWeight v ≤ θ`, the uniform average of `Q` over all `y : Fin θ → Option (Fin n)` satisfying
`sumOptBasis y = v` agrees with a polynomial `R : MvPolynomial (Fin n) ℝ` of total degree at most
`Q.totalDegree`. -/
theorem symmetrize_basis_poly {n θ : ℕ} (Q : MvPolynomial (Fin θ × Fin n) ℝ) :
    ∃ R : MvPolynomial (Fin n) ℝ,
      R.totalDegree ≤ Q.totalDegree ∧
      ∀ v : Fin n → ℕ, vecWeight v ≤ θ →
        let Yv : Finset (Fin θ → Option (Fin n)) := Finset.univ.filter fun y => sumOptBasis y = v
        ((Yv.card : ℝ)⁻¹ *
          ∑ y ∈ Yv, MvPolynomial.eval (fun p : Fin θ × Fin n => optToBasis (y p.1) p.2) Q) =
        MvPolynomial.eval (fun i => (v i : ℝ)) R := by
  classical
  -- Step 1: Falling-factorial univariate polynomial `X (X - 1) ... (X - (k - 1))` embedded at `i : Fin n`.
  let descPoly (i : Fin n) (k : ℕ) : MvPolynomial (Fin n) ℝ :=
    ∏ j ∈ Finset.range k, (MvPolynomial.X i - MvPolynomial.C (j : ℝ))
  have hdesc_eval : ∀ (i : Fin n) (k : ℕ) (v : Fin n → ℕ),
      MvPolynomial.eval (fun r => (v r : ℝ)) (descPoly i k) = ((v i).descFactorial k : ℝ) := fun i k v => by
    dsimp only [descPoly]
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Finset.prod_range_succ, map_mul, ih, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
          Nat.descFactorial_succ]
        by_cases hk : k ≤ v i
        · rw [Nat.cast_mul, Nat.cast_sub hk]; ring
        · have h0 : (v i).descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
          rw [h0]; simp
  have hdesc_deg : ∀ (i : Fin n) (k : ℕ), (descPoly i k).totalDegree ≤ k := fun i k => by
    dsimp only [descPoly]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc ∑ j ∈ Finset.range k, (MvPolynomial.X i - MvPolynomial.C (j : ℝ) : MvPolynomial (Fin n) ℝ).totalDegree
        ≤ ∑ _j ∈ Finset.range k, 1 := Finset.sum_le_sum fun j _ =>
          (MvPolynomial.totalDegree_sub _ _).trans
            (max_le (MvPolynomial.totalDegree_X (R := ℝ) i).le (by rw [MvPolynomial.totalDegree_C]; omega))
      _ = k := by simp
  -- Step 2: For any single monomial `m : (Fin θ × Fin n) →₀ ℕ`, its `optToBasis` evaluation is
  -- either identically `0` (if two distinct coordinates `i₁ ≠ i₂` share the same slot `t`) or
  -- `∏_{t ∈ T} optToBasis (y t) (idx t)` on a set `T ⊆ Fin θ` of size `k = |T| ≤ deg m`.
  let slotCoords (m : (Fin θ × Fin n) →₀ ℕ) (t : Fin θ) : Finset (Fin n) :=
    Finset.univ.filter fun i => 0 < m (t, i)
  let validMon (m : (Fin θ × Fin n) →₀ ℕ) : Prop :=
    ∀ t : Fin θ, (slotCoords m t).card ≤ 1
  let activeSlots (m : (Fin θ × Fin n) →₀ ℕ) : Finset (Fin θ) :=
    Finset.univ.filter fun t => (slotCoords m t).Nonempty
  let multOf (m : (Fin θ × Fin n) →₀ ℕ) (i : Fin n) : ℕ :=
    (Finset.univ.filter fun t : Fin θ => 0 < m (t, i)).card
  let monPoly (m : (Fin θ × Fin n) →₀ ℕ) : MvPolynomial (Fin n) ℝ :=
    if validMon m then
      MvPolynomial.C (((θ.descFactorial (activeSlots m).card : ℕ) : ℝ)⁻¹) *
        ∏ i : Fin n, descPoly i (multOf m i)
    else 0
  have hmon_avg : ∀ (m : (Fin θ × Fin n) →₀ ℕ) (v : Fin n → ℕ), vecWeight v ≤ θ →
      let Yv : Finset (Fin θ → Option (Fin n)) := Finset.univ.filter fun y => sumOptBasis y = v
      ((Yv.card : ℝ)⁻¹ *
        ∑ y ∈ Yv, ∏ p : Fin θ × Fin n, optToBasis (y p.1) p.2 ^ m p) =
      MvPolynomial.eval (fun i => (v i : ℝ)) (monPoly m) := fun m v hv => by
    dsimp only
    let Yv : Finset (Fin θ → Option (Fin n)) := Finset.univ.filter fun y => sumOptBasis y = v
    have hYv_ne : Yv.Nonempty := exists_optBasis_with_sum v hv
    have hYv_pos : (0 : ℝ) < (Yv.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hYv_ne
    by_cases hval : validMon m
    · -- Valid monomial: `∏_p optToBasis (y p.1) p.2 ^ m p` is `1` iff `y` matches the fixed coordinate
      -- on every slot `t ∈ activeSlots m`, and `0` otherwise.
      have hcoord_ex : ∀ t ∈ activeSlots m, ∃! i : Fin n, 0 < m (t, i) := fun t ht => by
        obtain ⟨i0, hi0⟩ := (Finset.mem_filter.mp ht).2
        refine ⟨i0, (Finset.mem_filter.mp hi0).2, fun j hj => ?_⟩
        have hcard1 := hval t
        have hjmem : j ∈ slotCoords m t := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
        by_contra hne
        have h2 : ({j, i0} : Finset (Fin n)).card ≤ (slotCoords m t).card :=
          Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hjmem, Finset.singleton_subset_iff.mpr hi0⟩)
        rw [Finset.card_pair hne] at h2; omega
      let target (t : Fin θ) (ht : t ∈ activeSlots m) : Fin n := (hcoord_ex t ht).choose
      have htarget_pos : ∀ t (ht : t ∈ activeSlots m), 0 < m (t, target t ht) :=
        fun t ht => (hcoord_ex t ht).choose_spec.1
      have htarget_uniq : ∀ t (ht : t ∈ activeSlots m) (i : Fin n), 0 < m (t, i) → i = target t ht :=
        fun t ht i hi => (hcoord_ex t ht).choose_spec.2 i hi
      have hmon_ind : ∀ y : Fin θ → Option (Fin n),
          (∏ p : Fin θ × Fin n, optToBasis (y p.1) p.2 ^ m p) =
            if ∀ t (ht : t ∈ activeSlots m), y t = some (target t ht) then 1 else 0 := fun y => by
        rw [Fintype.prod_prod_type]
        by_cases hmatch : ∀ t (ht : t ∈ activeSlots m), y t = some (target t ht)
        · rw [ite_t hmatch]
          refine Finset.prod_eq_one fun t _ => Finset.prod_eq_one fun i _ => ?_
          by_cases hm0 : m (t, i) = 0
          · rw [hm0, pow_zero]
          · have hpos : 0 < m (t, i) := Nat.pos_of_ne_zero hm0
            have ht : t ∈ activeSlots m :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩⟩⟩
            have hi : i = target t ht := htarget_uniq t ht i hpos
            rw [hmatch t ht, hi]; simp [optToBasis]
        · rw [ite_f hmatch]; push Not at hmatch; obtain ⟨t0, ht0, hne⟩ := hmatch
          refine Finset.prod_eq_zero (Finset.mem_univ t0) ?_
          refine Finset.prod_eq_zero (Finset.mem_univ (target t0 ht0)) ?_
          have h0 : optToBasis (y t0) (target t0 ht0) = 0 := by
            cases hy : y t0 with
            | none => rfl
            | some j =>
                dsimp only [optToBasis]
                rw [ite_f fun heq => hne (by rw [hy, heq])]
          rw [h0, zero_pow (Nat.ne_of_gt (htarget_pos t0 ht0))]
      -- Average over `Equiv.Perm (Fin θ)`: every `y ∈ Yv` has the same orbit average!
      let G : Finset (Equiv.Perm (Fin θ)) := Finset.univ
      have hact_mem : ∀ (σ : Equiv.Perm (Fin θ)) (y : Fin θ → Option (Fin n)),
          y ∈ Yv → (fun t => y (σ t)) ∈ Yv := fun σ y hy => by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun i => ?_⟩
        have hbi : sumOptBasis (fun t => y (σ t)) i = sumOptBasis y i := by
          dsimp only [sumOptBasis]
          exact Finset.card_bij (fun t _ => σ t)
            (fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩)
            (fun _ _ _ _ h => σ.injective h)
            (fun t ht => ⟨σ.symm t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              simpa using (Finset.mem_filter.mp ht).2⟩, σ.apply_symm_apply t⟩)
        rw [hbi, (Finset.mem_filter.mp hy).2]
      -- For any FIXED `y ∈ Yv`, count `σ ∈ Perm (Fin θ)` matching `target` on `activeSlots m`:
      let k := (activeSlots m).card
      have hk_le : k ≤ θ := (Finset.card_le_univ _).trans (by simp)
      have hperm_count : ∀ y ∈ Yv,
          ((Finset.univ.filter fun σ : Equiv.Perm (Fin θ) =>
              ∀ t (ht : t ∈ activeSlots m), y (σ t) = some (target t ht)).card : ℝ) *
            ((θ.descFactorial k : ℕ) : ℝ) =
          (θ.factorial : ℝ) * ∏ i : Fin n, ((v i).descFactorial (multOf m i) : ℝ) := fun y hy => by
        -- Count injections `φ : {t // t ∈ activeSlots m} ↪ Fin θ` with `y (φ t) = some (target t)`:
        -- Each such injection extends to `(θ - k)!` permutations `σ`, and the number of such injections
        -- is `∏_{i : Fin n} (v i).descFactorial (multOf m i)`.
        let A := {t : Fin θ // t ∈ activeSlots m}
        let GoodEmb : Finset (A → Fin θ) :=
          Finset.univ.filter fun φ => Function.Injective φ ∧ ∀ a : A, y (φ a) = some (target a.1 a.2)
        let GoodPerm : Finset (Equiv.Perm (Fin θ)) :=
          Finset.univ.filter fun σ => ∀ t (ht : t ∈ activeSlots m), y (σ t) = some (target t ht)
        -- Step A: `GoodPerm.card = GoodEmb.card * (θ - k)!`:
        have hPerm_eq : GoodPerm.card = GoodEmb.card * (θ - k).factorial := by
          have hmaps : ∀ σ ∈ GoodPerm, (fun a : A => σ a.1) ∈ GoodEmb := fun σ hσ =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a₁ a₂ h => Subtype.ext (σ.injective h),
              fun a => (Finset.mem_filter.mp hσ).2 a.1 a.2⟩
          rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
          have hfib_card : ∀ φ ∈ GoodEmb,
              (∑ _σ ∈ GoodPerm.filter (fun σ => (fun a : A => σ a.1) = φ), 1) = (θ - k).factorial := fun φ hφ => by
            rw [← Finset.card_eq_sum_ones]
            obtain ⟨hφ_inj, hφ_val⟩ := (Finset.mem_filter.mp hφ).2
            let Ac := {t : Fin θ // t ∉ activeSlots m}
            let Im : Finset (Fin θ) := Finset.univ.image φ
            let Imc := {t : Fin θ // t ∉ Im}
            have hAc_card : Fintype.card Ac = θ - k := by
              rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype]
              congr 1; exact Finset.card_filter _ _ |>.trans (by simp [k])
            have hIm_card : Im.card = k := by
              rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_subtype]
              simp [k]
            have hImc_card : Fintype.card Imc = θ - k := by
              rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype]
              congr 1; simp [hIm_card]
            let eDom : Ac ≃ Imc := Fintype.equivOfCardEq (by rw [hAc_card, hImc_card])
            have hbij : (GoodPerm.filter fun σ => (fun a : A => σ a.1) = φ).card =
                Fintype.card (Ac ≃ Imc) := by
              rw [← Finset.card_univ]
              refine Finset.card_bij (fun σ hσ =>
                { toFun := fun b => ⟨σ b.1, fun hm => by
                    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hm
                    have hσa : σ a.1 = φ a := congrFun (Finset.mem_filter.mp hσ).2 a
                    have : a.1 = b.1 := σ.injective (hσa.trans ha)
                    exact b.2 (this ▸ a.2)⟩
                  invFun := fun c => ⟨σ.symm c.1, fun hm => c.2 (Finset.mem_image.mpr
                    ⟨⟨σ.symm c.1, hm⟩, Finset.mem_univ _, by
                      have hσa := congrFun (Finset.mem_filter.mp hσ).2 ⟨σ.symm c.1, hm⟩
                      exact hσa.symm.trans (σ.apply_symm_apply c.1)⟩)⟩
                  left_inv := fun b => Subtype.ext (σ.symm_apply_apply b.1)
                  right_inv := fun c => Subtype.ext (σ.apply_symm_apply c.1) })
                (fun _ _ => Finset.mem_univ _)
                (fun σ₁ h₁ σ₂ h₂ heq => Equiv.ext fun t => by
                  by_cases ht : t ∈ activeSlots m
                  · exact (congrFun (Finset.mem_filter.mp h₁).2 ⟨t, ht⟩).trans
                      (congrFun (Finset.mem_filter.mp h₂).2 ⟨t, ht⟩).symm
                  · have hval' := congrArg (fun (e : Ac ≃ Imc) => (e ⟨t, ht⟩).1) heq
                    exact hval')
                (fun e _ => by
                  let toF (t : Fin θ) : Fin θ :=
                    if h : t ∈ activeSlots m then φ ⟨t, h⟩ else (e ⟨t, h⟩).1
                  have htoF_inj : Function.Injective toF := fun t₁ t₂ h => by
                    dsimp only [toF] at h
                    by_cases h1 : t₁ ∈ activeSlots m <;> by_cases h2 : t₂ ∈ activeSlots m
                    · simp only [h1, h2, ↓reduceDIte] at h
                      exact congrArg Subtype.val (hφ_inj h)
                    · simp only [h1, h2, ↓reduceDIte] at h
                      exact absurd (h ▸ Finset.mem_image.mpr ⟨⟨t₁, h1⟩, Finset.mem_univ _, rfl⟩)
                        (e ⟨t₂, h2⟩).2
                    · simp only [h1, h2, ↓reduceDIte] at h
                      exact absurd (h.symm ▸ Finset.mem_image.mpr ⟨⟨t₂, h2⟩, Finset.mem_univ _, rfl⟩)
                        (e ⟨t₁, h1⟩).2
                    · simp only [h1, h2, ↓reduceDIte] at h
                      exact congrArg Subtype.val (e.injective (Subtype.ext h))
                  let σ : Equiv.Perm (Fin θ) := Equiv.ofBijective toF (Finite.injective_iff_bijective.mp htoF_inj)
                  refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t ht => ?_⟩, ?_⟩, ?_⟩
                  · have hσt : σ t = φ ⟨t, ht⟩ := by
                      change toF t = φ ⟨t, ht⟩; simp only [toF, ht, ↓reduceDIte]
                    rw [hσt]; exact hφ_val ⟨t, ht⟩
                  · funext a
                    change toF a.1 = φ a; simp only [toF, a.2, ↓reduceDIte, Subtype.eta]
                  · refine Equiv.ext fun b => Subtype.ext ?_
                    change toF b.1 = (e b).1; simp only [toF, b.2, ↓reduceDIte, Subtype.eta])
            rw [hbij, Fintype.card_congr (Equiv.equivCongr (Equiv.refl Ac) eDom.symm),
              Fintype.card_perm, hAc_card]
          rw [Finset.sum_congr rfl hfib_card, Finset.sum_const, smul_eq_mul]
        -- Step B: `GoodEmb.card = ∏ i : Fin n, (v i).descFactorial (multOf m i)`:
        have hEmb_eq : GoodEmb.card = ∏ i : Fin n, (v i).descFactorial (multOf m i) := by
          let Ai (i : Fin n) := {t : Fin θ // 0 < m (t, i)}
          let Bi (i : Fin n) := {t : Fin θ // y t = some i}
          have hAi_card : ∀ i : Fin n, Fintype.card (Ai i) = multOf m i := fun i => by
            rw [Fintype.card_subtype]
          have hBi_card : ∀ i : Fin n, Fintype.card (Bi i) = v i := fun i => by
            rw [Fintype.card_subtype]
            exact congrFun (Finset.mem_filter.mp hy).2 i
          let GoodFam : Finset ((i : Fin n) → Ai i → Bi i) :=
            Fintype.piFinset fun i => Finset.univ.filter fun f : Ai i → Bi i => Function.Injective f
          have hFam_card : GoodFam.card = ∏ i : Fin n, (v i).descFactorial (multOf m i) := by
            dsimp only [GoodFam]; rw [Fintype.card_piFinset]
            refine Finset.prod_congr rfl fun i _ => ?_
            have hbi : ((Finset.univ : Finset (Ai i → Bi i)).filter Function.Injective).card =
                Fintype.card (Ai i ↪ Bi i) := by
              rw [← Finset.card_univ]
              refine Finset.card_bij (fun f hf => ⟨f, (Finset.mem_filter.mp hf).2⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => congrArg (fun (e : Ai i ↪ Bi i) => (e : Ai i → Bi i)) h)
                (fun e _ => ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.injective⟩, rfl⟩)
            rw [hbi, Fintype.card_embedding_eq, hAi_card i, hBi_card i]
          rw [← hFam_card]
          refine Finset.card_bij (fun φ hφ i a =>
              ⟨φ ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩⟩⟩⟩, by
                have ha_act : a.1 ∈ activeSlots m :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩⟩⟩
                have hval' := (Finset.mem_filter.mp hφ).2.2 ⟨a.1, ha_act⟩
                have hi := htarget_uniq a.1 ha_act i a.2
                rwa [← hi] at hval'⟩)
            (fun φ hφ => Fintype.mem_piFinset.mpr fun i => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              fun a₁ a₂ h => by
                have hval_eq : φ ⟨a₁.1, _⟩ = φ ⟨a₂.1, _⟩ := congrArg Subtype.val h
                have hsub : (⟨a₁.1, _⟩ : A) = ⟨a₂.1, _⟩ := (Finset.mem_filter.mp hφ).2.1 hval_eq
                exact Subtype.ext (congrArg (Subtype.val : A → Fin θ) hsub)⟩)
            (fun φ₁ _ φ₂ _ h => funext fun a => by
              have hi := htarget_pos a.1 a.2
              exact congrArg Subtype.val (congrFun (congrFun h (target a.1 a.2)) ⟨a.1, hi⟩))
            (fun F hF => by
              let φ (a : A) : Fin θ := (F (target a.1 a.2) ⟨a.1, htarget_pos a.1 a.2⟩).1
              have hφ_mem : φ ∈ GoodEmb := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a₁ a₂ h => ?_, fun a =>
                  (F (target a.1 a.2) ⟨a.1, htarget_pos a.1 a.2⟩).2⟩
                have hy1 := (F (target a₁.1 a₁.2) ⟨a₁.1, htarget_pos a₁.1 a₁.2⟩).2
                have hy2 := (F (target a₂.1 a₂.2) ⟨a₂.1, htarget_pos a₂.1 a₂.2⟩).2
                have ht_eq : target a₁.1 a₁.2 = target a₂.1 a₂.2 := by
                  have h1 : y (φ a₁) = some (target a₁.1 a₁.2) := hy1
                  have h2 : y (φ a₂) = some (target a₂.1 a₂.2) := hy2
                  rw [h] at h1
                  exact Option.some.inj (h1.symm.trans h2)
                have haux : ∀ (i₁ i₂ : Fin n) (heq : i₁ = i₂) (p₁ : 0 < m (a₁.1, i₁)) (p₂ : 0 < m (a₂.1, i₂)),
                    (F i₁ ⟨a₁.1, p₁⟩).1 = (F i₂ ⟨a₂.1, p₂⟩).1 → a₁.1 = a₂.1 := by
                  rintro i₁ _ rfl p₁ p₂ hFval
                  have hinj := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hF i₁)).2
                  have hAi_eq : (⟨a₁.1, p₁⟩ : Ai i₁) = ⟨a₂.1, p₂⟩ := hinj (Subtype.ext hFval)
                  exact congrArg (Subtype.val : Ai i₁ → Fin θ) hAi_eq
                exact Subtype.ext (haux _ _ ht_eq (htarget_pos a₁.1 a₁.2) (htarget_pos a₂.1 a₂.2) h)
              refine ⟨φ, hφ_mem, ?_⟩
              funext i a; apply Subtype.ext
              have ha_act : a.1 ∈ activeSlots m :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩⟩⟩
              have hi : target a.1 ha_act = i := (htarget_uniq a.1 ha_act i a.2).symm
              have haux2 : ∀ (j : Fin n) (hj : j = i) (p : 0 < m (a.1, j)),
                  (F j ⟨a.1, p⟩).1 = (F i a).1 := by rintro _ rfl _; rfl
              exact haux2 (target a.1 ha_act) hi (htarget_pos a.1 ha_act))
        -- Combine Steps A and B using `θ.descFactorial k * (θ - k)! = θ!`:
        have hdesc_mul : θ.descFactorial k * (θ - k).factorial = θ.factorial := by
          calc θ.descFactorial k * (θ - k).factorial
              = (k.factorial * θ.choose k) * (θ - k).factorial := by
                rw [Nat.descFactorial_eq_factorial_mul_choose]
            _ = θ.choose k * k.factorial * (θ - k).factorial := by ring
            _ = θ.factorial := Nat.choose_mul_factorial_mul_factorial hk_le
        have hnat : GoodPerm.card * θ.descFactorial k =
            θ.factorial * ∏ i : Fin n, (v i).descFactorial (multOf m i) := by
          rw [hPerm_eq, hEmb_eq, mul_assoc, mul_comm (θ - k).factorial, hdesc_mul, mul_comm]
        exact_mod_cast hnat
      -- Double-count `(σ, y) ∈ Perm (Fin θ) × Yv`:
      have hdouble : (θ.factorial : ℝ) * (∑ y ∈ Yv, ∏ p : Fin θ × Fin n, optToBasis (y p.1) p.2 ^ m p) =
          ∑ y ∈ Yv, ((Finset.univ.filter fun σ : Equiv.Perm (Fin θ) =>
            ∀ t (ht : t ∈ activeSlots m), y (σ t) = some (target t ht)).card : ℝ) := by
        have hstep : ∀ σ : Equiv.Perm (Fin θ),
            (∑ y ∈ Yv, ∏ p : Fin θ × Fin n, optToBasis (y p.1) p.2 ^ m p) =
              ∑ y ∈ Yv, ∏ p : Fin θ × Fin n, optToBasis (y (σ p.1)) p.2 ^ m p := fun σ => by
          refine Finset.sum_bij (fun y _ t => y (σ.symm t))
            (fun y hy => hact_mem σ.symm y hy)
            (fun y₁ _ y₂ _ h => funext fun t => by
              have := congrFun h (σ t); simpa using this)
            (fun y hy => ⟨fun t => y (σ t), hact_mem σ y hy, funext fun t => by simp⟩)
            fun y _ => Finset.prod_congr rfl fun p _ => by simp
        have hsum_σ : (θ.factorial : ℝ) * (∑ y ∈ Yv, ∏ p : Fin θ × Fin n, optToBasis (y p.1) p.2 ^ m p) =
            ∑ σ : Equiv.Perm (Fin θ), ∑ y ∈ Yv, ∏ p : Fin θ × Fin n, optToBasis (y (σ p.1)) p.2 ^ m p := by
          rw [Finset.sum_congr rfl fun σ _ => (hstep σ).symm, Finset.sum_const, Finset.card_univ,
            Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
        rw [hsum_σ, Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_congr rfl fun σ _ => hmon_ind (fun t => y (σ t)),
          ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hdesc_pos : (0 : ℝ) < (θ.descFactorial k : ℝ) := by
        exact_mod_cast (Nat.descFactorial_pos.mpr hk_le)
      have hfac_pos : (0 : ℝ) < (θ.factorial : ℝ) := by positivity
      have hprod_eval : MvPolynomial.eval (fun i => (v i : ℝ)) (monPoly m) =
          ((θ.descFactorial k : ℕ) : ℝ)⁻¹ * ∏ i : Fin n, ((v i).descFactorial (multOf m i) : ℝ) := by
        dsimp only [monPoly]; rw [ite_t hval, map_mul, MvPolynomial.eval_C, map_prod]
        congr 1; exact Finset.prod_congr rfl fun i _ => hdesc_eval i (multOf m i) v
      rw [hprod_eval]
      have htot_eq : (θ.factorial : ℝ) * ((θ.descFactorial k : ℕ) : ℝ) *
          (∑ y ∈ Yv, ∏ p : Fin θ × Fin n, optToBasis (y p.1) p.2 ^ m p) =
          (Yv.card : ℝ) * ((θ.factorial : ℝ) * ∏ i : Fin n, ((v i).descFactorial (multOf m i) : ℝ)) := by
        calc (θ.factorial : ℝ) * ((θ.descFactorial k : ℕ) : ℝ) *
              (∑ y ∈ Yv, ∏ p : Fin θ × Fin n, optToBasis (y p.1) p.2 ^ m p)
            = ((θ.descFactorial k : ℕ) : ℝ) *
                ((θ.factorial : ℝ) * ∑ y ∈ Yv, ∏ p : Fin θ × Fin n, optToBasis (y p.1) p.2 ^ m p) := by ring
          _ = ((θ.descFactorial k : ℕ) : ℝ) * ∑ y ∈ Yv, ((Finset.univ.filter fun σ : Equiv.Perm (Fin θ) =>
                ∀ t (ht : t ∈ activeSlots m), y (σ t) = some (target t ht)).card : ℝ) := by rw [hdouble]
          _ = ∑ y ∈ Yv, ((Finset.univ.filter fun σ : Equiv.Perm (Fin θ) =>
                ∀ t (ht : t ∈ activeSlots m), y (σ t) = some (target t ht)).card : ℝ) *
                ((θ.descFactorial k : ℕ) : ℝ) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ = ∑ _y ∈ Yv, (θ.factorial : ℝ) * ∏ i : Fin n, ((v i).descFactorial (multOf m i) : ℝ) :=
              Finset.sum_congr rfl fun y hy => hperm_count y hy
          _ = (Yv.card : ℝ) * ((θ.factorial : ℝ) * ∏ i : Fin n, ((v i).descFactorial (multOf m i) : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      field_simp [hYv_pos.ne', hdesc_pos.ne']
      nlinarith
    · -- Invalid monomial: some slot `t0` has two distinct positive coordinates `i₁ ≠ i₂`, so every term is `0`.
      dsimp only [monPoly]; rw [ite_f hval, map_zero]
      have hbad : ∃ t0 : Fin θ, ∃ i₁ i₂ : Fin n, i₁ ≠ i₂ ∧ 0 < m (t0, i₁) ∧ 0 < m (t0, i₂) := by
        dsimp only [validMon] at hval; push Not at hval
        obtain ⟨t0, ht0⟩ := hval
        obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp ht0
        exact ⟨t0, i₁, i₂, hne, (Finset.mem_filter.mp hi₁).2, (Finset.mem_filter.mp hi₂).2⟩
      obtain ⟨t0, i₁, i₂, hne, hm1, hm2⟩ := hbad
      have hterm0 : ∀ y : Fin θ → Option (Fin n),
          (∏ p : Fin θ × Fin n, optToBasis (y p.1) p.2 ^ m p) = 0 := fun y => by
        rw [Fintype.prod_prod_type]
        refine Finset.prod_eq_zero (Finset.mem_univ t0) ?_
        cases hy : y t0 with
        | none =>
            exact Finset.prod_eq_zero (Finset.mem_univ i₁) (by
              rw [hy]; dsimp only [optToBasis]; exact zero_pow (Nat.ne_of_gt hm1))
        | some j =>
            by_cases hj : i₁ = j
            · have hne2 : i₂ ≠ j := fun h => hne (hj.trans h.symm)
              exact Finset.prod_eq_zero (Finset.mem_univ i₂) (by
                rw [hy]; dsimp only [optToBasis]; rw [ite_f hne2, zero_pow (Nat.ne_of_gt hm2)])
            · exact Finset.prod_eq_zero (Finset.mem_univ i₁) (by
                rw [hy]; dsimp only [optToBasis]; rw [ite_f hj, zero_pow (Nat.ne_of_gt hm1)])
      rw [Finset.sum_congr rfl fun y _ => hterm0 y, Finset.sum_const_zero, mul_zero]
  -- Step 3: Assemble `R := ∑ m ∈ Q.support, C (Q.coeff m) * monPoly m`!
  let R : MvPolynomial (Fin n) ℝ := ∑ m ∈ Q.support, MvPolynomial.C (Q.coeff m) * monPoly m
  refine ⟨R, ?_, fun v hv => ?_⟩
  · have hgen : ∀ s : Finset ((Fin θ × Fin n) →₀ ℕ),
        (∀ m ∈ s, m.sum (fun _ k => k) ≤ Q.totalDegree) →
        (∑ m ∈ s, MvPolynomial.C (Q.coeff m) * monPoly m).totalDegree ≤ Q.totalDegree := fun s hs => by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert m s hm ih =>
          rw [Finset.sum_insert hm]
          refine (MvPolynomial.totalDegree_add _ _).trans
            (max_le ?_ (ih fun m' hm' => hs m' (Finset.mem_insert_of_mem hm')))
          refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [MvPolynomial.totalDegree_C, zero_add]
          dsimp only [monPoly]
          split_ifs
          · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
            rw [MvPolynomial.totalDegree_C, zero_add]
            refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
            calc ∑ i : Fin n, (descPoly i (multOf m i)).totalDegree
                ≤ ∑ i : Fin n, multOf m i := Finset.sum_le_sum fun i _ => hdesc_deg i _
              _ = ∑ i : Fin n, ∑ t : Fin θ, if 0 < m (t, i) then 1 else 0 := by
                  refine Finset.sum_congr rfl fun i _ => by
                    dsimp only [multOf]; rw [Finset.card_filter]
              _ ≤ ∑ i : Fin n, ∑ t : Fin θ, m (t, i) :=
                  Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun t _ => by split_ifs <;> omega
              _ = ∑ t : Fin θ, ∑ i : Fin n, m (t, i) := Finset.sum_comm
              _ = ∑ p : Fin θ × Fin n, m p := (Fintype.sum_prod_type _).symm
              _ = m.sum (fun _ k => k) := (Finsupp.sum_fintype m (fun _ k => k) (fun _ => rfl)).symm
              _ ≤ Q.totalDegree := hs m (Finset.mem_insert_self m s)
          · simp
    exact hgen Q.support fun m hm => MvPolynomial.le_totalDegree hm
  · dsimp only [R]
    rw [map_sum]
    have hQeval : ∀ y : Fin θ → Option (Fin n),
        MvPolynomial.eval (fun p : Fin θ × Fin n => optToBasis (y p.1) p.2) Q =
          ∑ m ∈ Q.support, Q.coeff m * ∏ p : Fin θ × Fin n, optToBasis (y p.1) p.2 ^ m p := fun y => by
      rw [MvPolynomial.eval_eq']
    simp_rw [hQeval]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.mul_sum, mul_left_comm, map_mul, MvPolynomial.eval_C, hmon_avg m v hv]

/-- Explicit `mod3`-free DNF `AC0Circuit` computing an arbitrary predicate `P : (Fin θ → Fin L → Bool) → Bool`
of the form `∃ t : Fin θ, h (x t) = true`, with depth `≤ 2`, size `≤ 2 * θ * L + θ * 2^L + 1`,
and bottom `AND` fan-in `≤ L`. -/
noncomputable def blockDisjDNF (θ L : ℕ) (h : (Fin L → Bool) → Bool) : AC0Circuit :=
  let nVars := θ * L
  -- Wires `0 .. nVars - 1`: positive input gates `input k`.
  let posGates : List AC0GateOp := (List.range nVars).map AC0GateOp.input
  -- Wires `nVars .. 2 * nVars - 1`: negated input gates `neg k`.
  let negGates : List AC0GateOp := (List.range nVars).map AC0GateOp.neg
  -- For each `t < θ` and each `u : Fin L → Bool` with `h u = true`, one `andGate` of `L` literals:
  let acceptList : List (Fin L → Bool) := (Finset.univ.filter fun u => h u = true).toList
  let termGates : List AC0GateOp :=
    (List.range θ).flatMap fun t =>
      acceptList.map fun u =>
        AC0GateOp.andGate ((List.range L).map fun j =>
          if hj : j < L then
            if u ⟨j, hj⟩ then t * L + j else nVars + (t * L + j)
          else 0)
  let nTerms := termGates.length
  let outGate : AC0GateOp := AC0GateOp.orGate ((List.range nTerms).map fun k => 2 * nVars + k)
  { varCount := nVars
    gates := posGates ++ negGates ++ termGates ++ [outGate]
    output := 2 * nVars + nTerms }

private theorem ac0EvalGates_append (x : Word) (gs₁ gs₂ : List AC0GateOp) (prev : List Bool) :
    ac0EvalGates x (gs₁ ++ gs₂) prev = ac0EvalGates x gs₂ (ac0EvalGates x gs₁ prev) := by
  dsimp only [ac0EvalGates]; exact List.foldl_append

private theorem ac0EvalGates_length_eq (x : Word) (gs : List AC0GateOp) (prev : List Bool) :
    (ac0EvalGates x gs prev).length = prev.length + gs.length := by
  dsimp only [ac0EvalGates]
  induction gs generalizing prev with
  | nil => simp
  | cons g gs ih => rw [List.foldl_cons, ih, List.length_append, List.length_singleton, List.length_cons]; omega

private theorem ac0EvalGates_lookup_lt (x : Word) (gs : List AC0GateOp) (prev : List Bool)
    (i : ℕ) (hi : i < prev.length) :
    OracleCircuit.lookup (ac0EvalGates x gs prev) i = OracleCircuit.lookup prev i := by
  induction gs generalizing prev with
  | nil => rfl
  | cons g gs ih =>
      have hlt : i < (prev ++ [g.eval x prev]).length := by rw [List.length_append]; omega
      have h1 : ac0EvalGates x (g :: gs) prev = ac0EvalGates x gs (prev ++ [g.eval x prev]) := rfl
      rw [h1, ih (prev ++ [g.eval x prev]) hlt]
      dsimp only [OracleCircuit.lookup]
      rw [List.getElem?_append_left hi]

private theorem ac0EvalGates_lookup_step (x : Word) (gs₁ gs₂ : List AC0GateOp) (g : AC0GateOp) :
    OracleCircuit.lookup (ac0EvalGates x (gs₁ ++ [g] ++ gs₂) []) gs₁.length =
      g.eval x (ac0EvalGates x gs₁ []) := by
  rw [ac0EvalGates_append, ac0EvalGates_append]
  have hlen : (ac0EvalGates x [g] (ac0EvalGates x gs₁ [])).length = gs₁.length + 1 := by
    rw [ac0EvalGates_length_eq, ac0EvalGates_length_eq]; simp
  rw [ac0EvalGates_lookup_lt x gs₂ _ gs₁.length (by omega)]
  have hone : ac0EvalGates x [g] (ac0EvalGates x gs₁ []) =
      ac0EvalGates x gs₁ [] ++ [g.eval x (ac0EvalGates x gs₁ [])] := rfl
  have hl1 : (ac0EvalGates x gs₁ []).length = gs₁.length := by rw [ac0EvalGates_length_eq]; simp
  rw [hone]; dsimp only [OracleCircuit.lookup]
  rw [List.getElem?_append_right (by omega), hl1, Nat.sub_self, List.getElem?_cons_zero]; rfl

/-- Encoding of a matrix `X : Fin θ → Fin L → Bool` as a flat `Word` of length `θ * L`. -/
def matToWord {θ L : ℕ} (X : Fin θ → Fin L → Bool) : Word :=
  (List.range (θ * L)).map fun k =>
    if hL : 0 < L then
      if ht : k / L < θ then X ⟨k / L, ht⟩ ⟨k % L, Nat.mod_lt k hL⟩ else false
    else false

private theorem lookup_matToWord {θ L : ℕ} (X : Fin θ → Fin L → Bool) (t : Fin θ) (j : Fin L) :
    OracleCircuit.lookup (matToWord X) (t.val * L + j.val) = X t j := by
  have hL : 0 < L := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hlt : t.val * L + j.val < θ * L := by
    calc t.val * L + j.val < t.val * L + L := Nat.add_lt_add_left j.isLt _
      _ = (t.val + 1) * L := by ring
      _ ≤ θ * L := Nat.mul_le_mul_right L (Nat.succ_le_of_lt t.isLt)
  dsimp only [OracleCircuit.lookup, matToWord]
  rw [List.getElem?_map, List.getElem?_range hlt, Option.map_some, Option.getD_some]
  have hdiv : (t.val * L + j.val) / L = t.val := by
    rw [add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt j.isLt, zero_add]
  have hmod : (t.val * L + j.val) % L = j.val := by
    rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
  have ht' : (t.val * L + j.val) / L < θ := by rw [hdiv]; exact t.isLt
  simp only [hL, ht', ↓reduceDIte]
  congr 1
  · exact Fin.ext hdiv
  · exact Fin.ext hmod

/-- Complete correctness, well-formedness, `mod3`-freeness, depth-`≤ 2`, and size specification of
`blockDisjDNF`. -/
theorem blockDisjDNF_spec (θ L : ℕ) (h : (Fin L → Bool) → Bool) :
    let C := blockDisjDNF θ L h
    C.WellFormed ∧
    (∀ g ∈ C.gates, ∀ srcs, g ≠ AC0GateOp.mod3 srcs) ∧
    C.depth ≤ 2 ∧
    C.gates.length ≤ 2 * θ * L + θ * 2 ^ L + 1 ∧
    (∀ X : Fin θ → Fin L → Bool,
      C.eval (matToWord X) = decide (∃ t : Fin θ, h (X t) = true)) := by
  classical
  dsimp only [blockDisjDNF]
  set nVars := θ * L
  set posGates : List AC0GateOp := (List.range nVars).map AC0GateOp.input
  set negGates : List AC0GateOp := (List.range nVars).map AC0GateOp.neg
  set acceptList : List (Fin L → Bool) := (Finset.univ.filter fun u => h u = true).toList
  set termGates : List AC0GateOp :=
    (List.range θ).flatMap fun t =>
      acceptList.map fun u =>
        AC0GateOp.andGate ((List.range L).map fun j =>
          if hj : j < L then
            if u ⟨j, hj⟩ then t * L + j else nVars + (t * L + j)
          else 0)
  set nTerms := termGates.length
  set outGate : AC0GateOp := AC0GateOp.orGate ((List.range nTerms).map fun k => 2 * nVars + k)
  set gs := posGates ++ negGates ++ termGates ++ [outGate]
  have hpos_len : posGates.length = nVars := by simp [posGates]
  have hneg_len : negGates.length = nVars := by simp [negGates]
  have hacc_len : acceptList.length ≤ 2 ^ L := by
    dsimp only [acceptList]; rw [Finset.length_toList]
    exact (Finset.card_filter_le _ _).trans (by simp)
  have hterm_len : nTerms ≤ θ * 2 ^ L := by
    dsimp only [nTerms, termGates]
    rw [List.length_flatMap]
    calc ((List.range θ).map fun t => (acceptList.map _).length).sum
        = ((List.range θ).map fun _ => acceptList.length).sum := by
          congr 1; exact List.map_congr_left fun _ _ => List.length_map _
      _ = θ * acceptList.length := by rw [List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]
      _ ≤ θ * 2 ^ L := Nat.mul_le_mul_left θ hacc_len
  have hgs_len : gs.length = 2 * nVars + nTerms + 1 := by
    simp [gs, hpos_len, hneg_len, nTerms]; omega
  -- Prove well-formedness, `mod3`-freeness, depth `≤ 2`, size, and evaluation:
  refine ⟨?_, ?_, ?_, ?_, fun X => ?_⟩
  · refine ⟨by change 2 * nVars + nTerms < gs.length; rw [hgs_len]; omega, fun idx => ?_⟩
    have hi : idx.val < gs.length := idx.isLt
    by_cases h1 : idx.val < nVars
    · have hget : gs[idx.val] = AC0GateOp.input idx.val := by
        have h1' : idx.val < (posGates ++ negGates ++ termGates).length := by
          simp [hpos_len, hneg_len]; omega
        rw [List.getElem_append_left h1', List.getElem_append_left (by simp [hpos_len, hneg_len]; omega),
          List.getElem_append_left (by omega)]
        simp [posGates]
      rw [hget]; simp [AC0GateOp.valid, h1]
    · by_cases h2 : idx.val < 2 * nVars
      · have hget : gs[idx.val] = AC0GateOp.neg (idx.val - nVars) := by
          have h1' : idx.val < (posGates ++ negGates ++ termGates).length := by
            simp [hpos_len, hneg_len]; omega
          rw [List.getElem_append_left h1', List.getElem_append_left (by simp [hpos_len, hneg_len]; omega),
            List.getElem_append_right (by omega)]
          simp [negGates, hpos_len]
        rw [hget]; simp [AC0GateOp.valid]; omega
      · by_cases h3 : idx.val < 2 * nVars + nTerms
        · have hmem : gs[idx.val] ∈ termGates := by
            have h1' : idx.val < (posGates ++ negGates ++ termGates).length := by
              simp [hpos_len, hneg_len, nTerms]; omega
            rw [List.getElem_append_left h1', List.getElem_append_right (by simp [hpos_len, hneg_len]; omega)]
            exact List.getElem_mem _
          simp only [termGates, List.mem_flatMap, List.mem_range, List.mem_map] at hmem
          obtain ⟨t, ht, u, _, heq⟩ := hmem
          rw [← heq]
          simp only [AC0GateOp.valid, List.all_eq_true, List.mem_map, List.mem_range, decide_eq_true_eq]
          rintro s ⟨j, hj, rfl⟩
          simp only [hj, ↓reduceDIte]
          have htj : t * L + j < nVars := by
            calc t * L + j < t * L + L := Nat.add_lt_add_left hj _
              _ = (t + 1) * L := by ring
              _ ≤ θ * L := Nat.mul_le_mul_right L (Nat.succ_le_of_lt ht)
          have h2le : 2 * nVars ≤ idx.val := Nat.le_of_not_lt h2
          split_ifs
          · exact lt_of_lt_of_le (lt_of_lt_of_le htj (Nat.le_mul_of_pos_left _ (by omega))) h2le
          · exact lt_of_lt_of_le (by simpa [two_mul] using Nat.add_lt_add_left htj nVars) h2le
        · have heq : idx.val = 2 * nVars + nTerms := by omega
          have hget : gs[idx.val] = outGate := by
            rw [List.getElem_append_right (by simp [hpos_len, hneg_len, nTerms]; omega)]
            simp [hpos_len, hneg_len, nTerms, heq]
          rw [hget]
          simp only [outGate, AC0GateOp.valid, List.all_eq_true, List.mem_map, List.mem_range, decide_eq_true_eq]
          rintro s ⟨k, hk, rfl⟩; omega
  · intro g hg srcs
    simp only [gs, List.mem_append, List.mem_singleton] at hg
    rcases hg with ((hg | hg) | hg) | rfl
    · simp only [posGates, List.mem_map] at hg; obtain ⟨_, _, rfl⟩ := hg; intro h; cases h
    · simp only [negGates, List.mem_map] at hg; obtain ⟨_, _, rfl⟩ := hg; intro h; cases h
    · simp only [termGates, List.mem_flatMap, List.mem_map] at hg
      obtain ⟨_, _, _, _, rfl⟩ := hg; intro h; cases h
    · dsimp only [outGate]; intro h; cases h
  · -- Depth bound `≤ 2`: wires `< 2 * nVars` have depth `0`, `termGates` have depth `1`, `outGate` has depth `2`.
    have hfold : ∀ (l : List AC0GateOp) (ds : List ℕ) (B : ℕ),
        (∀ d ∈ ds, d ≤ B) →
        (∀ g ∈ l, ∀ cur : List ℕ, (∀ d ∈ cur, d ≤ B) → ac0GateDepth cur g ≤ B) →
        ∀ d ∈ l.foldl (fun acc g => acc ++ [ac0GateDepth acc g]) ds, d ≤ B := fun l ds B hds hstep => by
      induction l generalizing ds with
      | nil => exact hds
      | cons g l ih =>
          rw [List.foldl_cons]
          refine ih (ds ++ [ac0GateDepth ds g]) (fun d hd => ?_) (fun g' hg' => hstep g' (List.mem_cons_of_mem g hg'))
          rcases List.mem_append.mp hd with hd | hd
          · exact hds d hd
          · rw [List.mem_singleton.mp hd]; exact hstep g (List.mem_cons_self ..) ds hds
    have hD1 : ∀ d ∈ (posGates ++ negGates).foldl (fun acc g => acc ++ [ac0GateDepth acc g]) [], d ≤ 0 := by
      refine hfold (posGates ++ negGates) [] 0 (fun _ h => by cases h) fun g hg cur hcur => ?_
      rcases List.mem_append.mp hg with hg | hg
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; rfl
      · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hg
        dsimp only [ac0GateDepth]
        by_cases hk : k < cur.length
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
          exact hcur _ (List.getElem_mem hk)
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hk)]; rfl
    have hD2 : ∀ d ∈ (posGates ++ negGates ++ termGates).foldl (fun acc g => acc ++ [ac0GateDepth acc g]) [],
        d ≤ 1 := by
      rw [List.foldl_append]
      set ds1 := (posGates ++ negGates).foldl (fun acc g => acc ++ [ac0GateDepth acc g]) []
      have hds1_len : ds1.length = 2 * nVars := by
        have hlen : ∀ (l : List AC0GateOp) (ds : List ℕ),
            (l.foldl (fun acc g => acc ++ [ac0GateDepth acc g]) ds).length = ds.length + l.length := fun l => by
          induction l with
          | nil => intro ds; simp
          | cons g l ih =>
              intro ds
              rw [List.foldl_cons, ih, List.length_append, List.length_singleton, List.length_cons]
              omega
        rw [hlen, List.length_nil, zero_add, List.length_append, hpos_len, hneg_len]; omega
      have hds1_pref : ∀ (l : List AC0GateOp) (ds : List ℕ) (i : ℕ) (hi : i < ds.length),
          (l.foldl (fun acc g => acc ++ [ac0GateDepth acc g]) ds).getD i 0 = ds.getD i 0 := fun l => by
        induction l with
        | nil => intro _ _ _; rfl
        | cons g l ih =>
            intro ds i hi
            rw [List.foldl_cons, ih _ i (by rw [List.length_append]; omega)]
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
      -- Each `termGate` only reads indices `< 2 * nVars`, whose depths in `ds1` are `0`!
      have hstep' : ∀ (l : List AC0GateOp) (ds : List ℕ),
          2 * nVars ≤ ds.length →
          (∀ i < 2 * nVars, ds.getD i 0 = 0) →
          (∀ d ∈ ds, d ≤ 1) →
          (∀ g ∈ l, ∃ srcs : List ℕ, g = AC0GateOp.andGate srcs ∧ ∀ s ∈ srcs, s < 2 * nVars) →
          ∀ d ∈ l.foldl (fun acc g => acc ++ [ac0GateDepth acc g]) ds, d ≤ 1 := fun l => by
        induction l with
        | nil => intro _ _ _ hd _; exact hd
        | cons g l ih =>
            intro ds hlen hzero hd hl
            rw [List.foldl_cons]
            obtain ⟨srcs, rfl, hsrcs⟩ := hl g (List.mem_cons_self ..)
            have hgd : ac0GateDepth ds (AC0GateOp.andGate srcs) ≤ 1 := by
              dsimp only [ac0GateDepth]
              have hf0 : ∀ (ss : List ℕ) (acc : ℕ), acc = 0 → (∀ s ∈ ss, s < 2 * nVars) →
                  ss.foldl (fun a s => max a (ds.getD s 0)) acc = 0 := fun ss => by
                induction ss with
                | nil => intro acc ha _; exact ha
                | cons s ss ihs =>
                    intro acc ha hss
                    rw [List.foldl_cons, ihs _ (by rw [ha, hzero s (hss s (List.mem_cons_self ..))]; rfl)
                      fun s' hs' => hss s' (List.mem_cons_of_mem s hs')]
              rw [hf0 srcs 0 rfl hsrcs]
            refine ih (ds ++ [ac0GateDepth ds (AC0GateOp.andGate srcs)])
              (by rw [List.length_append]; omega)
              (fun i hi => by
                have hlt : i < ds.length := lt_of_lt_of_le hi hlen
                simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]; exact hzero i hi)
              (fun d hm => by
                rcases List.mem_append.mp hm with hm | hm
                · exact hd d hm
                · rw [List.mem_singleton.mp hm]; exact hgd)
              (fun g' hg' => hl g' (List.mem_cons_of_mem _ hg'))
      refine hstep' termGates ds1 (by omega)
        (fun i hi => by
          have hlt : i < ds1.length := by omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
          exact Nat.le_zero.mp (hD1 _ (List.getElem_mem hlt)))
        (fun d hd => (hD1 d hd).trans (by omega))
        (fun g hg => by
          simp only [termGates, List.mem_flatMap, List.mem_range, List.mem_map] at hg
          obtain ⟨t, ht, u, _, rfl⟩ := hg
          refine ⟨_, rfl, fun s hs => ?_⟩
          simp only [List.mem_map, List.mem_range] at hs
          obtain ⟨j, hj, rfl⟩ := hs
          simp only [hj, ↓reduceDIte]
          have htj : t * L + j < nVars := by
            calc t * L + j < t * L + L := Nat.add_lt_add_left hj _
              _ = (t + 1) * L := by ring
              _ ≤ θ * L := Nat.mul_le_mul_right L (Nat.succ_le_of_lt ht)
          split_ifs
          · exact lt_of_lt_of_le htj (Nat.le_mul_of_pos_left _ (by omega))
          · simpa [two_mul] using Nat.add_lt_add_left htj nVars)
    have hDall : ∀ d ∈ ac0Depths gs, d ≤ 2 := by
      dsimp only [ac0Depths, gs]
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      set ds2 := (posGates ++ negGates ++ termGates).foldl (fun acc g => acc ++ [ac0GateDepth acc g]) []
      intro d hd
      rcases List.mem_append.mp hd with hd | hd
      · exact (hD2 d hd).trans (by omega)
      · rw [List.mem_singleton.mp hd]
        dsimp only [outGate, ac0GateDepth]
        have hf1 : ∀ (ss : List ℕ) (acc : ℕ), acc ≤ 1 →
            ss.foldl (fun a s => max a (ds2.getD s 0)) acc ≤ 1 := fun ss => by
          induction ss with
          | nil => intro acc ha; exact ha
          | cons s ss ihs =>
              intro acc ha
              rw [List.foldl_cons]
              refine ihs _ (max_le ha ?_)
              by_cases hs : s < ds2.length
              · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs, Option.getD_some]
                exact hD2 _ (List.getElem_mem hs)
              · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hs)]; simp
        have := hf1 ((List.range nTerms).map fun k => 2 * nVars + k) 0 (by omega)
        omega
    dsimp only [AC0Circuit.depth]
    have hmax : ∀ (l : List ℕ) (acc : ℕ), acc ≤ 2 → (∀ d ∈ l, d ≤ 2) → l.foldl max acc ≤ 2 := fun l => by
      induction l with
      | nil => intro _ ha _; exact ha
      | cons d l ih =>
          intro acc ha hl
          rw [List.foldl_cons]
          exact ih _ (max_le ha (hl d (List.mem_cons_self ..))) fun d' hd' => hl d' (List.mem_cons_of_mem _ hd')
    exact hmax _ 0 (by omega) hDall
  · rw [hgs_len]
    have h2nv : 2 * nVars = 2 * θ * L := by dsimp only [nVars]; ring
    omega
  · -- Evaluation on `matToWord X`:
    let w := matToWord X
    let eval1 := ac0EvalGates w posGates []
    let eval2 := ac0EvalGates w negGates eval1
    let eval3 := ac0EvalGates w termGates eval2
    have hpos_val : ∀ k (hk : k < nVars), OracleCircuit.lookup eval1 k = OracleCircuit.lookup w k := fun k hk => by
      have hsplit : posGates = posGates.take k ++ [AC0GateOp.input k] ++ posGates.drop (k + 1) := by
        have hget : posGates[k]'(by omega) = AC0GateOp.input k := by simp [posGates]
        conv_lhs => rw [← List.take_append_drop k posGates]
        rw [List.drop_eq_getElem_cons (by omega), hget, List.append_assoc]; simp
      have htk : (posGates.take k).length = k := by simp [hpos_len, Nat.min_eq_left (Nat.le_of_lt hk)]
      dsimp only [eval1]
      have hstep := ac0EvalGates_lookup_step w (posGates.take k) (posGates.drop (k + 1)) (AC0GateOp.input k)
      rw [← hsplit, htk] at hstep
      exact hstep
    have hneg_val : ∀ k (hk : k < nVars),
        OracleCircuit.lookup eval2 (nVars + k) = !(OracleCircuit.lookup w k) := fun k hk => by
      have hsplit : posGates ++ negGates =
          (posGates ++ negGates.take k) ++ [AC0GateOp.neg k] ++ negGates.drop (k + 1) := by
        have hget : negGates[k]'(by omega) = AC0GateOp.neg k := by simp [negGates]
        conv_lhs => rw [← List.take_append_drop k negGates]
        rw [List.drop_eq_getElem_cons (by omega), hget]; simp [List.append_assoc]
      have hlen : (posGates ++ negGates.take k).length = nVars + k := by
        simp [hpos_len, hneg_len, Nat.min_eq_left (Nat.le_of_lt hk)]
      have hev2 : eval2 = ac0EvalGates w (posGates ++ negGates) [] := by
        dsimp only [eval2, eval1]; rw [ac0EvalGates_append]
      rw [hev2, hsplit, ← hlen, ac0EvalGates_lookup_step]
      dsimp only [AC0GateOp.eval]
      rw [ac0EvalGates_append, ac0EvalGates_lookup_lt w (negGates.take k) eval1 k
        (by rw [ac0EvalGates_length_eq]; simp [hpos_len, hk]), hpos_val k hk]
    have hterm_val : ∀ k (hk : k < nTerms),
        OracleCircuit.lookup eval3 (2 * nVars + k) =
          (termGates[k]'hk).eval w eval2 := fun k hk => by
      have hsplit : posGates ++ negGates ++ termGates =
          (posGates ++ negGates ++ termGates.take k) ++ [termGates[k]'hk] ++ termGates.drop (k + 1) := by
        conv_lhs => rw [← List.take_append_drop k termGates]
        rw [List.drop_eq_getElem_cons hk]; simp [List.append_assoc]
      have hlen : (posGates ++ negGates ++ termGates.take k).length = 2 * nVars + k := by
        simp [hpos_len, hneg_len, nTerms, Nat.min_eq_left (Nat.le_of_lt hk)]; omega
      have hev3 : eval3 = ac0EvalGates w (posGates ++ negGates ++ termGates) [] := by
        dsimp only [eval3, eval2, eval1]; rw [ac0EvalGates_append, ac0EvalGates_append]
      rw [hev3, hsplit, ← hlen, ac0EvalGates_lookup_step]
      have hmem : termGates[k]'hk ∈ termGates := List.getElem_mem hk
      simp only [termGates, List.mem_flatMap, List.mem_range, List.mem_map] at hmem
      obtain ⟨t, ht, u, _, heq⟩ := hmem
      rw [← heq]
      dsimp only [AC0GateOp.eval]
      have hall_congr : ∀ (l : List ℕ) (p q : ℕ → Bool),
          (∀ s ∈ l, p s = q s) → l.all p = l.all q := fun l p q hpq => by
        induction l with
        | nil => rfl
        | cons a l ih =>
            simp only [List.all_cons, hpq a (List.mem_cons_self ..),
              ih fun s hs => hpq s (List.mem_cons_of_mem _ hs)]
      refine hall_congr _ _ _ fun s hs => ?_
      simp only [List.mem_map, List.mem_range] at hs
      obtain ⟨j, hj, rfl⟩ := hs
      simp only [hj, ↓reduceDIte]
      have htj : t * L + j < nVars := by
        calc t * L + j < t * L + L := Nat.add_lt_add_left hj _
          _ = (t + 1) * L := by ring
          _ ≤ θ * L := Nat.mul_le_mul_right L (Nat.succ_le_of_lt ht)
      rw [ac0EvalGates_append, ac0EvalGates_append]
      refine ac0EvalGates_lookup_lt w (termGates.take k) eval2 _ ?_
      have hev2_len : eval2.length = 2 * nVars := by
        dsimp only [eval2, eval1]; rw [ac0EvalGates_length_eq, ac0EvalGates_length_eq]
        simp [hpos_len, hneg_len]; omega
      rw [hev2_len]
      split_ifs
      · exact lt_of_lt_of_le htj (Nat.le_mul_of_pos_left _ (by omega))
      · simpa [two_mul] using Nat.add_lt_add_left htj nVars
    -- Final output wire `2 * nVars + nTerms`:
    dsimp only [AC0Circuit.eval]
    have hlen_pre : (posGates ++ negGates ++ termGates).length = 2 * nVars + nTerms := by
      simp [hpos_len, hneg_len, nTerms]; omega
    have hout : OracleCircuit.lookup (ac0EvalGates w gs []) (2 * nVars + nTerms) =
        outGate.eval w eval3 := by
      dsimp only [gs]
      have := ac0EvalGates_lookup_step w (posGates ++ negGates ++ termGates) [] outGate
      rw [List.append_nil, hlen_pre] at this
      rw [this]; congr 1
      dsimp only [eval3, eval2, eval1]; rw [ac0EvalGates_append, ac0EvalGates_append]
    rw [hout]
    dsimp only [outGate, AC0GateOp.eval]
    rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨s, hs, htrue⟩
      simp only [List.mem_map, List.mem_range] at hs
      obtain ⟨k, hk, rfl⟩ := hs
      rw [hterm_val k hk] at htrue
      have hmem : termGates[k]'hk ∈ termGates := List.getElem_mem hk
      simp only [termGates, List.mem_flatMap, List.mem_range, List.mem_map] at hmem
      obtain ⟨t, ht, u, hu, heq⟩ := hmem
      rw [← heq] at htrue
      dsimp only [AC0GateOp.eval] at htrue
      rw [List.all_eq_true] at htrue
      have hXu : X ⟨t, ht⟩ = u := funext fun j => by
        let litFn (jj : ℕ) : ℕ :=
          if hj : jj < L then if u ⟨jj, hj⟩ then t * L + jj else nVars + (t * L + jj) else 0
        have hmem_s : litFn j.val ∈ (List.range L).map litFn :=
          List.mem_map.mpr ⟨j.val, List.mem_range.mpr j.isLt, rfl⟩
        have hok := htrue (litFn j.val) hmem_s
        simp only [litFn, j.isLt, ↓reduceDIte] at hok
        have htj : t * L + j.val < nVars := by
          calc t * L + j.val < t * L + L := Nat.add_lt_add_left j.isLt _
            _ = (t + 1) * L := by ring
            _ ≤ θ * L := Nat.mul_le_mul_right L (Nat.succ_le_of_lt ht)
        cases huj : u j
        · simp only [huj, Bool.false_eq_true, ↓reduceIte] at hok
          rw [hneg_val (t * L + j.val) htj, lookup_matToWord X ⟨t, ht⟩ j] at hok
          simpa using hok
        · simp only [huj, ↓reduceIte] at hok
          rw [ac0EvalGates_lookup_lt w negGates eval1 (t * L + j.val)
              (by rw [ac0EvalGates_length_eq]; simp [hpos_len, htj]),
            hpos_val (t * L + j.val) htj, lookup_matToWord X ⟨t, ht⟩ j] at hok
          exact hok
      refine ⟨⟨t, ht⟩, ?_⟩
      rw [hXu]
      exact (Finset.mem_filter.mp (Finset.mem_toList.mp hu)).2
    · rintro ⟨t, ht⟩
      have hu_mem : X t ∈ acceptList :=
        Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
      let gTarget := AC0GateOp.andGate ((List.range L).map fun j =>
        if hj : j < L then
          if X t ⟨j, hj⟩ then t.val * L + j else nVars + (t.val * L + j)
        else 0)
      have hg_mem : gTarget ∈ termGates := by
        dsimp only [termGates]
        exact List.mem_flatMap.mpr ⟨t.val, List.mem_range.mpr t.isLt,
          List.mem_map.mpr ⟨X t, hu_mem, rfl⟩⟩
      obtain ⟨k, hk, hgk⟩ := List.mem_iff_getElem.mp hg_mem
      refine ⟨2 * nVars + k, List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩, ?_⟩
      rw [hterm_val k hk, hgk]
      dsimp only [gTarget, AC0GateOp.eval]
      rw [List.all_eq_true]
      intro s hs
      simp only [List.mem_map, List.mem_range] at hs
      obtain ⟨j, hj, rfl⟩ := hs
      simp only [hj, ↓reduceDIte]
      have htj : t.val * L + j < nVars := by
        calc t.val * L + j < t.val * L + L := Nat.add_lt_add_left hj _
          _ = (t.val + 1) * L := by ring
          _ ≤ θ * L := Nat.mul_le_mul_right L (Nat.succ_le_of_lt t.isLt)
      cases hXtj : X t ⟨j, hj⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hneg_val (t.val * L + j) htj, lookup_matToWord X t ⟨j, hj⟩, hXtj]; rfl
      · simp only [↓reduceIte]
        rw [ac0EvalGates_lookup_lt w negGates eval1 (t.val * L + j)
            (by rw [ac0EvalGates_length_eq]; simp [hpos_len, htj]),
          hpos_val (t.val * L + j) htj, lookup_matToWord X t ⟨j, hj⟩, hXtj]

/-- **Theorem 3.9 of Sherstov–Wu (hypercube-to-integer weight-bounded compressor):**
for any integers `n, θ ≥ 1`, letting `ℓ = ceilLog2 (n + 1)` and `L = 6 * ℓ`, there exists a
surjection `G : (Fin θ → Fin L → Bool) → (Fin n → ℕ)` onto `{v | vecWeight v ≤ θ}` such that:
1. For every polynomial `P : MvPolynomial (Fin θ × Fin L) ℝ`, the fiber average
   `v ↦ avg_{G⁻¹(v)} P` agrees on `{v | vecWeight v ≤ θ}` with a polynomial
   `R : MvPolynomial (Fin n) ℝ` of total degree at most `P.totalDegree / (ℓ + 1)`;
2. For every coordinate `i : Fin n`, `X ↦ decide (1 ≤ G X i)` is computed by an explicit
   `mod3`-free DNF `AC0Circuit` of depth `≤ 2` and size `≤ 2 * θ * L + θ * 2^L + 1`. -/
theorem sherstov_compressor {n θ : ℕ} (hn : 1 ≤ n) :
    let ℓ := ceilLog2 (n + 1)
    let L := 6 * ℓ
    ∃ G : (Fin θ → Fin L → Bool) → (Fin n → ℕ),
      (∀ X, vecWeight (G X) ≤ θ) ∧
      (∀ v : Fin n → ℕ, vecWeight v ≤ θ → (Finset.univ.filter fun X => G X = v).Nonempty) ∧
      (∀ P : MvPolynomial (Fin θ × Fin L) ℝ,
        ∃ R : MvPolynomial (Fin n) ℝ,
          R.totalDegree ≤ P.totalDegree / (ℓ + 1) ∧
          ∀ v : Fin n → ℕ, vecWeight v ≤ θ →
            let Gv := Finset.univ.filter fun X => G X = v
            ((Gv.card : ℝ)⁻¹ *
              ∑ X ∈ Gv, MvPolynomial.eval (fun p : Fin θ × Fin L => boolToReal (X p.1) p.2) P) =
            MvPolynomial.eval (fun i => (v i : ℝ)) R) ∧
      (∀ i : Fin n, ∃ (h_i : (Fin L → Bool) → Bool) (C : AC0Circuit),
        (∀ X : Fin θ → Fin L → Bool, decide (∃ t : Fin θ, h_i (X t) = true) = decide (1 ≤ G X i)) ∧
        C.varCount = θ * L ∧
        C.WellFormed ∧
        (∀ g ∈ C.gates, ∀ srcs, g ≠ AC0GateOp.mod3 srcs) ∧
        C.depth ≤ 2 ∧
        C.gates.length ≤ 2 * θ * L + θ * 2 ^ L + 1 ∧
        ∀ X : Fin θ → Fin L → Bool, C.eval (matToWord X) = decide (1 ≤ G X i)) := by
  classical
  let ℓ := ceilLog2 (n + 1)
  let L := 6 * ℓ
  obtain ⟨g, hcard_some, hcard_none, hg_ne, hg_avg⟩ := sherstov_encoding_lemma hn
  let G (X : Fin θ → Fin L → Bool) : Fin n → ℕ := sumOptBasis (fun t => g (X t))
  have hwtG : ∀ X, vecWeight (G X) ≤ θ := fun X => vecWeight_sumOptBasis_le _
  have h2ℓ : n + 1 ≤ 2 ^ ℓ := succ_le_two_pow_ceilLog2 n
  -- Every `y` with `sumOptBasis y = v` has the EXACT SAME product-fiber cardinality `fibCard v`:
  let fibCard (v : Fin n → ℕ) : ℝ :=
    ((2 ^ ℓ - n : ℕ) : ℝ) ^ (θ - vecWeight v) * ((2 : ℝ) ^ (5 * ℓ)) ^ θ
  have hfibCard_pos : ∀ v, 0 < fibCard v := fun v =>
    mul_pos (pow_pos (by exact_mod_cast (by omega : 0 < 2 ^ ℓ - n)) _) (by positivity)
  have hprod_card : ∀ (v : Fin n → ℕ) (y : Fin θ → Option (Fin n)), sumOptBasis y = v →
      ((Fintype.piFinset fun t => Finset.univ.filter fun x => g x = y t).card : ℝ) = fibCard v := fun v y hy => by
    rw [Fintype.card_piFinset, Nat.cast_prod]
    have hnone_cnt : (Finset.univ.filter fun t : Fin θ => y t = none).card = θ - vecWeight v := by
      have hdisj : Disjoint (Finset.univ.filter fun t : Fin θ => y t = none)
          (Finset.univ.filter fun t : Fin θ => (y t).isSome) :=
        Finset.disjoint_left.mpr fun t h1 h2 => by
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2
          rw [this] at *; simp_all
      have hunion : (Finset.univ.filter fun t : Fin θ => y t = none) ∪
          (Finset.univ.filter fun t : Fin θ => (y t).isSome) = Finset.univ := by
        ext t; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        cases y t <;> simp
      have hsome_eq : (Finset.univ.filter fun t : Fin θ => (y t).isSome).card = vecWeight v := by
        have hpart : (Finset.univ.filter fun t : Fin θ => (y t).isSome) =
            Finset.univ.biUnion fun i : Fin n => Finset.univ.filter fun t : Fin θ => y t = some i := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
          cases y t <;> simp
        have hpd : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin n)) : Set (Fin n))
            (fun i => Finset.univ.filter fun t : Fin θ => y t = some i) := fun i _ j _ hne =>
          Finset.disjoint_left.mpr fun t h1 h2 =>
            hne (Option.some.inj ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
        rw [hpart, Finset.card_biUnion hpd]
        dsimp only [vecWeight]; refine Finset.sum_congr rfl fun i _ => congrFun hy i
      have htot := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin, hsome_eq] at htot
      omega
    have hfac : ∀ t : Fin θ,
        ((Finset.univ.filter fun x => g x = y t).card : ℝ) =
          (if y t = none then ((2 ^ ℓ - n : ℕ) : ℝ) else 1) * (2 : ℝ) ^ (5 * ℓ) := fun t => by
      cases hy_t : y t with
      | none => rw [ite_t rfl, hcard_none]
      | some i => rw [ite_f (by simp), one_mul, hcard_some i]
    rw [Finset.prod_congr rfl fun t _ => hfac t, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Finset.prod_ite, Finset.prod_const_one, mul_one,
      Finset.prod_const, hnone_cnt]
  -- Partition `G⁻¹(v)` into disjoint `Fintype.piFinset`s indexed by `y ∈ Yv`:
  have hpart_G : ∀ v : Fin n → ℕ,
      (Finset.univ.filter fun X : Fin θ → Fin L → Bool => G X = v) =
        (Finset.univ.filter fun y : Fin θ → Option (Fin n) => sumOptBasis y = v).biUnion
          fun y => Fintype.piFinset fun t => Finset.univ.filter fun x => g x = y t := fun v => by
    ext X
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Fintype.mem_piFinset, G]
    constructor
    · intro h; exact ⟨fun t => g (X t), h, fun _ => rfl⟩
    · rintro ⟨y, hy, hX⟩
      have : (fun t => g (X t)) = y := funext hX
      rw [this]; exact hy
  have hdisj_G : ∀ v : Fin n → ℕ,
      Set.PairwiseDisjoint
        ((Finset.univ.filter fun y : Fin θ → Option (Fin n) => sumOptBasis y = v) :
          Set (Fin θ → Option (Fin n)))
        (fun y => Fintype.piFinset fun t => Finset.univ.filter fun x => g x = y t) := fun v y₁ _ y₂ _ hne =>
    Finset.disjoint_left.mpr fun X h1 h2 =>
      hne (funext fun t =>
        (Finset.mem_filter.mp (Fintype.mem_piFinset.mp h1 t)).2.symm.trans
          (Finset.mem_filter.mp (Fintype.mem_piFinset.mp h2 t)).2)
  refine ⟨G, hwtG, fun v hv => ?_, fun P => ?_, fun i => ?_⟩
  · -- Surjectivity: pick any `y` with `sumOptBasis y = v` and pick one preimage per slot via `hg_ne`:
    obtain ⟨y, hy⟩ := exists_optBasis_with_sum (θ := θ) v hv
    refine ⟨fun t => (hg_ne (y t)).choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    dsimp only [G]
    have hge : (fun t => g (hg_ne (y t)).choose) = y := funext fun t =>
      (Finset.mem_filter.mp (hg_ne (y t)).choose_spec).2
    rw [hge]; exact (Finset.mem_filter.mp hy).2
  · -- Degree compression: compose Lemma 3.8 + Corollary 2.13:
    obtain ⟨Q, hQ_deg, hQ_eval⟩ := sherstov_encoding_tensor g hg_ne hg_avg P
    obtain ⟨R, hR_deg, hR_eval⟩ := symmetrize_basis_poly Q
    refine ⟨R, hR_deg.trans hQ_deg, fun v hv => ?_⟩
    dsimp only
    let Yv := Finset.univ.filter fun y : Fin θ → Option (Fin n) => sumOptBasis y = v
    let Gv := Finset.univ.filter fun X : Fin θ → Fin L → Bool => G X = v
    have hGv_card : (Gv.card : ℝ) = (Yv.card : ℝ) * fibCard v := by
      dsimp only [Gv]; rw [hpart_G v, Finset.card_biUnion (hdisj_G v), Nat.cast_sum]
      rw [Finset.sum_congr rfl fun y hy => hprod_card v y (Finset.mem_filter.mp hy).2,
        Finset.sum_const, nsmul_eq_mul]
    rw [hGv_card, mul_inv, mul_assoc]
    rw [hpart_G v, Finset.sum_biUnion (hdisj_G v), Finset.mul_sum]
    have hinner : ∀ y ∈ Yv,
        (fibCard v)⁻¹ *
          ∑ X ∈ Fintype.piFinset (fun t => Finset.univ.filter fun x => g x = y t),
            MvPolynomial.eval (fun p : Fin θ × Fin L => boolToReal (X p.1) p.2) P =
        MvPolynomial.eval (fun p : Fin θ × Fin n => optToBasis (y p.1) p.2) Q := fun y hy => by
      rw [← hprod_card v y (Finset.mem_filter.mp hy).2]
      exact hQ_eval y
    rw [Finset.sum_congr rfl hinner]
    exact hR_eval v hv
  · -- Explicit DNF `AC0Circuit` witness for `OR*_θ(G(X)_i) = decide (1 ≤ G X i)`:
    let h_i (u : Fin L → Bool) : Bool := decide (g u = some i)
    obtain ⟨hwf, hnomod, hdep, hsz, hev⟩ := blockDisjDNF_spec θ L h_i
    have heq_h : ∀ X : Fin θ → Fin L → Bool,
        decide (∃ t : Fin θ, h_i (X t) = true) = decide (1 ≤ G X i) := fun X => by
      congr 1; refine propext ?_
      dsimp only [h_i, G, sumOptBasis]
      rw [Nat.one_le_iff_ne_zero, ne_eq, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      push Not
      constructor
      · rintro ⟨t, ht⟩; exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, of_decide_eq_true ht⟩⟩
      · rintro ⟨t, ht⟩; exact ⟨t, decide_eq_true (Finset.mem_filter.mp ht).2⟩
    exact ⟨h_i, blockDisjDNF θ L h_i, heq_h, rfl, hwf, hnomod, hdep, hsz,
      fun X => (hev X).trans (heq_h X)⟩



/-! ## Section 4: Layered Monotone `AC⁰` Circuits and Depth-`+2` Merged Composition -/

/-- A layered `AC⁰` circuit (unbounded fan-in `AND`/`OR` layers over `varCount` inputs,
optionally with depth-`0` negated inputs when `negated = true`). Each entry `(isAnd, gs)` of
`layers` consists of `gs.length` gates of type `andGate` (if `isAnd = true`) or `orGate` (if
`isAnd = false`) referencing strictly earlier wires, so compiling to `AC0Circuit` preserves
acyclicity, `mod3`-freeness, monotonicity (`negated = false`), depth `≤ layers.length`, and exact
gate count. -/
structure LayeredCircuit where
  varCount : ℕ
  negated : Bool
  layers : List (Bool × List (List ℕ))
  output : ℕ

/-- Initial wire count of a `LayeredCircuit` before any `AND`/`OR` layers (`varCount` if monotone,
`2 * varCount` if negated literals are included). -/
def LayeredCircuit.baseWires (C : LayeredCircuit) : ℕ :=
  if C.negated then 2 * C.varCount else C.varCount

/-- Total wire count after evaluating a list of layers starting from `w` wires. -/
def LayeredCircuit.wiresAfter (w : ℕ) : List (Bool × List (List ℕ)) → ℕ
  | [] => w
  | L :: ls => LayeredCircuit.wiresAfter (w + L.2.length) ls

/-- Validity of a sequence of layers starting from `w` wires: every gate in every layer references
only wire indices strictly below the wire count prior to that layer. -/
def LayeredCircuit.LayersValid (w : ℕ) : List (Bool × List (List ℕ)) → Prop
  | [] => True
  | L :: ls => (∀ srcs ∈ L.2, ∀ s ∈ srcs, s < w) ∧ LayeredCircuit.LayersValid (w + L.2.length) ls

/-- Validity of a `LayeredCircuit`: all layer wire references are strictly layered and `output`
is a valid wire index. -/
def LayeredCircuit.Valid (C : LayeredCircuit) : Prop :=
  LayeredCircuit.LayersValid C.baseWires C.layers ∧
    C.output < LayeredCircuit.wiresAfter C.baseWires C.layers

/-- Strictly monotone layered circuit whose bottom (`layer 0`) gates are `AND` gates, and whose
higher layers (`≥ 1`) never read depth-`0` input wires directly (`all wires in layer ≥ 1 are
`≥ varCount``) with `varCount ≤ output`. This invariant is preserved under `AND`-layer-merged
composition with `AND-OR-AND` compressors and under De Morgan dualization of `OR-AND` circuits. -/
def LayeredCircuit.IsBottomAndMonotone (C : LayeredCircuit) : Prop :=
  C.negated = false ∧ C.Valid ∧ C.varCount ≤ C.output ∧
    match C.layers with
    | [] => False
    | (isAnd, _) :: rest =>
        isAnd = true ∧
        ∀ L ∈ rest, ∀ srcs ∈ L.2, ∀ s ∈ srcs, C.varCount ≤ s

/-- Maximum fan-in of the bottom (`layer 0`) gates of a `LayeredCircuit`. -/
def LayeredCircuit.bottomFanIn (C : LayeredCircuit) : ℕ :=
  match C.layers with
  | [] => 0
  | L :: _ => L.2.foldl (fun acc srcs => max acc srcs.length) 0

/-- Compile a single layer `(isAnd, gs)` into a list of `AC0GateOp`s. -/
def LayeredCircuit.layerToGates (L : Bool × List (List ℕ)) : List AC0GateOp :=
  L.2.map fun srcs => if L.1 then AC0GateOp.andGate srcs else AC0GateOp.orGate srcs

/-- Compile a `LayeredCircuit` into a standard `AC0Circuit`. -/
def LayeredCircuit.toAC0Circuit (C : LayeredCircuit) : AC0Circuit :=
  let posGates := (List.range C.varCount).map AC0GateOp.input
  let negGates := if C.negated then (List.range C.varCount).map AC0GateOp.neg else []
  let layGates := C.layers.flatMap LayeredCircuit.layerToGates
  { varCount := C.varCount
    gates := posGates ++ negGates ++ layGates
    output := C.output }

/-- Parallel layer-by-layer wire evaluation of a `LayeredCircuit` on an input word `w`. -/
def LayeredCircuit.evalLayers (prev : List Bool) : List (Bool × List (List ℕ)) → List Bool
  | [] => prev
  | L :: ls =>
      let next := prev ++ L.2.map fun srcs =>
        if L.1 then srcs.all (OracleCircuit.lookup prev)
        else srcs.any (OracleCircuit.lookup prev)
      LayeredCircuit.evalLayers next ls

/-- Base wire values of a `LayeredCircuit` on word `w`. -/
def LayeredCircuit.evalBase (C : LayeredCircuit) (w : Word) : List Bool :=
  let pos := (List.range C.varCount).map (OracleCircuit.lookup w)
  if C.negated then pos ++ (List.range C.varCount).map (fun i => !(OracleCircuit.lookup w i))
  else pos

/-- Output bit of a `LayeredCircuit` evaluated layer-by-layer on `w`. -/
def LayeredCircuit.eval (C : LayeredCircuit) (w : Word) : Bool :=
  OracleCircuit.lookup (LayeredCircuit.evalLayers (C.evalBase w) C.layers) C.output

/-- Wire lookup into `List.ofFn x` at index `r < n` equals `x ⟨r, hr⟩`. -/
theorem lookup_ofFn {n : ℕ} (x : Fin n → Bool) (r : ℕ) (hr : r < n) :
    OracleCircuit.lookup (List.ofFn x) r = x ⟨r, hr⟩ := by
  dsimp only [OracleCircuit.lookup]
  rw [List.getElem?_eq_getElem (by simp; exact hr), Option.getD_some, List.getElem_ofFn]

private theorem ac0EvalGates_layerToGates (w : Word) (L : Bool × List (List ℕ)) (prev : List Bool)
    (hvalid : ∀ srcs ∈ L.2, ∀ s ∈ srcs, s < prev.length) :
    ac0EvalGates w (LayeredCircuit.layerToGates L) prev =
      prev ++ L.2.map fun srcs =>
        if L.1 then srcs.all (OracleCircuit.lookup prev)
        else srcs.any (OracleCircuit.lookup prev) := by
  rcases L with ⟨isAnd, gs⟩
  have hgen : ∀ (l : List (List ℕ)) (acc : List Bool),
      prev.length ≤ acc.length →
      (∀ i < prev.length, OracleCircuit.lookup acc i = OracleCircuit.lookup prev i) →
      (∀ srcs ∈ l, ∀ s ∈ srcs, s < prev.length) →
      ac0EvalGates w (l.map fun srcs =>
        if isAnd then AC0GateOp.andGate srcs else AC0GateOp.orGate srcs) acc =
        acc ++ l.map fun srcs =>
          if isAnd then srcs.all (OracleCircuit.lookup prev)
          else srcs.any (OracleCircuit.lookup prev) := fun l => by
    induction l with
    | nil => intro acc _ _ _; simp [ac0EvalGates]
    | cons srcs l ih =>
        intro acc hlen hpref hv
        unfold ac0EvalGates
        rw [List.map_cons, List.foldl_cons]
        have hsrcs := hv srcs (List.mem_cons_self ..)
        have hval : (if isAnd then AC0GateOp.andGate srcs else AC0GateOp.orGate srcs).eval w acc =
            if isAnd then srcs.all (OracleCircuit.lookup prev)
            else srcs.any (OracleCircuit.lookup prev) := by
          cases isAnd
          · simp only [Bool.false_eq_true, ↓reduceIte, AC0GateOp.eval]
            rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
            exact ⟨fun ⟨s, hs, ht⟩ => ⟨s, hs, by rwa [← hpref s (hsrcs s hs)]⟩,
              fun ⟨s, hs, ht⟩ => ⟨s, hs, by rwa [hpref s (hsrcs s hs)]⟩⟩
          · simp only [↓reduceIte, AC0GateOp.eval]
            rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
            exact ⟨fun h s hs => by rw [← hpref s (hsrcs s hs)]; exact h s hs,
              fun h s hs => by rw [hpref s (hsrcs s hs)]; exact h s hs⟩
        rw [hval]
        have hrec := ih (acc ++ [if isAnd then srcs.all (OracleCircuit.lookup prev)
            else srcs.any (OracleCircuit.lookup prev)])
          (by rw [List.length_append]; omega)
          (fun i hi => by
            have hlt : i < acc.length := lt_of_lt_of_le hi hlen
            dsimp only [OracleCircuit.lookup]
            rw [List.getElem?_append_left hlt]
            exact hpref i hi)
          (fun srcs' hs' => hv srcs' (List.mem_cons_of_mem _ hs'))
        dsimp only [ac0EvalGates] at hrec
        rw [hrec, List.append_assoc, List.singleton_append, List.map_cons]
  exact hgen gs prev le_rfl (fun _ _ => rfl) hvalid

private theorem ac0EvalGates_pos_neg (w : Word) (n : ℕ) (neg : Bool) :
    ac0EvalGates w
      ((List.range n).map AC0GateOp.input ++
        if neg then (List.range n).map AC0GateOp.neg else []) [] =
      (let pos := (List.range n).map (OracleCircuit.lookup w)
       if neg then pos ++ (List.range n).map (fun i => !(OracleCircuit.lookup w i)) else pos) := by
  have hpos : ∀ m : ℕ, ac0EvalGates w ((List.range m).map AC0GateOp.input) [] =
      (List.range m).map (OracleCircuit.lookup w) := fun m => by
    induction m with
    | zero => rfl
    | succ m ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.map_append,
          List.map_singleton]
        unfold ac0EvalGates at ih ⊢
        rw [List.foldl_append, ih]
        simp [AC0GateOp.eval]
  unfold ac0EvalGates
  rw [List.foldl_append]
  have hpos' : ((List.range n).map AC0GateOp.input).foldl (fun acc g => acc ++ [g.eval w acc]) [] =
      (List.range n).map (OracleCircuit.lookup w) := hpos n
  rw [hpos']
  cases neg
  · simp
  · simp only [↓reduceIte]
    have hneg : ∀ m : ℕ, m ≤ n →
        ((List.range m).map AC0GateOp.neg).foldl (fun acc g => acc ++ [g.eval w acc])
          ((List.range n).map (OracleCircuit.lookup w)) =
        (List.range n).map (OracleCircuit.lookup w) ++
          (List.range m).map (fun i => !(OracleCircuit.lookup w i)) := fun m => by
      induction m with
      | zero => intro _; simp
      | succ m ih =>
          intro hm
          rw [List.range_succ, List.map_append, List.map_singleton, List.map_append,
            List.map_singleton, List.foldl_append, ih (by omega), ← List.append_assoc]
          dsimp only [List.foldl_cons, List.foldl_nil, AC0GateOp.eval]
          congr 2; congr 1
          have hlt : m < ((List.range n).map (OracleCircuit.lookup w)).length := by simp; omega
          dsimp only [OracleCircuit.lookup]
          rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt, Option.getD_some,
            List.getElem_map, List.getElem_range]
          rfl
    exact hneg n le_rfl

private theorem wiresAfter_eq (w : ℕ) (ls : List (Bool × List (List ℕ))) :
    LayeredCircuit.wiresAfter w ls = w + (ls.flatMap LayeredCircuit.layerToGates).length := by
  induction ls generalizing w with
  | nil => simp [LayeredCircuit.wiresAfter]
  | cons L ls ih =>
      simp only [LayeredCircuit.wiresAfter, List.flatMap_cons, List.length_append, ih,
        LayeredCircuit.layerToGates, List.length_map]
      omega

private theorem evalBase_length (C : LayeredCircuit) (w : Word) :
    (C.evalBase w).length = C.baseWires := by
  dsimp only [LayeredCircuit.evalBase, LayeredCircuit.baseWires]
  cases C.negated
  · simp
  · simp; omega

private theorem ac0Depths_layer_step (L : Bool × List (List ℕ)) (ds : List ℕ) (k : ℕ)
    (hvalid : ∀ srcs ∈ L.2, ∀ s ∈ srcs, s < ds.length)
    (hd : ∀ d ∈ ds, d ≤ k) :
    let ds' := (LayeredCircuit.layerToGates L).foldl (fun acc g => acc ++ [ac0GateDepth acc g]) ds
    ds'.length = ds.length + L.2.length ∧ (∀ d ∈ ds', d ≤ k + 1) := by
  rcases L with ⟨isAnd, gs⟩
  have hgen : ∀ (l : List (List ℕ)) (acc : List ℕ),
      ds.length ≤ acc.length →
      (∀ i < ds.length, acc.getD i 0 ≤ k) →
      (∀ d ∈ acc, d ≤ k + 1) →
      (∀ srcs ∈ l, ∀ s ∈ srcs, s < ds.length) →
      let out := (l.map fun srcs =>
        if isAnd then AC0GateOp.andGate srcs else AC0GateOp.orGate srcs).foldl
        (fun a g => a ++ [ac0GateDepth a g]) acc
      out.length = acc.length + l.length ∧ (∀ d ∈ out, d ≤ k + 1) := fun l => by
    induction l with
    | nil => intro acc _ _ hacc _; exact ⟨by simp, hacc⟩
    | cons srcs l ih =>
        intro acc hlen hpref hacc hv
        have hsrcs := hv srcs (List.mem_cons_self ..)
        have hgd : ac0GateDepth acc
            (if isAnd then AC0GateOp.andGate srcs else AC0GateOp.orGate srcs) ≤ k + 1 := by
          have hfold : ∀ (ss : List ℕ) (init : ℕ), init ≤ k →
              (∀ s ∈ ss, s < ds.length) →
              ss.foldl (fun a s => max a (acc.getD s 0)) init ≤ k := fun ss => by
            induction ss with
            | nil => intro init hi _; exact hi
            | cons s ss ihs =>
                intro init hi hss
                rw [List.foldl_cons]
                exact ihs _ (max_le hi (hpref s (hss s (List.mem_cons_self ..))))
                  fun s' hs' => hss s' (List.mem_cons_of_mem _ hs')
          cases isAnd <;> simp only [Bool.false_eq_true, ↓reduceIte, ac0GateDepth]
          · have := hfold srcs 0 (Nat.zero_le k) hsrcs; omega
          · have := hfold srcs 0 (Nat.zero_le k) hsrcs; omega
        have hrec := ih (acc ++ [ac0GateDepth acc
            (if isAnd then AC0GateOp.andGate srcs else AC0GateOp.orGate srcs)])
          (by rw [List.length_append]; omega)
          (fun i hi => by
            have hlt : i < acc.length := lt_of_lt_of_le hi hlen
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
              ← List.getD_eq_getElem?_getD]
            exact hpref i hi)
          (fun d hm => by
            rcases List.mem_append.mp hm with hm | hm
            · exact hacc d hm
            · rw [List.mem_singleton.mp hm]; exact hgd)
          (fun srcs' hs' => hv srcs' (List.mem_cons_of_mem _ hs'))
        simp only [List.map_cons, List.foldl_cons]
        exact ⟨by rw [hrec.1, List.length_append, List.length_singleton, List.length_cons]; omega, hrec.2⟩
  exact hgen gs ds le_rfl
    (fun i hi => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact hd _ (List.getElem_mem hi))
    (fun d hm => (hd d hm).trans (Nat.le_succ k)) hvalid

/-- Soundness of compiling any valid `LayeredCircuit` into an `AC0Circuit`: preserves well-formedness,
`mod3`-freeness, monotonicity (when `negated = false`), depth `≤ layers.length`, exact gate count,
and functional equivalence on every input word. -/
theorem LayeredCircuit.toAC0Circuit_spec (C : LayeredCircuit) (hV : C.Valid) :
    C.toAC0Circuit.varCount = C.varCount ∧
    C.toAC0Circuit.WellFormed ∧
    (∀ g ∈ C.toAC0Circuit.gates, ∀ srcs, g ≠ AC0GateOp.mod3 srcs) ∧
    (C.negated = false → ∀ g ∈ C.toAC0Circuit.gates, ∀ s, g ≠ AC0GateOp.neg s) ∧
    C.toAC0Circuit.depth ≤ C.layers.length ∧
    C.toAC0Circuit.gates.length = LayeredCircuit.wiresAfter C.baseWires C.layers ∧
    ∀ w : Word, C.toAC0Circuit.eval w = C.eval w := by
  let posGates := (List.range C.varCount).map AC0GateOp.input
  let negGates := if C.negated then (List.range C.varCount).map AC0GateOp.neg else []
  let layGates := C.layers.flatMap LayeredCircuit.layerToGates
  have hbase_len : (posGates ++ negGates).length = C.baseWires := by
    dsimp only [posGates, negGates, LayeredCircuit.baseWires]
    cases C.negated
    · simp
    · simp; omega
  have hgs_len : C.toAC0Circuit.gates.length = LayeredCircuit.wiresAfter C.baseWires C.layers := by
    dsimp only [LayeredCircuit.toAC0Circuit]
    rw [List.length_append, hbase_len, wiresAfter_eq]
  have hnomod : ∀ g ∈ C.toAC0Circuit.gates, ∀ srcs, g ≠ AC0GateOp.mod3 srcs := by
    intro g hg srcs
    dsimp only [LayeredCircuit.toAC0Circuit] at hg
    rcases List.mem_append.mp hg with h1 | h2
    · rcases List.mem_append.mp h1 with hpos | hneg
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hpos; simp
      · cases hcn : C.negated
        · simp [hcn] at hneg
        · simp only [hcn, ↓reduceIte, List.mem_map] at hneg
          obtain ⟨_, _, rfl⟩ := hneg; simp
    · obtain ⟨L, _, hL⟩ := List.mem_flatMap.mp h2
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hL
      cases L.1 <;> simp
  have hnoneg : C.negated = false → ∀ g ∈ C.toAC0Circuit.gates, ∀ s, g ≠ AC0GateOp.neg s := by
    intro hcn g hg s
    dsimp only [LayeredCircuit.toAC0Circuit] at hg
    rcases List.mem_append.mp hg with h1 | h2
    · rcases List.mem_append.mp h1 with hpos | hneg
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hpos; simp
      · simp [hcn] at hneg
    · obtain ⟨L, _, hL⟩ := List.mem_flatMap.mp h2
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hL
      cases L.1 <;> simp
  have hwf : C.toAC0Circuit.WellFormed := by
    refine ⟨by rw [hgs_len]; exact hV.2, fun idx => ?_⟩
    have hidx : idx.val < (posGates ++ negGates ++ layGates).length := idx.isLt
    let allGates := posGates ++ negGates ++ layGates
    change (allGates[idx.val]'hidx).valid C.varCount idx.val = true
    by_cases h1 : idx.val < (posGates ++ negGates).length
    · dsimp only [allGates]
      rw [List.getElem_append_left h1]
      by_cases h0 : idx.val < posGates.length
      · rw [List.getElem_append_left h0]
        simp only [posGates, List.getElem_map, List.getElem_range, AC0GateOp.valid, decide_eq_true_eq]
        simp only [posGates, List.length_map, List.length_range] at h0; exact h0
      · rw [List.getElem_append_right (Nat.le_of_not_lt h0)]
        cases hcn : C.negated
        · simp [posGates, negGates, hcn] at h0 h1; omega
        · simp only [negGates, hcn, ↓reduceIte, List.getElem_map, List.getElem_range,
            AC0GateOp.valid, decide_eq_true_eq]
          have hplen : posGates.length = C.varCount := by simp [posGates]
          simp only [posGates, negGates, hcn, ↓reduceIte, List.length_append, List.length_map,
            List.length_range] at h0 h1
          omega
    · dsimp only [allGates]
      rw [List.getElem_append_right (Nat.le_of_not_lt h1)]
      have hlay_valid : ∀ (ls : List (Bool × List (List ℕ))) (w k : ℕ)
          (hk : k < (ls.flatMap LayeredCircuit.layerToGates).length),
          LayeredCircuit.LayersValid w ls →
          let xs := ls.flatMap LayeredCircuit.layerToGates
          (xs[k]'hk).valid C.varCount (w + k) = true := fun ls => by
        induction ls with
        | nil => intro _ _ hk _; simp at hk
        | cons L ls ih =>
            intro w k hk ⟨hL, hls⟩
            dsimp only
            by_cases hkL : k < (LayeredCircuit.layerToGates L).length
            · have hflat : (L :: ls).flatMap LayeredCircuit.layerToGates =
                  LayeredCircuit.layerToGates L ++ ls.flatMap LayeredCircuit.layerToGates :=
                List.flatMap_cons
              let lhs := (L :: ls).flatMap LayeredCircuit.layerToGates
              let rhs := LayeredCircuit.layerToGates L ++ ls.flatMap LayeredCircuit.layerToGates
              let lgL := LayeredCircuit.layerToGates L
              have hget1 : lhs[k]'hk = lgL[k]'hkL := by
                have heq : lhs[k]'hk = rhs[k]'(by dsimp only [rhs]; rw [← hflat]; exact hk) := by congr 1
                rw [heq]; exact List.getElem_append_left hkL
              have hkL2 : k < L.2.length := by simpa [LayeredCircuit.layerToGates] using hkL
              have hget2 : lgL[k]'hkL =
                  (if L.1 then AC0GateOp.andGate (L.2[k]'hkL2) else AC0GateOp.orGate (L.2[k]'hkL2)) :=
                List.getElem_map _
              change (lhs[k]'hk).valid C.varCount (w + k) = true
              rw [hget1, hget2]
              have hsrc : L.2[k]'hkL2 ∈ L.2 := List.getElem_mem hkL2
              cases L.1 <;> simp only [Bool.false_eq_true, ↓reduceIte, AC0GateOp.valid,
                List.all_eq_true, decide_eq_true_eq]
              · exact fun s hs => (hL _ hsrc s hs).trans_le (Nat.le_add_right w k)
              · exact fun s hs => (hL _ hsrc s hs).trans_le (Nat.le_add_right w k)
            · simp only [List.flatMap_cons, List.getElem_append_right (Nat.le_of_not_lt hkL)]
              have hk' : k - (LayeredCircuit.layerToGates L).length <
                  (ls.flatMap LayeredCircuit.layerToGates).length := by
                simp only [List.flatMap_cons, List.length_append] at hk; omega
              have hrec := ih (w + L.2.length) (k - (LayeredCircuit.layerToGates L).length) hk' hls
              have heq : w + L.2.length + (k - (LayeredCircuit.layerToGates L).length) = w + k := by
                simp only [LayeredCircuit.layerToGates, List.length_map] at hkL ⊢; omega
              rwa [heq] at hrec
      have hk : idx.val - (posGates ++ negGates).length < layGates.length := by
        rw [List.length_append] at hidx; omega
      have hres := hlay_valid C.layers C.baseWires (idx.val - (posGates ++ negGates).length) hk hV.1
      have heq : C.baseWires + (idx.val - (posGates ++ negGates).length) = idx.val := by omega
      rwa [heq] at hres
  have hdep : C.toAC0Circuit.depth ≤ C.layers.length := by
    dsimp only [AC0Circuit.depth, LayeredCircuit.toAC0Circuit, ac0Depths]
    rw [List.foldl_append]
    set ds0 := (posGates ++ negGates).foldl (fun acc g => acc ++ [ac0GateDepth acc g]) []
    have hds0 : ds0.length = C.baseWires ∧ ∀ d ∈ ds0, d ≤ 0 := by
      have hstep : ∀ (l : List AC0GateOp) (acc : List ℕ),
          (∀ d ∈ acc, d ≤ 0) →
          (∀ g ∈ l, (∃ i, g = AC0GateOp.input i) ∨ (∃ s, g = AC0GateOp.neg s)) →
          let out := l.foldl (fun a g => a ++ [ac0GateDepth a g]) acc
          out.length = acc.length + l.length ∧ ∀ d ∈ out, d ≤ 0 := fun l => by
        induction l with
        | nil => intro acc ha _; exact ⟨by simp, ha⟩
        | cons g l ih =>
            intro acc ha hl
            rw [List.foldl_cons]
            have hgd : ac0GateDepth acc g ≤ 0 := by
              rcases hl g (List.mem_cons_self ..) with ⟨i, rfl⟩ | ⟨s, rfl⟩
              · rfl
              · dsimp only [ac0GateDepth]
                by_cases hs : s < acc.length
                · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs, Option.getD_some]
                  exact ha _ (List.getElem_mem hs)
                · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hs)]; simp
            have hrec := ih (acc ++ [ac0GateDepth acc g])
              (fun d hm => by
                rcases List.mem_append.mp hm with hm | hm
                · exact ha d hm
                · rw [List.mem_singleton.mp hm]; exact hgd)
              (fun g' hg' => hl g' (List.mem_cons_of_mem _ hg'))
            exact ⟨by rw [hrec.1, List.length_append, List.length_singleton, List.length_cons]; omega, hrec.2⟩
      have hres := hstep (posGates ++ negGates) [] (fun _ h => by simp at h) (fun g hg => by
        rcases List.mem_append.mp hg with hp | hn
        · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp; exact Or.inl ⟨i, rfl⟩
        · cases hcn : C.negated
          · simp [negGates, hcn] at hn
          · simp only [negGates, hcn, ↓reduceIte, List.mem_map] at hn
            obtain ⟨s, _, rfl⟩ := hn; exact Or.inr ⟨s, rfl⟩)
      exact ⟨by rw [hres.1, List.length_nil, zero_add, hbase_len], hres.2⟩
    have hfold_ls : ∀ (ls : List (Bool × List (List ℕ))) (ds : List ℕ) (k : ℕ),
        LayeredCircuit.LayersValid ds.length ls → (∀ d ∈ ds, d ≤ k) →
        ∀ d ∈ (ls.flatMap LayeredCircuit.layerToGates).foldl
          (fun acc g => acc ++ [ac0GateDepth acc g]) ds, d ≤ k + ls.length := fun ls => by
      induction ls with
      | nil => intro ds k _ hd d hm; simpa using hd d hm
      | cons L ls ih =>
          intro ds k ⟨hL, hls⟩ hd
          rw [List.flatMap_cons, List.foldl_append]
          obtain ⟨hlen', hd'⟩ := ac0Depths_layer_step L ds k hL hd
          have hrec := ih _ (k + 1) (by rw [hlen']; exact hls) hd'
          simpa [Nat.add_assoc, Nat.add_comm 1] using hrec
    have hall := hfold_ls C.layers ds0 0 (by rw [hds0.1]; exact hV.1) hds0.2
    have hmax : ∀ (l : List ℕ) (acc : ℕ), acc ≤ C.layers.length →
        (∀ d ∈ l, d ≤ C.layers.length) → l.foldl max acc ≤ C.layers.length := fun l => by
      induction l with
      | nil => intro _ ha _; exact ha
      | cons d l ih =>
          intro acc ha hl; rw [List.foldl_cons]
          exact ih _ (max_le ha (hl d (List.mem_cons_self ..)))
            fun d' hd' => hl d' (List.mem_cons_of_mem _ hd')
    exact hmax _ 0 (Nat.zero_le _) fun d hd => by simpa using hall d hd
  have heval : ∀ w : Word, C.toAC0Circuit.eval w = C.eval w := fun w => by
    dsimp only [AC0Circuit.eval, LayeredCircuit.toAC0Circuit, LayeredCircuit.eval]
    have happ : ∀ (g1 g2 : List AC0GateOp) (acc : List Bool),
        ac0EvalGates w (g1 ++ g2) acc = ac0EvalGates w g2 (ac0EvalGates w g1 acc) :=
      fun _ _ _ => List.foldl_append
    rw [happ, ac0EvalGates_pos_neg]
    congr 1
    have hrun : ∀ (ls : List (Bool × List (List ℕ))) (prev : List Bool),
        LayeredCircuit.LayersValid prev.length ls →
        ac0EvalGates w (ls.flatMap LayeredCircuit.layerToGates) prev =
          LayeredCircuit.evalLayers prev ls := fun ls => by
      induction ls with
      | nil => intro _ _; rfl
      | cons L ls ih =>
          intro prev ⟨hL, hls⟩
          rw [List.flatMap_cons, happ, ac0EvalGates_layerToGates w L prev hL]
          dsimp only [LayeredCircuit.evalLayers]
          exact ih _ (by rw [List.length_append, List.length_map]; exact hls)
    exact hrun C.layers (C.evalBase w) (by rw [evalBase_length]; exact hV.1)
  exact ⟨rfl, hwf, hnomod, hnoneg, hdep, hgs_len, heval⟩

/-- De Morgan dual of a monotone (`negated = false`) `LayeredCircuit`: flips every `AND ↔ OR`
layer without changing `varCount`, `layers.length`, or gate counts. -/
def LayeredCircuit.dual (C : LayeredCircuit) : LayeredCircuit :=
  { varCount := C.varCount
    negated := false
    layers := C.layers.map fun L => (!L.1, L.2)
    output := C.output }

/-- `LayeredCircuit.dual` preserves validity, gate count, and depth, and computes `¬C(¬w)` on
every monotone circuit. -/
theorem LayeredCircuit.dual_spec (C : LayeredCircuit) (hneg : C.negated = false) (hV : C.Valid) :
    C.dual.Valid ∧
    C.dual.layers.length = C.layers.length ∧
    LayeredCircuit.wiresAfter C.dual.baseWires C.dual.layers =
      LayeredCircuit.wiresAfter C.baseWires C.layers ∧
    ∀ x : Fin C.varCount → Bool,
      C.dual.eval (List.ofFn fun i => !x i) = !(C.eval (List.ofFn x)) := by
  have hbw : C.dual.baseWires = C.baseWires := by
    simp [LayeredCircuit.dual, LayeredCircuit.baseWires, hneg]
  have hwa : ∀ w ls, LayeredCircuit.wiresAfter w (ls.map fun L => (!L.1, L.2)) =
      LayeredCircuit.wiresAfter w ls := fun w ls => by
    induction ls generalizing w with
    | nil => rfl
    | cons L ls ih => exact ih (w + L.2.length)
  have hlv : ∀ w ls, LayeredCircuit.LayersValid w ls →
      LayeredCircuit.LayersValid w (ls.map fun L => (!L.1, L.2)) := fun w ls => by
    induction ls generalizing w with
    | nil => intro _; trivial
    | cons L ls ih => intro ⟨hL, hls⟩; exact ⟨hL, ih _ hls⟩
  refine ⟨⟨by rw [hbw]; exact hlv _ _ hV.1,
      by rw [hbw]; dsimp only [LayeredCircuit.dual]; rw [hwa]; exact hV.2⟩,
    by simp [LayeredCircuit.dual], by rw [hbw]; dsimp only [LayeredCircuit.dual]; exact hwa _ _, fun x => ?_⟩
  have hstep : ∀ (ls : List (Bool × List (List ℕ))) (prev1 prev2 : List Bool),
      prev1.length = prev2.length →
      (∀ i < prev1.length, OracleCircuit.lookup prev1 i = !(OracleCircuit.lookup prev2 i)) →
      LayeredCircuit.LayersValid prev1.length ls →
      let out1 := LayeredCircuit.evalLayers prev1 (ls.map fun L => (!L.1, L.2))
      let out2 := LayeredCircuit.evalLayers prev2 ls
      out1.length = out2.length ∧
        ∀ i < out1.length, OracleCircuit.lookup out1 i = !(OracleCircuit.lookup out2 i) := fun ls => by
    induction ls with
    | nil => intro _ _ hlen hinv _; exact ⟨hlen, hinv⟩
    | cons L ls ih =>
        intro prev1 prev2 hlen hinv ⟨hL, hls⟩
        dsimp only [List.map_cons, LayeredCircuit.evalLayers]
        have hlt_eq : (prev1 ++ L.2.map fun srcs =>
            if !L.1 then srcs.all (OracleCircuit.lookup prev1)
            else srcs.any (OracleCircuit.lookup prev1)).length =
          (prev2 ++ L.2.map fun srcs =>
            if L.1 then srcs.all (OracleCircuit.lookup prev2)
            else srcs.any (OracleCircuit.lookup prev2)).length := by simp [hlen]
        refine ih _ _ hlt_eq (fun i hi => ?_) (by rw [List.length_append, List.length_map]; exact hls)
        by_cases hi1 : i < prev1.length
        · have hi2 : i < prev2.length := by omega
          dsimp only [OracleCircuit.lookup]
          rw [List.getElem?_append_left hi1,
            List.getElem?_append_left hi2]
          exact hinv i hi1
        · have hi2 : ¬ i < prev2.length := by omega
          have hk : i - prev1.length < L.2.length := by simp at hi; omega
          have hsrc : L.2[i - prev1.length]'hk ∈ L.2 := List.getElem_mem hk
          dsimp only [OracleCircuit.lookup]
          rw [List.getElem?_append_right (Nat.le_of_not_lt hi1),
            List.getElem?_eq_getElem (by simp; omega), Option.getD_some, List.getElem_map,
            List.getElem?_append_right (Nat.le_of_not_lt hi2),
            List.getElem?_eq_getElem (by simp; omega), Option.getD_some, List.getElem_map]
          have hget_eq : L.2[i - prev2.length]'(by omega) = L.2[i - prev1.length]'hk := by
            congr 1; omega
          rw [hget_eq]
          by_cases hL1 : L.1 = true
          · simp only [hL1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            rw [Bool.eq_iff_iff, List.any_eq_true]
            simp only [Bool.not_eq_true', List.all_eq_false]
            exact ⟨fun ⟨s, hs, ht⟩ => ⟨s, hs, by rw [hinv s (hL _ hsrc s hs)] at ht; simpa using ht⟩,
              fun ⟨s, hs, hf⟩ => ⟨s, hs, by rw [hinv s (hL _ hsrc s hs)]; simpa using hf⟩⟩
          · have hL1f : L.1 = false := Bool.eq_false_iff.mpr hL1
            simp only [hL1f, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
            rw [Bool.eq_iff_iff, List.all_eq_true]
            simp only [Bool.not_eq_true', List.any_eq_false]
            exact ⟨fun h s hs => by have := h s hs; rw [hinv s (hL _ hsrc s hs)] at this; simpa using this,
              fun h s hs => by rw [hinv s (hL _ hsrc s hs)]; simpa using h s hs⟩
  have hbase_len : (C.dual.evalBase (List.ofFn fun i => !x i)).length =
      (C.evalBase (List.ofFn x)).length := by
    rw [evalBase_length, evalBase_length, hbw]
  have hbase_inv : ∀ i < (C.dual.evalBase (List.ofFn fun i => !x i)).length,
      OracleCircuit.lookup (C.dual.evalBase (List.ofFn fun i => !x i)) i =
      !(OracleCircuit.lookup (C.evalBase (List.ofFn x)) i) := fun i hi => by
    have hi' : i < C.varCount := by
      simpa [LayeredCircuit.dual, LayeredCircuit.evalBase] using hi
    dsimp only [LayeredCircuit.dual, LayeredCircuit.evalBase, OracleCircuit.lookup]
    simp only [hneg, Bool.false_eq_true, ↓reduceIte]
    rw [List.getElem?_eq_getElem (by simp; exact hi'), Option.getD_some,
      List.getElem_map, List.getElem_range,
      List.getElem?_eq_getElem (by simp; exact hi'), Option.getD_some,
      List.getElem_map, List.getElem_range,
      lookup_ofFn _ i hi', lookup_ofFn _ i hi']
  have hres := hstep C.layers _ _ hbase_len hbase_inv
    (by rw [evalBase_length, hbw]; exact hV.1)
  have hout : C.output < (LayeredCircuit.evalLayers (C.dual.evalBase (List.ofFn fun i => !x i))
      (C.layers.map fun L => (!L.1, L.2))).length := by
    have hlen_l : ∀ (ls : List (Bool × List (List ℕ))) (p : List Bool),
        (LayeredCircuit.evalLayers p ls).length = LayeredCircuit.wiresAfter p.length ls := fun ls => by
      induction ls with
      | nil => intro _; rfl
      | cons L ls ih => intro p; dsimp only [LayeredCircuit.evalLayers, LayeredCircuit.wiresAfter]
                        rw [ih, List.length_append, List.length_map]
    rw [hlen_l, evalBase_length, hbw, hwa]; exact hV.2
  exact hres.2 C.output hout

/-- Monotone projection circuit `f(x) = x_0` (`depth = 1`, `IsBottomAndMonotone`, `size = n + 1`). -/
def projLayeredCircuit (n : ℕ) : LayeredCircuit :=
  { varCount := n
    negated := false
    layers := [(true, [[0]])]
    output := n }

/-- `projLayeredCircuit n` (`1 ≤ n`) is a valid `IsBottomAndMonotone` depth-1 circuit computing `x 0`. -/
theorem projLayeredCircuit_spec {n : ℕ} (hn : 1 ≤ n) :
    (projLayeredCircuit n).IsBottomAndMonotone ∧
    (projLayeredCircuit n).layers.length = 1 ∧
    (projLayeredCircuit n).bottomFanIn = 1 ∧
    LayeredCircuit.wiresAfter (projLayeredCircuit n).baseWires (projLayeredCircuit n).layers = n + 1 ∧
    ∀ x : Fin n → Bool, (projLayeredCircuit n).eval (List.ofFn x) = x ⟨0, hn⟩ := by
  refine ⟨⟨rfl, ⟨⟨fun srcs hs s hmem => by
      simp only [List.mem_singleton] at hs; subst hs
      simp only [List.mem_singleton] at hmem; subst hmem
      simp only [projLayeredCircuit, LayeredCircuit.baseWires, Bool.false_eq_true, ↓reduceIte]; omega,
      trivial⟩, by simp [projLayeredCircuit, LayeredCircuit.wiresAfter, LayeredCircuit.baseWires]⟩,
      le_rfl, ⟨rfl, fun _ h => by simp at h⟩⟩, rfl, rfl,
    by simp [projLayeredCircuit, LayeredCircuit.wiresAfter, LayeredCircuit.baseWires], fun x => ?_⟩
  dsimp only [LayeredCircuit.eval, projLayeredCircuit, LayeredCircuit.evalLayers,
    LayeredCircuit.evalBase, OracleCircuit.lookup]
  simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, List.all_cons,
    List.all_nil, Bool.and_true]
  rw [List.getElem?_append_right (by simp),
    show n - ((List.range n).map (OracleCircuit.lookup (List.ofFn x))).length = 0 by simp,
    List.getElem?_cons_zero, Option.getD_some]
  dsimp only [OracleCircuit.lookup]
  rw [List.getElem?_eq_getElem (by simp; exact hn), Option.getD_some,
    List.getElem_map, List.getElem_range, lookup_ofFn x 0 hn]


/-- Compose a strictly monotone `IsBottomAndMonotone` `LayeredCircuit` `C` (`varCount = n`,
`depth = d ≥ 1`, bottom layer = `AND`) with an `AND_m ∘ OR_θ ∘ AND_L` compressor induced by
block predicates `h : Fin n → Fin m → (Fin L → Bool) → Bool` on `θ * L ≤ N` bits, **merging**
`C`'s bottom `AND` layer with the top `AND_m` layer and replacing negated inputs `¬x_k` with fresh
unnegated inputs `N + k` (`2 * N` inputs total). The output is strictly monotone
(`IsBottomAndMonotone`), has exact depth `C.layers.length + 2`, bottom fan-in `≤ L`, and computes
`C(fun i => ∀ j, ∃ t, h i j (X t) = true)` on `x ++ ¬x`. -/
noncomputable def composeMonotoneAndOrAnd {n m θ L N : ℕ}
    (C : LayeredCircuit) (h : Fin n → Fin m → (Fin L → Bool) → Bool) : LayeredCircuit :=
  let allU : List (Fin L → Bool) := (Finset.univ : Finset (Fin L → Bool)).toList
  -- Layer 1 (`AND` gates, fan-in `L`): for each `t : Fin θ` and `u ∈ allU`, checks `X t = u`
  -- using positive wires `t * L + j` and fresh negated-input wires `N + (t * L + j)`.
  let l1 : List (List ℕ) :=
    (List.range θ).flatMap fun t =>
      allU.map fun u =>
        (List.range L).map fun j =>
          if hj : j < L then
            if u ⟨j, hj⟩ then t * L + j else N + (t * L + j)
          else 0
  let w1 := 2 * N + l1.length
  -- Layer 2 (`OR` gates, `n * m` gates): for each `i < n`, `j < m`, ORs all `(t, u)` in Layer 1
  -- with `h i j u = true`.
  let l2 : List (List ℕ) :=
    (List.range (n * m)).map fun idx =>
      if hidx : idx < n * m then
        let p := finProdFinEquiv.symm (⟨idx, hidx⟩ : Fin (n * m))
        (List.range θ).flatMap fun t =>
          (List.range allU.length).filterMap fun ui =>
            if hui : ui < allU.length then
              if h p.1 p.2 (allU[ui]'hui) then some (2 * N + t * allU.length + ui) else none
            else none
      else []
  let w2 := w1 + n * m
  -- Layer 3+ : merge `C`'s Layer 0 (`AND`) with `AND_m` over Layer 2, then shift `C`'s higher layers.
  let shiftWire (s : ℕ) : ℕ := w2 + (s - n)
  let newLayers : List (Bool × List (List ℕ)) :=
    match C.layers with
    | [] => [(true, l1), (false, l2)]
    | (_, botGates) :: rest =>
        let mergedBot : List (List ℕ) :=
          botGates.map fun srcs =>
            srcs.flatMap fun i => (List.range m).map fun j => w1 + i * m + j
        let shiftedRest : List (Bool × List (List ℕ)) :=
          rest.map fun Lay => (Lay.1, Lay.2.map fun srcs => srcs.map shiftWire)
        (true, l1) :: (false, l2) :: (true, mergedBot) :: shiftedRest
  { varCount := 2 * N
    negated := false
    layers := newLayers
    output := shiftWire C.output }

/-- **Depth-`+2` Monotone `AND`-Layer-Merged Composition Theorem:** compiling `composeMonotoneAndOrAnd`
preserves `IsBottomAndMonotone`, increases depth by exactly `2` (`layers.length + 2`), keeps bottom
fan-in `≤ L`, increases gate count by `≤ 2 * N + θ * 2^L + n * m + C.size`, and on `x ++ ¬x`
computes `C(fun i => ∀ j, ∃ t, h i j (X t) = true)`. -/
theorem composeMonotoneAndOrAnd_spec {n m θ L N : ℕ} (hN : θ * L ≤ N)
    (C : LayeredCircuit) (hC_var : C.varCount = n) (hC : C.IsBottomAndMonotone)
    (h : Fin n → Fin m → (Fin L → Bool) → Bool) :
    let C' := composeMonotoneAndOrAnd (θ := θ) (N := N) C h
    C'.IsBottomAndMonotone ∧
    C'.layers.length = C.layers.length + 2 ∧
    C'.bottomFanIn ≤ L ∧
    LayeredCircuit.wiresAfter C'.baseWires C'.layers ≤
      2 * N + θ * 2 ^ L + n * m + LayeredCircuit.wiresAfter C.baseWires C.layers ∧
    ∀ x : Fin N → Bool,
      let X : Fin θ → Fin L → Bool := fun t j =>
        x ⟨t.val * L + j.val, lt_of_lt_of_le (by
          calc t.val * L + j.val < t.val * L + L := Nat.add_lt_add_left j.isLt _
            _ = (t.val + 1) * L := by ring
            _ ≤ θ * L := Nat.mul_le_mul_right L (Nat.succ_le_of_lt t.isLt)) hN⟩
      let xMon : Fin (2 * N) → Bool := fun k =>
        if hk : k.val < N then x ⟨k.val, hk⟩ else !(x ⟨k.val - N, by omega⟩)
      C'.eval (List.ofFn xMon) =
        C.eval (List.ofFn fun i : Fin n =>
          decide (∀ j : Fin m, ∃ t : Fin θ, h i j (X t) = true)) := by
  classical
  rcases hC with ⟨hC_neg, hC_valid, hC_out_ge, hC_lay⟩
  cases hCL : C.layers with
  | nil => rw [hCL] at hC_lay; exact False.elim hC_lay
  | cons bot rest =>
      rcases bot with ⟨isAnd, botGates⟩
      rw [hCL] at hC_lay
      rcases hC_lay with ⟨rfl, hrest_ge⟩
      let allU : List (Fin L → Bool) := (Finset.univ : Finset (Fin L → Bool)).toList
      have hallU_len : allU.length = 2 ^ L := by
        simp [allU]
      let l1 : List (List ℕ) :=
        (List.range θ).flatMap fun t =>
          allU.map fun u =>
            (List.range L).map fun j =>
              if hj : j < L then
                if u ⟨j, hj⟩ then t * L + j else N + (t * L + j)
              else 0
      have hl1_len : l1.length = θ * allU.length := by
        dsimp only [l1]
        have hfl : ∀ t ∈ List.range θ, (allU.map fun u =>
            (List.range L).map fun j =>
              if hj : j < L then
                if u ⟨j, hj⟩ then t * L + j else N + (t * L + j)
              else 0).length = allU.length := fun _ _ => by simp
        rw [List.length_flatMap, List.map_congr_left hfl, List.map_const', List.sum_replicate,
          List.length_range]; simp [smul_eq_mul]
      let w1 := 2 * N + l1.length
      let l2 : List (List ℕ) :=
        (List.range (n * m)).map fun idx =>
          if hidx : idx < n * m then
            let p := finProdFinEquiv.symm (⟨idx, hidx⟩ : Fin (n * m))
            (List.range θ).flatMap fun t =>
              (List.range allU.length).filterMap fun ui =>
                if hui : ui < allU.length then
                  if h p.1 p.2 (allU[ui]'hui) then some (2 * N + t * allU.length + ui) else none
                else none
          else []
      have hl2_len : l2.length = n * m := by simp [l2]
      let w2 := w1 + n * m
      let shiftWire (s : ℕ) : ℕ := w2 + (s - n)
      let mergedBot : List (List ℕ) :=
        botGates.map fun srcs =>
          srcs.flatMap fun i => (List.range m).map fun j => w1 + i * m + j
      let shiftedRest : List (Bool × List (List ℕ)) :=
        rest.map fun Lay => (Lay.1, Lay.2.map fun srcs => srcs.map shiftWire)
      have hbw_C : C.baseWires = n := by
        simp [LayeredCircuit.baseWires, hC_neg, hC_var]
      have hC_lv : LayeredCircuit.LayersValid n ((true, botGates) :: rest) := by
        have := hC_valid.1; rwa [hbw_C, hCL] at this
      have hC_out_lt : C.output < LayeredCircuit.wiresAfter n ((true, botGates) :: rest) := by
        have := hC_valid.2; rwa [hbw_C, hCL] at this
      -- Helper on `wiresAfter` for `shiftedRest` (under `n ≤ w`):
      have hwa_rest : ∀ (ls : List (Bool × List (List ℕ))) (w : ℕ), n ≤ w →
          LayeredCircuit.wiresAfter (w2 + (w - n))
            (ls.map fun Lay => (Lay.1, Lay.2.map fun srcs => srcs.map shiftWire)) =
          w2 + (LayeredCircuit.wiresAfter w ls - n) := fun ls => by
        induction ls with
        | nil => intro _ _; rfl
        | cons Lay ls ih =>
            intro w hnw
            rw [List.map_cons]; dsimp only [LayeredCircuit.wiresAfter]
            rw [List.length_map]
            have heq : w2 + (w - n) + Lay.2.length = w2 + (w + Lay.2.length - n) := by omega
            rw [heq]; exact ih (w + Lay.2.length) (by omega)
      have hlv_rest : ∀ (ls : List (Bool × List (List ℕ))) (w : ℕ), n ≤ w →
          LayeredCircuit.LayersValid w ls →
          (∀ Lay ∈ ls, ∀ srcs ∈ Lay.2, ∀ s ∈ srcs, n ≤ s) →
          LayeredCircuit.LayersValid (w2 + (w - n))
            (ls.map fun Lay => (Lay.1, Lay.2.map fun srcs => srcs.map shiftWire)) := fun ls => by
        induction ls with
        | nil => intro _ _ _ _; trivial
        | cons Lay ls ih =>
            intro w hnw ⟨hL, hls⟩ hge
            refine ⟨fun srcs hs s hm => ?_, ?_⟩
            · obtain ⟨srcs₀, hsrcs₀, rfl⟩ := List.mem_map.mp hs
              obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hm
              have hlt : s₀ < w := hL srcs₀ hsrcs₀ s₀ hs₀
              have hle : n ≤ s₀ := hge Lay (List.mem_cons_self ..) srcs₀ hsrcs₀ s₀ hs₀
              dsimp only [shiftWire]; omega
            · rw [List.length_map]
              have heq : w2 + (w - n) + Lay.2.length = w2 + (w + Lay.2.length - n) := by omega
              rw [heq]
              exact ih (w + Lay.2.length) (by omega) hls
                (fun Lay' hLay' => hge Lay' (List.mem_cons_of_mem _ hLay'))
      have hl1_valid : ∀ srcs ∈ l1, ∀ s ∈ srcs, s < 2 * N := fun srcs hs s hm => by
        obtain ⟨t, ht, hmem⟩ := List.mem_flatMap.mp hs
        rw [List.mem_range] at ht
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hmem
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
        rw [List.mem_range] at hj
        simp only [hj, ↓reduceDIte]
        have hlt : t * L + j < N := lt_of_lt_of_le (by
          calc t * L + j < t * L + L := Nat.add_lt_add_left hj _
            _ = (t + 1) * L := by ring
            _ ≤ θ * L := Nat.mul_le_mul_right L (Nat.succ_le_of_lt ht)) hN
        by_cases hu : u ⟨j, hj⟩ = true
        · simp only [hu, ↓reduceIte]; omega
        · simp only [hu, Bool.false_eq_true, ↓reduceIte]; omega
      have hl2_valid : ∀ srcs ∈ l2, ∀ s ∈ srcs, s < w1 := fun srcs hs s hm => by
        obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hs
        rw [List.mem_range] at hidx
        simp only [hidx, ↓reduceDIte] at hm
        obtain ⟨t, ht, hmem⟩ := List.mem_flatMap.mp hm
        rw [List.mem_range] at ht
        obtain ⟨ui, hui, hsome⟩ := List.mem_filterMap.mp hmem
        rw [List.mem_range] at hui
        simp only [hui, ↓reduceDIte] at hsome
        split_ifs at hsome
        injection hsome with hs_eq; subst hs_eq
        dsimp only [w1]; rw [hl1_len]
        have h1 : t * allU.length + ui < θ * allU.length := by
          calc t * allU.length + ui < t * allU.length + allU.length := Nat.add_lt_add_left hui _
            _ = (t + 1) * allU.length := by ring
            _ ≤ θ * allU.length := Nat.mul_le_mul_right allU.length (Nat.succ_le_of_lt ht)
        omega
      have hmb_valid : ∀ srcs ∈ mergedBot, ∀ s ∈ srcs, s < w2 := fun srcs hs s hm => by
        obtain ⟨srcs₀, hsrcs₀, rfl⟩ := List.mem_map.mp hs
        obtain ⟨i, hi, hm'⟩ := List.mem_flatMap.mp hm
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm'
        rw [List.mem_range] at hj
        have hi_lt : i < n := hC_lv.1 srcs₀ hsrcs₀ i hi
        have h1 : i * m + j < n * m := by
          calc i * m + j < i * m + m := Nat.add_lt_add_left hj _
            _ = (i + 1) * m := by ring
            _ ≤ n * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hi_lt)
        dsimp only [w2]; omega
      have hvalid_C' : (composeMonotoneAndOrAnd (θ := θ) (N := N) C h).Valid := by
        dsimp only [composeMonotoneAndOrAnd, LayeredCircuit.Valid, LayeredCircuit.baseWires]
        rw [hCL]; simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨⟨hl1_valid, ⟨hl2_valid, ⟨?_, ?_⟩⟩⟩, ?_⟩
        · change ∀ srcs ∈ mergedBot, ∀ s ∈ srcs, s < w1 + l2.length
          rw [hl2_len]; exact hmb_valid
        · have heq : 2 * N + l1.length + l2.length + mergedBot.length =
              w2 + (n + botGates.length - n) := by
            dsimp only [w2, w1, mergedBot]; rw [hl2_len, List.length_map]; omega
          rw [heq]
          exact hlv_rest rest (n + botGates.length) (Nat.le_add_right _ _) hC_lv.2
            (fun Lay hLay srcs hs s hm => by
              have := hrest_ge Lay hLay srcs hs s hm; omega)
        · dsimp only [LayeredCircuit.wiresAfter]
          have heq : 2 * N + l1.length + l2.length + mergedBot.length =
              w2 + (n + botGates.length - n) := by
            dsimp only [w2, w1, mergedBot]; rw [hl2_len, List.length_map]; omega
          rw [heq, hwa_rest rest (n + botGates.length) (Nat.le_add_right _ _)]
          change w2 + (C.output - n) < w2 + (LayeredCircuit.wiresAfter (n + botGates.length) rest - n)
          dsimp only [LayeredCircuit.wiresAfter] at hC_out_lt
          omega
      have hbot_mono : (composeMonotoneAndOrAnd (θ := θ) (N := N) C h).IsBottomAndMonotone := by
        refine ⟨rfl, hvalid_C', ?_, ?_⟩
        · change 2 * N ≤ w2 + (C.output - n); dsimp only [w2, w1]; omega
        · dsimp only [composeMonotoneAndOrAnd]; rw [hCL]
          refine ⟨rfl, fun Lay hLay srcs hs s hm => ?_⟩
          rcases List.mem_cons.mp hLay with rfl | hLay2
          · obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hs
            rw [List.mem_range] at hidx; simp only [hidx, ↓reduceDIte] at hm
            obtain ⟨t, _, hm'⟩ := List.mem_flatMap.mp hm
            obtain ⟨ui, hui, hsome⟩ := List.mem_filterMap.mp hm'
            rw [List.mem_range] at hui; simp only [hui, ↓reduceDIte] at hsome
            split_ifs at hsome
            injection hsome with hseq; subst hseq; omega
          · rcases List.mem_cons.mp hLay2 with rfl | hLay3
            · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hs
              obtain ⟨_, _, hm'⟩ := List.mem_flatMap.mp hm
              obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm'
              omega
            · obtain ⟨Lay₀, _, rfl⟩ := List.mem_map.mp hLay3
              obtain ⟨_, _, rfl⟩ := List.mem_map.mp hs
              obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm
              omega
      have hbf_le : (composeMonotoneAndOrAnd (θ := θ) (N := N) C h).bottomFanIn ≤ L := by
        dsimp only [composeMonotoneAndOrAnd, LayeredCircuit.bottomFanIn]; rw [hCL]
        have hfold : ∀ (ls : List (List ℕ)) (acc : ℕ), acc ≤ L →
            (∀ srcs ∈ ls, srcs.length ≤ L) →
            ls.foldl (fun a srcs => max a srcs.length) acc ≤ L := fun ls => by
          induction ls with
          | nil => intro _ ha _; exact ha
          | cons srcs ls ih =>
              intro acc ha hls; rw [List.foldl_cons]
              exact ih _ (max_le ha (hls srcs (List.mem_cons_self ..)))
                fun s' hs' => hls s' (List.mem_cons_of_mem _ hs')
        refine hfold l1 0 (Nat.zero_le L) fun srcs hs => ?_
        obtain ⟨_, _, hmem⟩ := List.mem_flatMap.mp hs
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hmem
        simp
      have hsz_le : LayeredCircuit.wiresAfter (composeMonotoneAndOrAnd (θ := θ) (N := N) C h).baseWires
          (composeMonotoneAndOrAnd (θ := θ) (N := N) C h).layers ≤
          2 * N + θ * 2 ^ L + n * m + LayeredCircuit.wiresAfter C.baseWires C.layers := by
        dsimp only [composeMonotoneAndOrAnd, LayeredCircuit.baseWires]
        rw [hCL, hC_neg, hC_var]; simp only [Bool.false_eq_true, ↓reduceIte, LayeredCircuit.wiresAfter]
        have heq : 2 * N + l1.length + l2.length + mergedBot.length =
            w2 + (n + botGates.length - n) := by
          dsimp only [w2, w1, mergedBot]; rw [hl2_len, List.length_map]; omega
        rw [heq, hwa_rest rest (n + botGates.length) (Nat.le_add_right _ _)]
        dsimp only [w2, w1]; rw [hl1_len, hallU_len]; omega
      refine ⟨hbot_mono, by dsimp only [composeMonotoneAndOrAnd]; rw [hCL]; simp, hbf_le,
        by rw [← hCL]; exact hsz_le, fun x => ?_⟩
      -- Prove exact evaluation equality on `xMon`:
      let X : Fin θ → Fin L → Bool := fun t j =>
        x ⟨t.val * L + j.val, lt_of_lt_of_le (by
          calc t.val * L + j.val < t.val * L + L := Nat.add_lt_add_left j.isLt _
            _ = (t.val + 1) * L := by ring
            _ ≤ θ * L := Nat.mul_le_mul_right L (Nat.succ_le_of_lt t.isLt)) hN⟩
      let xMon : Fin (2 * N) → Bool := fun k =>
        if hk : k.val < N then x ⟨k.val, hk⟩ else !(x ⟨k.val - N, by omega⟩)
      let yOut : Fin n → Bool := fun i => decide (∀ j : Fin m, ∃ t : Fin θ, h i j (X t) = true)
      -- Step 1: Evaluate base wires + Layer 1 + Layer 2 of `C'`:
      let b0 := (composeMonotoneAndOrAnd (θ := θ) (N := N) C h).evalBase (List.ofFn xMon)
      have hb0_len : b0.length = 2 * N := by simp [b0, LayeredCircuit.evalBase, composeMonotoneAndOrAnd]
      have hb0_at : ∀ r (hr : r < 2 * N), OracleCircuit.lookup b0 r = xMon ⟨r, hr⟩ := fun r hr => by
        dsimp only [b0, LayeredCircuit.evalBase, composeMonotoneAndOrAnd, OracleCircuit.lookup]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [List.getElem?_eq_getElem (by simp; exact hr), Option.getD_some,
          List.getElem_map, List.getElem_range, lookup_ofFn xMon r hr]
      let ev1 := b0 ++ l1.map fun srcs => srcs.all (OracleCircuit.lookup b0)
      have hev1_len : ev1.length = w1 := by dsimp only [ev1, w1]; rw [List.length_append, hb0_len, List.length_map]
      have hev1_at : ∀ (t : Fin θ) (ui : ℕ) (hui : ui < allU.length),
          OracleCircuit.lookup ev1 (2 * N + t.val * allU.length + ui) =
            decide (X t = allU[ui]'hui) := fun t ui hui => by
        have hpos : t.val * allU.length + ui < l1.length := by
          rw [hl1_len]
          calc t.val * allU.length + ui < t.val * allU.length + allU.length := Nat.add_lt_add_left hui _
            _ = (t.val + 1) * allU.length := by ring
            _ ≤ θ * allU.length := Nat.mul_le_mul_right allU.length (Nat.succ_le_of_lt t.isLt)
        have hl1_get : l1[t.val * allU.length + ui]'hpos =
            (List.range L).map fun j =>
              if hj : j < L then
                if (allU[ui]'hui) ⟨j, hj⟩ then t.val * L + j else N + (t.val * L + j)
              else 0 := by
          have hgen : ∀ (k : ℕ) (f : ℕ → List (List ℕ)) (hf : ∀ r < k, (f r).length = allU.length)
              (t' : ℕ) (ht' : t' < k) (ui' : ℕ) (hui' : ui' < allU.length)
              (hidx : t' * allU.length + ui' < ((List.range k).flatMap f).length),
              let xs := (List.range k).flatMap f
              let ft := f t'
              xs[t' * allU.length + ui']'hidx = ft[ui']'(by rw [hf t' ht']; exact hui') := fun k => by
            induction k with
            | zero => intro _ _ _ ht'; omega
            | succ k ih =>
                intro f hf t' ht' ui' hui' hidx
                dsimp only
                have hpref_len : ((List.range k).flatMap f).length = k * allU.length := by
                  rw [List.length_flatMap, List.map_congr_left (fun r hr => hf r (by rw [List.mem_range] at hr; omega)),
                    List.map_const', List.sum_replicate, List.length_range]; simp [smul_eq_mul]
                have hsplit : (List.range (k + 1)).flatMap f = (List.range k).flatMap f ++ f k := by
                  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
                let xs := (List.range (k + 1)).flatMap f
                let ys := (List.range k).flatMap f ++ f k
                let ft := f t'
                have hget_eq : xs[t' * allU.length + ui']'hidx =
                    ys[t' * allU.length + ui']'(by dsimp only [ys]; rw [← hsplit]; exact hidx) := by
                  congr 1
                change xs[t' * allU.length + ui']'hidx = ft[ui']'(by dsimp only [ft]; rw [hf t' ht']; exact hui')
                rw [hget_eq]
                dsimp only [ys]
                by_cases htk : t' < k
                · have hlt : t' * allU.length + ui' < ((List.range k).flatMap f).length := by
                    rw [hpref_len]
                    calc t' * allU.length + ui' < t' * allU.length + allU.length := Nat.add_lt_add_left hui' _
                      _ = (t' + 1) * allU.length := by ring
                      _ ≤ k * allU.length := Nat.mul_le_mul_right allU.length (Nat.succ_le_of_lt htk)
                  rw [List.getElem_append_left hlt]
                  exact ih f (fun r hr => hf r (by omega)) t' htk ui' hui' hlt
                · have hteq : t' = k := by omega
                  subst hteq
                  rw [List.getElem_append_right (by rw [hpref_len]; omega)]
                  congr 1; omega
          have hres := hgen θ (fun t' => allU.map fun u => (List.range L).map fun j =>
              if hj : j < L then if u ⟨j, hj⟩ then t' * L + j else N + (t' * L + j) else 0)
            (fun _ _ => by simp) t.val t.isLt ui hui hpos
          simpa [l1] using hres
        dsimp only [ev1, OracleCircuit.lookup]
        rw [List.getElem?_append_right (by omega),
          show 2 * N + t.val * allU.length + ui - b0.length = t.val * allU.length + ui by omega,
          List.getElem?_eq_getElem (by rw [List.length_map]; exact hpos), Option.getD_some,
          List.getElem_map, hl1_get]
        rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff]
        constructor
        · intro hall; funext j
          have hj := hall (if (allU[ui]'hui) j then t.val * L + j.val else N + (t.val * L + j.val))
            (List.mem_map.mpr ⟨j.val, List.mem_range.mpr j.isLt, by simp [j.isLt]⟩)
          have hlt : t.val * L + j.val < N := lt_of_lt_of_le (by
            calc t.val * L + j.val < t.val * L + L := Nat.add_lt_add_left j.isLt _
              _ = (t.val + 1) * L := by ring
              _ ≤ θ * L := Nat.mul_le_mul_right L (Nat.succ_le_of_lt t.isLt)) hN
          cases hu : (allU[ui]'hui) j
          · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hj
            rw [hb0_at (N + (t.val * L + j.val)) (by omega)] at hj
            dsimp only [xMon] at hj
            split_ifs at hj with hlt'
            · omega
            · have hsub : N + (t.val * L + j.val) - N = t.val * L + j.val := by omega
              have hXeq : X t j = x ⟨N + (t.val * L + j.val) - N, by omega⟩ := by
                dsimp only [X]; congr 1; exact Fin.ext hsub.symm
              rw [hXeq]; simpa using hj
          · simp only [hu, ↓reduceIte] at hj
            rw [hb0_at (t.val * L + j.val) (by omega)] at hj
            dsimp only [xMon] at hj
            split_ifs at hj
            exact hj
        · intro hXeq s hs
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hs
          rw [List.mem_range] at hj; simp only [hj, ↓reduceDIte]
          have hlt : t.val * L + j < N := lt_of_lt_of_le (by
            calc t.val * L + j < t.val * L + L := Nat.add_lt_add_left hj _
              _ = (t.val + 1) * L := by ring
              _ ≤ θ * L := Nat.mul_le_mul_right L (Nat.succ_le_of_lt t.isLt)) hN
          have hXj := congrFun hXeq ⟨j, hj⟩
          cases hu : (allU[ui]'hui) ⟨j, hj⟩
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hb0_at (N + (t.val * L + j)) (by omega)]
            dsimp only [xMon]; split_ifs with hlt'
            · omega
            · have hsub : N + (t.val * L + j) - N = t.val * L + j := by omega
              have hXeq' : X t ⟨j, hj⟩ = x ⟨N + (t.val * L + j) - N, by omega⟩ := by
                dsimp only [X]; congr 1; exact Fin.ext hsub.symm
              rw [← hXeq', hXj, hu]; rfl
          · simp only [↓reduceIte]
            rw [hb0_at (t.val * L + j) (by omega)]
            dsimp only [xMon]; split_ifs
            exact hXj.trans hu
      let ev2 := ev1 ++ l2.map fun srcs => srcs.any (OracleCircuit.lookup ev1)
      have hev2_len : ev2.length = w2 := by
        dsimp only [ev2, w2]; rw [List.length_append, hev1_len, List.length_map, hl2_len]
      have hev2_at : ∀ (i : Fin n) (j : Fin m),
          OracleCircuit.lookup ev2 (w1 + i.val * m + j.val) =
            decide (∃ t : Fin θ, h i j (X t) = true) := fun i j => by
        have hij : i.val * m + j.val < n * m := by
          calc i.val * m + j.val < i.val * m + m := Nat.add_lt_add_left j.isLt _
            _ = (i.val + 1) * m := by ring
            _ ≤ n * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt i.isLt)
        dsimp only [ev2, OracleCircuit.lookup]
        rw [List.getElem?_append_right (by omega),
          show w1 + i.val * m + j.val - ev1.length = i.val * m + j.val by omega,
          List.getElem?_eq_getElem (by rw [List.length_map, hl2_len]; exact hij), Option.getD_some,
          List.getElem_map]
        have hl2_get : l2[i.val * m + j.val]'(by rw [hl2_len]; exact hij) =
            (List.range θ).flatMap fun t =>
              (List.range allU.length).filterMap fun ui =>
                if hui : ui < allU.length then
                  if h i j (allU[ui]'hui) then some (2 * N + t * allU.length + ui) else none
                else none := by
          simp only [l2, List.getElem_map, List.getElem_range, hij, ↓reduceDIte]
          have hfp : finProdFinEquiv.symm (⟨i.val * m + j.val, hij⟩ : Fin (n * m)) = (i, j) := by
            apply finProdFinEquiv.injective; rw [finProdFinEquiv.apply_symm_apply]
            exact Fin.ext (by dsimp only [finProdFinEquiv]; simp; ring)
          rw [hfp]
        rw [hl2_get, Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_iff]
        constructor
        · rintro ⟨s, hs, hst⟩
          obtain ⟨t, ht, hm'⟩ := List.mem_flatMap.mp hs
          rw [List.mem_range] at ht
          obtain ⟨ui, hui, hsome⟩ := List.mem_filterMap.mp hm'
          rw [List.mem_range] at hui; simp only [hui, ↓reduceDIte] at hsome
          split_ifs at hsome
          injection hsome with hseq; subst hseq
          have hXt := hev1_at ⟨t, ht⟩ ui hui
          rw [hst] at hXt
          have heq := of_decide_eq_true hXt.symm
          exact ⟨⟨t, ht⟩, by rwa [heq]⟩
        · rintro ⟨t, ht⟩
          have hmem_allU : X t ∈ allU := Finset.mem_toList.mpr (Finset.mem_univ _)
          obtain ⟨ui, hui, hget⟩ := List.mem_iff_getElem.mp hmem_allU
          refine ⟨2 * N + t.val * allU.length + ui, ?_, ?_⟩
          · refine List.mem_flatMap.mpr ⟨t.val, List.mem_range.mpr t.isLt,
              List.mem_filterMap.mpr ⟨ui, List.mem_range.mpr hui, ?_⟩⟩
            simp only [hui, ↓reduceDIte, hget, ht, ↓reduceIte]
          · rw [hev1_at t ui hui, hget]; simp
      -- Step 2: Match Layer 3 (`mergedBot`) with `C`'s Layer 0 (`botGates`) on `yOut`!
      let bC := C.evalBase (List.ofFn yOut)
      have hbC_len : bC.length = n := by rw [evalBase_length, hbw_C]
      have hbC_at : ∀ i (hi : i < n), OracleCircuit.lookup bC i = yOut ⟨i, hi⟩ := fun i hi => by
        dsimp only [bC, LayeredCircuit.evalBase, OracleCircuit.lookup]
        simp only [hC_neg, Bool.false_eq_true, ↓reduceIte, hC_var]
        rw [List.getElem?_eq_getElem (by simp; exact hi), Option.getD_some,
          List.getElem_map, List.getElem_range, lookup_ofFn yOut i hi]
      let ev3 := ev2 ++ mergedBot.map fun srcs => srcs.all (OracleCircuit.lookup ev2)
      let evC1 := bC ++ botGates.map fun srcs => srcs.all (OracleCircuit.lookup bC)
      have hev3_match : ev3.length = w2 + (evC1.length - n) ∧
          ∀ s, n ≤ s → s < evC1.length →
            OracleCircuit.lookup ev3 (shiftWire s) = OracleCircuit.lookup evC1 s := by
        have hlen3 : ev3.length = w2 + (evC1.length - n) := by
          dsimp only [ev3, evC1, mergedBot]; rw [List.length_append, hev2_len, List.length_append,
            hbC_len, List.length_map, List.length_map, List.length_map]; omega
        refine ⟨hlen3, fun s hns hslt => ?_⟩
        have hk : s - n < botGates.length := by
          dsimp only [evC1] at hslt; rw [List.length_append, hbC_len, List.length_map] at hslt; omega
        dsimp only [ev3, evC1, shiftWire, OracleCircuit.lookup]
        rw [List.getElem?_append_right (by omega),
          show w2 + (s - n) - ev2.length = s - n by omega,
          List.getElem?_eq_getElem (by dsimp only [mergedBot]; rw [List.length_map, List.length_map]; exact hk),
          Option.getD_some, List.getElem_map,
          List.getElem?_append_right (by omega),
          show s - bC.length = s - n by omega,
          List.getElem?_eq_getElem (by rw [List.length_map]; exact hk), Option.getD_some,
          List.getElem_map]
        rw [List.getElem_map]
        rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
        have hsrcs := hC_lv.1 (botGates[s - n]'hk) (List.getElem_mem hk)
        constructor
        · intro hall i hi
          have hi_lt : i < n := hsrcs i hi
          rw [hbC_at i hi_lt]; dsimp only [yOut]; rw [decide_eq_true_iff]
          intro j
          have hj := hall (w1 + i * m + j.val)
            (List.mem_flatMap.mpr ⟨i, hi, List.mem_map.mpr ⟨j.val, List.mem_range.mpr j.isLt, rfl⟩⟩)
          rw [hev2_at ⟨i, hi_lt⟩ j] at hj
          exact of_decide_eq_true hj
        · intro hall w hw
          obtain ⟨i, hi, hm'⟩ := List.mem_flatMap.mp hw
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm'
          rw [List.mem_range] at hj
          have hi_lt : i < n := hsrcs i hi
          have hi_val := hall i hi
          rw [hbC_at i hi_lt] at hi_val
          rw [hev2_at ⟨i, hi_lt⟩ ⟨j, hj⟩, decide_eq_true_iff]
          exact of_decide_eq_true hi_val ⟨j, hj⟩
      -- Step 3: Induct across `rest` matching `shiftedRest` with `rest`!
      have hstep_rest : ∀ (ls : List (Bool × List (List ℕ))) (p1 p2 : List Bool),
          n ≤ p2.length → p1.length = w2 + (p2.length - n) →
          (∀ s, n ≤ s → s < p2.length → OracleCircuit.lookup p1 (shiftWire s) = OracleCircuit.lookup p2 s) →
          LayeredCircuit.LayersValid p2.length ls →
          (∀ Lay ∈ ls, ∀ srcs ∈ Lay.2, ∀ s ∈ srcs, n ≤ s) →
          let o1 := LayeredCircuit.evalLayers p1
            (ls.map fun Lay => (Lay.1, Lay.2.map fun srcs => srcs.map shiftWire))
          let o2 := LayeredCircuit.evalLayers p2 ls
          o1.length = w2 + (o2.length - n) ∧
            ∀ s, n ≤ s → s < o2.length →
              OracleCircuit.lookup o1 (shiftWire s) = OracleCircuit.lookup o2 s := fun ls => by
        induction ls with
        | nil => intro _ _ _ hlen hm _ _; exact ⟨hlen, hm⟩
        | cons Lay ls ih =>
            intro p1 p2 hnp2 hlen hm ⟨hL, hls⟩ hge
            dsimp only [List.map_cons, LayeredCircuit.evalLayers]
            refine ih _ _ (by rw [List.length_append]; omega)
              (by rw [List.length_append, List.length_append, List.length_map, List.length_map,
                List.length_map]; omega)
              (fun s hns hslt => ?_)
              (by rw [List.length_append, List.length_map]; exact hls)
              (fun Lay' hLay' => hge Lay' (List.mem_cons_of_mem _ hLay'))
            by_cases hsp2 : s < p2.length
            · have hsw : shiftWire s < p1.length := by dsimp only [shiftWire]; omega
              dsimp only [OracleCircuit.lookup]
              rw [List.getElem?_append_left hsw,
                List.getElem?_append_left hsp2]
              exact hm s hns hsp2
            · have hk : s - p2.length < Lay.2.length := by
                rw [List.length_append, List.length_map] at hslt; omega
              have hsrc : Lay.2[s - p2.length]'hk ∈ Lay.2 := List.getElem_mem hk
              have hsw_ge : p1.length ≤ shiftWire s := by dsimp only [shiftWire]; omega
              have hsub_eq : shiftWire s - p1.length = s - p2.length := by dsimp only [shiftWire]; omega
              dsimp only [OracleCircuit.lookup]
              rw [List.getElem?_append_right hsw_ge, hsub_eq,
                List.getElem?_eq_getElem (by rw [List.length_map, List.length_map]; exact hk),
                Option.getD_some, List.getElem_map, List.getElem_map,
                List.getElem?_append_right (Nat.le_of_not_lt hsp2),
                List.getElem?_eq_getElem (by rw [List.length_map]; exact hk), Option.getD_some,
                List.getElem_map]
              cases Lay.1
              · simp only [Bool.false_eq_true, ↓reduceIte]
                rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
                constructor
                · rintro ⟨w', hw', hwt⟩
                  obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hw'
                  exact ⟨s₀, hs₀, by rw [← hm s₀ (hge Lay (List.mem_cons_self ..) _ hsrc s₀ hs₀)
                    (hL _ hsrc s₀ hs₀)]; exact hwt⟩
                · rintro ⟨s₀, hs₀, hst⟩
                  exact ⟨shiftWire s₀, List.mem_map.mpr ⟨s₀, hs₀, rfl⟩,
                    by rw [hm s₀ (hge Lay (List.mem_cons_self ..) _ hsrc s₀ hs₀) (hL _ hsrc s₀ hs₀)]; exact hst⟩
              · simp only [↓reduceIte]
                rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
                constructor
                · intro hall s₀ hs₀
                  rw [← hm s₀ (hge Lay (List.mem_cons_self ..) _ hsrc s₀ hs₀) (hL _ hsrc s₀ hs₀)]
                  exact hall (shiftWire s₀) (List.mem_map.mpr ⟨s₀, hs₀, rfl⟩)
                · intro hall w' hw'
                  obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hw'
                  rw [hm s₀ (hge Lay (List.mem_cons_self ..) _ hsrc s₀ hs₀) (hL _ hsrc s₀ hs₀)]
                  exact hall s₀ hs₀
      have hfinal := hstep_rest rest ev3 evC1
        (by dsimp only [evC1]; rw [List.length_append, hbC_len]; omega)
        hev3_match.1 hev3_match.2
        (by dsimp only [evC1]; rw [List.length_append, hbC_len, List.length_map]; exact hC_lv.2)
        (fun Lay hLay srcs hs s hm => by have := hrest_ge Lay hLay srcs hs s hm; omega)
      have hout_lt_o2 : C.output < (LayeredCircuit.evalLayers evC1 rest).length := by
        have hlen_l : ∀ (ls : List (Bool × List (List ℕ))) (p : List Bool),
            (LayeredCircuit.evalLayers p ls).length = LayeredCircuit.wiresAfter p.length ls := fun ls => by
          induction ls with
          | nil => intro _; rfl
          | cons L ls ih => intro p; dsimp only [LayeredCircuit.evalLayers, LayeredCircuit.wiresAfter]
                            rw [ih, List.length_append, List.length_map]
        rw [hlen_l]
        have hevC1_len : evC1.length = n + botGates.length := by
          dsimp only [evC1]; rw [List.length_append, hbC_len, List.length_map]
        rw [hevC1_len]; exact hC_out_lt
      have hgoal := hfinal.2 C.output (by omega) hout_lt_o2
      dsimp only [LayeredCircuit.eval, composeMonotoneAndOrAnd]
      rw [hCL]
      exact hgoal


/-- Pad a strictly monotone `LayeredCircuit` with `N - C.varCount` unused trailing variables,
shifting non-input wire indices `s ≥ C.varCount` upward by `N - C.varCount`. -/
def LayeredCircuit.padVars (C : LayeredCircuit) (N : ℕ) : LayeredCircuit :=
  let shift := N - C.varCount
  let mapW (s : ℕ) : ℕ := if s < C.varCount then s else s + shift
  { varCount := N
    negated := false
    layers := C.layers.map fun Lay => (Lay.1, Lay.2.map fun srcs => srcs.map mapW)
    output := mapW C.output }

/-- `LayeredCircuit.padVars` preserves `IsBottomAndMonotone`, depth, bottom fan-in, adds at most
`N - C.varCount` wires, and ignores the trailing `N - C.varCount` input bits. -/
theorem LayeredCircuit.padVars_spec (C : LayeredCircuit) {N : ℕ} (hN : C.varCount ≤ N)
    (hC : C.IsBottomAndMonotone) :
    (C.padVars N).varCount = N ∧
    (C.padVars N).IsBottomAndMonotone ∧
    (C.padVars N).layers.length = C.layers.length ∧
    (C.padVars N).bottomFanIn = C.bottomFanIn ∧
    LayeredCircuit.wiresAfter (C.padVars N).baseWires (C.padVars N).layers =
      LayeredCircuit.wiresAfter C.baseWires C.layers + (N - C.varCount) ∧
    ∀ x : Fin N → Bool,
      (C.padVars N).eval (List.ofFn x) =
        C.eval (List.ofFn fun i : Fin C.varCount => x ⟨i.val, lt_of_lt_of_le i.isLt hN⟩) := by
  rcases hC with ⟨hneg, hV, hout_ge, hlay⟩
  let shift := N - C.varCount
  let mapW (s : ℕ) : ℕ := if s < C.varCount then s else s + shift
  have hbw_C : C.baseWires = C.varCount := by simp [LayeredCircuit.baseWires, hneg]
  have hbw_P : (C.padVars N).baseWires = N := by simp [LayeredCircuit.padVars, LayeredCircuit.baseWires]
  have hwa : ∀ (ls : List (Bool × List (List ℕ))) (w : ℕ),
      LayeredCircuit.wiresAfter (w + shift)
        (ls.map fun Lay => (Lay.1, Lay.2.map fun srcs => srcs.map mapW)) =
      LayeredCircuit.wiresAfter w ls + shift := fun ls => by
    induction ls with
    | nil => intro _; rfl
    | cons Lay ls ih =>
        intro w; rw [List.map_cons]; dsimp only [LayeredCircuit.wiresAfter]
        rw [List.length_map, show w + shift + Lay.2.length = (w + Lay.2.length) + shift by omega]
        exact ih (w + Lay.2.length)
  have hlv : ∀ (ls : List (Bool × List (List ℕ))) (w : ℕ), C.varCount ≤ w →
      LayeredCircuit.LayersValid w ls →
      LayeredCircuit.LayersValid (w + shift)
        (ls.map fun Lay => (Lay.1, Lay.2.map fun srcs => srcs.map mapW)) := fun ls => by
    induction ls with
    | nil => intro _ _ _; trivial
    | cons Lay ls ih =>
        intro w hcw ⟨hL, hls⟩
        refine ⟨fun srcs hs s hm => ?_, ?_⟩
        · obtain ⟨srcs₀, hsrcs₀, rfl⟩ := List.mem_map.mp hs
          obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hm
          have hlt := hL srcs₀ hsrcs₀ s₀ hs₀
          dsimp only [mapW]; split_ifs <;> omega
        · rw [List.length_map, show w + shift + Lay.2.length = (w + Lay.2.length) + shift by omega]
          exact ih (w + Lay.2.length) (by omega) hls
  have hN_eq : C.varCount + shift = N := by dsimp only [shift]; omega
  have hV_P : (C.padVars N).Valid := by
    have hV1 : LayeredCircuit.LayersValid C.varCount C.layers := by
      have := hV.1; rwa [hbw_C] at this
    refine ⟨?_, ?_⟩
    · change LayeredCircuit.LayersValid (C.padVars N).baseWires
        (C.layers.map fun Lay => (Lay.1, Lay.2.map fun srcs => srcs.map mapW))
      rw [hbw_P, ← hN_eq]
      exact hlv C.layers C.varCount le_rfl hV1
    · change mapW C.output < LayeredCircuit.wiresAfter (C.padVars N).baseWires
        (C.layers.map fun Lay => (Lay.1, Lay.2.map fun srcs => srcs.map mapW))
      rw [hbw_P, ← hN_eq, hwa]
      dsimp only [mapW]; split_ifs
      · omega
      · have := hV.2; rw [hbw_C] at this; omega
  have hmono_P : (C.padVars N).IsBottomAndMonotone := by
    refine ⟨rfl, hV_P, ?_, ?_⟩
    · dsimp only [LayeredCircuit.padVars, mapW]; split_ifs <;> omega
    · cases hCL : C.layers with
      | nil => rw [hCL] at hlay; exact False.elim hlay
      | cons bot rest =>
          rcases bot with ⟨isAnd, botGates⟩
          rw [hCL] at hlay; rcases hlay with ⟨rfl, hrest⟩
          dsimp only [LayeredCircuit.padVars]; rw [hCL]
          refine ⟨rfl, fun Lay hLay srcs hs s hm => ?_⟩
          obtain ⟨Lay₀, hLay₀, rfl⟩ := List.mem_map.mp hLay
          obtain ⟨srcs₀, hsrcs₀, rfl⟩ := List.mem_map.mp hs
          obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hm
          have hge := hrest Lay₀ hLay₀ srcs₀ hsrcs₀ s₀ hs₀
          split_ifs <;> omega
  have hbf_P : (C.padVars N).bottomFanIn = C.bottomFanIn := by
    dsimp only [LayeredCircuit.bottomFanIn, LayeredCircuit.padVars]
    cases C.layers with
    | nil => rfl
    | cons Lay _ =>
        dsimp only [List.map_cons]
        have hfold : ∀ (gs : List (List ℕ)) (acc : ℕ),
            (gs.map fun srcs => srcs.map mapW).foldl (fun a srcs => max a srcs.length) acc =
            gs.foldl (fun a srcs => max a srcs.length) acc := fun gs => by
          induction gs with
          | nil => intro _; rfl
          | cons srcs gs ih => intro acc; simp only [List.map_cons, List.foldl_cons, List.length_map]; exact ih _
        exact hfold Lay.2 0
  have hwa_P : LayeredCircuit.wiresAfter (C.padVars N).baseWires (C.padVars N).layers =
      LayeredCircuit.wiresAfter C.baseWires C.layers + (N - C.varCount) := by
    change LayeredCircuit.wiresAfter (C.padVars N).baseWires
      (C.layers.map fun Lay => (Lay.1, Lay.2.map fun srcs => srcs.map mapW)) =
      LayeredCircuit.wiresAfter C.baseWires C.layers + shift
    rw [hbw_P, hbw_C, ← hN_eq]; exact hwa C.layers C.varCount
  refine ⟨rfl, hmono_P, by simp [LayeredCircuit.padVars], hbf_P, hwa_P, fun x => ?_⟩
  let xSub : Fin C.varCount → Bool := fun i => x ⟨i.val, lt_of_lt_of_le i.isLt hN⟩
  have hstep : ∀ (ls : List (Bool × List (List ℕ))) (p1 p2 : List Bool),
      C.varCount ≤ p2.length → p1.length = p2.length + shift →
      (∀ s < p2.length, OracleCircuit.lookup p1 (mapW s) = OracleCircuit.lookup p2 s) →
      LayeredCircuit.LayersValid p2.length ls →
      let o1 := LayeredCircuit.evalLayers p1
        (ls.map fun Lay => (Lay.1, Lay.2.map fun srcs => srcs.map mapW))
      let o2 := LayeredCircuit.evalLayers p2 ls
      o1.length = o2.length + shift ∧
        ∀ s < o2.length, OracleCircuit.lookup o1 (mapW s) = OracleCircuit.lookup o2 s := fun ls => by
    induction ls with
    | nil => intro _ _ _ hlen hm _; exact ⟨hlen, hm⟩
    | cons Lay ls ih =>
        intro p1 p2 hcp2 hlen hm ⟨hL, hls⟩
        dsimp only [List.map_cons, LayeredCircuit.evalLayers]
        refine ih _ _ (by rw [List.length_append]; omega)
          (by rw [List.length_append, List.length_append, List.length_map, List.length_map,
            List.length_map]; omega)
          (fun s hslt => ?_) (by rw [List.length_append, List.length_map]; exact hls)
        by_cases hsp2 : s < p2.length
        · have hsw : mapW s < p1.length := by dsimp only [mapW]; split_ifs <;> omega
          dsimp only [OracleCircuit.lookup]
          rw [List.getElem?_append_left hsw, List.getElem?_append_left hsp2]
          exact hm s hsp2
        · have hk : s - p2.length < Lay.2.length := by
            rw [List.length_append, List.length_map] at hslt; omega
          have hsrc : Lay.2[s - p2.length]'hk ∈ Lay.2 := List.getElem_mem hk
          have hsw_eq : mapW s = s + shift := by dsimp only [mapW]; split_ifs <;> omega
          have hsw_ge : p1.length ≤ mapW s := by omega
          have hsub_eq : mapW s - p1.length = s - p2.length := by omega
          dsimp only [OracleCircuit.lookup]
          rw [List.getElem?_append_right hsw_ge, hsub_eq,
            List.getElem?_eq_getElem (by rw [List.length_map, List.length_map]; exact hk),
            Option.getD_some, List.getElem_map, List.getElem_map,
            List.getElem?_append_right (Nat.le_of_not_lt hsp2),
            List.getElem?_eq_getElem (by rw [List.length_map]; exact hk), Option.getD_some,
            List.getElem_map]
          cases Lay.1
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
            constructor
            · rintro ⟨w', hw', hwt⟩
              obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hw'
              exact ⟨s₀, hs₀, by rw [← hm s₀ (hL _ hsrc s₀ hs₀)]; exact hwt⟩
            · rintro ⟨s₀, hs₀, hst⟩
              exact ⟨mapW s₀, List.mem_map.mpr ⟨s₀, hs₀, rfl⟩,
                by rw [hm s₀ (hL _ hsrc s₀ hs₀)]; exact hst⟩
          · simp only [↓reduceIte]
            rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
            constructor
            · intro hall s₀ hs₀
              rw [← hm s₀ (hL _ hsrc s₀ hs₀)]
              exact hall (mapW s₀) (List.mem_map.mpr ⟨s₀, hs₀, rfl⟩)
            · intro hall w' hw'
              obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hw'
              rw [hm s₀ (hL _ hsrc s₀ hs₀)]
              exact hall s₀ hs₀
  have hbase_m : ∀ s < (C.evalBase (List.ofFn xSub)).length,
      OracleCircuit.lookup ((C.padVars N).evalBase (List.ofFn x)) (mapW s) =
        OracleCircuit.lookup (C.evalBase (List.ofFn xSub)) s := fun s hs => by
    have hs' : s < C.varCount := by rw [evalBase_length, hbw_C] at hs; exact hs
    have hms : mapW s = s := by simp only [mapW, hs', ↓reduceIte]
    rw [hms]
    dsimp only [LayeredCircuit.evalBase, LayeredCircuit.padVars, OracleCircuit.lookup]
    simp only [hneg, Bool.false_eq_true, ↓reduceIte]
    rw [List.getElem?_eq_getElem (by simp; omega), Option.getD_some, List.getElem_map, List.getElem_range,
      List.getElem?_eq_getElem (by simp; exact hs'), Option.getD_some, List.getElem_map, List.getElem_range,
      lookup_ofFn x s (lt_of_lt_of_le hs' hN), lookup_ofFn xSub s hs']
  have hV1 : LayeredCircuit.LayersValid C.varCount C.layers := by
    have := hV.1; rwa [hbw_C] at this
  have hres := hstep C.layers ((C.padVars N).evalBase (List.ofFn x)) (C.evalBase (List.ofFn xSub))
    (by rw [evalBase_length, hbw_C]) (by rw [evalBase_length, evalBase_length, hbw_P, hbw_C]; omega)
    hbase_m (by rw [evalBase_length, hbw_C]; exact hV1)
  have hout_lt : C.output < (LayeredCircuit.evalLayers (C.evalBase (List.ofFn xSub)) C.layers).length := by
    have hlen_l : ∀ (ls : List (Bool × List (List ℕ))) (p : List Bool),
        (LayeredCircuit.evalLayers p ls).length = LayeredCircuit.wiresAfter p.length ls := fun ls => by
      induction ls with
      | nil => intro _; rfl
      | cons L ls ih => intro p; dsimp only [LayeredCircuit.evalLayers, LayeredCircuit.wiresAfter]
                        rw [ih, List.length_append, List.length_map]
    rw [hlen_l, evalBase_length]; exact hV.2
  exact hres.2 C.output hout_lt


end PNP.SW19CompressorAndEncodingCore
