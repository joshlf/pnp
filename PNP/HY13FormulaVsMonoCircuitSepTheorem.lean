/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.NNRat.BigOperators
import Mathlib.Data.NNRat.Defs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.Nisan91NonCommABPCore
import PNP.Nisan91ExactRankCharCore
import PNP.ConicalJuntaAndNonnegRankCore
import PNP.NonnegRankWeakRankMeasuresCore
import PNP.HWYNCStructureAndTensorDecompCore
import PNP.HY13NoncommMonotoneCircuitCore
import PNP.HY13CentralDecompDisjLBCore

/-!
# HY13 Exponential Formula vs. Monotone Circuit & ABP Separations and Nonnegative Matrix Rank

This module completes the main lower-bound, separation, and matrix-rank theorems for Pavel Hrubeš
and Amir Yehudayoff, *Formulas are Exponentially Stronger than Monotone Circuits in
Non-commutative Setting* (ECCC `TR12-061`, `https://eccc.weizmann.ac.il/report/2012/061/`;
*CCC '13*, pp. 10–14, `https://doi.org/10.1109/CCC.2013.11`):

1. **`HY13 Theorem 2` (Exponential Monotone Circuit Lower Bound, `[HY13-0BB, E2, E3, E4]`):**
   Combines zero-gate-pruned `Lemma 4` (`monotone_hwy_balanced_decomp`) with `Lemma 5`
   (`hy13_lemma5_central_term_bound` and `hy13_lemma5_klauck10_bound`) to prove:
   - `2 ^ ((N / 3 + 1) / 192 - 4) ≤ (2 * N + 1) * C.size` for every monotone circuit
     `C : NCCircuit F 2` computing `disjSqPoly F N` over any `IsPosZeroCancel F` (`NNRat`, `ℚ`,
     `ℝ`, `Nat`), for **every** `N ≥ 3` (`0` divisibility restriction);
   - `(51 / 50 : ℝ) ^ ((N / 3) / 20000) ≤ 48 * ((2 * N + 1) * C.size : ℝ)` for `N ≥ 12` via
     `Klauck10.razborov_lifted_all_universes`.

2. **Simultaneous Formula vs. Monotone Circuit & ABP Separations (`Theorem 1 + Theorem 2`):**
   Exhibits `disjSqFormulaHalfSize F N` of size `O(N^3)` (`≤ 4N^3 + 12N^2 + 12N + 10`) and an
   equivalent general `NCABP F 2 (2 * N)` of size `O(N^4)` while proving `2^{Ω(N)}` lower bounds
   against monotone circuits, monotone formulas, monotone `NCABP`s, and weakly monotone `NCABP`s.

3. **`HY13 §4` Exact `ℚ`-Rank vs. `2^{Ω(N)}` Nonnegative Matrix Rank (`[HY13-0BB, E5]`):**
   Defines `disjSqMat F n : Matrix (Fin n → Fin 2) (Fin n → Fin 2) F` (matching the middle cut
   `nisanMat (disjSqPoly F n) (2 * n) n`), proves:
   - `(disjSqMat F n).rank = 1 + n + Nat.choose n 2` over every field `F` with `(2 : F) ≠ 0`
     (in particular `(disjSqMat ℚ n).rank = 1 + n + Nat.choose n 2`), collapsing to
     `(disjSqMat (ZMod 2) n).rank = 1 + n` in characteristic `2`;
   - `2 ^ ((n + 1) / 192 - 4) ≤ covRank (disjSqMat F n) ≤ weakNonnegRank (disjSqMat F n) ≤
     nonnegRank (disjSqMat F n)`, bridged directly to
     `ConicalJuntaAndNonnegRankCore.HasNonnegRank` / `hasNonnegRank_implies_hasRectCover` and
     `NonnegRankWeakRankMeasuresCore.prop1_monotone_width_ge_nonnegRank` /
     `prop3_weaklyMonotone_width_ge_weakNonnegRank`.
-/

set_option autoImplicit false

namespace PNP.HY13FormulaVsMonoCircuitSepTheorem

open scoped BigOperators
open Matrix
open PNP.FiniteSearch (Assignment)
open PNP.CommunicationComplexityClassesCore (BoolRect)
open PNP.KLMY21MonomialHittingSetLPAndMBS (setToAssign)
open PNP.KLMY21ANDLogRankAndLiftingTheorem (udisjU udisjD0 udisjD1)
open PNP.ConicalJuntaAndNonnegRankCore
  (commMatrix HasNonnegRank nonnegRank nonnegRank_spec nonnegRank_le_of_hasNonnegRank
    HasRectCover hasNonnegRank_implies_hasRectCover)
open PNP.AlgebraicNaturalProofsCore (HasFactorRank Matrix.rank_le_of_hasFactorRank)
open PNP.Nisan91NonCommABPCore
open PNP.Nisan91ExactRankCharCore
open PNP.NonnegRankWeakRankMeasuresCore
open PNP.HWYNCStructureAndTensorDecompCore
open PNP.HY13NoncommMonotoneCircuitCore
open PNP.HY13CentralDecompDisjLBCore

/-! ## Section 1: `HY13 Theorem 2` (`IsPosZeroCancel`, `NNRat`, `ℚ`, `ℝ`, & `Klauck10`) -/

private theorem list_sum_ncCoeff_map {F : Type*} [Semiring F] {n d : Nat}
    (L : List (WrapTerm F n d)) (w : List (Fin n)) :
    ncCoeff w (L.map WrapTerm.eval).sum = (L.map fun T => ncCoeff w T.eval).sum := by
  induction L with
  | nil => simp
  | cons a t ih => simp [ih]

private theorem list_sum_nonneg_of_posZeroCancel {F α : Type*} [CommSemiring F] [Preorder F]
    [IsPosZeroCancel F] (L : List α) (f : α → F) (hnn : ∀ x ∈ L, 0 ≤ f x) :
    0 ≤ (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      exact IsPosZeroCancel.add_nonneg _ _ (hnn a List.mem_cons_self)
        (ih fun y hy => hnn y (List.mem_cons_of_mem a hy))

private theorem list_sum_eq_zero_of_posZeroCancel {F α : Type*} [CommSemiring F] [Preorder F]
    [IsPosZeroCancel F] (L : List α) (f : α → F)
    (hnn : ∀ x ∈ L, 0 ≤ f x) (hsum : (L.map f).sum = 0) :
    ∀ x ∈ L, f x = 0 := by
  induction L with
  | nil => intro x hx; simp at hx
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons] at hsum
      have ha0 : 0 ≤ f a := hnn a List.mem_cons_self
      have ht_sum_nn : 0 ≤ (t.map f).sum :=
        list_sum_nonneg_of_posZeroCancel t f fun y hy => hnn y (List.mem_cons_of_mem a hy)
      have hpair := IsPosZeroCancel.add_eq_zero _ _ ha0 ht_sum_nn hsum
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hpair.1
      · exact ih (fun y hy => hnn y (List.mem_cons_of_mem a hy)) hpair.2 x hx'

private theorem list_exists_ne_zero_of_sum_ne_zero {F α : Type*} [AddCommMonoid F]
    (L : List α) (f : α → F) (hsum : (L.map f).sum ≠ 0) :
    ∃ x ∈ L, f x ≠ 0 := by
  by_contra hno
  push Not at hno
  apply hsum
  apply List.sum_eq_zero
  intro y hy
  rw [List.mem_map] at hy
  rcases hy with ⟨x, hx, rfl⟩
  exact hno x hx

private theorem finset_card_le_sum_of_mem_cover {α β : Type*} [DecidableEq α]
    (S : Finset α) (L : List β) (F : β → Finset α)
    (hcov : ∀ a ∈ S, ∃ b ∈ L, a ∈ F b) :
    S.card ≤ (L.map fun b => (F b).card).sum := by
  have hsub : S ⊆ L.foldr (fun b acc => F b ∪ acc) ∅ := by
    intro a ha
    obtain ⟨b, hbL, haFb⟩ := hcov a ha
    clear hcov ha
    induction L with
    | nil => simp at hbL
    | cons x t ih =>
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp hbL with rfl | hbt
        · exact Finset.mem_union_left _ haFb
        · exact Finset.mem_union_right _ (ih hbt)
  have hfold_le : ∀ (M : List β),
      (M.foldr (fun b acc => F b ∪ acc) ∅).card ≤ (M.map fun b => (F b).card).sum := by
    intro M
    induction M with
    | nil => simp
    | cons x t ih =>
        simp only [List.foldr_cons, List.map_cons, List.sum_cons]
        exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left ih _)
  exact le_trans (Finset.card_le_card hsub) (hfold_le L)

/-- **`HY13 Theorem 2` (Exponential Monotone Non-Commutative Circuit Lower Bound,
`[HY13-0BB, E2, E3, E4]`):**
Over any `IsPosZeroCancel F` semiring (`NNRat`, `ℚ`, `ℝ`, `Nat`) and for **every** `N ≥ 3`,
any monotone non-commutative circuit `C : NCCircuit F 2` computing `disjSqPoly F N` satisfies
`2 ^ ((N / 3 + 1) / 192 - 4) ≤ (2 * N + 1) * C.size`. -/
theorem hy13_theorem2_posZeroCancel {F : Type*} [CommSemiring F] [Preorder F] [IsPosZeroCancel F]
    {N : Nat} (hN : 3 ≤ N) (C : NCCircuit F 2) (hmono : IsMonotoneNCCircuit C)
    (hC : C.evalOut = disjSqPoly F N) :
    2 ^ ((N / 3 + 1) / 192 - 4) ≤ (2 * N + 1) * C.size := by
  let r := (N / 3 + 1) / 192
  by_cases hr4 : r ≤ 4
  · have hexp0 : r - 4 = 0 := by omega
    change 2 ^ (r - 4) ≤ (2 * N + 1) * C.size
    rw [hexp0, pow_zero]
    have hpos : 0 < C.size := Fin.pos C.out
    exact le_trans (Nat.succ_le_of_lt hpos) (Nat.le_mul_of_pos_left C.size (by omega))
  · have hr : 1 ≤ r := by omega
    have hr5 : 5 ≤ r := by omega
    have hfit : udisjU r ≤ N / 3 := by dsimp [udisjU, r]; omega
    have hhom : IsHomogNCPoly (2 * N) C.evalOut := by
      rw [hC]; exact disjSqPoly_isHomog F N
    obtain ⟨terms, hlen, hprops, hsum⟩ :=
      monotone_hwy_balanced_decomp (by omega : 2 ≤ 2 * N) C hmono hhom
    have hvanish1 : ∀ T ∈ terms, ∀ u v : Fin N → Fin 2, interCount u v = 1 →
        ncCoeff (List.ofFn u ++ List.ofFn v) T.eval = 0 := by
      intro T hT u v hinter
      have htot0 : (terms.map fun T' => ncCoeff (List.ofFn u ++ List.ofFn v) T'.eval).sum = 0 := by
        rw [← list_sum_ncCoeff_map, hsum, hC, ncCoeff_disjSqPoly, hinter, disjSqNat_one,
          Nat.cast_zero]
      exact list_sum_eq_zero_of_posZeroCancel terms _
        (fun T' hT' => (hprops T' hT').2.ncCoeff_nonneg _) htot0 T hT
    have hcov : ∀ uv ∈ lambda3Set N r, ∃ T ∈ terms, uv ∈ lambda3Supp N r T.eval := by
      intro uv huv
      have hinter0 := lambda3Set_interCount_eq_zero hN hfit huv
      have hsum_nz :
          (terms.map fun T => ncCoeff (List.ofFn uv.1 ++ List.ofFn uv.2) T.eval).sum ≠ 0 := by
        rw [← list_sum_ncCoeff_map, hsum, hC, ncCoeff_disjSqPoly, hinter0, disjSqNat_zero,
          Nat.cast_one]
        exact IsPosZeroCancel.one_ne_zero
      obtain ⟨T, hT, hTne⟩ := list_exists_ne_zero_of_sum_ne_zero terms _ hsum_nz
      exact ⟨T, hT, (mem_lambda3Supp).mpr ⟨huv, hTne⟩⟩
    have hcard_le := finset_card_le_sum_of_mem_cover (lambda3Set N r) terms
      (fun T => lambda3Supp N r T.eval) hcov
    have hbound : 2 ^ r * (lambda3Set N r).card ≤ terms.length * (16 * (lambda3Set N r).card) := by
      calc
        2 ^ r * (lambda3Set N r).card
          ≤ 2 ^ r * (terms.map fun T => (lambda3Supp N r T.eval).card).sum :=
              Nat.mul_le_mul_left _ hcard_le
        _ = (terms.map fun T => 2 ^ r * (lambda3Supp N r T.eval).card).sum := by
              clear hcov hcard_le hvanish1 hlen hprops hsum
              induction terms with
              | nil => simp
              | cons T tl ih => simp [Nat.mul_add, ih]
        _ ≤ terms.length * (16 * (lambda3Set N r).card) := by
              have hall : ∀ T ∈ terms,
                  2 ^ r * (lambda3Supp N r T.eval).card ≤ 16 * (lambda3Set N r).card := by
                intro T hT
                exact hy13_lemma5_central_term_bound hN hr hfit T (hprops T hT).1
                  (hprops T hT).2 (hvanish1 T hT)
              clear hcov hcard_le hvanish1 hlen hprops hsum
              induction terms with
              | nil => simp
              | cons T tl ih =>
                  simp only [List.map_cons, List.sum_cons, List.length_cons]
                  have h1 := hall T List.mem_cons_self
                  have h2 := ih fun T' hT' => hall T' (List.mem_cons_of_mem T hT')
                  rw [Nat.add_mul, Nat.one_mul]
                  omega
    have hpos_card : 0 < (lambda3Set N r).card := lambda3Set_card_pos hN hr hfit
    have hdiv : 2 ^ r ≤ terms.length * 16 := by
      have hrw : terms.length * (16 * (lambda3Set N r).card) =
          (terms.length * 16) * (lambda3Set N r).card := by ring
      rw [hrw] at hbound
      exact Nat.le_of_mul_le_mul_right hbound hpos_card
    have hpow : 2 ^ r = 2 ^ (r - 4) * 16 := by
      rw [← show (r - 4) + 4 = r by omega, pow_add]
      norm_num
    change 2 ^ (r - 4) ≤ (2 * N + 1) * C.size
    rw [hpow] at hdiv
    have hsub16 : 2 ^ (r - 4) ≤ terms.length := Nat.le_of_mul_le_mul_right hdiv (by omega)
    exact le_trans hsub16 hlen

/-- **`NNRat` Specialization of `HY13 Theorem 2` (`[HY13-0BB, E3]`):**
Every `NCCircuit NNRat 2` computing `disjSqPoly NNRat N` (`N ≥ 3`) is automatically monotone and
requires `2 ^ ((N / 3 + 1) / 192 - 4) ≤ (2 * N + 1) * C.size`. -/
theorem hy13_theorem2_nnrat {N : Nat} (hN : 3 ≤ N) (C : NCCircuit NNRat 2)
    (hC : C.evalOut = disjSqPoly NNRat N) :
    2 ^ ((N / 3 + 1) / 192 - 4) ≤ (2 * N + 1) * C.size :=
  hy13_theorem2_posZeroCancel hN C (isMonotoneNCCircuit_nnrat C) hC

/-- **`ℚ` Specialization of `HY13 Theorem 2`:**
Every monotone `NCCircuit ℚ 2` computing `disjSqPoly ℚ N` (`N ≥ 3`) satisfies
`2 ^ ((N / 3 + 1) / 192 - 4) ≤ (2 * N + 1) * C.size`. -/
theorem hy13_theorem2_rat {N : Nat} (hN : 3 ≤ N) (C : NCCircuit ℚ 2)
    (hmono : IsMonotoneNCCircuit C) (hC : C.evalOut = disjSqPoly ℚ N) :
    2 ^ ((N / 3 + 1) / 192 - 4) ≤ (2 * N + 1) * C.size :=
  hy13_theorem2_posZeroCancel hN C hmono hC

/-- **`ℝ` Specialization of `HY13 Theorem 2`:**
Every monotone `NCCircuit ℝ 2` computing `disjSqPoly ℝ N` (`N ≥ 3`) satisfies
`2 ^ ((N / 3 + 1) / 192 - 4) ≤ (2 * N + 1) * C.size`. -/
theorem hy13_theorem2_real {N : Nat} (hN : 3 ≤ N) (C : NCCircuit ℝ 2)
    (hmono : IsMonotoneNCCircuit C) (hC : C.evalOut = disjSqPoly ℝ N) :
    2 ^ ((N / 3 + 1) / 192 - 4) ≤ (2 * N + 1) * C.size :=
  hy13_theorem2_posZeroCancel hN C hmono hC

/-- **`Klauck10` Real Correspondence Form of `HY13 Theorem 2` (`[HY13-0BB]`):**
Wired directly through `hy13_lemma5_klauck10_bound` (`Klauck10.razborov_lifted_all_universes`):
for `N ≥ 12`, any monotone `NCCircuit F 2` computing `disjSqPoly F N` satisfies
`(51 / 50 : ℝ) ^ ((N / 3) / 20000) ≤ 48 * ((2 * N + 1) * C.size : ℝ)`. -/
theorem hy13_theorem2_klauck10_real {F : Type*} [CommSemiring F] [Preorder F] [IsPosZeroCancel F]
    {N : Nat} (hN : 12 ≤ N) (C : NCCircuit F 2) (hmono : IsMonotoneNCCircuit C)
    (hC : C.evalOut = disjSqPoly F N) :
    (51 / 50 : ℝ) ^ ((N / 3) / 20000) ≤ 48 * ((2 * N + 1) * C.size : ℝ) := by
  let m' := (N / 3) / 4
  have hm' : 1 ≤ m' := by dsimp [m']; omega
  have hV : 4 * m' - 1 ≤ N / 3 := by dsimp [m']; omega
  have hhom : IsHomogNCPoly (2 * N) C.evalOut := by
    rw [hC]; exact disjSqPoly_isHomog F N
  obtain ⟨terms, hlen, hprops, hsum⟩ :=
    monotone_hwy_balanced_decomp (by omega : 2 ≤ 2 * N) C hmono hhom
  have hvanish1 : ∀ T ∈ terms, ∀ u v : Fin N → Fin 2, interCount u v = 1 →
      ncCoeff (List.ofFn u ++ List.ofFn v) T.eval = 0 := by
    intro T hT u v hinter
    have htot0 : (terms.map fun T' => ncCoeff (List.ofFn u ++ List.ofFn v) T'.eval).sum = 0 := by
      rw [← list_sum_ncCoeff_map, hsum, hC, ncCoeff_disjSqPoly, hinter, disjSqNat_one,
        Nat.cast_zero]
    exact list_sum_eq_zero_of_posZeroCancel terms _
      (fun T' hT' => (hprops T' hT').2.ncCoeff_nonneg _) htot0 T hT
  have hcov : ∀ uv ∈ klauckLambda3Set N m', ∃ T ∈ terms, uv ∈ klauckLambda3Supp N m' T.eval := by
    intro uv huv
    have hinter0 := klauckLambda3Set_interCount_eq_zero (by omega : 3 ≤ N) huv
    have hsum_nz :
        (terms.map fun T => ncCoeff (List.ofFn uv.1 ++ List.ofFn uv.2) T.eval).sum ≠ 0 := by
      rw [← list_sum_ncCoeff_map, hsum, hC, ncCoeff_disjSqPoly, hinter0, disjSqNat_zero,
        Nat.cast_one]
      exact IsPosZeroCancel.one_ne_zero
    obtain ⟨T, hT, hTne⟩ := list_exists_ne_zero_of_sum_ne_zero terms _ hsum_nz
    exact ⟨T, hT, by classical simp [klauckLambda3Supp, huv, hTne]⟩
  have hcard_le := finset_card_le_sum_of_mem_cover (klauckLambda3Set N m') terms
    (fun T => klauckLambda3Supp N m' T.eval) hcov
  have hsum_real : ((klauckLambda3Set N m').card : ℝ) ≤
      (terms.length : ℝ) * (48 * (50 / 51 : ℝ) ^ (m' / 5000) *
        ((klauckLambda3Set N m').card : ℝ)) := by
    calc
      ((klauckLambda3Set N m').card : ℝ)
        ≤ ((terms.map fun T => (klauckLambda3Supp N m' T.eval).card).sum : ℝ) :=
            Nat.cast_le.mpr hcard_le
      _ = (terms.map fun T => ((klauckLambda3Supp N m' T.eval).card : ℝ)).sum := by
            clear hcov hcard_le hvanish1 hlen hprops hsum
            induction terms with
            | nil => simp
            | cons T tl ih => simp [ih]
      _ ≤ (terms.length : ℝ) * (48 * (50 / 51 : ℝ) ^ (m' / 5000) *
            ((klauckLambda3Set N m').card : ℝ)) := by
            have hall : ∀ T ∈ terms, ((klauckLambda3Supp N m' T.eval).card : ℝ) ≤
                48 * (50 / 51 : ℝ) ^ (m' / 5000) * ((klauckLambda3Set N m').card : ℝ) := by
              intro T hT
              exact hy13_lemma5_klauck10_bound (by omega : 3 ≤ N) hm' hV T
                (hprops T hT).1 (hprops T hT).2 (hvanish1 T hT)
            clear hcov hcard_le hvanish1 hlen hprops hsum
            induction terms with
            | nil => simp
            | cons T tl ih =>
                simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
                  Nat.cast_one]
                have h1 := hall T List.mem_cons_self
                have h2 := ih fun T' hT' => hall T' (List.mem_cons_of_mem T hT')
                linarith
  have hpos_card : (0 : ℝ) < ((klauckLambda3Set N m').card : ℝ) :=
    Nat.cast_pos.mpr (klauckLambda3Set_card (by omega : 3 ≤ N) hV).2
  have h1le : (1 : ℝ) ≤ (terms.length : ℝ) * 48 * (50 / 51 : ℝ) ^ (m' / 5000) := by
    have hmul : 1 * ((klauckLambda3Set N m').card : ℝ) ≤
        ((terms.length : ℝ) * 48 * (50 / 51 : ℝ) ^ (m' / 5000)) *
          ((klauckLambda3Set N m').card : ℝ) := by
      simpa only [one_mul, mul_assoc] using hsum_real
    exact le_of_mul_le_mul_right hmul hpos_card
  have hdiv_eq : m' / 5000 = (N / 3) / 20000 := by
    dsimp [m']; rw [Nat.div_div_eq_div_mul]
  have hmul_pow : (51 / 50 : ℝ) ^ ((N / 3) / 20000) * (50 / 51 : ℝ) ^ (m' / 5000) = 1 := by
    rw [hdiv_eq, ← mul_pow]
    norm_num
  have hpow_pos : (0 : ℝ) < (51 / 50 : ℝ) ^ ((N / 3) / 20000) := by positivity
  have hmul_le := mul_le_mul_of_nonneg_left h1le (le_of_lt hpow_pos)
  have hlen_real : (terms.length : ℝ) ≤ ((2 * N + 1) * C.size : ℝ) := by
    exact_mod_cast hlen
  calc
    (51 / 50 : ℝ) ^ ((N / 3) / 20000)
      ≤ (51 / 50 : ℝ) ^ ((N / 3) / 20000) *
          ((terms.length : ℝ) * 48 * (50 / 51 : ℝ) ^ (m' / 5000)) := by
          simpa [mul_one] using hmul_le
    _ = 48 * (terms.length : ℝ) *
          ((51 / 50 : ℝ) ^ ((N / 3) / 20000) * (50 / 51 : ℝ) ^ (m' / 5000)) := by ring
    _ = 48 * (terms.length : ℝ) := by rw [hmul_pow, mul_one]
    _ ≤ 48 * ((2 * N + 1) * C.size : ℝ) := by linarith

/-! ## Section 2: `disjSqMat`, Exponential Nonnegative Rank LB, & `§4` Exact `ℚ`-Rank (`[HY13-0BB, E5]`) -/

/-- The middle-cut `(2^n × 2^n)` bilinear coefficient matrix of `disjSqPoly F n`:
`(disjSqMat F n) u v = ((disjSqNat (interCount u v) : Nat) : F)`. -/
noncomputable def disjSqMat (F : Type) [Semiring F] (n : Nat) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) F :=
  Matrix.of fun u v => ncCoeff (List.ofFn u ++ List.ofFn v) (disjSqPoly F n)

/-- Entry formula over any ring: `disjSqMat F n u v = ((interCount u v : F) - 1) ^ 2`. -/
theorem disjSqMat_apply_ring (F : Type) [Ring F] (n : Nat) (u v : Fin n → Fin 2) :
    disjSqMat F n u v = ((interCount u v : F) - 1) ^ 2 := by
  simp [disjSqMat, ncCoeff_disjSqPoly, disjSqNat_cast_eq]

/-- `disjSqMat F n` is entrywise nonnegative over any `LinearOrder` semiring. -/
theorem disjSqMat_nonneg {F : Type} [Semiring F] [PartialOrder F] [IsOrderedRing F]
    (n : Nat) (u v : Fin n → Fin 2) : 0 ≤ disjSqMat F n u v := by
  simp [disjSqMat, ncCoeff_disjSqPoly]

/-- `disjSqMat F n` equals the right-reindexed middle Nisan matrix
`nisanMat (disjSqPoly F n) (2 * n) n` (and vice versa). -/
theorem disjSqMat_eq_submatrix_nisanMat (F : Type) [Semiring F] (n : Nat) :
    disjSqMat F n =
      (nisanMat (disjSqPoly F n) (2 * n) n).submatrix id (fun v i => v ⟨i.val, by omega⟩) := by
  ext u v
  simp only [disjSqMat, Matrix.of_apply, Matrix.submatrix_apply, id_eq, nisanMat]
  congr 2
  apply List.ext_getElem
  · simp; omega
  · intro k hk1 _; simp

/-- Reverse submatrix identity: `nisanMat (disjSqPoly F n) (2 * n) n` equals a column-reindexing
of `disjSqMat F n`. -/
theorem nisanMat_eq_submatrix_disjSqMat (F : Type) [Semiring F] (n : Nat) :
    nisanMat (disjSqPoly F n) (2 * n) n =
      (disjSqMat F n).submatrix id (fun v i => v ⟨i.val, by omega⟩) := by
  ext u v
  simp only [nisanMat, Matrix.submatrix_apply, id_eq, disjSqMat, Matrix.of_apply]
  congr 2
  apply List.ext_getElem
  · simp; omega
  · intro k hk1 _; simp

/-- Submatrix rank equality between `disjSqMat F n` and `nisanMat (disjSqPoly F n) (2 * n) n`. -/
theorem disjSqMat_rank_eq_nisanMat_rank (F : Type) [Field F] (n : Nat) :
    (disjSqMat F n).rank = (nisanMat (disjSqPoly F n) (2 * n) n).rank := by
  apply le_antisymm
  · rw [disjSqMat_eq_submatrix_nisanMat]
    exact Matrix.rank_submatrix_le _ _ _
  · rw [nisanMat_eq_submatrix_disjSqMat]
    exact Matrix.rank_submatrix_le _ _ _

/-- Equality of `covRank`, `weakNonnegRank`, and `nonnegRank` between `disjSqMat F n` and
`nisanMat (disjSqPoly F n) (2 * n) n`. -/
theorem disjSqMat_rank_measures_eq_nisanMat (F : Type) [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (n : Nat) :
    covRank (disjSqMat F n) = covRank (nisanMat (disjSqPoly F n) (2 * n) n) ∧
    weakNonnegRank (disjSqMat F n) = weakNonnegRank (nisanMat (disjSqPoly F n) (2 * n) n) ∧
    nonnegRank (disjSqMat F n) = nonnegRank (nisanMat (disjSqPoly F n) (2 * n) n) := by
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · rw [disjSqMat_eq_submatrix_nisanMat]; exact covRank_submatrix_le _ _ _
  · rw [nisanMat_eq_submatrix_disjSqMat]; exact covRank_submatrix_le _ _ _
  · rw [disjSqMat_eq_submatrix_nisanMat]; exact weakNonnegRank_submatrix_le _ _ _
  · rw [nisanMat_eq_submatrix_disjSqMat]; exact weakNonnegRank_submatrix_le _ _ _
  · rw [disjSqMat_eq_submatrix_nisanMat]
    exact nonnegRank_submatrix_le _ (fun u v => by
      simp only [nisanMat]
      have hl : List.ofFn v = List.ofFn (fun i : Fin n => v ⟨i.val, by omega⟩) := by
        apply List.ext_getElem <;> simp; omega
      rw [hl, ncCoeff_disjSqPoly]
      exact Nat.cast_nonneg _) _ _
  · rw [nisanMat_eq_submatrix_disjSqMat]
    exact nonnegRank_submatrix_le _ (disjSqMat_nonneg n) _ _

/-- **Exponential Cover-Rank Lower Bound (`disjSqMat_covRank_ge`):**
Over **every** field `F` (all characteristics) and every `n : Nat`,
`2 ^ ((n + 1) / 192 - 4) ≤ covRank (disjSqMat F n)`. -/
theorem disjSqMat_covRank_ge (F : Type) [Field F] (n : Nat) :
    2 ^ ((n + 1) / 192 - 4) ≤ covRank (disjSqMat F n) := by
  classical
  let r := covRank (disjSqMat F n)
  let r₀ := (n + 1) / 192
  obtain ⟨A, B, hsupp, hcov⟩ := (covRank_spec (disjSqMat F n)).1
  by_cases hr4 : r₀ ≤ 4
  · change 2 ^ (r₀ - 4) ≤ r
    rw [show r₀ - 4 = 0 by omega, pow_zero]
    have h00 : disjSqMat F n (fun _ => 0) (fun _ => 0) ≠ 0 := by
      rw [disjSqMat_apply_ring]
      have hi : interCount (fun _ : Fin n => (0 : Fin 2)) (fun _ => 0) = 0 := by
        simp [interCount]
      simp [hi]
    obtain ⟨t, _, _⟩ := hcov _ _ h00
    exact Nat.succ_le_of_lt (Fin.pos t)
  · have hr₀ : 1 ≤ r₀ := by omega
    have hr5 : 5 ≤ r₀ := by omega
    have hfit : udisjU r₀ ≤ n := by dsimp [udisjU, r₀]; omega
    let pad : Assignment (udisjU r₀) → (Fin n → Fin 2) :=
      fun x i => if h : i.val < udisjU r₀ then boolToWord x ⟨i.val, h⟩ else 0
    have hinter_pad : ∀ P : Finset (Fin (udisjU r₀)) × Finset (Fin (udisjU r₀)),
        interCount (pad (setToAssign P.1)) (pad (setToAssign P.2)) = (P.1 ∩ P.2).card := by
      intro ⟨P1, P2⟩
      have hlt_of_pad : ∀ i : Fin n, pad (setToAssign P1) i = 1 → i.val < udisjU r₀ := by
        intro i hi
        dsimp only [pad] at hi
        by_contra hnot
        simp only [hnot, ↓reduceDIte] at hi
        exact absurd hi (by decide)
      unfold interCount
      refine Finset.card_bij (fun i hi =>
        ⟨i.val, hlt_of_pad i (Finset.mem_filter.mp hi).2.1⟩) ?_ ?_ ?_
      · intro i hi
        have hboth := (Finset.mem_filter.mp hi).2
        have hlt := hlt_of_pad i hboth.1
        dsimp only [pad] at hboth
        simp only [hlt, ↓reduceDIte, boolToWord, setToAssign, decide_eq_true_eq] at hboth
        refine Finset.mem_inter.mpr ⟨?_, ?_⟩
        · by_contra hnotin; simp [hnotin] at hboth
        · by_contra hnotin; simp [hnotin] at hboth
      · intro i₁ _ i₂ _ heq
        exact Fin.ext (congrArg (Fin.val : Fin (udisjU r₀) → Nat) heq)
      · intro j hj
        obtain ⟨hj1, hj2⟩ := Finset.mem_inter.mp hj
        refine ⟨⟨j.val, lt_of_lt_of_le j.isLt hfit⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, rfl⟩
        · simp [pad, j.isLt, boolToWord, setToAssign, hj1]
        · simp [pad, j.isLt, boolToWord, setToAssign, hj2]
    let R : Fin r → BoolRect (Assignment (udisjU r₀)) (Assignment (udisjU r₀)) := fun t =>
      { A := fun x => decide (A t (pad x)),
        B := fun y => decide (B t (pad y)) }
    have hdisj1 : ∀ t : Fin r, ∀ ab ∈ udisjD1 r₀,
        (R t).mem (setToAssign ab.1) (setToAssign ab.2) = false := by
      intro t ⟨P1, P2⟩ hab
      have hcard1 : (P1 ∩ P2).card = 1 := (Finset.mem_filter.mp hab).2
      have hm0 : disjSqMat F n (pad (setToAssign P1)) (pad (setToAssign P2)) = 0 := by
        rw [disjSqMat_apply_ring, hinter_pad (P1, P2), hcard1]
        simp
      by_contra htrue
      simp only [Bool.not_eq_false, R, BoolRect.mem, Bool.and_eq_true, decide_eq_true_eq] at htrue
      exact hsupp t _ _ htrue.1 htrue.2 hm0
    have hcovD0 : ∀ ab ∈ udisjD0 r₀,
        ∃ t : Fin r, (R t).mem (setToAssign ab.1) (setToAssign ab.2) = true := by
      intro ⟨P1, P2⟩ hab
      have hdisj : Disjoint P1 P2 := (Finset.mem_filter.mp hab).2
      have hm1 : disjSqMat F n (pad (setToAssign P1)) (pad (setToAssign P2)) ≠ 0 := by
        rw [disjSqMat_apply_ring, hinter_pad (P1, P2),
          Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty]
        simp
      obtain ⟨t, htA, htB⟩ := hcov _ _ hm1
      exact ⟨t, by simp [R, BoolRect.mem, htA, htB]⟩
    have hsum_card : (udisjD0 r₀).card ≤
        ∑ t : Fin r, ((udisjD0 r₀).filter fun ab =>
          (R t).mem (setToAssign ab.1) (setToAssign ab.2) = true).card := by
      have hsub : udisjD0 r₀ ⊆ Finset.univ.biUnion fun t : Fin r =>
          (udisjD0 r₀).filter fun ab => (R t).mem (setToAssign ab.1) (setToAssign ab.2) = true := by
        intro ab hab
        obtain ⟨t, ht⟩ := hcovD0 ab hab
        exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hab, ht⟩⟩
      exact le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    have hbound : 2 ^ r₀ * (udisjD0 r₀).card ≤ r * 16 * (udisjD0 r₀).card := by
      calc
        2 ^ r₀ * (udisjD0 r₀).card
          ≤ 2 ^ r₀ * ∑ t : Fin r, ((udisjD0 r₀).filter fun ab =>
              (R t).mem (setToAssign ab.1) (setToAssign ab.2) = true).card :=
              Nat.mul_le_mul_left _ hsum_card
        _ = ∑ t : Fin r, 2 ^ r₀ * ((udisjD0 r₀).filter fun ab =>
              (R t).mem (setToAssign ab.1) (setToAssign ab.2) = true).card := by
              rw [Finset.mul_sum]
        _ ≤ ∑ _t : Fin r, 16 * (udisjD0 r₀).card :=
              Finset.sum_le_sum fun t _ => udisj_rect_corruption_disjoint hr₀ (R t) (hdisj1 t)
        _ = r * 16 * (udisjD0 r₀).card := by
              simp [r, Nat.mul_assoc]
    have hpos_d0 : 0 < (udisjD0 r₀).card := udisjD0_card_pos hr₀
    have hdiv := Nat.le_of_mul_le_mul_right hbound hpos_d0
    have hpow : 2 ^ r₀ = 2 ^ (r₀ - 4) * 16 := by
      rw [← show (r₀ - 4) + 4 = r₀ by omega, pow_add]
      norm_num
    change 2 ^ (r₀ - 4) ≤ r
    rw [hpow] at hdiv
    exact Nat.le_of_mul_le_mul_right hdiv (by omega)

/-- **Exponential Weakly-Nonnegative Rank Lower Bound (`disjSqMat_weakNonnegRank_ge`):**
Over every field `F`, `2 ^ ((n + 1) / 192 - 4) ≤ weakNonnegRank (disjSqMat F n)`. -/
theorem disjSqMat_weakNonnegRank_ge (F : Type) [Field F] (n : Nat) :
    2 ^ ((n + 1) / 192 - 4) ≤ weakNonnegRank (disjSqMat F n) :=
  le_trans (disjSqMat_covRank_ge F n) (prop2_covRank_le_weakNonnegRank (disjSqMat F n))

/-- **Exponential Nonnegative Matrix Rank Lower Bound (`disjSqMat_nonnegRank_ge`, `[HY13-0BB, E5]`):**
Over every linearly ordered field `F` (`ℚ`, `ℝ`, etc.):
1. `2 ^ ((n + 1) / 192 - 4) ≤ nonnegRank (disjSqMat F n)`.
2. Every `HasNonnegRank (disjSqMat F n) r` (`ConicalJuntaAndNonnegRankCore.HasNonnegRank`) requires
   `2 ^ ((n + 1) / 192 - 4) ≤ r`.
3. Over the `0`-intersection Boolean kernel matrix `commMatrix F (fun x y => decide (...))`,
   `HasNonnegRank` -> `HasRectCover` via `hasNonnegRank_implies_hasRectCover` directly yields the
   same `2 ^ ((n + 1) / 192 - 4) ≤ r` lower bound. -/
theorem disjSqMat_nonnegRank_ge (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (n : Nat) :
    2 ^ ((n + 1) / 192 - 4) ≤ nonnegRank (disjSqMat F n) ∧
    (∀ r : Nat, HasNonnegRank (disjSqMat F n) r → 2 ^ ((n + 1) / 192 - 4) ≤ r) ∧
    (∀ r : Nat, ∀ _hfit : udisjU ((n + 1) / 192) ≤ n,
      HasNonnegRank (commMatrix F (fun x y : Assignment (udisjU ((n + 1) / 192)) =>
        decide (∀ i, ¬ (x i = true ∧ y i = true)))) r →
      2 ^ ((n + 1) / 192 - 4) ≤ r) := by
  have hnn_ge : 2 ^ ((n + 1) / 192 - 4) ≤ nonnegRank (disjSqMat F n) :=
    le_trans (disjSqMat_weakNonnegRank_ge F n)
      (prop2_weakNonnegRank_le_nonnegRank (disjSqMat F n) (disjSqMat_nonneg n))
  refine ⟨hnn_ge, fun r hr => le_trans hnn_ge (nonnegRank_le_of_hasNonnegRank hr), ?_⟩
  intro r _hfit hr
  classical
  let r₀ := (n + 1) / 192
  by_cases hr4 : r₀ ≤ 4
  · change 2 ^ (r₀ - 4) ≤ r
    rw [show r₀ - 4 = 0 by omega, pow_zero]
    obtain ⟨A, B, hcov⟩ := hasNonnegRank_implies_hasRectCover hr
    have h0 : (decide (∀ i : Fin (udisjU ((n + 1) / 192)),
        ¬ (false = true ∧ false = true))) = true := by simp
    obtain ⟨t, _, _⟩ := (hcov (fun _ => false) (fun _ => false)).mp h0
    exact Nat.succ_le_of_lt (Fin.pos t)
  · have hr₀ : 1 ≤ r₀ := by omega
    obtain ⟨A, B, hcov⟩ := hasNonnegRank_implies_hasRectCover hr
    let R : Fin r → BoolRect (Assignment (udisjU r₀)) (Assignment (udisjU r₀)) := fun t =>
      { A := fun x => A t x, B := fun y => B t y }
    have hdisj1 : ∀ t : Fin r, ∀ ab ∈ udisjD1 r₀,
        (R t).mem (setToAssign ab.1) (setToAssign ab.2) = false := by
      intro t ⟨P1, P2⟩ hab
      have hcard1 : (P1 ∩ P2).card = 1 := (Finset.mem_filter.mp hab).2
      have hne_empty : (P1 ∩ P2).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨j, hj⟩ := hne_empty
      obtain ⟨hj1, hj2⟩ := Finset.mem_inter.mp hj
      have hfalse : decide (∀ i : Fin (udisjU ((n + 1) / 192)),
          ¬ (setToAssign P1 i = true ∧ setToAssign P2 i = true)) = false := by
        simp only [decide_eq_false_iff_not, not_forall, Classical.not_not]
        exact ⟨j, by simp [setToAssign, hj1, hj2]⟩
      by_contra htrue
      simp only [Bool.not_eq_false, R, BoolRect.mem, Bool.and_eq_true] at htrue
      have htrue' := (hcov (setToAssign P1) (setToAssign P2)).mpr ⟨t, htrue⟩
      dsimp only [r₀] at htrue'
      rw [htrue'] at hfalse
      cases hfalse
    have hcovD0 : ∀ ab ∈ udisjD0 r₀,
        ∃ t : Fin r, (R t).mem (setToAssign ab.1) (setToAssign ab.2) = true := by
      intro ⟨P1, P2⟩ hab
      have hdisj := Finset.disjoint_iff_inter_eq_empty.mp (Finset.mem_filter.mp hab).2
      have htrue : decide (∀ i : Fin (udisjU ((n + 1) / 192)),
          ¬ (setToAssign P1 i = true ∧ setToAssign P2 i = true)) = true := by
        simp only [decide_eq_true_eq, setToAssign, decide_eq_true_eq]
        intro i ⟨hi1, hi2⟩
        have hmem : i ∈ P1 ∩ P2 := Finset.mem_inter.mpr ⟨hi1, hi2⟩
        rw [hdisj] at hmem
        simp at hmem
      obtain ⟨t, ht⟩ := (hcov (setToAssign P1) (setToAssign P2)).mp htrue
      exact ⟨t, by simp [R, BoolRect.mem, ht]⟩
    have hsum_card : (udisjD0 r₀).card ≤
        ∑ t : Fin r, ((udisjD0 r₀).filter fun ab =>
          (R t).mem (setToAssign ab.1) (setToAssign ab.2) = true).card := by
      have hsub : udisjD0 r₀ ⊆ Finset.univ.biUnion fun t : Fin r =>
          (udisjD0 r₀).filter fun ab => (R t).mem (setToAssign ab.1) (setToAssign ab.2) = true := by
        intro ab hab
        obtain ⟨t, ht⟩ := hcovD0 ab hab
        exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hab, ht⟩⟩
      exact le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    have hbound : 2 ^ r₀ * (udisjD0 r₀).card ≤ r * 16 * (udisjD0 r₀).card := by
      calc
        2 ^ r₀ * (udisjD0 r₀).card
          ≤ 2 ^ r₀ * ∑ t : Fin r, ((udisjD0 r₀).filter fun ab =>
              (R t).mem (setToAssign ab.1) (setToAssign ab.2) = true).card :=
              Nat.mul_le_mul_left _ hsum_card
        _ = ∑ t : Fin r, 2 ^ r₀ * ((udisjD0 r₀).filter fun ab =>
              (R t).mem (setToAssign ab.1) (setToAssign ab.2) = true).card := by
              rw [Finset.mul_sum]
        _ ≤ ∑ _t : Fin r, 16 * (udisjD0 r₀).card :=
              Finset.sum_le_sum fun t _ => udisj_rect_corruption_disjoint hr₀ (R t) (hdisj1 t)
        _ = r * 16 * (udisjD0 r₀).card := by simp [Nat.mul_assoc]
    have hdiv := Nat.le_of_mul_le_mul_right hbound (udisjD0_card_pos hr₀)
    have hpow : 2 ^ r₀ = 2 ^ (r₀ - 4) * 16 := by
      rw [← show (r₀ - 4) + 4 = r₀ by omega, pow_add]
      norm_num
    change 2 ^ (r₀ - 4) ≤ r
    rw [hpow] at hdiv
    exact Nat.le_of_mul_le_mul_right hdiv (by omega)

/-- Subsets `S : Finset (Fin n)` of cardinality `≤ 2`. -/
def smallSubsets (n : Nat) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun S : Finset (Fin n) => S.card ≤ 2

/-- Subsets `S : Finset (Fin n)` of cardinality `≤ 1`. -/
def unitSubsets (n : Nat) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun S : Finset (Fin n) => S.card ≤ 1

/-- Exact cardinality `(smallSubsets n).card = 1 + n + Nat.choose n 2`. -/
theorem smallSubsets_card (n : Nat) : (smallSubsets n).card = 1 + n + Nat.choose n 2 := by
  let P0 : Finset (Finset (Fin n)) := Finset.univ.powersetCard 0
  let P1 : Finset (Finset (Fin n)) := Finset.univ.powersetCard 1
  let P2 : Finset (Finset (Fin n)) := Finset.univ.powersetCard 2
  have heq : smallSubsets n = (P0 ∪ P1) ∪ P2 := by
    ext S
    simp only [smallSubsets, P0, P1, P2, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_powersetCard, Finset.subset_univ]
    omega
  have hd01 : Disjoint P0 P1 := by
    rw [Finset.disjoint_left]
    intro S h0 h1
    have c0 := (Finset.mem_powersetCard.mp h0).2
    have c1 := (Finset.mem_powersetCard.mp h1).2
    omega
  have hd012 : Disjoint (P0 ∪ P1) P2 := by
    rw [Finset.disjoint_left]
    intro S h01 h2
    have c2 := (Finset.mem_powersetCard.mp h2).2
    rcases Finset.mem_union.mp h01 with h0 | h1
    · have c0 := (Finset.mem_powersetCard.mp h0).2; omega
    · have c1 := (Finset.mem_powersetCard.mp h1).2; omega
  rw [heq, Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01]
  simp only [P0, P1, P2, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    Nat.choose_zero_right, Nat.choose_one_right]

/-- Exact cardinality `(unitSubsets n).card = 1 + n`. -/
theorem unitSubsets_card (n : Nat) : (unitSubsets n).card = 1 + n := by
  let P0 : Finset (Finset (Fin n)) := Finset.univ.powersetCard 0
  let P1 : Finset (Finset (Fin n)) := Finset.univ.powersetCard 1
  have heq : unitSubsets n = P0 ∪ P1 := by
    ext S
    simp only [unitSubsets, P0, P1, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_powersetCard, Finset.subset_univ]
    omega
  have hd01 : Disjoint P0 P1 := by
    rw [Finset.disjoint_left]
    intro S h0 h1
    have c0 := (Finset.mem_powersetCard.mp h0).2
    have c1 := (Finset.mem_powersetCard.mp h1).2
    omega
  rw [heq, Finset.card_union_of_disjoint hd01]
  simp only [P0, P1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    Nat.choose_zero_right, Nat.choose_one_right]

private def subsetInd {F : Type} [Zero F] [One F] {n : Nat}
    (S : Finset (Fin n)) (w : Fin n → Fin 2) : F :=
  if ∀ i ∈ S, w i = 1 then 1 else 0

private theorem nat_disjSq_binom_identity (k : Nat) :
    ((disjSqNat k : Nat) : Int) = 1 - (k : Int) + 2 * (Nat.choose k 2 : Int) := by
  cases k with
  | zero => simp [disjSqNat]
  | succ m =>
      have hnat : 2 * Nat.choose (m + 1) 2 = (m + 1) * m := by
        have hct := Nat.choose_two_right (m + 1)
        have hm : (m + 1) - 1 = m := by omega
        rw [hm] at hct
        have heven : 2 ∣ (m + 1) * m := by
          rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · exact ⟨(2 * t + 1) * t, by ring⟩
          · exact ⟨(t + 1) * (2 * t + 1), by ring⟩
        rw [hct]
        exact Nat.mul_div_cancel' heven
      have hchoose2 : (2 : Int) * (Nat.choose (m + 1) 2 : Int) = ((m + 1 : Int) * m) := by
        exact_mod_cast hnat
      have hsq : ((disjSqNat (m + 1) : Nat) : Int) = ((m : Int)) ^ 2 := by
        simp [disjSqNat]
      rw [hsq, hchoose2]
      push_cast
      ring

private theorem sum_powersetCard_subsetInd {F : Type} [CommRing F] {n : Nat}
    (W : Finset (Fin n)) (k : Nat) :
    (∑ S ∈ (Finset.univ.powersetCard k : Finset (Finset (Fin n))),
      if S ⊆ W then (1 : F) else 0) = (Nat.choose W.card k : F) := by
  classical
  have hf : ((Finset.univ.powersetCard k : Finset (Finset (Fin n))).filter fun S => S ⊆ W) =
      W.powersetCard k := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    tauto
  calc
    (∑ S ∈ (Finset.univ.powersetCard k : Finset (Finset (Fin n))),
        if S ⊆ W then (1 : F) else 0)
      = (((Finset.univ.powersetCard k : Finset (Finset (Fin n))).filter fun S =>
          S ⊆ W).card : F) := by
          simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    _ = ((W.powersetCard k).card : F) := by rw [hf]
    _ = (Nat.choose W.card k : F) := by rw [Finset.card_powersetCard]

/-- Exact factor decomposition of `disjSqMat F n` over every commutative ring `F`, splitting
over `smallSubsets n` (`1 + n + binom(n, 2)` terms), and over `unitSubsets n` (`1 + n` terms)
whenever `(2 : F) = 0`. -/
theorem disjSqMat_factor_decomp (F : Type) [CommRing F] (n : Nat) :
    (∀ u v : Fin n → Fin 2,
      disjSqMat F n u v = ∑ S ∈ smallSubsets n,
        ((if S.card = 0 then (1 : F) else if S.card = 1 then -1 else 2) *
          subsetInd S u) * subsetInd S v) ∧
    ((2 : F) = 0 → ∀ u v : Fin n → Fin 2,
      disjSqMat F n u v = ∑ S ∈ unitSubsets n,
        ((if S.card = 0 then (1 : F) else -1) * subsetInd S u) * subsetInd S v) := by
  classical
  have hmain : ∀ u v : Fin n → Fin 2,
      disjSqMat F n u v = ∑ S ∈ smallSubsets n,
        ((if S.card = 0 then (1 : F) else if S.card = 1 then -1 else 2) *
          subsetInd S u) * subsetInd S v := by
    intro u v
    let U : Finset (Fin n) := Finset.univ.filter fun i => u i = 1
    let V : Finset (Fin n) := Finset.univ.filter fun i => v i = 1
    have hinter_eq : interCount u v = (U ∩ V).card := by
      unfold interCount
      congr 1; ext i; simp [U, V, Finset.mem_inter]
    have hprod_ind : ∀ S : Finset (Fin n),
        (subsetInd S u : F) * subsetInd S v = if S ⊆ U ∩ V then (1 : F) else 0 := by
      intro S
      unfold subsetInd
      have hU : (∀ i ∈ S, u i = 1) ↔ S ⊆ U := by
        simp [U, Finset.subset_iff]
      have hV : (∀ i ∈ S, v i = 1) ↔ S ⊆ V := by
        simp [V, Finset.subset_iff]
      by_cases hu : S ⊆ U <;> by_cases hv : S ⊆ V <;>
        simp [hU, hV, Finset.subset_inter_iff, hu, hv]
    let P0 : Finset (Finset (Fin n)) := Finset.univ.powersetCard 0
    let P1 : Finset (Finset (Fin n)) := Finset.univ.powersetCard 1
    let P2 : Finset (Finset (Fin n)) := Finset.univ.powersetCard 2
    have heq : smallSubsets n = (P0 ∪ P1) ∪ P2 := by
      ext S
      simp only [smallSubsets, P0, P1, P2, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union, Finset.mem_powersetCard, Finset.subset_univ]
      omega
    have hd01 : Disjoint P0 P1 := by
      rw [Finset.disjoint_left]; intro S h0 h1
      have c0 := (Finset.mem_powersetCard.mp h0).2
      have c1 := (Finset.mem_powersetCard.mp h1).2
      omega
    have hd012 : Disjoint (P0 ∪ P1) P2 := by
      rw [Finset.disjoint_left]; intro S h01 h2
      have c2 := (Finset.mem_powersetCard.mp h2).2
      rcases Finset.mem_union.mp h01 with h0 | h1
      · have c0 := (Finset.mem_powersetCard.mp h0).2; omega
      · have c1 := (Finset.mem_powersetCard.mp h1).2; omega
    have hRHS_eq :
        (∑ S ∈ smallSubsets n,
          ((if S.card = 0 then (1 : F) else if S.card = 1 then -1 else 2) *
            subsetInd S u) * subsetInd S v) =
          1 - ((U ∩ V).card : F) + 2 * (Nat.choose (U ∩ V).card 2 : F) := by
      have hrw : ∀ S : Finset (Fin n),
          ((if S.card = 0 then (1 : F) else if S.card = 1 then -1 else 2) *
            subsetInd S u) * subsetInd S v =
            (if S.card = 0 then (1 : F) else if S.card = 1 then -1 else 2) *
              (if S ⊆ U ∩ V then (1 : F) else 0) := by
        intro S; rw [mul_assoc, hprod_ind]
      simp_rw [hrw]
      rw [heq, Finset.sum_union hd012, Finset.sum_union hd01]
      have s0 : (∑ S ∈ P0, (if S.card = 0 then (1 : F) else if S.card = 1 then -1 else 2) *
          (if S ⊆ U ∩ V then (1 : F) else 0)) = 1 := by
        have hc : ∑ S ∈ P0, (if S.card = 0 then (1 : F) else if S.card = 1 then -1 else 2) *
            (if S ⊆ U ∩ V then (1 : F) else 0) =
            ∑ S ∈ P0, (if S ⊆ U ∩ V then (1 : F) else 0) :=
          Finset.sum_congr rfl fun S hS => by
            have := (Finset.mem_powersetCard.mp hS).2
            simp [this]
        rw [hc, sum_powersetCard_subsetInd (U ∩ V) 0]
        simp
      have s1 : (∑ S ∈ P1, (if S.card = 0 then (1 : F) else if S.card = 1 then -1 else 2) *
          (if S ⊆ U ∩ V then (1 : F) else 0)) = -((U ∩ V).card : F) := by
        have hc : ∑ S ∈ P1, (if S.card = 0 then (1 : F) else if S.card = 1 then -1 else 2) *
            (if S ⊆ U ∩ V then (1 : F) else 0) =
            - ∑ S ∈ P1, (if S ⊆ U ∩ V then (1 : F) else 0) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun S hS => ?_
          have := (Finset.mem_powersetCard.mp hS).2
          by_cases hsub : S ⊆ U ∩ V <;> simp [this, hsub]
        rw [hc, sum_powersetCard_subsetInd (U ∩ V) 1]
        simp
      have s2 : (∑ S ∈ P2, (if S.card = 0 then (1 : F) else if S.card = 1 then -1 else 2) *
          (if S ⊆ U ∩ V then (1 : F) else 0)) = 2 * (Nat.choose (U ∩ V).card 2 : F) := by
        have hc : ∑ S ∈ P2, (if S.card = 0 then (1 : F) else if S.card = 1 then -1 else 2) *
            (if S ⊆ U ∩ V then (1 : F) else 0) =
            2 * ∑ S ∈ P2, (if S ⊆ U ∩ V then (1 : F) else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun S hS => ?_
          have := (Finset.mem_powersetCard.mp hS).2
          by_cases hsub : S ⊆ U ∩ V <;> simp [this, hsub]
        rw [hc, sum_powersetCard_subsetInd (U ∩ V) 2]
      rw [s0, s1, s2]
      ring
    rw [hRHS_eq, disjSqMat, Matrix.of_apply, ncCoeff_disjSqPoly, hinter_eq]
    have hint := congrArg (Int.cast (R := F)) (nat_disjSq_binom_identity (U ∩ V).card)
    simpa only [Int.cast_natCast, Int.cast_add, Int.cast_sub, Int.cast_one, Int.cast_mul,
      Int.cast_ofNat] using hint
  refine ⟨hmain, fun h2 u v => ?_⟩
  rw [hmain u v]
  let P01 := unitSubsets n
  let P2 : Finset (Finset (Fin n)) := Finset.univ.powersetCard 2
  have heq : smallSubsets n = unitSubsets n ∪ P2 := by
    ext S
    simp only [smallSubsets, unitSubsets, P2, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_powersetCard, Finset.subset_univ]
    omega
  have hd : Disjoint (unitSubsets n) P2 := by
    rw [Finset.disjoint_left]; intro S h01 h2mem
    have c01 := (Finset.mem_filter.mp h01).2
    have c2 := (Finset.mem_powersetCard.mp h2mem).2
    omega
  rw [heq, Finset.sum_union hd]
  have h2z : (∑ S ∈ P2,
      ((if S.card = 0 then (1 : F) else if S.card = 1 then -1 else 2) *
        subsetInd S u) * subsetInd S v) = 0 := by
    apply Finset.sum_eq_zero
    intro S hS
    have c2 := (Finset.mem_powersetCard.mp hS).2
    simp [c2, h2]
  rw [h2z, add_zero]
  refine Finset.sum_congr rfl fun S hS => ?_
  have c01 := (Finset.mem_filter.mp hS).2
  by_cases h0 : S.card = 0
  · simp [h0]
  · have h1 : S.card = 1 := by omega
    simp [h1]

/-- Rank upper bound over every field: `(disjSqMat F n).rank ≤ 1 + n + Nat.choose n 2`, and
`(disjSqMat F n).rank ≤ 1 + n` whenever `(2 : F) = 0`. -/
theorem disjSqMat_rank_le (F : Type) [Field F] (n : Nat) :
    (disjSqMat F n).rank ≤ 1 + n + Nat.choose n 2 ∧
    ((2 : F) = 0 → (disjSqMat F n).rank ≤ 1 + n) := by
  constructor
  · let e := (smallSubsets n).equivFin
    have hfac : HasFactorRank (disjSqMat F n) (smallSubsets n).card := by
      refine ⟨fun t u =>
          (if (e.symm t).1.card = 0 then (1 : F) else if (e.symm t).1.card = 1 then -1 else 2) *
            subsetInd (e.symm t).1 u,
          fun t v => subsetInd (e.symm t).1 v, ?_⟩
      ext u v
      simp only [Matrix.sum_apply, Matrix.vecMulVec_apply]
      rw [(disjSqMat_factor_decomp F n).1 u v]
      symm
      rw [← Finset.sum_coe_sort (smallSubsets n)]
      exact Equiv.sum_comp e.symm fun S : smallSubsets n =>
        ((if S.1.card = 0 then (1 : F) else if S.1.card = 1 then -1 else 2) *
          subsetInd S.1 u) * subsetInd S.1 v
    have hr := Matrix.rank_le_of_hasFactorRank hfac
    rwa [smallSubsets_card] at hr
  · intro h2
    let e := (unitSubsets n).equivFin
    have hfac : HasFactorRank (disjSqMat F n) (unitSubsets n).card := by
      refine ⟨fun t u =>
          (if (e.symm t).1.card = 0 then (1 : F) else -1) * subsetInd (e.symm t).1 u,
          fun t v => subsetInd (e.symm t).1 v, ?_⟩
      ext u v
      simp only [Matrix.sum_apply, Matrix.vecMulVec_apply]
      rw [(disjSqMat_factor_decomp F n).2 h2 u v]
      symm
      rw [← Finset.sum_coe_sort (unitSubsets n)]
      exact Equiv.sum_comp e.symm fun S : unitSubsets n =>
        ((if S.1.card = 0 then (1 : F) else -1) * subsetInd S.1 u) * subsetInd S.1 v
    have hr := Matrix.rank_le_of_hasFactorRank hfac
    rwa [unitSubsets_card] at hr

private theorem subsetInd_assignToWord {F : Type} [Zero F] [One F] {n : Nat}
    (S T : Finset (Fin n)) :
    (subsetInd S (assignToWord T) : F) = if S ⊆ T then 1 else 0 := by
  unfold subsetInd
  have hiff : (∀ i ∈ S, assignToWord T i = 1) ↔ S ⊆ T := by
    simp only [assignToWord_apply, Finset.subset_iff]
    constructor
    · intro h i hi; have := h i hi; by_cases ht : i ∈ T <;> simp_all
    · intro h i hi; simp [h hi]
  by_cases hs : S ⊆ T
  · simp only [hs, ↓reduceIte]
    split_ifs with h
    · rfl
    · exact absurd (hiff.mpr hs) h
  · simp only [hs, ↓reduceIte]
    split_ifs with h
    · exact absurd (hiff.mp h) hs
    · rfl

private theorem subsetInd_linearIndependent (F : Type) [Field F] (n : Nat)
    (sub : Finset (Finset (Fin n))) :
    LinearIndependent F (fun S : sub => (fun v => (subsetInd S.1 v : F))) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc S
  suffices h : ∀ (k : Nat) (T : sub), T.1.card = k → c T = 0 from h S.1.card S rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro T hT
      have hev := congrFun hc (assignToWord T.1)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        subsetInd_assignToWord] at hev
      rw [Finset.sum_eq_single T] at hev
      · simpa using hev
      · intro S' _ hne
        by_cases hsub : S'.1 ⊆ T.1
        · have hne' : S'.1 ≠ T.1 := fun h => hne (Subtype.ext h)
          have hlt : S'.1.card < T.1.card := Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hsub, hne'⟩)
          have hc0 := ih S'.1.card (hT ▸ hlt) S' rfl
          simp [hc0]
        · simp [hsub]
      · intro hnot; exact absurd (Finset.mem_univ T) hnot

private theorem rank_ge_card_of_linearIndep_in_rowSpace {F X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [Field F] (M : Matrix X Y F)
    {ι : Type} [Fintype ι] [DecidableEq ι] (φ : ι → (Y → F))
    (hli : LinearIndependent F φ)
    (hmem : ∀ i : ι, φ i ∈ Submodule.span F (Set.range M.row)) :
    Fintype.card ι ≤ M.rank := by
  let L : Submodule F (Y → F) := Submodule.span F (Set.range φ)
  have hle : L ≤ Submodule.span F (Set.range M.row) :=
    Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hmem i)
  have hfinL : Module.finrank F L = Fintype.card ι := finrank_span_eq_card hli
  have hfinR : Module.finrank F (Submodule.span F (Set.range M.row)) = M.rank :=
    M.rank_eq_finrank_span_row.symm
  calc
    Fintype.card ι = Module.finrank F L := hfinL.symm
    _ ≤ Module.finrank F (Submodule.span F (Set.range M.row)) := Submodule.finrank_mono hle
    _ = M.rank := hfinR

/-- Rank lower bound:
1. Over any field `F` with `(2 : F) ≠ 0`, `1 + n + Nat.choose n 2 ≤ (disjSqMat F n).rank`.
2. Over **every** field `F` (including `ZMod 2`), `1 + n ≤ (disjSqMat F n).rank`. -/
theorem disjSqMat_rank_ge (F : Type) [Field F] (n : Nat) :
    ((2 : F) ≠ 0 → 1 + n + Nat.choose n 2 ≤ (disjSqMat F n).rank) ∧
    1 + n ≤ (disjSqMat F n).rank := by
  let rowSp := Submodule.span F (Set.range (disjSqMat F n).row)
  have hr_mem : ∀ S : Finset (Fin n), (disjSqMat F n).row (assignToWord S) ∈ rowSp :=
    fun S => Submodule.subset_span ⟨assignToWord S, rfl⟩
  have h0_eq : (fun v => (subsetInd (∅ : Finset (Fin n)) v : F)) =
      (disjSqMat F n).row (assignToWord ∅) := by
    funext v
    have hi : interCount (assignToWord (∅ : Finset (Fin n))) v = 0 := by
      simp [interCount, assignToWord_apply]
    simp [Matrix.row_apply, disjSqMat_apply_ring, hi, subsetInd]
  have h0_mem : (fun v => (subsetInd (∅ : Finset (Fin n)) v : F)) ∈ rowSp := by
    rw [h0_eq]; exact hr_mem ∅
  have h1_mem : ∀ i : Fin n, (fun v => (subsetInd ({i} : Finset (Fin n)) v : F)) ∈ rowSp := by
    intro i
    have hdiff : (fun v => (subsetInd ({i} : Finset (Fin n)) v : F)) =
        (disjSqMat F n).row (assignToWord ∅) - (disjSqMat F n).row (assignToWord {i}) := by
      funext v
      have hi0 : interCount (assignToWord (∅ : Finset (Fin n))) v = 0 := by
        simp [interCount, assignToWord_apply]
      have hii : interCount (assignToWord ({i} : Finset (Fin n))) v =
          if v i = 1 then 1 else 0 := by
        unfold interCount
        by_cases hvi : v i = 1
        · have hf : (Finset.univ.filter fun j : Fin n =>
              assignToWord ({i} : Finset (Fin n)) j = 1 ∧ v j = 1) = {i} := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              assignToWord_apply]
            constructor
            · intro h; by_cases hj : j = i <;> simp_all
            · rintro rfl; simp [hvi]
          rw [hf, Finset.card_singleton]; simp [hvi]
        · have hf : (Finset.univ.filter fun j : Fin n =>
              assignToWord ({i} : Finset (Fin n)) j = 1 ∧ v j = 1) = ∅ := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, not_and, assignToWord_apply]
            intro hj; by_cases hji : j = i <;> simp_all
          rw [hf, Finset.card_empty]; simp [hvi]
      simp only [Pi.sub_apply, Matrix.row_apply, disjSqMat_apply_ring, hi0, hii, subsetInd]
      by_cases hvi : v i = 1 <;> simp [hvi]
    rw [hdiff]
    exact Submodule.sub_mem _ (hr_mem ∅) (hr_mem {i})
  constructor
  · intro h2ne
    have h2_mem : ∀ S ∈ smallSubsets n, (fun v => (subsetInd S v : F)) ∈ rowSp := by
      intro S hS
      have hc := (Finset.mem_filter.mp hS).2
      rcases Nat.le_succ_iff.mp hc with hc01 | hc2
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc01 with hc0 | hc1
        · rw [Finset.card_eq_zero.mp hc0]; exact h0_mem
        · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hc1; exact h1_mem i
      · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hc2
        have hij_eq : (2 : F) • (fun v => (subsetInd ({i, j} : Finset (Fin n)) v : F)) =
            (disjSqMat F n).row (assignToWord ({i, j} : Finset (Fin n))) -
              (disjSqMat F n).row (assignToWord ∅) +
              ((fun v => (subsetInd ({i} : Finset (Fin n)) v : F)) +
               (fun v => (subsetInd ({j} : Finset (Fin n)) v : F))) := by
          funext v
          have hi0 : interCount (assignToWord (∅ : Finset (Fin n))) v = 0 := by
            simp [interCount, assignToWord_apply]
          have hbij : interCount (assignToWord ({i, j} : Finset (Fin n))) v =
              (if v i = 1 then 1 else 0) + (if v j = 1 then 1 else 0) := by
            unfold interCount
            have hfe : (Finset.univ.filter fun k : Fin n =>
                assignToWord ({i, j} : Finset (Fin n)) k = 1 ∧ v k = 1) =
                (Finset.univ.filter fun k : Fin n => k = i ∧ v i = 1) ∪
                  (Finset.univ.filter fun k : Fin n => k = j ∧ v j = 1) := by
              ext k
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                assignToWord_apply]
              constructor
              · rintro ⟨hk1, hvk⟩
                by_cases hki : k = i
                · left; exact ⟨hki, hki ▸ hvk⟩
                · by_cases hkj : k = j
                  · right; exact ⟨hkj, hkj ▸ hvk⟩
                  · simp [hki, hkj] at hk1
              · rintro (⟨rfl, hvi⟩ | ⟨rfl, hvj⟩) <;> simp [*]
            have hd : Disjoint
                (Finset.univ.filter fun k : Fin n => k = i ∧ v i = 1)
                (Finset.univ.filter fun k : Fin n => k = j ∧ v j = 1) := by
              rw [Finset.disjoint_filter]; rintro k _ ⟨rfl, _⟩ ⟨hkj, _⟩; exact hij hkj
            rw [hfe, Finset.card_union_of_disjoint hd]
            have hc1 : (Finset.univ.filter fun k : Fin n => k = i ∧ v i = 1).card =
                if v i = 1 then 1 else 0 := by
              by_cases hvi : v i = 1
              · simp [hvi, Finset.filter_eq']
              · simp [hvi]
            have hc2 : (Finset.univ.filter fun k : Fin n => k = j ∧ v j = 1).card =
                if v j = 1 then 1 else 0 := by
              by_cases hvj : v j = 1
              · simp [hvj, Finset.filter_eq']
              · simp [hvj]
            rw [hc1, hc2]
          simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Matrix.row_apply,
            disjSqMat_apply_ring, hi0, hbij, subsetInd]
          by_cases hvi : v i = 1 <;> by_cases hvj : v j = 1 <;>
            (simp [hvi, hvj]; try ring)
        have hcomb : (2 : F) • (fun v => (subsetInd ({i, j} : Finset (Fin n)) v : F)) ∈ rowSp := by
          rw [hij_eq]
          exact Submodule.add_mem _ (Submodule.sub_mem _ (hr_mem {i, j}) (hr_mem ∅))
            (Submodule.add_mem _ (h1_mem i) (h1_mem j))
        have hinv : (fun v => (subsetInd ({i, j} : Finset (Fin n)) v : F)) =
            (2 : F)⁻¹ • ((2 : F) • (fun v => (subsetInd ({i, j} : Finset (Fin n)) v : F))) := by
          ext v; simp [h2ne]
        rw [hinv]
        exact Submodule.smul_mem _ _ hcomb
    have hcard := rank_ge_card_of_linearIndep_in_rowSpace (disjSqMat F n)
      (fun S : smallSubsets n => (fun v => (subsetInd S.1 v : F)))
      (subsetInd_linearIndependent F n (smallSubsets n))
      (fun S => h2_mem S.1 S.2)
    simpa [Fintype.card_coe, smallSubsets_card] using hcard
  · have h1_mem' : ∀ S ∈ unitSubsets n, (fun v => (subsetInd S v : F)) ∈ rowSp := by
      intro S hS
      have hc := (Finset.mem_filter.mp hS).2
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with hc0 | hc1
      · rw [Finset.card_eq_zero.mp hc0]; exact h0_mem
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hc1; exact h1_mem i
    have hcard := rank_ge_card_of_linearIndep_in_rowSpace (disjSqMat F n)
      (fun S : unitSubsets n => (fun v => (subsetInd S.1 v : F)))
      (subsetInd_linearIndependent F n (unitSubsets n))
      (fun S => h1_mem' S.1 S.2)
    simpa [Fintype.card_coe, unitSubsets_card] using hcard

/-- Exact **`HY13 §4`** polynomial-rank vs. exponential-nonnegative-rank separation (`[HY13-0BB, E5]`):
1. Over any field `F` with `(2 : F) ≠ 0`, `(disjSqMat F n).rank = 1 + n + Nat.choose n 2`
   (in particular `(disjSqMat ℚ n).rank = 1 + n + Nat.choose n 2` and
   `(disjSqMat ℝ n).rank = 1 + n + Nat.choose n 2`);
2. Over `ZMod 2`, rank collapses further to `(disjSqMat (ZMod 2) n).rank = 1 + n`;
3. Over any ordered field `F` (`ℚ`, `ℝ`, etc.),
   `2 ^ ((n + 1) / 192 - 4) ≤ covRank (disjSqMat F n) ≤ weakNonnegRank (disjSqMat F n) ≤
   nonnegRank (disjSqMat F n)` (and similarly for `nisanMat (disjSqPoly F n) (2 * n) n`). -/
theorem hy13_section4_rank_vs_nonnegRank (n : Nat) :
    (∀ (F : Type) [Field F], (2 : F) ≠ 0 →
      (disjSqMat F n).rank = 1 + n + Nat.choose n 2 ∧
      (nisanMat (disjSqPoly F n) (2 * n) n).rank = 1 + n + Nat.choose n 2) ∧
    ((disjSqMat ℚ n).rank = 1 + n + Nat.choose n 2 ∧
     (disjSqMat ℝ n).rank = 1 + n + Nat.choose n 2 ∧
     (disjSqMat (ZMod 2) n).rank = 1 + n) ∧
    (∀ (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F],
      2 ^ ((n + 1) / 192 - 4) ≤ covRank (disjSqMat F n) ∧
      covRank (disjSqMat F n) ≤ weakNonnegRank (disjSqMat F n) ∧
      weakNonnegRank (disjSqMat F n) ≤ nonnegRank (disjSqMat F n) ∧
      2 ^ ((n + 1) / 192 - 4) ≤ nonnegRank (nisanMat (disjSqPoly F n) (2 * n) n)) := by
  refine ⟨fun F _ h2 => ?_, ⟨?_, ?_, ?_⟩, fun F _ _ _ => ?_⟩
  · have hrank : (disjSqMat F n).rank = 1 + n + Nat.choose n 2 :=
      le_antisymm (disjSqMat_rank_le F n).1 ((disjSqMat_rank_ge F n).1 h2)
    exact ⟨hrank, (disjSqMat_rank_eq_nisanMat_rank F n).symm.trans hrank⟩
  · exact le_antisymm (disjSqMat_rank_le ℚ n).1 ((disjSqMat_rank_ge ℚ n).1 (by norm_num))
  · exact le_antisymm (disjSqMat_rank_le ℝ n).1 ((disjSqMat_rank_ge ℝ n).1 (by norm_num))
  · exact le_antisymm ((disjSqMat_rank_le (ZMod 2) n).2 (by decide)) (disjSqMat_rank_ge (ZMod 2) n).2
  · have hmeas := disjSqMat_rank_measures_eq_nisanMat F n
    have hcov := disjSqMat_covRank_ge F n
    have hcw := prop2_covRank_le_weakNonnegRank (disjSqMat F n)
    have hwnn := prop2_weakNonnegRank_le_nonnegRank (disjSqMat F n) (disjSqMat_nonneg n)
    exact ⟨hcov, hcw, hwnn, hmeas.2.2 ▸ le_trans hcov (le_trans hcw hwnn)⟩

/-! ## Section 3: Simultaneous Formula vs. Monotone Circuit & ABP Separations -/

/-- **Main `HY13` Exponential Separation Theorem (`hy13_formula_vs_monotone_circuit_and_abp_sep`):**
Unites `Theorem 1`, `Theorem 2`, `Proposition 1`/`3` (ABP widths), and `§4` for every ordered field `F`
and every `N ≥ 3`:
1. **Polynomial Upper Bounds:** `disjSqFormulaHalfSize F N` (`NCFormula`) has size
   `≤ 4N^3 + 12N^2 + 12N + 10`, compiling to a general circuit of that same size and a general
   `NCABP F 2 (2 * N)` of total size `≤ (2N + 1) * (4N^3 + 12N^2 + 12N + 10)`.
2. **Exponential Monotone Lower Bounds:**
   - Every monotone `NCCircuit F 2` computing `disjSqPoly F N` satisfies
     `2 ^ ((N / 3 + 1) / 192 - 4) ≤ (2 * N + 1) * C.size`.
   - Every monotone `NCFormula F 2` computing `disjSqPoly F N` satisfies
     `2 ^ ((N / 3 + 1) / 192 - 4) ≤ (2 * N + 1) * ψ.size`.
   - Every monotone OR weakly monotone `NCABP F 2 (2 * N)` computing `disjSqPoly F N` has
     middle-cut width `B.width ⟨N, by omega⟩` (and `B.totalSize`) at least
     `2 ^ ((N + 1) / 192 - 4)`. -/
theorem hy13_formula_vs_monotone_circuit_and_abp_sep
    (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F] {N : Nat} (hN : 3 ≤ N) :
    (∃ φ : NCFormula F 2,
      φ.eval = disjSqPoly F N ∧
      φ.size ≤ 4 * N ^ 3 + 12 * N ^ 2 + 12 * N + 10) ∧
    (∃ C : NCCircuit F 2,
      C.evalOut = disjSqPoly F N ∧
      C.size ≤ 4 * N ^ 3 + 12 * N ^ 2 + 12 * N + 10) ∧
    (∃ B : NCABP F 2 (2 * N),
      B.evalPoly = disjSqPoly F N ∧
      B.totalSize ≤ (2 * N + 1) * (4 * N ^ 3 + 12 * N ^ 2 + 12 * N + 10)) ∧
    (∀ C : NCCircuit F 2, IsMonotoneNCCircuit C → C.evalOut = disjSqPoly F N →
      2 ^ ((N / 3 + 1) / 192 - 4) ≤ (2 * N + 1) * C.size) ∧
    (∀ ψ : NCFormula F 2, IsMonotoneNCFormula ψ → ψ.eval = disjSqPoly F N →
      2 ^ ((N / 3 + 1) / 192 - 4) ≤ (2 * N + 1) * ψ.size) ∧
    (∀ B : NCABP F 2 (2 * N), IsMonotoneNCABP B → B.evalPoly = disjSqPoly F N →
      2 ^ ((N + 1) / 192 - 4) ≤ B.width ⟨N, by omega⟩ ∧
      2 ^ ((N + 1) / 192 - 4) ≤ B.totalSize) ∧
    (∀ B : NCABP F 2 (2 * N), IsWeaklyMonotoneNCABP B → B.evalPoly = disjSqPoly F N →
      2 ^ ((N + 1) / 192 - 4) ≤ B.width ⟨N, by omega⟩ ∧
      2 ^ ((N + 1) / 192 - 4) ≤ B.totalSize) := by
  have ht1 := hy13_theorem1_repaired_and_halfsize F N
  have hmeas := disjSqMat_rank_measures_eq_nisanMat F N
  have hcov := disjSqMat_covRank_ge F N
  have hcw := prop2_covRank_le_weakNonnegRank (disjSqMat F N)
  have hwnn := prop2_weakNonnegRank_le_nonnegRank (disjSqMat F N) (disjSqMat_nonneg N)
  have hweak_lb : 2 ^ ((N + 1) / 192 - 4) ≤ weakNonnegRank (nisanMat (disjSqPoly F N) (2 * N) N) :=
    hmeas.2.1 ▸ le_trans hcov hcw
  have hnn_lb : 2 ^ ((N + 1) / 192 - 4) ≤ nonnegRank (nisanMat (disjSqPoly F N) (2 * N) N) :=
    hmeas.2.2 ▸ le_trans hcov (le_trans hcw hwnn)
  refine ⟨⟨disjSqFormulaHalfSize F N, ht1.2.1, ht1.2.2.2⟩,
    ⟨ncFormulaToNCCircuit (disjSqFormulaHalfSize F N),
      (ncFormulaToNCCircuit_evalOut _).trans ht1.2.1,
      (ncFormulaToNCCircuit_size _).le.trans ht1.2.2.2⟩, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨B, hBe, hBsz⟩ :=
      ncFormula_to_ncABP_of_isHomog (disjSqFormulaHalfSize F N) ht1.2.1 (disjSqPoly_isHomog F N)
    exact ⟨B, hBe, le_trans hBsz (Nat.mul_le_mul_left _ ht1.2.2.2)⟩
  · intro C hmono hC
    exact hy13_theorem2_posZeroCancel hN C hmono hC
  · intro ψ hmono hψ
    have hC := hy13_theorem2_posZeroCancel hN (ncFormulaToNCCircuit ψ)
      (ncFormulaToNCCircuit_isMonotone hmono) ((ncFormulaToNCCircuit_evalOut ψ).trans hψ)
    rwa [ncFormulaToNCCircuit_size] at hC
  · intro B hB hBe
    have hp1 := (prop1_monotone_width_ge_nonnegRank B hB hBe).1 ⟨N, by omega⟩
    have hwidth : 2 ^ ((N + 1) / 192 - 4) ≤ B.width ⟨N, by omega⟩ := le_trans hnn_lb hp1
    have htot : B.width ⟨N, by omega⟩ ≤ B.totalSize :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    exact ⟨hwidth, le_trans hwidth htot⟩
  · intro B hB hBe
    have hp3 := (prop3_weaklyMonotone_width_ge_weakNonnegRank B hB hBe).1 ⟨N, by omega⟩
    have hwidth : 2 ^ ((N + 1) / 192 - 4) ≤ B.width ⟨N, by omega⟩ := le_trans hweak_lb hp3
    have htot : B.width ⟨N, by omega⟩ ≤ B.totalSize :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    exact ⟨hwidth, le_trans hwidth htot⟩

end PNP.HY13FormulaVsMonoCircuitSepTheorem
