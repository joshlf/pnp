/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Computability.DFA
import Mathlib.Computability.Language
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import PNP.GJL18SlidingWindowModelCore
import PNP.Parikh66ParikhTheorem

/-!
# Sub-Logarithmic Sliding-Window Space Gap for Context-Free Languages

This module proves the main sub-logarithmic space gap theorem of:

- Moses Ganardi, Artur Jeż, and Markus Lohrey, *"Sliding Windows over Context-Free Languages"*,
  in *43rd International Symposium on Mathematical Foundations of Computer Science (MFCS 2018)*,
  *LIPIcs* Vol. 117, Art. 15, pp. 15:1–15:15 (2018), `doi:10.4230/LIPIcs.MFCS.2018.15`.

## Main Definitions and Results

1. **Increasing Plateau Majorant (`Section 1`, `Lemma 6`):** Pure-`ℕ` step-aligned piecewise
   integer majorant `gjl18_lemma6_plateau_majorant`, repairing the non-monotonicity slip in the
   paper's base interval without using reals or rationals.
2. **Strict `2`-GNF Trees, Contexts, and Simultaneous Pumping (`Section 2`):** Concrete
   derivation trees `GNF2Tree` and one-hole contexts `GNF2Ctx` anchored on
   `Greib65GreibachTransformCore.toGNF2`, proving yield-height bounds (`≤ 2^h - 1`) and
   simultaneous multi-start pumping up (`+ c₁!`) and down (`- m ∈ [1, c₁)`).
3. **Top-Down Disjoint Segmentation and `Lemma 7` (`Section 3`):** Disjoint context segmentation
   along a deepest spine (`gnf2Ctx_shorten`, `gnf2Tree_shorten_disjoint`), repairing both the
   `2|N|` divisor slip and the interleaving/nested coloring gap in the original argument, and
   establishing **Lemma 7** (`gjl18_lemma7_prefix_preserving_pump`) with explicit `ε`-handling.
4. **Indistinguishability, Parikh Length-Language Regularity, and `Theorem 4` (`Section 4`):**
   **Lemma 8** (`gjl18_lemma8_prefix_indistinguishable`), regularity of context-free length
   languages via `Parikh66ParikhTheorem.parikh66_unary_cfl_is_regular`, and **Theorem 4** in both
   prefix (`gjl18_theorem4_prefix`) and suffix (`gjl18_theorem4_suffix`) forms.
5. **Sub-Logarithmic Gap `Theorem 2` and Sharpness Witness (`Section 5`):** Complete proof
   that every Boolean combination of suffix-testable and regular length languages is regular and
   has `FL(n) ∈ O(1)`, yielding **Theorem 2** (`gjl18_theorem2_sublog_regular_and_const_space`),
   together with the sharpness family `{ x a y | |x| = k |a y| }` showing `f(n) ∈ o(n)` cannot be
   relaxed to `⌈n / (k + 1)⌉`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace PNP.GJL18SubLogSpaceRegularityTheorem

open PNP.CS63DyckAndCFGCore
open PNP.GJL18SlidingWindowModelCore
open PNP.Greib65CFGAndLeftRecCore
open PNP.Greib65GreibachTransformCore
open PNP.Parikh66CFGSemilinearCore
open PNP.Parikh66ParikhTheorem
open PNP.RS59FiniteAutomataCore

/-! ## Section 1: Pure-`ℕ` Increasing Plateau Majorant (`Lemma 6`) -/

section Lemma6

/-- A function `g : ℕ → ℕ` has the increasing plateau property (GJL18 Section 3.2) if for every
`k ≥ 1`, eventually `g (n + k) ≤ g n + 1`. -/
def IncreasingPlateau (g : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ n₀ : ℕ, ∀ n ≥ n₀, g (n + k) ≤ g n + 1

/-- Every monotonic function with the increasing plateau property is in `o(n)`. -/
theorem IncreasingPlateau.isLittleO {g : ℕ → ℕ} (hmono : Monotone g)
    (hp : IncreasingPlateau g) : IsLittleO g := by
  intro c hc
  obtain ⟨n₀, hn₀⟩ := hp (2 * c) (by omega)
  have hiter : ∀ q : ℕ, g (n₀ + q * (2 * c)) ≤ g n₀ + q := by
    intro q; induction q with
    | zero => simp
    | succ q ih =>
        have hstep := hn₀ (n₀ + q * (2 * c)) (Nat.le_add_right _ _)
        rw [show n₀ + (q + 1) * (2 * c) = n₀ + q * (2 * c) + 2 * c by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]]; omega
  refine ⟨max n₀ (2 * c * (g n₀ + 1)), fun n hn => ?_⟩
  have hn_n0 : n₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn_base : 2 * c * (g n₀ + 1) ≤ n := le_trans (le_max_right _ _) hn
  let q := (n - n₀) / (2 * c) + 1
  have hle_n : n ≤ n₀ + q * (2 * c) := by
    have hmod := Nat.div_add_mod (n - n₀) (2 * c)
    have hlt := Nat.mod_lt (n - n₀) (by omega : 0 < 2 * c)
    have hdiv : (n - n₀) < ((n - n₀) / (2 * c) + 1) * (2 * c) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega
    dsimp only [q]; omega
  have hq_bound : (q - 1) * (2 * c) ≤ n := by
    rw [show q - 1 = (n - n₀) / (2 * c) by simp [q], Nat.mul_comm]
    exact le_trans (Nat.mul_div_le (n - n₀) (2 * c)) (Nat.sub_le n n₀)
  have hg_le : g n ≤ g n₀ + q := le_trans (hmono hle_n) (hiter q)
  have h1 : 2 * (c * g n) ≤ 2 * c * (g n₀ + q) := by
    simpa [Nat.mul_assoc] using Nat.mul_le_mul_left (2 * c) hg_le
  have hq1 : 1 ≤ q := by simp [q]
  have h2 : 2 * c * (g n₀ + q) = 2 * c * (g n₀ + 1) + (q - 1) * (2 * c) := by
    rw [show g n₀ + q = (g n₀ + 1) + (q - 1) by omega, Nat.mul_add, Nat.mul_comm (2 * c) (q - 1)]
  omega

/-- Pure-`ℕ` step-aligned knot sequence `(n_i, h_i)` for `Lemma 6`: on `[n_i, n_{i+1}]`, the
integer majorant has exact slope `1 / (i + 1)` and exact integer knot increment `h_{i+1} - h_i`. -/
noncomputable def plateauKnots (f : ℕ → ℕ) (hf : IsLittleO f) : ℕ → ℕ × ℕ
  | 0 =>
      let N₀ := Classical.choose (hf 1 (by omega))
      let M₀ := max N₀ ((Finset.range (N₀ + 1)).sup f)
      (M₀, M₀)
  | i + 1 =>
      let prev := plateauKnots f hf i
      let N := Classical.choose (hf (i + 3) (by omega))
      let B := max N ((i + 3) * (prev.1 + i + 2))
      let q := (B - prev.1) / (i + 1) + 1
      (prev.1 + q * (i + 1), prev.2 + q)

/-- Exact step-alignment relation between consecutive knots of `plateauKnots`. -/
theorem plateauKnots_step (f : ℕ → ℕ) (hf : IsLittleO f) (i : ℕ) :
    ∃ q : ℕ, 1 ≤ q ∧
      (plateauKnots f hf (i + 1)).1 = (plateauKnots f hf i).1 + q * (i + 1) ∧
      (plateauKnots f hf (i + 1)).2 = (plateauKnots f hf i).2 + q := by
  let prev := plateauKnots f hf i
  let N := Classical.choose (hf (i + 3) (by omega))
  let B := max N ((i + 3) * (prev.1 + i + 2))
  let q := (B - prev.1) / (i + 1) + 1
  exact ⟨q, Nat.succ_pos _, rfl, rfl⟩

/-- Knot abscissae grow by at least `i + 1` at stage `i`. -/
theorem plateauKnots_fst_strict (f : ℕ → ℕ) (hf : IsLittleO f) (i : ℕ) :
    (plateauKnots f hf i).1 + (i + 1) ≤ (plateauKnots f hf (i + 1)).1 := by
  obtain ⟨q, hq, h1, _⟩ := plateauKnots_step f hf i
  rw [h1]
  have : 1 * (i + 1) ≤ q * (i + 1) := Nat.mul_le_mul_right (i + 1) hq
  omega

/-- Knot abscissae are unbounded: `i ≤ (plateauKnots f hf i).1`. -/
theorem le_plateauKnots_fst (f : ℕ → ℕ) (hf : IsLittleO f) :
    ∀ i : ℕ, i ≤ (plateauKnots f hf i).1
  | 0 => Nat.zero_le _
  | i + 1 => by
      have h1 := le_plateauKnots_fst f hf i
      have h2 := plateauKnots_fst_strict f hf i
      omega

/-- Knot abscissae are strictly monotone. -/
theorem plateauKnots_fst_lt {f : ℕ → ℕ} {hf : IsLittleO f} {i j : ℕ} (hij : i < j) :
    (plateauKnots f hf i).1 < (plateauKnots f hf j).1 := by
  induction hij with
  | refl =>
      have := plateauKnots_fst_strict f hf i
      change (plateauKnots f hf i).1 < (plateauKnots f hf (i + 1)).1
      omega
  | @step m _ ih =>
      have := plateauKnots_fst_strict f hf m
      change (plateauKnots f hf i).1 < (plateauKnots f hf (m + 1)).1
      omega

/-- Majorization invariant below the first knot `n_0`: `f n ≤ h_0` for all `n < n_0`. -/
theorem plateauKnots_base_lt (f : ℕ → ℕ) (hf : IsLittleO f) {n : ℕ}
    (hn : n < (plateauKnots f hf 0).1) :
    f n ≤ (plateauKnots f hf 0).2 := by
  let N₀ := Classical.choose (hf 1 (by omega))
  have hN₀ : ∀ m ≥ N₀, 1 * f m ≤ m := Classical.choose_spec (hf 1 (by omega))
  change n < max N₀ ((Finset.range (N₀ + 1)).sup f) at hn
  change f n ≤ max N₀ ((Finset.range (N₀ + 1)).sup f)
  by_cases hle : n ≤ N₀
  · have hmem : n ∈ Finset.range (N₀ + 1) := Finset.mem_range.mpr (by omega)
    exact le_trans (Finset.le_sup (f := f) hmem) (le_max_right _ _)
  · have h1 := hN₀ n (by omega)
    omega

/-- Majorization invariant at every stage `i`: for all `n ≥ n_i`,
`f n ≤ h_i + (n - n_i) / (i + 1)`. -/
theorem plateauKnots_bound (f : ℕ → ℕ) (hf : IsLittleO f) :
    ∀ i n : ℕ, (plateauKnots f hf i).1 ≤ n →
      f n ≤ (plateauKnots f hf i).2 + (n - (plateauKnots f hf i).1) / (i + 1)
  | 0, n, hn => by
      let N₀ := Classical.choose (hf 1 (by omega))
      have hN₀ : ∀ m ≥ N₀, 1 * f m ≤ m := Classical.choose_spec (hf 1 (by omega))
      have hgeN₀ : N₀ ≤ n := le_trans (le_max_left _ _) hn
      have h1 := hN₀ n hgeN₀
      change f n ≤ (plateauKnots f hf 0).1 + (n - (plateauKnots f hf 0).1) / 1
      rw [Nat.div_one]
      omega
  | i + 1, n, hn => by
      let prev := plateauKnots f hf i
      let N := Classical.choose (hf (i + 3) (by omega))
      have hN : ∀ m ≥ N, (i + 3) * f m ≤ m := Classical.choose_spec (hf (i + 3) (by omega))
      let B := max N ((i + 3) * (prev.1 + i + 2))
      let q := (B - prev.1) / (i + 1) + 1
      have hB_le : B ≤ (plateauKnots f hf (i + 1)).1 := by
        change B ≤ prev.1 + q * (i + 1)
        have hlt : B - prev.1 < q * (i + 1) := by
          have hmod := Nat.div_add_mod (B - prev.1) (i + 1)
          have hr := Nat.mod_lt (B - prev.1) (by omega : 0 < i + 1)
          have hqmul : q * (i + 1) = (i + 1) * ((B - prev.1) / (i + 1)) + (i + 1) := by
            dsimp only [q]; ring
          omega
        omega
      have hnB : B ≤ n := le_trans hB_le hn
      have hnN : N ≤ n := le_trans (le_max_left _ _) hnB
      have hnBig : (i + 3) * (prev.1 + i + 2) ≤ n := le_trans (le_max_right _ _) hnB
      have hfn : (i + 3) * f n ≤ n := hN n hnN
      have hmul : (i + 2) * f n + (prev.1 + i + 2) ≤ n := by
        by_cases hsmall : f n ≤ prev.1 + i + 2
        · have h1 : (i + 2) * f n ≤ (i + 2) * (prev.1 + i + 2) :=
            Nat.mul_le_mul_left (i + 2) hsmall
          have h2 : (i + 2) * (prev.1 + i + 2) + (prev.1 + i + 2) =
              (i + 3) * (prev.1 + i + 2) := by ring
          omega
        · have h2 : (i + 3) * f n = (i + 2) * f n + f n := by ring
          omega
      have hdiv_step : f n ≤ (n - prev.1) / (i + 2) := by
        rw [Nat.le_div_iff_mul_le (by omega : 0 < i + 2)]
        rw [Nat.mul_comm]
        omega
      have hslope : (n - prev.1) / (i + 2) ≤
          q + (n - (prev.1 + q * (i + 1))) / (i + 2) := by
        have hnum : n - prev.1 ≤ q * (i + 2) + (n - (prev.1 + q * (i + 1))) := by
          have h1 : q * (i + 1) ≤ q * (i + 2) := Nat.mul_le_mul_left q (by omega)
          have h2 : prev.1 + q * (i + 1) ≤ n := hn
          omega
        calc
          (n - prev.1) / (i + 2)
              ≤ (q * (i + 2) + (n - (prev.1 + q * (i + 1)))) / (i + 2) :=
                Nat.div_le_div_right hnum
          _ = q + (n - (prev.1 + q * (i + 1))) / (i + 2) := by
                rw [Nat.mul_comm q (i + 2), Nat.mul_add_div (by omega : 0 < i + 2)]
      change f n ≤ prev.2 + q + (n - (prev.1 + q * (i + 1))) / (i + 2)
      omega

/-- Every natural `n` lies strictly below some knot abscissa `(plateauKnots f hf (i + 1)).1`. -/
theorem exists_knot_gt (f : ℕ → ℕ) (hf : IsLittleO f) (n : ℕ) :
    ∃ i : ℕ, n < (plateauKnots f hf (i + 1)).1 :=
  ⟨n, by have := le_plateauKnots_fst f hf (n + 1); omega⟩

/-- The pure-`ℕ` piecewise integer majorant constructed in `Lemma 6`. -/
noncomputable def plateauMajorant (f : ℕ → ℕ) (hf : IsLittleO f) (n : ℕ) : ℕ :=
  if n < (plateauKnots f hf 0).1 then
    (plateauKnots f hf 0).2
  else
    let i := Nat.find (exists_knot_gt f hf n)
    (plateauKnots f hf i).2 + (n - (plateauKnots f hf i).1) / (i + 1)

/-- Formula for `plateauMajorant` inside a knot interval `n_i ≤ n < n_{i+1}`. -/
theorem plateauMajorant_eq_on_interval (f : ℕ → ℕ) (hf : IsLittleO f) {i n : ℕ}
    (hlo : (plateauKnots f hf i).1 ≤ n) (hhi : n < (plateauKnots f hf (i + 1)).1) :
    plateauMajorant f hf n =
      (plateauKnots f hf i).2 + (n - (plateauKnots f hf i).1) / (i + 1) := by
  have hge0 : (plateauKnots f hf 0).1 ≤ n := by
    cases i with
    | zero => exact hlo
    | succ m => exact le_trans (Nat.le_of_lt (plateauKnots_fst_lt (Nat.zero_lt_succ m))) hlo
  unfold plateauMajorant
  rw [ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr hge0))]
  have hfind : Nat.find (exists_knot_gt f hf n) = i := by
    apply le_antisymm
    · exact Nat.find_min' (exists_knot_gt f hf n) hhi
    · by_contra hlt
      push Not at hlt
      have hspec := Nat.find_spec (exists_knot_gt f hf n)
      have hle_i : Nat.find (exists_knot_gt f hf n) + 1 ≤ i := hlt
      have hknot : (plateauKnots f hf (Nat.find (exists_knot_gt f hf n) + 1)).1 ≤
          (plateauKnots f hf i).1 := by
        rcases eq_or_lt_of_le hle_i with heq | hlt'
        · rw [heq]
        · exact Nat.le_of_lt (plateauKnots_fst_lt hlt')
      omega
  dsimp only
  rw [hfind]

/-- **Lemma 6 (GJL18, pure-`ℕ` repaired):**
For every `f : ℕ → ℕ` with `f ∈ o(n)`, there exists a monotonic function `g : ℕ → ℕ` with the
increasing plateau property such that `f n ≤ g n` for all `n` (and hence `g ∈ o(n)`). -/
theorem gjl18_lemma6_plateau_majorant {f : ℕ → ℕ} (hf : IsLittleO f) :
    ∃ g : ℕ → ℕ, Monotone g ∧ IncreasingPlateau g ∧ (∀ n, f n ≤ g n) ∧ IsLittleO g := by
  let g := plateauMajorant f hf
  have hlo_of_ge0 : ∀ {n : ℕ}, (plateauKnots f hf 0).1 ≤ n →
      (plateauKnots f hf (Nat.find (exists_knot_gt f hf n))).1 ≤ n := by
    intro n hn0
    cases hi : Nat.find (exists_knot_gt f hf n) with
    | zero => exact hn0
    | succ m =>
        by_contra hlt; push Not at hlt
        have hmin := Nat.find_min' (exists_knot_gt f hf n) (m := m) hlt; omega
  have hle : ∀ n, f n ≤ g n := by
    intro n
    by_cases h0 : n < (plateauKnots f hf 0).1
    · change f n ≤ plateauMajorant f hf n; unfold plateauMajorant
      rw [ite_eq_left_iff.mpr (fun hc => absurd h0 hc)]; exact plateauKnots_base_lt f hf h0
    · let i := Nat.find (exists_knot_gt f hf n)
      have hhi : n < (plateauKnots f hf (i + 1)).1 := Nat.find_spec (exists_knot_gt f hf n)
      have hlo : (plateauKnots f hf i).1 ≤ n := hlo_of_ge0 (by omega)
      change f n ≤ plateauMajorant f hf n
      rw [plateauMajorant_eq_on_interval f hf hlo hhi]; exact plateauKnots_bound f hf i n hlo
  have hmono : Monotone g := by
    apply monotone_nat_of_le_succ; intro n
    by_cases h0 : n + 1 < (plateauKnots f hf 0).1
    · have h0' : n < (plateauKnots f hf 0).1 := by omega
      change plateauMajorant f hf n ≤ plateauMajorant f hf (n + 1); unfold plateauMajorant
      rw [ite_eq_left_iff.mpr (fun hc => absurd h0' hc), ite_eq_left_iff.mpr (fun hc => absurd h0 hc)]
    · by_cases h0' : n < (plateauKnots f hf 0).1
      · have heq : n + 1 = (plateauKnots f hf 0).1 := by omega
        have hlt1 : n + 1 < (plateauKnots f hf 1).1 := by
          have := plateauKnots_fst_strict f hf 0; change n + 1 < (plateauKnots f hf (0 + 1)).1; omega
        change plateauMajorant f hf n ≤ plateauMajorant f hf (n + 1)
        rw [plateauMajorant_eq_on_interval f hf (le_of_eq heq.symm) hlt1]
        unfold plateauMajorant; rw [ite_eq_left_iff.mpr (fun hc => absurd h0' hc)]; omega
      · let i := Nat.find (exists_knot_gt f hf n)
        have hhi : n < (plateauKnots f hf (i + 1)).1 := Nat.find_spec (exists_knot_gt f hf n)
        have hlo : (plateauKnots f hf i).1 ≤ n := hlo_of_ge0 (by omega)
        change plateauMajorant f hf n ≤ plateauMajorant f hf (n + 1)
        rw [plateauMajorant_eq_on_interval f hf hlo hhi]
        by_cases hsame : n + 1 < (plateauKnots f hf (i + 1)).1
        · rw [plateauMajorant_eq_on_interval f hf (by omega) hsame]
          exact Nat.add_le_add_left (Nat.div_le_div_right (by omega)) _
        · have heq : n + 1 = (plateauKnots f hf (i + 1)).1 := by omega
          have hhi2 : n + 1 < (plateauKnots f hf (i + 2)).1 := by
            have := plateauKnots_fst_strict f hf (i + 1)
            change n + 1 < (plateauKnots f hf ((i + 1) + 1)).1; omega
          rw [plateauMajorant_eq_on_interval f hf (le_of_eq heq.symm) hhi2]
          obtain ⟨q, hq, hfst, hsnd⟩ := plateauKnots_step f hf i
          rw [heq, Nat.sub_self, Nat.zero_div, Nat.add_zero, hsnd]
          have hdiv_lt : (n - (plateauKnots f hf i).1) / (i + 1) ≤ q :=
            Nat.mul_div_cancel q (by omega : 0 < i + 1) ▸ Nat.div_le_div_right (by omega)
          omega
  have hplat : IncreasingPlateau g := by
    intro k hk; refine ⟨(plateauKnots f hf k).1, fun n hn => ?_⟩
    let i := Nat.find (exists_knot_gt f hf n)
    have hhi : n < (plateauKnots f hf (i + 1)).1 := Nat.find_spec (exists_knot_gt f hf n)
    have hlo : (plateauKnots f hf i).1 ≤ n :=
      hlo_of_ge0 (le_trans (Nat.le_of_lt (plateauKnots_fst_lt hk)) hn)
    have hik : k ≤ i := by
      by_contra hlt; push Not at hlt
      have hknot : (plateauKnots f hf (i + 1)).1 ≤ (plateauKnots f hf k).1 := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with rfl | hlt'
        · exact le_rfl
        · exact Nat.le_of_lt (plateauKnots_fst_lt hlt')
      omega
    change plateauMajorant f hf (n + k) ≤ plateauMajorant f hf n + 1
    rw [plateauMajorant_eq_on_interval f hf hlo hhi]
    by_cases hsame : n + k < (plateauKnots f hf (i + 1)).1
    · rw [plateauMajorant_eq_on_interval f hf (by omega) hsame]
      have hstep : (n + k - (plateauKnots f hf i).1) / (i + 1) ≤
          (n - (plateauKnots f hf i).1) / (i + 1) + 1 :=
        Nat.add_div_right (n - (plateauKnots f hf i).1) (by omega : 0 < i + 1) ▸
          Nat.div_le_div_right (by omega)
      omega
    · push Not at hsame
      have hhi2 : n + k < (plateauKnots f hf (i + 2)).1 := by
        have := plateauKnots_fst_strict f hf (i + 1)
        change n + k < (plateauKnots f hf ((i + 1) + 1)).1; omega
      rw [plateauMajorant_eq_on_interval f hf hsame hhi2,
        Nat.div_eq_of_lt (by omega : n + k - (plateauKnots f hf (i + 1)).1 < i + 2), Nat.add_zero]
      obtain ⟨q, hq, hfst, hsnd⟩ := plateauKnots_step f hf i
      rw [hsnd]
      have hge_q : q - 1 ≤ (n - (plateauKnots f hf i).1) / (i + 1) := by
        rw [Nat.le_div_iff_mul_le (by omega : 0 < i + 1)]
        have h1 : (q - 1) * (i + 1) + (i + 1) = q * (i + 1) := by
          conv_rhs => rw [show q = (q - 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
        omega
      omega
  exact ⟨g, hmono, hplat, hle, hplat.isLittleO hmono⟩

end Lemma6

/-! ## Section 2: Strict `2`-GNF Trees, One-Hole Contexts, and Multi-Start Pumping -/

section GNF2TreesAndPumping

variable {NT T : Type}

/-- Finite set of nonterminals appearing on rule LHSs of grammar `G`. -/
def lhsSet [DecidableEq NT] (G : GreibCFG NT T) : Finset NT :=
  (G.rules.map Rule.lhs).toFinset

/-- Concrete derivation tree for a strict `2`-GNF grammar (`IsGNF2 G`), where every rule has
exact shape `A → a`, `A → a B`, or `A → a B C`. -/
inductive GNF2Tree (G : GreibCFG NT T) : NT → Type where
  -- Terminal rule `A → a`.
  | leaf (r : Rule NT T) (hr : r ∈ G.rules) (a : T) (hrhs : r.rhs = [Sym.tm a]) :
      GNF2Tree G r.lhs
  -- Unary GNF2 rule `A → a B`.
  | unary (r : Rule NT T) (hr : r ∈ G.rules) (a : T) (B : NT)
      (hrhs : r.rhs = [Sym.tm a, Sym.nt B]) (t : GNF2Tree G B) :
      GNF2Tree G r.lhs
  -- Binary GNF2 rule `A → a B C`.
  | binary (r : Rule NT T) (hr : r ∈ G.rules) (a : T) (B C : NT)
      (hrhs : r.rhs = [Sym.tm a, Sym.nt B, Sym.nt C])
      (t₁ : GNF2Tree G B) (t₂ : GNF2Tree G C) :
      GNF2Tree G r.lhs

/-- Terminal yield word of a `GNF2Tree`. -/
def GNF2Tree.yield {G : GreibCFG NT T} : ∀ {A : NT}, GNF2Tree G A → List T
  | _, .leaf _ _ a _ => [a]
  | _, .unary _ _ a _ _ t => a :: t.yield
  | _, .binary _ _ a _ _ _ t₁ t₂ => a :: (t₁.yield ++ t₂.yield)

/-- Height (longest root-to-leaf nonterminal chain) of a `GNF2Tree`. -/
def GNF2Tree.height {G : GreibCFG NT T} : ∀ {A : NT}, GNF2Tree G A → ℕ
  | _, .leaf _ _ _ _ => 1
  | _, .unary _ _ _ _ _ t => t.height + 1
  | _, .binary _ _ _ _ _ _ t₁ t₂ => max t₁.height t₂.height + 1

/-- Every `GNF2Tree` root nonterminal lies in `lhsSet G`. -/
theorem GNF2Tree.root_mem_lhsSet [DecidableEq NT] {G : GreibCFG NT T} {A : NT}
    (t : GNF2Tree G A) : A ∈ lhsSet G := by
  cases t <;> exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, ‹_›, rfl⟩)

/-- Every `GNF2Tree` has height at least `1`. -/
theorem GNF2Tree.height_pos {G : GreibCFG NT T} {A : NT} (t : GNF2Tree G A) : 1 ≤ t.height := by
  cases t <;> simp [GNF2Tree.height]

/-- Every `GNF2Tree` yields a nonempty word (`1 ≤ t.yield.length`). -/
theorem GNF2Tree.yield_length_pos {G : GreibCFG NT T} {A : NT} (t : GNF2Tree G A) :
    1 ≤ t.yield.length := by cases t <;> simp [GNF2Tree.yield]

/-- Exact binary-tree yield-height bound: `t.yield.length + 1 ≤ 2 ^ t.height`. -/
theorem GNF2Tree.yield_length_le_two_pow_height {G : GreibCFG NT T} :
    ∀ {A : NT} (t : GNF2Tree G A), t.yield.length + 1 ≤ 2 ^ t.height
  | _, .leaf _ _ _ _ => by simp [GNF2Tree.yield, GNF2Tree.height]
  | _, .unary _ _ _ _ _ t => by
      have ih := t.yield_length_le_two_pow_height
      have hpow : 1 ≤ 2 ^ t.height := Nat.one_le_pow _ _ (by omega)
      simp only [GNF2Tree.yield, GNF2Tree.height, List.length_cons, pow_succ]
      omega
  | _, .binary _ _ _ _ _ _ t₁ t₂ => by
      have ih₁ := t₁.yield_length_le_two_pow_height
      have ih₂ := t₂.yield_length_le_two_pow_height
      have h1 : 2 ^ t₁.height ≤ 2 ^ max t₁.height t₂.height :=
        Nat.pow_le_pow_right (by omega) (le_max_left _ _)
      have h2 : 2 ^ t₂.height ≤ 2 ^ max t₁.height t₂.height :=
        Nat.pow_le_pow_right (by omega) (le_max_right _ _)
      simp only [GNF2Tree.yield, GNF2Tree.height, List.length_cons, List.length_append, pow_succ]
      omega

/-- Every `GNF2Tree G A` produces a valid `Yields G [Sym.nt A] t.yield` derivation. -/
theorem GNF2Tree.toYields {G : GreibCFG NT T} :
    ∀ {A : NT} (t : GNF2Tree G A), Yields G [Sym.nt A] t.yield
  | _, .leaf r hr a hrhs =>
      ⟨1, by
        have h1 : YieldsN G (0 + 0 + 1) (Sym.nt r.lhs :: []) ([a] ++ []) :=
          .cons_nt hr (by rw [hrhs]; exact .cons_tm a .nil) .nil
        simpa [GNF2Tree.yield] using h1⟩
  | _, .unary r hr a B hrhs t => by
      obtain ⟨k, hk⟩ := t.toYields
      refine ⟨k + 1, ?_⟩
      have h1 : YieldsN G (k + 0 + 1) (Sym.nt r.lhs :: []) ((a :: t.yield) ++ []) :=
        .cons_nt hr (by rw [hrhs]; exact .cons_tm a hk) .nil
      simpa [GNF2Tree.yield] using h1
  | _, .binary r hr a B C hrhs t₁ t₂ => by
      obtain ⟨k₁, h₁⟩ := t₁.toYields
      obtain ⟨k₂, h₂⟩ := t₂.toYields
      refine ⟨k₁ + k₂ + 1, ?_⟩
      have hpair : YieldsN G (k₁ + k₂) [Sym.nt B, Sym.nt C] (t₁.yield ++ t₂.yield) := by
        simpa using h₁.append h₂
      have h1 : YieldsN G ((k₁ + k₂) + 0 + 1) (Sym.nt r.lhs :: [])
          ((a :: (t₁.yield ++ t₂.yield)) ++ []) :=
        YieldsN.cons_nt (k₁ := k₁ + k₂) (k₂ := 0) hr (by rw [hrhs]; exact .cons_tm a hpair) .nil
      simpa [GNF2Tree.yield] using h1

/-- Completeness: in an `IsGNF2` grammar `G`, every `YieldsN G k [Sym.nt A] w` yields a concrete
`GNF2Tree G A`. -/
theorem yieldsN_to_gnf2Tree {G : GreibCFG NT T} (hgnf2 : IsGNF2 G) :
    ∀ k : ℕ, ∀ {A : NT} {w : List T}, YieldsN G k [Sym.nt A] w →
      ∃ t : GNF2Tree G A, t.yield = w := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro A w hy
      obtain ⟨r, k', hr, hlhs, rfl, h1⟩ := yieldsN_single_nt_iff.mp hy
      subst hlhs
      obtain ⟨a, α, hrhs, hlen⟩ := hgnf2 r hr
      rw [hrhs] at h1
      cases h1 with
      | cons_tm _ hrest =>
          cases α with
          | nil =>
              rcases yieldsN_nil_iff.mp hrest with ⟨_, rfl⟩
              exact ⟨.leaf r hr a (by simpa using hrhs), rfl⟩
          | cons B α' =>
              cases α' with
              | nil =>
                  have hlt : k' < k' + 1 := Nat.lt_succ_self k'
                  obtain ⟨t, ht⟩ := ih k' hlt (by simpa using hrest)
                  exact ⟨.unary r hr a B (by simpa using hrhs) t, by simp [GNF2Tree.yield, ht]⟩
              | cons C α'' =>
                  cases α'' with
                  | nil =>
                      have hsplit : ([Sym.nt B, Sym.nt C] : List (Sym NT T)) =
                          [Sym.nt B] ++ [Sym.nt C] := rfl
                      rw [List.map_cons, List.map_cons, List.map_nil, hsplit] at hrest
                      obtain ⟨k₁, k₂, w₁, w₂, rfl, rfl, hB, hC⟩ := yieldsN_append_iff.mp hrest
                      obtain ⟨t₁, ht₁⟩ := ih k₁ (by omega) hB
                      obtain ⟨t₂, ht₂⟩ := ih k₂ (by omega) hC
                      exact ⟨.binary r hr a B C (by simpa using hrhs) t₁ t₂,
                        by simp [GNF2Tree.yield, ht₁, ht₂]⟩
                  | cons _ _ =>
                      simp at hlen

/-- One-hole context in a `GNF2Tree` with hole nonterminal `B` and root nonterminal `A`. -/
inductive GNF2Ctx (G : GreibCFG NT T) (B : NT) : NT → Type where
  -- Empty context (the hole itself).
  | hole : GNF2Ctx G B B
  -- Unary step above the context.
  | unary (r : Rule NT T) (hr : r ∈ G.rules) (a : T) (D : NT)
      (hrhs : r.rhs = [Sym.tm a, Sym.nt D]) (c : GNF2Ctx G B D) :
      GNF2Ctx G B r.lhs
  -- Binary step with hole in left child and off-spine right subtree `t₂`.
  | binLeft (r : Rule NT T) (hr : r ∈ G.rules) (a : T) (D E : NT)
      (hrhs : r.rhs = [Sym.tm a, Sym.nt D, Sym.nt E])
      (c : GNF2Ctx G B D) (t₂ : GNF2Tree G E) :
      GNF2Ctx G B r.lhs
  -- Binary step with off-spine left subtree `t₁` and hole in right child.
  | binRight (r : Rule NT T) (hr : r ∈ G.rules) (a : T) (D E : NT)
      (hrhs : r.rhs = [Sym.tm a, Sym.nt D, Sym.nt E])
      (t₁ : GNF2Tree G D) (c : GNF2Ctx G B E) :
      GNF2Ctx G B r.lhs

/-- Plugs a subtree `t : GNF2Tree G B` into the hole of `c : GNF2Ctx G B A`. -/
def GNF2Ctx.plug {G : GreibCFG NT T} {B : NT} :
    ∀ {A : NT}, GNF2Ctx G B A → GNF2Tree G B → GNF2Tree G A
  | _, .hole, t => t
  | _, .unary r hr a D hrhs c, t => .unary r hr a D hrhs (c.plug t)
  | _, .binLeft r hr a D E hrhs c t₂, t => .binary r hr a D E hrhs (c.plug t) t₂
  | _, .binRight r hr a D E hrhs t₁ c, t => .binary r hr a D E hrhs t₁ (c.plug t)

/-- Composes outer context `c₁ : GNF2Ctx G B A` with inner context `c₂ : GNF2Ctx G C B`. -/
def GNF2Ctx.comp {G : GreibCFG NT T} {B C : NT} :
    ∀ {A : NT}, GNF2Ctx G B A → GNF2Ctx G C B → GNF2Ctx G C A
  | _, .hole, c₂ => c₂
  | _, .unary r hr a D hrhs c₁, c₂ => .unary r hr a D hrhs (c₁.comp c₂)
  | _, .binLeft r hr a D E hrhs c₁ t₂, c₂ => .binLeft r hr a D E hrhs (c₁.comp c₂) t₂
  | _, .binRight r hr a D E hrhs t₁ c₁, c₂ => .binRight r hr a D E hrhs t₁ (c₁.comp c₂)

/-- Number of derivation steps from root to hole in a `GNF2Ctx`. -/
def GNF2Ctx.depth {G : GreibCFG NT T} {B : NT} : ∀ {A : NT}, GNF2Ctx G B A → ℕ
  | _, .hole => 0
  | _, .unary _ _ _ _ _ c => c.depth + 1
  | _, .binLeft _ _ _ _ _ _ c _ => c.depth + 1
  | _, .binRight _ _ _ _ _ _ _ c => c.depth + 1

/-- Total number of terminal symbols contributed outside the hole of `c`. -/
def GNF2Ctx.yieldLen {G : GreibCFG NT T} {B : NT} : ∀ {A : NT}, GNF2Ctx G B A → ℕ
  | _, .hole => 0
  | _, .unary _ _ _ _ _ c => 1 + c.yieldLen
  | _, .binLeft _ _ _ _ _ _ c t₂ => 1 + c.yieldLen + t₂.yield.length
  | _, .binRight _ _ _ _ _ _ t₁ c => 1 + t₁.yield.length + c.yieldLen

/-- Iterates a self-embedding context `c : GNF2Ctx G X X` `k` times. -/
def GNF2Ctx.iter {G : GreibCFG NT T} {X : NT} (c : GNF2Ctx G X X) : ℕ → GNF2Ctx G X X
  | 0 => .hole
  | k + 1 => c.comp (c.iter k)

/-- `plug` adds context and subtree yield lengths exactly. -/
theorem GNF2Ctx.plug_yield_length {G : GreibCFG NT T} {B : NT} :
    ∀ {A : NT} (c : GNF2Ctx G B A) (t : GNF2Tree G B),
      (c.plug t).yield.length = c.yieldLen + t.yield.length
  | _, .hole, _ => by simp [GNF2Ctx.plug, GNF2Ctx.yieldLen]
  | _, .unary _ _ _ _ _ c, t => by
      simp [GNF2Ctx.plug, GNF2Tree.yield, GNF2Ctx.yieldLen, c.plug_yield_length t]; omega
  | _, .binLeft _ _ _ _ _ _ c t₂, t => by
      simp [GNF2Ctx.plug, GNF2Tree.yield, GNF2Ctx.yieldLen, c.plug_yield_length t]; omega
  | _, .binRight _ _ _ _ _ _ t₁ c, t => by
      simp [GNF2Ctx.plug, GNF2Tree.yield, GNF2Ctx.yieldLen, c.plug_yield_length t]; omega

/-- `comp` corresponds to nested `plug`. -/
theorem GNF2Ctx.plug_comp {G : GreibCFG NT T} {B C : NT} :
    ∀ {A : NT} (c₁ : GNF2Ctx G B A) (c₂ : GNF2Ctx G C B) (t : GNF2Tree G C),
      (c₁.comp c₂).plug t = c₁.plug (c₂.plug t)
  | _, .hole, _, _ => rfl
  | _, .unary _ _ _ _ _ c₁, c₂, t => by simp [GNF2Ctx.comp, GNF2Ctx.plug, c₁.plug_comp c₂ t]
  | _, .binLeft _ _ _ _ _ _ c₁ _, c₂, t => by simp [GNF2Ctx.comp, GNF2Ctx.plug, c₁.plug_comp c₂ t]
  | _, .binRight _ _ _ _ _ _ _ c₁, c₂, t => by simp [GNF2Ctx.comp, GNF2Ctx.plug, c₁.plug_comp c₂ t]

/-- `comp` is associative. -/
theorem GNF2Ctx.comp_assoc {G : GreibCFG NT T} {B C D : NT} :
    ∀ {A : NT} (c₁ : GNF2Ctx G B A) (c₂ : GNF2Ctx G C B) (c₃ : GNF2Ctx G D C),
      (c₁.comp c₂).comp c₃ = c₁.comp (c₂.comp c₃)
  | _, .hole, _, _ => rfl
  | _, .unary _ _ _ _ _ c₁, c₂, c₃ => by simp [GNF2Ctx.comp, c₁.comp_assoc c₂ c₃]
  | _, .binLeft _ _ _ _ _ _ c₁ _, c₂, c₃ => by simp [GNF2Ctx.comp, c₁.comp_assoc c₂ c₃]
  | _, .binRight _ _ _ _ _ _ _ c₁, c₂, c₃ => by simp [GNF2Ctx.comp, c₁.comp_assoc c₂ c₃]

/-- `comp` adds depths. -/
theorem GNF2Ctx.comp_depth {G : GreibCFG NT T} {B C : NT} :
    ∀ {A : NT} (c₁ : GNF2Ctx G B A) (c₂ : GNF2Ctx G C B),
      (c₁.comp c₂).depth = c₁.depth + c₂.depth
  | _, .hole, _ => by simp [GNF2Ctx.comp, GNF2Ctx.depth]
  | _, .unary _ _ _ _ _ c₁, c₂ => by simp [GNF2Ctx.comp, GNF2Ctx.depth, c₁.comp_depth c₂]; omega
  | _, .binLeft _ _ _ _ _ _ c₁ _, c₂ => by
      simp [GNF2Ctx.comp, GNF2Ctx.depth, c₁.comp_depth c₂]; omega
  | _, .binRight _ _ _ _ _ _ _ c₁, c₂ => by
      simp [GNF2Ctx.comp, GNF2Ctx.depth, c₁.comp_depth c₂]; omega

/-- `comp` adds yield lengths. -/
theorem GNF2Ctx.comp_yieldLen {G : GreibCFG NT T} {B C : NT} :
    ∀ {A : NT} (c₁ : GNF2Ctx G B A) (c₂ : GNF2Ctx G C B),
      (c₁.comp c₂).yieldLen = c₁.yieldLen + c₂.yieldLen
  | _, .hole, _ => by simp [GNF2Ctx.comp, GNF2Ctx.yieldLen]
  | _, .unary _ _ _ _ _ c₁, c₂ => by
      simp [GNF2Ctx.comp, GNF2Ctx.yieldLen, c₁.comp_yieldLen c₂]; omega
  | _, .binLeft _ _ _ _ _ _ c₁ _, c₂ => by
      simp [GNF2Ctx.comp, GNF2Ctx.yieldLen, c₁.comp_yieldLen c₂]; omega
  | _, .binRight _ _ _ _ _ _ _ c₁, c₂ => by
      simp [GNF2Ctx.comp, GNF2Ctx.yieldLen, c₁.comp_yieldLen c₂]; omega

/-- Yield length of `c.iter k` is exact `k * c.yieldLen`. -/
theorem GNF2Ctx.iter_yieldLen {G : GreibCFG NT T} {X : NT} (c : GNF2Ctx G X X) :
    ∀ k : ℕ, (c.iter k).yieldLen = k * c.yieldLen
  | 0 => by simp [GNF2Ctx.iter, GNF2Ctx.yieldLen]
  | k + 1 => by
      rw [GNF2Ctx.iter, GNF2Ctx.comp_yieldLen, c.iter_yieldLen k, Nat.add_mul, Nat.one_mul]
      omega

/-- Every `GNF2Ctx` step emits at least one terminal, so `c.depth ≤ c.yieldLen`. -/
theorem GNF2Ctx.depth_le_yieldLen {G : GreibCFG NT T} {B : NT} :
    ∀ {A : NT} (c : GNF2Ctx G B A), c.depth ≤ c.yieldLen
  | _, .hole => le_rfl
  | _, .unary _ _ _ _ _ c => by
      have := c.depth_le_yieldLen; simp [GNF2Ctx.depth, GNF2Ctx.yieldLen]; omega
  | _, .binLeft _ _ _ _ _ _ c _ => by
      have := c.depth_le_yieldLen; simp [GNF2Ctx.depth, GNF2Ctx.yieldLen]; omega
  | _, .binRight _ _ _ _ _ _ _ c => by
      have := c.depth_le_yieldLen; simp [GNF2Ctx.depth, GNF2Ctx.yieldLen]; omega

/-- Predicate asserting every off-spine subtree along `c` has yield length `< bound`. -/
def GNF2Ctx.AllOffSpineLt {G : GreibCFG NT T} {B : NT} (bound : ℕ) :
    ∀ {A : NT}, GNF2Ctx G B A → Prop
  | _, .hole => True
  | _, .unary _ _ _ _ _ c => c.AllOffSpineLt bound
  | _, .binLeft _ _ _ _ _ _ c t₂ => t₂.yield.length < bound ∧ c.AllOffSpineLt bound
  | _, .binRight _ _ _ _ _ _ t₁ c => t₁.yield.length < bound ∧ c.AllOffSpineLt bound

/-- If every off-spine subtree along `c` has yield length `< bound` (`bound ≥ 1`), then
`c.yieldLen ≤ c.depth * bound`. -/
theorem GNF2Ctx.yieldLen_le_of_allOffSpineLt {G : GreibCFG NT T} {B : NT} {bound : ℕ}
    (hb : 1 ≤ bound) :
    ∀ {A : NT} (c : GNF2Ctx G B A), c.AllOffSpineLt bound → c.yieldLen ≤ c.depth * bound
  | _, .hole, _ => by simp [GNF2Ctx.yieldLen, GNF2Ctx.depth]
  | _, .unary _ _ _ _ _ c, h => by
      have ih := c.yieldLen_le_of_allOffSpineLt hb h
      simp only [GNF2Ctx.yieldLen, GNF2Ctx.depth, Nat.add_mul, Nat.one_mul]
      omega
  | _, .binLeft _ _ _ _ _ _ c t₂, h => by
      dsimp only [GNF2Ctx.AllOffSpineLt] at h
      rcases h with ⟨ht₂, hc⟩
      have ih := c.yieldLen_le_of_allOffSpineLt hb hc
      simp only [GNF2Ctx.yieldLen, GNF2Ctx.depth, Nat.add_mul, Nat.one_mul]
      omega
  | _, .binRight _ _ _ _ _ _ t₁ c, h => by
      dsimp only [GNF2Ctx.AllOffSpineLt] at h
      rcases h with ⟨ht₁, hc⟩
      have ih := c.yieldLen_le_of_allOffSpineLt hb hc
      simp only [GNF2Ctx.yieldLen, GNF2Ctx.depth, Nat.add_mul, Nat.one_mul]
      omega

/-- Descends `d` steps along a deepest spine of `t : GNF2Tree G A`, producing a context of depth
`d` and a subtree of height `t.height - d`. -/
theorem gnf2Tree_split_deepest {G : GreibCFG NT T} :
    ∀ (d : ℕ) {A : NT} (t : GNF2Tree G A), d < t.height →
      ∃ (B : NT) (c : GNF2Ctx G B A) (sub : GNF2Tree G B),
        c.depth = d ∧ c.plug sub = t ∧ sub.height = t.height - d
  | 0, A, t, _ => ⟨A, .hole, t, rfl, rfl, by simp⟩
  | d + 1, _, .leaf _ _ _ _, hlt => by simp [GNF2Tree.height] at hlt
  | d + 1, _, .unary r hr a D hrhs t, hlt => by
      have hlt' : d < t.height := by simp [GNF2Tree.height] at hlt; omega
      obtain ⟨B, c, sub, hd, hplug, hht⟩ := gnf2Tree_split_deepest d t hlt'
      refine ⟨B, .unary r hr a D hrhs c, sub, by simp [GNF2Ctx.depth, hd],
        by simp [GNF2Ctx.plug, hplug], ?_⟩
      simp [GNF2Tree.height]; omega
  | d + 1, _, .binary r hr a D E hrhs t₁ t₂, hlt => by
      have hlt' : d < max t₁.height t₂.height := by simp [GNF2Tree.height] at hlt; omega
      by_cases h12 : t₂.height ≤ t₁.height
      · have hm : max t₁.height t₂.height = t₁.height := max_eq_left h12
        rw [hm] at hlt'
        obtain ⟨B, c, sub, hd, hplug, hht⟩ := gnf2Tree_split_deepest d t₁ hlt'
        refine ⟨B, .binLeft r hr a D E hrhs c t₂, sub, by simp [GNF2Ctx.depth, hd],
          by simp [GNF2Ctx.plug, hplug], ?_⟩
        simp [GNF2Tree.height, hm]; omega
      · have hm : max t₁.height t₂.height = t₂.height := max_eq_right (by omega)
        rw [hm] at hlt'
        obtain ⟨B, c, sub, hd, hplug, hht⟩ := gnf2Tree_split_deepest d t₂ hlt'
        refine ⟨B, .binRight r hr a D E hrhs t₁ c, sub, by simp [GNF2Ctx.depth, hd],
          by simp [GNF2Ctx.plug, hplug], ?_⟩
        simp [GNF2Tree.height, hm]; omega

/-- Lists the root nonterminals of each step along a `GNF2Ctx` (length equals `c.depth`). -/
def GNF2Ctx.stepNTs {G : GreibCFG NT T} {B : NT} : ∀ {A : NT}, GNF2Ctx G B A → List NT
  | _, .hole => []
  | _, .unary r _ _ _ _ c => r.lhs :: c.stepNTs
  | _, .binLeft r _ _ _ _ _ c _ => r.lhs :: c.stepNTs
  | _, .binRight r _ _ _ _ _ _ c => r.lhs :: c.stepNTs

/-- `c.stepNTs.length = c.depth`. -/
@[simp] theorem GNF2Ctx.stepNTs_length {G : GreibCFG NT T} {B : NT} :
    ∀ {A : NT} (c : GNF2Ctx G B A), c.stepNTs.length = c.depth
  | _, .hole => rfl
  | _, .unary _ _ _ _ _ c => by simp [GNF2Ctx.stepNTs, GNF2Ctx.depth, c.stepNTs_length]
  | _, .binLeft _ _ _ _ _ _ c _ => by simp [GNF2Ctx.stepNTs, GNF2Ctx.depth, c.stepNTs_length]
  | _, .binRight _ _ _ _ _ _ _ c => by simp [GNF2Ctx.stepNTs, GNF2Ctx.depth, c.stepNTs_length]

/-- Every nonterminal in `c.stepNTs` lies in `lhsSet G`. -/
theorem GNF2Ctx.stepNTs_mem_lhsSet [DecidableEq NT] {G : GreibCFG NT T} {B : NT} :
    ∀ {A : NT} (c : GNF2Ctx G B A) {X : NT}, X ∈ c.stepNTs → X ∈ lhsSet G
  | _, .hole, _, hx => by cases hx
  | _, .unary r hr _ _ _ c, X, hx => by
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨r, hr, rfl⟩)
      · exact c.stepNTs_mem_lhsSet hx'
  | _, .binLeft r hr _ _ _ _ c _, X, hx => by
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨r, hr, rfl⟩)
      · exact c.stepNTs_mem_lhsSet hx'
  | _, .binRight r hr _ _ _ _ _ c, X, hx => by
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨r, hr, rfl⟩)
      · exact c.stepNTs_mem_lhsSet hx'

/-- Splits a `GNF2Ctx` at step `k < c.depth` into outer context `c₁` of depth `k` and inner
context `c₂` whose root is `(c.stepNTs)[k]`, preserving `AllOffSpineLt`. -/
theorem gnf2Ctx_split_at {G : GreibCFG NT T} {B : NT} :
    ∀ {A : NT} (c : GNF2Ctx G B A) (k : ℕ) (hk : k < c.depth) (bound : ℕ),
      ∃ (X : NT) (c₁ : GNF2Ctx G X A) (c₂ : GNF2Ctx G B X),
        X = c.stepNTs[k]'(by simp [hk]) ∧
        c₁.depth = k ∧
        c₁.comp c₂ = c ∧
        (c.AllOffSpineLt bound → c₁.AllOffSpineLt bound ∧ c₂.AllOffSpineLt bound)
  | _, .hole, _, hk, _ => by simp [GNF2Ctx.depth] at hk
  | _, .unary r hr a D hrhs c, 0, _, _ =>
      ⟨r.lhs, .hole, .unary r hr a D hrhs c, rfl, rfl, rfl, fun h => ⟨trivial, h⟩⟩
  | _, .binLeft r hr a D E hrhs c t₂, 0, _, _ =>
      ⟨r.lhs, .hole, .binLeft r hr a D E hrhs c t₂, rfl, rfl, rfl, fun h => ⟨trivial, h⟩⟩
  | _, .binRight r hr a D E hrhs t₁ c, 0, _, _ =>
      ⟨r.lhs, .hole, .binRight r hr a D E hrhs t₁ c, rfl, rfl, rfl, fun h => ⟨trivial, h⟩⟩
  | _, .unary r hr a D hrhs c, k + 1, hk, bound => by
      have hk' : k < c.depth := by simp [GNF2Ctx.depth] at hk; omega
      obtain ⟨X, c₁, c₂, hX, hd, hcomp, hoff⟩ := gnf2Ctx_split_at c k hk' bound
      refine ⟨X, .unary r hr a D hrhs c₁, c₂, by simpa [GNF2Ctx.stepNTs] using hX,
        by simp [GNF2Ctx.depth, hd], by simp [GNF2Ctx.comp, hcomp], fun h => hoff h⟩
  | _, .binLeft r hr a D E hrhs c t₂, k + 1, hk, bound => by
      have hk' : k < c.depth := by simp [GNF2Ctx.depth] at hk; omega
      obtain ⟨X, c₁, c₂, hX, hd, hcomp, hoff⟩ := gnf2Ctx_split_at c k hk' bound
      refine ⟨X, .binLeft r hr a D E hrhs c₁ t₂, c₂, by simpa [GNF2Ctx.stepNTs] using hX,
        by simp [GNF2Ctx.depth, hd], by simp [GNF2Ctx.comp, hcomp], fun h => by
          dsimp only [GNF2Ctx.AllOffSpineLt] at h ⊢
          exact ⟨⟨h.1, (hoff h.2).1⟩, (hoff h.2).2⟩⟩
  | _, .binRight r hr a D E hrhs t₁ c, k + 1, hk, bound => by
      have hk' : k < c.depth := by simp [GNF2Ctx.depth] at hk; omega
      obtain ⟨X, c₁, c₂, hX, hd, hcomp, hoff⟩ := gnf2Ctx_split_at c k hk' bound
      refine ⟨X, .binRight r hr a D E hrhs t₁ c₁, c₂, by simpa [GNF2Ctx.stepNTs] using hX,
        by simp [GNF2Ctx.depth, hd], by simp [GNF2Ctx.comp, hcomp], fun h => by
          dsimp only [GNF2Ctx.AllOffSpineLt] at h ⊢
          exact ⟨⟨h.1, (hoff h.2).1⟩, (hoff h.2).2⟩⟩

/-- `stepNTs` of a composition `c₁.comp c₂` equals `c₁.stepNTs ++ c₂.stepNTs`. -/
theorem GNF2Ctx.stepNTs_comp {G : GreibCFG NT T} {B C : NT} :
    ∀ {A : NT} (c₁ : GNF2Ctx G B A) (c₂ : GNF2Ctx G C B),
      (c₁.comp c₂).stepNTs = c₁.stepNTs ++ c₂.stepNTs
  | _, .hole, _ => rfl
  | _, .unary _ _ _ _ _ c₁, c₂ => by simp [GNF2Ctx.comp, GNF2Ctx.stepNTs, c₁.stepNTs_comp c₂]
  | _, .binLeft _ _ _ _ _ _ c₁ _, c₂ => by
      simp [GNF2Ctx.comp, GNF2Ctx.stepNTs, c₁.stepNTs_comp c₂]
  | _, .binRight _ _ _ _ _ _ _ c₁, c₂ => by
      simp [GNF2Ctx.comp, GNF2Ctx.stepNTs, c₁.stepNTs_comp c₂]

/-- Pigeonhole self-embedding extraction: any `GNF2Ctx` of depth `> (lhsSet G).card` factors
as `cTop.comp (cMid.comp cBot)` with `cMid : GNF2Ctx G X X`, `1 ≤ cMid.depth < c.depth`,
inheriting any off-spine yield bound. -/
theorem gnf2Ctx_repeat [DecidableEq NT] {G : GreibCFG NT T} {B A : NT}
    (c : GNF2Ctx G B A) (hdepth : (lhsSet G).card < c.depth) (bound : ℕ) :
    ∃ (X : NT) (cTop : GNF2Ctx G X A) (cMid : GNF2Ctx G X X) (cBot : GNF2Ctx G B X),
      cTop.comp (cMid.comp cBot) = c ∧
      1 ≤ cMid.depth ∧
      cMid.depth < c.depth ∧
      (c.AllOffSpineLt bound → cMid.AllOffSpineLt bound) := by
  let f : Fin c.depth → { X : NT // X ∈ lhsSet G } := fun i =>
    ⟨c.stepNTs[i.val]'(by simp [i.isLt]),
      c.stepNTs_mem_lhsSet (List.getElem_mem _)⟩
  have hcard : Fintype.card { X : NT // X ∈ lhsSet G } < Fintype.card (Fin c.depth) := by
    simpa [Fintype.card_coe] using hdepth
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  wlog hlt : i.val < j.val generalizing i j
  · exact this j i hij.symm hfeq.symm (by
      have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      omega)
  have hntEq : c.stepNTs[i.val]'(by simp [i.isLt]) = c.stepNTs[j.val]'(by simp [j.isLt]) :=
    congrArg Subtype.val hfeq
  obtain ⟨X, cTop, cRest, hX, hdTop, hcomp1, hoff1⟩ := gnf2Ctx_split_at c i.val i.isLt bound
  have hRestDepth : cRest.depth = c.depth - i.val := by
    have := cTop.comp_depth cRest
    rw [hcomp1, hdTop] at this
    omega
  have hji_lt : j.val - i.val < cRest.depth := by have := j.isLt; omega
  obtain ⟨Y, cMid, cBot, hY, hdMid, hcomp2, hoff2⟩ :=
    gnf2Ctx_split_at cRest (j.val - i.val) hji_lt bound
  have hXY : Y = X := by
    have hst : c.stepNTs = cTop.stepNTs ++ cRest.stepNTs := by
      rw [← hcomp1, GNF2Ctx.stepNTs_comp]
    have hidx : cRest.stepNTs[j.val - i.val]'(by simp [hji_lt]) =
        c.stepNTs[j.val]'(by simp [j.isLt]) := by
      have hlenTop : cTop.stepNTs.length = i.val := by simp [hdTop]
      have hjget : (cTop.stepNTs ++ cRest.stepNTs)[j.val]'(by rw [← hst]; simp [j.isLt]) =
          cRest.stepNTs[j.val - cTop.stepNTs.length]'(by simp [hlenTop, hji_lt]) :=
        List.getElem_append_right (by omega)
      have hsub : c.stepNTs[j.val]'(by simp [j.isLt]) =
          (cTop.stepNTs ++ cRest.stepNTs)[j.val]'(by rw [← hst]; simp [j.isLt]) := by
        congr 1
      rw [hsub, hjget]
      simp [hlenTop]
    rw [hY, hidx, ← hntEq, ← hX]
  subst hXY
  refine ⟨Y, cTop, cMid, cBot, by rw [hcomp2, hcomp1], by omega, by have := j.isLt; omega,
    fun h => (hoff2 (hoff1 h).2).1⟩

/-- Simultaneous multi-start pumping constant `c₁ = 2 ^ ((lhsSet G).card + 2)` for `IsGNF2` `G`. -/
def gnf2PumpConst [DecidableEq NT] (G : GreibCFG NT T) : ℕ :=
  2 ^ ((lhsSet G).card + 2)

/-- `gnf2PumpConst G ≥ 4`. -/
theorem four_le_gnf2PumpConst [DecidableEq NT] (G : GreibCFG NT T) :
    4 ≤ gnf2PumpConst G := by
  unfold gnf2PumpConst
  calc
    4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ ((lhsSet G).card + 2) := Nat.pow_le_pow_right (by omega) (Nat.le_add_left 2 _)

/-- **Simultaneous Multi-Start Pumping for `IsGNF2` Grammars:**
For EVERY nonterminal `A` and every `t : GNF2Tree G A` with `t.yield.length ≥ c₁ = gnf2PumpConst G`,
there exist trees `tDown` (strictly shorter by `1 ≤ m < c₁`) and `tUp` (exact length
`t.yield.length + c₁!`) rooted at the same `A`. -/
theorem gnf2Tree_pump [DecidableEq NT] {G : GreibCFG NT T} {A : NT} (t : GNF2Tree G A)
    (hlen : gnf2PumpConst G ≤ t.yield.length) :
    (∃ tDown : GNF2Tree G A, ∃ m : ℕ, 1 ≤ m ∧ m < gnf2PumpConst G ∧
      tDown.yield.length + m = t.yield.length) ∧
    (∃ tUp : GNF2Tree G A, tUp.yield.length = t.yield.length + (gnf2PumpConst G).factorial) := by
  let N := (lhsSet G).card
  let c₁ := gnf2PumpConst G
  have hht : N + 3 ≤ t.height := by
    by_contra hlt
    push Not at hlt
    have h1 := t.yield_length_le_two_pow_height
    have h2 : 2 ^ t.height ≤ 2 ^ (N + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    change 2 ^ (N + 2) ≤ t.yield.length at hlen
    omega
  let d := t.height - (N + 2)
  obtain ⟨B, cOuter, sub, _, hplugOuter, hsubHt⟩ := gnf2Tree_split_deepest d t (by dsimp only [d]; omega)
  have hsubHtEq : sub.height = N + 2 := by dsimp only [d] at hsubHt; omega
  obtain ⟨C, cSeg, tail, hSegDepth, hplugSeg, _⟩ :=
    gnf2Tree_split_deepest (N + 1) sub (by omega)
  obtain ⟨X, cTop, cMid, cBot, hSegComp, hMidPos, _, _⟩ :=
    gnf2Ctx_repeat cSeg (by omega) 0
  have hSubLen : sub.yield.length < c₁ := by
    have h1 := sub.yield_length_le_two_pow_height
    rw [hsubHtEq] at h1
    change sub.yield.length < 2 ^ (N + 2)
    omega
  have hm_pos : 1 ≤ cMid.yieldLen := le_trans hMidPos cMid.depth_le_yieldLen
  have hm_lt : cMid.yieldLen < c₁ := by
    have heq : sub.yield.length = cTop.yieldLen + cMid.yieldLen + cBot.yieldLen +
        tail.yield.length := by
      rw [← hplugSeg, ← hSegComp, GNF2Ctx.plug_yield_length, GNF2Ctx.comp_yieldLen,
        GNF2Ctx.comp_yieldLen]
      omega
    omega
  have hfull : t.yield.length = cOuter.yieldLen + cTop.yieldLen + cMid.yieldLen +
      cBot.yieldLen + tail.yield.length := by
    rw [← hplugOuter, ← hplugSeg, ← hSegComp, GNF2Ctx.plug_yield_length,
      GNF2Ctx.plug_yield_length, GNF2Ctx.comp_yieldLen, GNF2Ctx.comp_yieldLen]
    omega
  constructor
  · let tDown : GNF2Tree G A := cOuter.plug ((cTop.comp cBot).plug tail)
    refine ⟨tDown, cMid.yieldLen, hm_pos, hm_lt, ?_⟩
    have hdown : tDown.yield.length = cOuter.yieldLen + cTop.yieldLen + cBot.yieldLen +
        tail.yield.length := by
      simp only [tDown, GNF2Ctx.plug_yield_length, GNF2Ctx.comp_yieldLen]
      omega
    omega
  · let q := c₁.factorial / cMid.yieldLen
    have hdvd : cMid.yieldLen ∣ c₁.factorial := Nat.dvd_factorial hm_pos (Nat.le_of_lt hm_lt)
    have hqmul : q * cMid.yieldLen = c₁.factorial := by
      rw [Nat.mul_comm]; exact Nat.mul_div_cancel' hdvd
    let tUp : GNF2Tree G A := cOuter.plug ((cTop.comp ((cMid.iter (q + 1)).comp cBot)).plug tail)
    refine ⟨tUp, ?_⟩
    have hup : tUp.yield.length = cOuter.yieldLen + cTop.yieldLen +
        (q + 1) * cMid.yieldLen + cBot.yieldLen + tail.yield.length := by
      simp only [tUp, GNF2Ctx.plug_yield_length, GNF2Ctx.comp_yieldLen, GNF2Ctx.iter_yieldLen]
      omega
    rw [Nat.add_mul, Nat.one_mul, hqmul] at hup
    change tUp.yield.length = t.yield.length + c₁.factorial
    omega

end GNF2TreesAndPumping

/-! ## Section 3: Top-Down Disjoint Segmentation and `Lemma 7` (`[GJL18-E2..E4]`) -/

section Lemma7

variable {NT T : Type}

/-- Replaces a single off-spine subtree of length `≥ c₁` inside a `GNF2Ctx` with a shorter
subtree, shrinking `c.yieldLen` by some `m ∈ [1, c₁)`. -/
theorem gnf2Ctx_shorten_offSpine [DecidableEq NT] {G : GreibCFG NT T} {B : NT} :
    ∀ {A : NT} (c : GNF2Ctx G B A), ¬ c.AllOffSpineLt (gnf2PumpConst G) →
      ∃ c' : GNF2Ctx G B A, ∃ m : ℕ, 1 ≤ m ∧ m < gnf2PumpConst G ∧
        c'.yieldLen + m = c.yieldLen
  | _, .hole, h => absurd trivial h
  | _, .unary r hr a D hrhs c, h => by
      obtain ⟨c', m, hm1, hm2, heq⟩ := gnf2Ctx_shorten_offSpine c h
      exact ⟨.unary r hr a D hrhs c', m, hm1, hm2, by simp [GNF2Ctx.yieldLen]; omega⟩
  | _, .binLeft r hr a D E hrhs c t₂, h => by
      by_cases ht₂ : t₂.yield.length < gnf2PumpConst G
      · have hc : ¬ c.AllOffSpineLt (gnf2PumpConst G) := fun hc' => h ⟨ht₂, hc'⟩
        obtain ⟨c', m, hm1, hm2, heq⟩ := gnf2Ctx_shorten_offSpine c hc
        exact ⟨.binLeft r hr a D E hrhs c' t₂, m, hm1, hm2, by simp [GNF2Ctx.yieldLen]; omega⟩
      · push Not at ht₂
        obtain ⟨⟨t₂', m, hm1, hm2, heq⟩, _⟩ := gnf2Tree_pump t₂ ht₂
        exact ⟨.binLeft r hr a D E hrhs c t₂', m, hm1, hm2, by simp [GNF2Ctx.yieldLen]; omega⟩
  | _, .binRight r hr a D E hrhs t₁ c, h => by
      by_cases ht₁ : t₁.yield.length < gnf2PumpConst G
      · have hc : ¬ c.AllOffSpineLt (gnf2PumpConst G) := fun hc' => h ⟨ht₁, hc'⟩
        obtain ⟨c', m, hm1, hm2, heq⟩ := gnf2Ctx_shorten_offSpine c hc
        exact ⟨.binRight r hr a D E hrhs t₁ c', m, hm1, hm2, by simp [GNF2Ctx.yieldLen]; omega⟩
      · push Not at ht₁
        obtain ⟨⟨t₁', m, hm1, hm2, heq⟩, _⟩ := gnf2Tree_pump t₁ ht₁
        exact ⟨.binRight r hr a D E hrhs t₁' c, m, hm1, hm2, by simp [GNF2Ctx.yieldLen]; omega⟩

/-- **Single-Segment Context Shortening (Repaired `[GJL18-E3..E4]`):**
Any segment context `c : GNF2Ctx G B A` of exact depth `(lhsSet G).card + 1` (with
`1 ≤ (lhsSet G).card`) can be strictly shortened into `c' : GNF2Ctx G B A` with deletion amount
`1 ≤ m ≤ (lhsSet G).card * gnf2PumpConst G`. -/
theorem gnf2Ctx_shorten [DecidableEq NT] {G : GreibCFG NT T} {B A : NT}
    (hN : 1 ≤ (lhsSet G).card) (c : GNF2Ctx G B A) (hd : c.depth = (lhsSet G).card + 1) :
    ∃ c' : GNF2Ctx G B A, ∃ m : ℕ, 1 ≤ m ∧ m ≤ (lhsSet G).card * gnf2PumpConst G ∧
      c'.yieldLen + m = c.yieldLen := by
  let N := (lhsSet G).card
  let c₁ := gnf2PumpConst G
  by_cases hoff : c.AllOffSpineLt c₁
  · obtain ⟨X, cTop, cMid, cBot, hcomp, hMidPos, hMidLt, hMidOff⟩ :=
      gnf2Ctx_repeat c (by omega) c₁
    have hc1_pos : 1 ≤ c₁ := le_trans (by omega) (four_le_gnf2PumpConst G)
    have hMidLe : cMid.yieldLen ≤ N * c₁ := by
      have h1 := cMid.yieldLen_le_of_allOffSpineLt hc1_pos (hMidOff hoff)
      have h2 : cMid.depth ≤ N := by omega
      exact le_trans h1 (Nat.mul_le_mul_right c₁ h2)
    refine ⟨cTop.comp cBot, cMid.yieldLen, le_trans hMidPos cMid.depth_le_yieldLen, hMidLe, ?_⟩
    rw [← hcomp, GNF2Ctx.comp_yieldLen, GNF2Ctx.comp_yieldLen, GNF2Ctx.comp_yieldLen]
    omega
  · obtain ⟨c', m, hm1, hm2, heq⟩ := gnf2Ctx_shorten_offSpine c hoff
    have hle : c₁ ≤ N * c₁ := by
      calc c₁ = 1 * c₁ := (Nat.one_mul c₁).symm
        _ ≤ N * c₁ := Nat.mul_le_mul_right c₁ hN
    exact ⟨c', m, hm1, le_trans (Nat.le_of_lt hm2) hle, heq⟩

/-- **Top-Down Disjoint Segmentation (`K` Independent Shortenings):**
If `t : GNF2Tree G A` has `K * ((lhsSet G).card + 1) < t.height`, there exist `K` shortening
sizes `m : Fin K → ℕ` in `[1, (lhsSet G).card * gnf2PumpConst G]` such that for EVERY subset
`I : Finset (Fin K)`, there is a tree `t_I : GNF2Tree G A` shrinking `t` by exact
`∑ j ∈ I, m j`. -/
theorem gnf2Tree_shorten_disjoint [DecidableEq NT] {G : GreibCFG NT T}
    (hN : 1 ≤ (lhsSet G).card) :
    ∀ (K : ℕ) {A : NT} (t : GNF2Tree G A),
      K * ((lhsSet G).card + 1) < t.height →
      ∃ m : Fin K → ℕ,
        (∀ j, 1 ≤ m j ∧ m j ≤ (lhsSet G).card * gnf2PumpConst G) ∧
        ∀ I : Finset (Fin K), ∃ tI : GNF2Tree G A,
          tI.yield.length + ∑ j ∈ I, m j = t.yield.length
  | 0, _, t, _ =>
      ⟨Fin.elim0, fun j => j.elim0, fun _ => ⟨t, by simp⟩⟩
  | K + 1, _, t, hht => by
      let N := (lhsSet G).card
      have hd_lt : N + 1 < t.height := by
        have h1 : 1 * (N + 1) ≤ (K + 1) * (N + 1) := Nat.mul_le_mul_right _ (by omega)
        have h2 : (K + 1) * (N + 1) < t.height := hht
        omega
      obtain ⟨B, c₀, rest, hc₀d, hplug₀, hrestHt⟩ := gnf2Tree_split_deepest (N + 1) t hd_lt
      obtain ⟨c₀', m₀, hm₀1, hm₀2, hc₀eq⟩ := gnf2Ctx_shorten hN c₀ hc₀d
      have hrestGt : K * (N + 1) < rest.height := by
        rw [hrestHt]
        have h1 : (K + 1) * (N + 1) = K * (N + 1) + (N + 1) := by rw [Nat.add_mul, Nat.one_mul]
        have h2 : (K + 1) * (N + 1) < t.height := hht
        omega
      obtain ⟨mRest, hmRestBnd, hRestSub⟩ := gnf2Tree_shorten_disjoint hN K rest hrestGt
      let m : Fin (K + 1) → ℕ := Fin.cons m₀ mRest
      refine ⟨m, ?_, ?_⟩
      · intro j
        refine Fin.cases ?_ ?_ j
        · exact ⟨hm₀1, hm₀2⟩
        · intro j'; exact hmRestBnd j'
      · intro I
        let I' : Finset (Fin K) := Finset.univ.filter (fun j => j.succ ∈ I)
        obtain ⟨tRest, htRest⟩ := hRestSub I'
        have hmap_eq : I'.map ⟨Fin.succ, Fin.succ_injective K⟩ = I.erase 0 := by
          ext x
          refine Fin.cases ?_ ?_ x
          · simp
          · intro j
            simp [I']
        have hsum_erase : ∑ j ∈ I.erase 0, m j = ∑ j ∈ I', mRest j := by
          rw [← hmap_eq, Finset.sum_map]
          apply Finset.sum_congr rfl
          intro j _
          rfl
        by_cases h0 : (0 : Fin (K + 1)) ∈ I
        · refine ⟨c₀'.plug tRest, ?_⟩
          have hsumI : ∑ j ∈ I, m j = m₀ + ∑ j ∈ I', mRest j := by
            rw [← hsum_erase]
            simpa [m] using (Finset.add_sum_erase I m h0).symm
          rw [hsumI, GNF2Ctx.plug_yield_length, ← hplug₀, GNF2Ctx.plug_yield_length]
          omega
        · refine ⟨c₀.plug tRest, ?_⟩
          have hsumI : ∑ j ∈ I, m j = ∑ j ∈ I', mRest j := by
            rw [← hsum_erase, Finset.erase_eq_of_notMem h0]
          rw [hsumI, GNF2Ctx.plug_yield_length, ← hplug₀, GNF2Ctx.plug_yield_length]
          omega

/-- **Uniform `M!`-Shortening via Pigeonhole on Disjoint Segments:**
Setting `M = (lhsSet G).card * gnf2PumpConst G`, if `t : GNF2Tree G A` has
`(M * M!) * ((lhsSet G).card + 1) < t.height`, then there exists `t' : GNF2Tree G A` with
`t'.yield.length + M! = t.yield.length`. -/
theorem gnf2Tree_shorten_factorial [DecidableEq NT] {G : GreibCFG NT T}
    (hN : 1 ≤ (lhsSet G).card) {A : NT} (t : GNF2Tree G A)
    (hht : ((lhsSet G).card * gnf2PumpConst G) * ((lhsSet G).card * gnf2PumpConst G).factorial *
      ((lhsSet G).card + 1) < t.height) :
    ∃ t' : GNF2Tree G A,
      t'.yield.length + ((lhsSet G).card * gnf2PumpConst G).factorial = t.yield.length := by
  let M := (lhsSet G).card * gnf2PumpConst G
  have hMpos : 1 ≤ M := by
    have := four_le_gnf2PumpConst G
    exact Nat.mul_pos hN (by omega)
  let K := M * M.factorial
  obtain ⟨m, hmBnd, hSub⟩ := gnf2Tree_shorten_disjoint hN K t hht
  -- Partition `Fin K` by bucket `m j - 1 ∈ Fin M`; some bucket has size `≥ M!`.
  let bucket : Fin M → Finset (Fin K) := fun b =>
    Finset.univ.filter (fun j => m j = b.val + 1)
  have hsum : ∑ b : Fin M, (bucket b).card = K := by
    have hunion : (Finset.univ : Finset (Fin K)) =
        Finset.univ.biUnion bucket := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_biUnion, true_and, bucket, Finset.mem_filter,
        true_iff]
      obtain ⟨h1, h2⟩ := hmBnd j
      have h2' : m j ≤ M := h2
      refine ⟨⟨m j - 1, by omega⟩, ?_⟩
      dsimp only
      omega
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin M)) : Set (Fin M)) bucket := by
      intro b₁ _ b₂ _ hne
      exact Finset.disjoint_left.mpr fun j hj₁ hj₂ => by
        simp only [bucket, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
        exact hne (Fin.ext (by omega))
    calc
      ∑ b : Fin M, (bucket b).card = (Finset.univ.biUnion bucket).card :=
        (Finset.card_biUnion hdisj).symm
      _ = (Finset.univ : Finset (Fin K)).card := by rw [← hunion]
      _ = K := by simp
  have hex_big : ∃ b : Fin M, M.factorial ≤ (bucket b).card := by
    by_contra hno
    push Not at hno
    have hsum_le : ∀ s : Finset (Fin M),
        ∑ b ∈ s, (bucket b).card ≤ ∑ _b ∈ s, (M.factorial - 1) := by
      intro s
      refine Finset.induction_on s (by simp) fun a s ha ih => ?_
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact Nat.add_le_add (Nat.le_sub_one_of_lt (hno a)) ih
    have hle_sum : ∑ b : Fin M, (bucket b).card ≤ ∑ _b : Fin M, (M.factorial - 1) :=
      hsum_le Finset.univ
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle_sum
    have hMf_pos : 1 ≤ M.factorial := Nat.factorial_pos M
    have hmul_lt : M * (M.factorial - 1) < M * M.factorial :=
      Nat.mul_lt_mul_of_pos_left (by omega) hMpos
    rw [hsum] at hle_sum
    change M * M.factorial ≤ M * (M.factorial - 1) at hle_sum
    omega
  obtain ⟨b, hbCard⟩ := hex_big
  let val := b.val + 1
  have hvalPos : 1 ≤ val := by omega
  have hvalLe : val ≤ M := b.isLt
  let r := M.factorial / val
  have hrLe : r ≤ (bucket b).card := le_trans (Nat.div_le_self _ _) hbCard
  obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq hrLe
  obtain ⟨t', ht'⟩ := hSub I
  have hsumI : ∑ j ∈ I, m j = M.factorial := by
    have hall : ∀ j ∈ I, m j = val := fun j hj =>
      (Finset.mem_filter.mp (hIsub hj)).2
    rw [Finset.sum_congr rfl hall, Finset.sum_const, nsmul_eq_mul, hIcard]
    rw [Nat.mul_comm]
    exact Nat.mul_div_cancel' (Nat.dvd_factorial hvalPos hvalLe)
  exact ⟨t', by rwa [hsumI] at ht'⟩

/-- Leftmost prefix factorization in an `IsGNF2` grammar: after emitting prefix `u` from a
nonterminal list `β`, the remaining nonterminal list `γ` has length `≤ β.length + u.length`,
derives `v`, and is substitutable for any `v'` derived from `γ`. -/
theorem gnf2_prefix_factor {G : GreibCFG NT T} (hgnf2 : IsGNF2 G) :
    ∀ (u : List T) (β : List NT) (v : List T),
      Yields G (β.map Sym.nt) (u ++ v) →
      ∃ γ : List NT,
        γ.length ≤ β.length + u.length ∧
        Yields G (γ.map Sym.nt) v ∧
        ∀ v' : List T, Yields G (γ.map Sym.nt) v' → Yields G (β.map Sym.nt) (u ++ v')
  | [], β, v, hy => ⟨β, by simp, hy, fun _ h => h⟩
  | a :: u, β, v, hy => by
      cases β with
      | nil =>
          obtain ⟨k, hk⟩ := hy
          rcases yieldsN_nil_iff.mp hk with ⟨_, hnil⟩
          cases hnil
      | cons A β' =>
          obtain ⟨k, hk⟩ := hy
          rw [List.map_cons] at hk
          obtain ⟨r, k₁, k₂, w₁, w₂, hr, hlhs, _, hEq, h₁, h₂⟩ := yieldsN_cons_nt_iff.mp hk
          obtain ⟨a', α, hrhs, hαlen⟩ := hgnf2 r hr
          rw [hrhs] at h₁
          cases h₁ with
          | @cons_tm _ _ _ w₁' hrest =>
              have haeq : a = a' := (List.cons.inj hEq).1
              have htail : u ++ v = w₁' ++ w₂ := (List.cons.inj hEq).2
              subst haeq
              have hcomb : Yields G ((α ++ β').map Sym.nt) (u ++ v) := by
                rw [List.map_append, htail]
                exact ⟨k₁ + k₂, hrest.append h₂⟩
              obtain ⟨γ, hγlen, hγv, hγsub⟩ := gnf2_prefix_factor hgnf2 u (α ++ β') v hcomb
              refine ⟨γ, ?_, hγv, fun v' hv' => ?_⟩
              · simp only [List.length_append, List.length_cons] at hγlen ⊢
                omega
              · obtain ⟨k', hk'⟩ := hγsub v' hv'
                rw [List.map_append] at hk'
                obtain ⟨ka, kb, wa, wb, _, hweq, hα', hβ'⟩ := yieldsN_append_iff.mp hk'
                have hA : YieldsN G (ka + kb + 1) (Sym.nt r.lhs :: β'.map Sym.nt)
                    ((a :: wa) ++ wb) :=
                  .cons_nt hr (by rw [hrhs]; exact .cons_tm a hα') hβ'
                rw [hlhs] at hA
                refine ⟨ka + kb + 1, ?_⟩
                simpa [List.cons_append, hweq] using hA

/-- Pigeonhole over a nonterminal list derivation: if `Yields G (γ.map Sym.nt) v` with
`γ ≠ []`, some factor `γ = γ₁ ++ [A] ++ γ₂` splits `v = v₁ ++ x ++ v₂` with
`Yields G [Sym.nt A] x`, `γ.length * x.length ≥ v.length`, and substitutability of `x`. -/
theorem yields_nt_list_pigeonhole {G : GreibCFG NT T} :
    ∀ (γ : List NT) (v : List T), Yields G (γ.map Sym.nt) v → γ ≠ [] →
      ∃ (A : NT) (v₁ x v₂ : List T),
        v = v₁ ++ x ++ v₂ ∧
        Yields G [Sym.nt A] x ∧
        v.length ≤ γ.length * x.length ∧
        ∀ x' : List T, Yields G [Sym.nt A] x' → Yields G (γ.map Sym.nt) (v₁ ++ x' ++ v₂)
  | [], _, _, hne => absurd rfl hne
  | [A], v, hy, _ =>
      ⟨A, [], v, [], by simp, hy, by simp, fun x' hx' => by simpa using hx'⟩
  | A :: B :: γ', v, hy, _ => by
      have hsplit : ((A :: B :: γ').map (Sym.nt (T := T))) =
          [Sym.nt A] ++ (B :: γ').map Sym.nt := rfl
      obtain ⟨k, hk⟩ := hy
      rw [hsplit] at hk
      obtain ⟨k₁, k₂, w₁, w₂, _, rfl, h₁, h₂⟩ := yieldsN_append_iff.mp hk
      obtain ⟨C, u₁, x, u₂, hw₂, hCx, hlenC, hsubC⟩ :=
        yields_nt_list_pigeonhole (B :: γ') w₂ ⟨k₂, h₂⟩ (List.cons_ne_nil _ _)
      by_cases hcmp : x.length ≤ w₁.length
      · refine ⟨A, [], w₁, w₂, by simp, ⟨k₁, h₁⟩, ?_, fun x' hx' => ?_⟩
        · have hmul : (B :: γ').length * x.length ≤ (B :: γ').length * w₁.length :=
            Nat.mul_le_mul_left _ hcmp
          simp only [List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul] at hlenC hmul ⊢
          omega
        · exact by simpa [hsplit] using Yields.append hx' ⟨k₂, h₂⟩
      · refine ⟨C, w₁ ++ u₁, x, u₂, by rw [hw₂]; simp [List.append_assoc], hCx, ?_,
          fun x' hx' => ?_⟩
        · simp only [List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul] at hlenC ⊢
          omega
        · have hrest := hsubC x' hx'
          simpa [hsplit, List.append_assoc] using Yields.append ⟨k₁, h₁⟩ hrest

/-- **Lemma 7 (GJL18, anchored on `toGNF2` with `[GJL18-E2..E4]` repaired):**
Let `L` be a context-free language and `f : ℕ → ℕ` be monotonic with `∀ n, 1 ≤ f n` and
`IsLittleO f`. Then there exist constants `n₀` and `c > 0` such that for every `n ≥ n₀`:
- `f n + c ≤ n`, and
- for every `u, v` with `u ++ v ∈ L`, `(u ++ v).length = n`, `u.length = f n`, there exist
  `v', v''` with `v'.length + c = v.length`, `v''.length = v.length + c`, and
  `u ++ v' ∈ L`, `u ++ v'' ∈ L`. -/
theorem gjl18_lemma7_prefix_preserving_pump {α : Type} [DecidableEq α]
    {L : Language α} (hL : IsCFL L) {f : ℕ → ℕ}
    (hmono : Monotone f) (hpos : ∀ n, 1 ≤ f n) (ho : IsLittleO f) :
    ∃ (n₀ c : ℕ), 0 < c ∧ ∀ n ≥ n₀,
      f n + c ≤ n ∧
      ∀ u v : List α, u ++ v ∈ L → (u ++ v).length = n → u.length = f n →
        (∃ v' : List α, v'.length + c = v.length ∧ u ++ v' ∈ L) ∧
        (∃ v'' : List α, v''.length = v.length + c ∧ u ++ v'' ∈ L) := by
  obtain ⟨N0, _, hDecN0, G0, rfl⟩ := hL
  let G := toGNF2 (cs63ToGreib G0)
  have hgnf2 : IsGNF2 G := greib65_toGNF2_isGNF2 _
  have hlangG : lang G = G0.lang \ {[]} := by
    rw [greib65_toGNF2_lang_eq, cs63ToGreib_lang]; rfl
  let N := (lhsSet G).card
  let c₁ := gnf2PumpConst G
  let c := c₁.factorial
  have hc_pos : 0 < c := Nat.factorial_pos c₁
  let M := max 1 N * c₁
  let H := M * M.factorial * (N + 1) + 1
  let B := max c₁ (2 ^ H)
  -- Choose `n₀ ≥ 1` so that for `n ≥ n₀`: `f n + c ≤ n` and `n - f n ≥ 2 * f n * B`.
  obtain ⟨N1, hN1⟩ := ho (2 * B + 2) (by omega)
  obtain ⟨N2, hN2⟩ := ho 2 (by omega)
  let n₀ := max (max N1 N2) (max (2 * c) 1)
  have hge_x : ∀ n ≥ n₀, 2 * f n * B ≤ n - f n := by
    intro n hn
    have h1 := hN1 n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn)
    have hmul : (2 * B + 2) * f n = 2 * f n * B + 2 * f n := by ring
    omega
  have hfc : ∀ n ≥ n₀, f n + c ≤ n := by
    intro n hn
    have h2 := hN2 n (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn)
    have h2c : 2 * c ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    omega
  -- Helper: extract a derivation tree `t` inside `v` of yield length `≥ B`.
  have hextract : ∀ n ≥ n₀, ∀ u v : List α,
      u ++ v ∈ G0.lang → (u ++ v).length = n → u.length = f n →
      ∃ (A : _) (v₁ x v₂ : List α) (t : GNF2Tree G A),
        v = v₁ ++ x ++ v₂ ∧ t.yield = x ∧ B ≤ x.length ∧
        (∀ t' : GNF2Tree G A, u ++ (v₁ ++ t'.yield ++ v₂) ∈ G0.lang) := by
    intro n hn u v huv hlen hu
    have hne : u ++ v ≠ [] := by
      intro hnil; rw [hnil] at hlen
      have h1 : 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
      simp at hlen; omega
    have huvG : u ++ v ∈ lang G := by rw [hlangG]; exact ⟨huv, hne⟩
    obtain ⟨γ, hγlen, hγv, hγsub⟩ :=
      gnf2_prefix_factor hgnf2 u [G.start] v (mem_lang_iff_yields.mp huvG)
    have hγle2 : γ.length ≤ 2 * f n := by
      have := hpos n; simp only [List.length_singleton] at hγlen; omega
    have hγne : γ ≠ [] := by
      intro hnil; rw [hnil] at hγv; obtain ⟨k, hk⟩ := hγv
      rcases yieldsN_nil_iff.mp hk with ⟨_, hv_nil⟩
      have h1 := hfc n hn; simp only [List.length_append, hu, hv_nil, List.length_nil] at hlen; omega
    obtain ⟨A, v₁, x, v₂, hv_eq, hAx, hvx, hsubA⟩ := yields_nt_list_pigeonhole γ v hγv hγne
    have hvlen : v.length = n - f n := by simp only [List.length_append, hu] at hlen; omega
    have hxB : B ≤ x.length := by
      have h1 := hge_x n hn
      have h2 : γ.length * x.length ≤ (2 * f n) * x.length := Nat.mul_le_mul_right _ hγle2
      exact Nat.le_of_mul_le_mul_left (by omega : (2 * f n) * B ≤ (2 * f n) * x.length)
        (by have := hpos n; omega)
    obtain ⟨kA, hkA⟩ := hAx
    obtain ⟨t, ht⟩ := yieldsN_to_gnf2Tree hgnf2 kA hkA
    exact ⟨A, v₁, x, v₂, t, hv_eq, ht, hxB, fun t' => by
      have h := mem_lang_iff_yields.mpr (hγsub _ (hsubA t'.yield t'.toYields))
      rw [hlangG] at h; exact h.1⟩
  have hpumpUp : ∀ n ≥ n₀, ∀ u v : List α,
      u ++ v ∈ G0.lang → (u ++ v).length = n → u.length = f n →
      ∃ v'' : List α, v''.length = v.length + c ∧ u ++ v'' ∈ G0.lang := by
    intro n hn u v huv hlen hu
    obtain ⟨A, v₁, x, v₂, t, hv_eq, ht, hxB, hsub⟩ := hextract n hn u v huv hlen hu
    obtain ⟨_, ⟨tUp, htUp⟩⟩ := gnf2Tree_pump t (by rw [ht]; exact le_trans (le_max_left _ _) hxB)
    refine ⟨v₁ ++ tUp.yield ++ v₂, ?_, hsub tUp⟩
    rw [hv_eq]; simp only [List.length_append, htUp, ht]
    change v₁.length + (x.length + c) + v₂.length = v₁.length + x.length + v₂.length + c; omega
  have hpumpDownM : ∀ n ≥ n₀, ∀ u v : List α,
      u ++ v ∈ G0.lang → (u ++ v).length = n → u.length = f n →
      ∃ v' : List α, v'.length + M.factorial = v.length ∧ u ++ v' ∈ G0.lang := by
    intro n hn u v huv hlen hu
    obtain ⟨A, v₁, x, v₂, t, hv_eq, ht, hxB, hsub⟩ := hextract n hn u v huv hlen hu
    have hN1_pos : 1 ≤ N := Finset.one_le_card.mpr ⟨A, t.root_mem_lhsSet⟩
    have hMeq : M = N * c₁ := by simp [M, max_eq_right hN1_pos]
    have hhtGt : M * M.factorial * (N + 1) < t.height := by
      by_contra hle; push Not at hle
      have h1 := t.yield_length_le_two_pow_height
      have h2 : 2 ^ t.height ≤ 2 ^ (H - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have h3 : 2 ^ H ≤ t.yield.length := by rw [ht]; exact le_trans (le_max_right _ _) hxB
      have h4 : 2 ^ (H - 1) < 2 ^ H := Nat.pow_lt_pow_right (by omega) (by omega)
      omega
    have hhtGt' : (N * c₁) * (N * c₁).factorial * (N + 1) < t.height := by rw [← hMeq]; exact hhtGt
    obtain ⟨t', ht'⟩ := gnf2Tree_shorten_factorial hN1_pos t hhtGt'
    rw [← hMeq] at ht'
    refine ⟨v₁ ++ t'.yield ++ v₂, ?_, hsub t'⟩
    rw [hv_eq]; simp only [List.length_append]; rw [ht] at ht'; omega
  -- Assemble Lemma 7: pump up `(M!/c - 1)` times (preserving prefix `u` by monotonicity of `f`),
  -- then pump down by `M!` (preserving `u` again by monotonicity of `f`).
  refine ⟨n₀, c, hc_pos, fun n hn => ⟨hfc n hn, fun u v huv hlen hu => ?_⟩⟩
  refine ⟨?_, hpumpUp n hn u v huv hlen hu⟩
  have hc1LeM : c₁ ≤ M := by
    have : 1 ≤ max 1 N := le_max_left _ _
    calc c₁ = 1 * c₁ := (Nat.one_mul c₁).symm
      _ ≤ max 1 N * c₁ := Nat.mul_le_mul_right c₁ this
  have hdvd : c ∣ M.factorial := Nat.factorial_dvd_factorial hc1LeM
  let q := M.factorial / c
  have hqmul : q * c = M.factorial := by rw [Nat.mul_comm]; exact Nat.mul_div_cancel' hdvd
  have hqPos : 1 ≤ q := by
    have hMf : 0 < M.factorial := Nat.factorial_pos M
    by_contra h0
    have hq0 : q = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h0)
    rw [hq0, Nat.zero_mul] at hqmul
    omega
  -- Iterate pump-up `t` times preserving prefix `u`.
  have hiterUp : ∀ t : ℕ, ∃ z : List α, z.length = v.length + t * c ∧ u ++ z ∈ G0.lang := by
    intro t; induction t with
    | zero => exact ⟨v, by simp, huv⟩
    | succ t ih =>
        obtain ⟨z, hzlen, huz⟩ := ih
        let n' := (u ++ z).length
        have hn' : n ≤ n' := by
          simp only [n', List.length_append, hu, hzlen]; simp only [List.length_append, hu] at hlen; omega
        have hfn_le : f n ≤ f n' := hmono hn'
        have hfn'_le : f n' ≤ n' := le_trans (Nat.le_add_right _ c) (hfc n' (le_trans hn hn'))
        let z₁ := z.take (f n' - f n); let z₂ := z.drop (f n' - f n)
        have hzsplit : z = z₁ ++ z₂ := (List.take_append_drop _ _).symm
        have hn'_eq : n' = f n + z.length := by simp [n', hu]
        have huz1 : (u ++ z₁).length = f n' := by simp only [List.length_append, hu, z₁, List.length_take]; omega
        obtain ⟨z₂'', hz₂'', huz''⟩ := hpumpUp n' (le_trans hn hn') (u ++ z₁) z₂
          (by rwa [List.append_assoc, ← hzsplit]) (by rw [List.append_assoc, ← hzsplit]) huz1
        refine ⟨z₁ ++ z₂'', ?_, by rwa [← List.append_assoc]⟩
        have hz_sum : z₁.length + z₂.length = z.length := by rw [← List.length_append, ← hzsplit]
        simp only [List.length_append, hz₂'', Nat.add_mul, Nat.one_mul]; omega
  obtain ⟨z, hzlen, huz⟩ := hiterUp (q - 1)
  let n' := (u ++ z).length
  have hn'_eq : n' = f n + z.length := by simp [n', hu]
  have hn' : n ≤ n' := by
    simp only [n', List.length_append, hu, hzlen]; simp only [List.length_append, hu] at hlen; omega
  have hfn_le : f n ≤ f n' := hmono hn'
  have hfn'_le : f n' ≤ n' := le_trans (Nat.le_add_right _ c) (hfc n' (le_trans hn hn'))
  let z₁ := z.take (f n' - f n); let z₂ := z.drop (f n' - f n)
  have hzsplit : z = z₁ ++ z₂ := (List.take_append_drop _ _).symm
  have huz1 : (u ++ z₁).length = f n' := by simp only [List.length_append, hu, z₁, List.length_take]; omega
  obtain ⟨z₂', hz₂', huz'⟩ := hpumpDownM n' (le_trans hn hn') (u ++ z₁) z₂
    (by rwa [List.append_assoc, ← hzsplit]) (by rw [List.append_assoc, ← hzsplit]) huz1
  refine ⟨z₁ ++ z₂', ?_, by rwa [← List.append_assoc]⟩
  have hz_sum : z₁.length + z₂.length = z.length := by rw [← List.length_append, ← hzsplit]
  have hqc : (q - 1) * c + c = M.factorial := by
    rw [← hqmul]; conv_rhs => rw [show q = (q - 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
  simp only [List.length_append]; omega

end Lemma7

/-! ## Section 4: `Lemma 8`, Parikh Length-Language Regularity, and `Theorem 4` -/

section Lemma8AndTheorem4

variable {α : Type}

/-- **Lemma 8 (GJL18):** If a context-free language `L` is `f`-prefix definable for some
`f ∈ o(n)`, there exists a constant `p` such that for every word `u` of length `p` and all words
`v, w` with `|v| = |w|`, `u ++ v ∈ L ↔ u ++ w ∈ L`. -/
theorem gjl18_lemma8_prefix_indistinguishable [DecidableEq α]
    {L : Language α} (hL : IsCFL L) {f : ℕ → ℕ} (ho : IsLittleO f)
    (hdef : IsPrefixDefinable f L) :
    ∃ p : ℕ, ∀ u v w : List α, u.length = p → v.length = w.length →
      (u ++ v ∈ L ↔ u ++ w ∈ L) := by
  obtain ⟨g, hmono, hplat, hfg, hgo⟩ := gjl18_lemma6_plateau_majorant ho
  have hdef_g : IsPrefixDefinable g L := hdef.mono hfg
  let f' : ℕ → ℕ := fun n => g n + 1
  have hf'_mono : Monotone f' := fun _ _ h => Nat.add_le_add_right (hmono h) 1
  have hf'_pos : ∀ n, 1 ≤ f' n := fun n => Nat.succ_le_succ (Nat.zero_le (g n))
  have hf'_o : IsLittleO f' := by
    intro c hc
    obtain ⟨N, hN⟩ := hgo (2 * c) (by omega)
    refine ⟨max N (2 * c), fun n hn => ?_⟩
    have h1 := hN n (le_trans (le_max_left _ _) hn)
    have h2 : 2 * c ≤ n := le_trans (le_max_right _ _) hn
    change c * (g n + 1) ≤ n
    have hmul : 2 * (c * (g n + 1)) = (2 * c) * g n + 2 * c := by ring
    omega
  obtain ⟨n₀, c, hc_pos, hlem7⟩ := gjl18_lemma7_prefix_preserving_pump hL hf'_mono hf'_pos hf'_o
  obtain ⟨m₁, hm₁⟩ := hplat c hc_pos
  let m := max (n₀ + c + 1) (m₁ + c)
  have hm_n0 : n₀ + c + 1 ≤ m := le_max_left _ _
  have hm_m1 : m₁ + c ≤ m := le_max_right _ _
  refine ⟨g m, ?_⟩
  have hmain : ∀ len : ℕ, ∀ u v w : List α,
      u.length = g m → v.length = len → w.length = len → (u ++ v ∈ L → u ++ w ∈ L) := by
    intro len; induction len using Nat.strong_induction_on with
    | h len ih =>
        intro u v w hu hv hw huv
        let n := (u ++ v).length
        have hnw : (u ++ w).length = n := by simp [n, hv, hw]
        by_cases hnm : n ≤ m
        · have hgn_le : g n ≤ u.length := by rw [hu]; exact hmono hnm
          have hsplit : u = u.take (g n) ++ u.drop (g n) := (List.take_append_drop _ _).symm
          have h1 : u ++ v = u.take (g n) ++ (u.drop (g n) ++ v) := by rw [← List.append_assoc, ← hsplit]
          have h2 : u ++ w = u.take (g n) ++ (u.drop (g n) ++ w) := by rw [← List.append_assoc, ← hsplit]
          rw [h1] at huv; rw [h2]
          exact (hdef_g n (u.take (g n)) (u.drop (g n) ++ v) (u.drop (g n) ++ w)
            (by rw [← h1]) (by rw [← h2]; exact hnw) (by simp [hgn_le])).mp huv
        · push Not at hnm
          have hgn_ge : u.length ≤ g n := by rw [hu]; exact hmono (Nat.le_of_lt hnm)
          have hn_ge_n0 : n₀ ≤ n := by omega
          have h7n := hlem7 n hn_ge_n0
          have hgap : g n + 1 + c ≤ n := h7n.1
          let d := f' n - u.length
          have hd_eq : d = g n + 1 - u.length := rfl
          have hd_le : d ≤ v.length := by (have : u.length + v.length = n := by simp [n]); omega
          let v₁a := v.take d; let v₂ := v.drop d
          have hv_split : v = v₁a ++ v₂ := (List.take_append_drop _ _).symm
          have huv1a : (u ++ v₁a).length = f' n := by
            simp only [List.length_append, v₁a, List.length_take]
            change u.length + min d v.length = g n + 1; omega
          obtain ⟨⟨v₂', hv₂'_len, huv'⟩, _⟩ := h7n.2 (u ++ v₁a) v₂
            (by rwa [List.append_assoc, ← hv_split]) (by rw [List.append_assoc, ← hv_split]) huv1a
          let w₁b := w.take d; let w₂ := w.drop d
          have hw_split : w = w₁b ++ w₂ := (List.take_append_drop _ _).symm
          have hw2_len : w₂.length = v₂.length := by simp [w₂, v₂, hv, hw]
          have hc_le_v2 : c ≤ v₂.length := by
            have : (u ++ v₁a).length + v₂.length = n := by
              rw [← List.length_append, List.append_assoc, ← hv_split]
            change (u ++ v₁a).length = g n + 1 at huv1a; omega
          let w₂' := w₂.take (w₂.length - c)
          have hw2'_len : w₂'.length = v₂'.length := by simp only [w₂', List.length_take]; omega
          have hshorter_len : (v₁a ++ v₂').length = len - c := by
            have hv1a_len : v₁a.length = d := by simp [v₁a, hd_le]
            have hv_sum : v₁a.length + v₂.length = len := by rw [← List.length_append, ← hv_split, hv]
            simp only [List.length_append]; omega
          have hw_shorter_len : (w₁b ++ w₂').length = len - c := by
            have hw1b_len : w₁b.length = d := by simp [w₁b, show d ≤ w.length by omega]
            have hw_sum : w₁b.length + w₂.length = len := by rw [← List.length_append, ← hw_split, hw]
            simp only [List.length_append]; omega
          have hlen_lt : len - c < len := by (have : v₂.length ≤ len := by simp [v₂, hv]); omega
          have huw'_mem : u ++ (w₁b ++ w₂') ∈ L :=
            ih (len - c) hlen_lt u (v₁a ++ v₂') (w₁b ++ w₂') hu hshorter_len hw_shorter_len
              (by rwa [← List.append_assoc])
          have hnc_len : (u ++ (w₁b ++ w₂')).length = n - c := by
            have : u.length + len = n := by simp [n, hv]
            simp only [List.length_append, hw_shorter_len]; omega
          have hnc_ge : n₀ ≤ n - c := by omega
          have hfn_nc : g n ≤ f' (n - c) := by
            have h1 := hm₁ (n - c) (by omega); rwa [show n - c + c = n by omega] at h1
          have hf'_nc_le : f' (n - c) ≤ n - c :=
            le_trans (Nat.le_add_right _ c) (hlem7 (n - c) hnc_ge).1
          let uw' := u ++ (w₁b ++ w₂')
          let p := uw'.take (f' (n - c)); let s := uw'.drop (f' (n - c))
          have hps : p ++ s = uw' := List.take_append_drop _ _
          have hp_len : p.length = f' (n - c) := List.length_take_of_le (by rw [hnc_len]; omega)
          obtain ⟨_, ⟨s'', hs'', hps''⟩⟩ := (hlem7 (n - c) hnc_ge).2 p s
            (by rwa [hps]) (by rw [hps, hnc_len]) hp_len
          have hps''_len : (p ++ s'').length = n := by
            have : p.length + s.length = n - c := by rw [← List.length_append, hps, hnc_len]
            simp only [List.length_append, hs'']; omega
          have hpref_eq : (p ++ s'').take (g n) = (u ++ w).take (g n) := by
            have h12 : (p ++ s'').take (g n) = uw'.take (g n) := by
              rw [List.take_append_of_le_length (by rw [hp_len]; exact hfn_nc)]
              simp [p, List.take_take, Nat.min_eq_left hfn_nc]
            have hw1b_len : w₁b.length = d := by simp [w₁b, show d ≤ w.length by omega]
            rw [h12]; simp only [uw', List.take_append, List.take_of_length_le hgn_ge]
            rw [show g n - u.length - w₁b.length = 0 by omega, List.take_zero, List.append_nil]
            simp only [w₁b, List.take_take, show min (g n - u.length) d = g n - u.length by omega]
          have hps''_split : p ++ s'' = (p ++ s'').take (g n) ++ (p ++ s'').drop (g n) :=
            (List.take_append_drop _ _).symm
          have huw_split : u ++ w = (u ++ w).take (g n) ++ (u ++ w).drop (g n) :=
            (List.take_append_drop _ _).symm
          rw [hps''_split, hpref_eq] at hps''; rw [huw_split]
          exact (hdef_g n ((u ++ w).take (g n)) ((p ++ s'').drop (g n)) ((u ++ w).drop (g n))
            (by rw [← hpref_eq, ← hps''_split, hps''_len]) (by rw [← huw_split, hnw])
            (by simp [hnw, show g n ≤ n by omega])).mp hps''
  intro u v w hu hvw
  exact ⟨hmain v.length u v w hu rfl hvw.symm, hmain w.length u w v hu rfl hvw⟩

/-- Every context-free length language is regular (via `Parikh66ParikhTheorem.parikh66_unary_cfl_is_regular`). -/
theorem isCFL_lengthLang_isRegular {L : Language α} (hL : IsCFL L) (hlen : IsLengthLang L) :
    L.IsRegular := by
  let toUnary : α → List (Fin 1) := fun _ => [0]
  have hUnaryCFL : IsCFL (homWord toUnary '' L) := cs63_cfl_hom_closure hL toUnary
  obtain ⟨V, hFinV, hDecV, G, hGeq⟩ := hUnaryCFL
  have hParikhReg : Language.IsRegular (cfgLanguage (cs63ToParikh G)) :=
    parikh66_unary_cfl_is_regular (cs63ToParikh G)
  rw [cs63ToParikh_lang, hGeq] at hParikhReg
  have hpull := isRegular_preimage_map (fun _ : α => (0 : Fin 1)) hParikhReg
  have heq : ({ w : List α | w.map (fun _ : α => (0 : Fin 1)) ∈ homWord toUnary '' L } :
      Language α) = L := by
    ext w
    have hhom : ∀ x : List α, homWord toUnary x = x.map (fun _ : α => (0 : Fin 1)) := by
      intro x
      induction x with
      | nil => rfl
      | cons a x ih =>
          change [0] ++ homWord toUnary x = 0 :: x.map (fun _ : α => (0 : Fin 1))
          rw [ih]
          rfl
    change w.map (fun _ : α => (0 : Fin 1)) ∈ homWord toUnary '' L ↔ w ∈ L
    constructor
    · rintro ⟨x, hxL, hxeq⟩
      rw [hhom] at hxeq
      have hlen_eq : x.length = w.length := by
        have := congrArg List.length hxeq
        simpa using this
      exact (hlen x w hlen_eq).mp hxL
    · intro hwL
      exact ⟨w, hwL, hhom w⟩
  exact heq ▸ hpull

/-- Prefix ideal `u Σ^* = { u ++ w | w ∈ Σ^* }`. -/
def prefixIdeal (u : List α) : Set (List α) :=
  { x | ∃ w : List α, x = u ++ w }

/-- Every prefix ideal `u Σ^*` is `|u|`-prefix testable. -/
theorem prefixIdeal_isPrefixTestable (u : List α) :
    IsPrefixTestable u.length (prefixIdeal u) := by
  intro x y z hz
  simp only [prefixIdeal, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, hw⟩
    have hzu : z = u := (List.append_inj hw hz).1
    subst hzu
    exact ⟨y, rfl⟩
  · rintro ⟨w, hw⟩
    have hzu : z = u := (List.append_inj hw hz).1
    subst hzu
    exact ⟨x, rfl⟩

/-- Every finite language `F ⊆ Σ^{< p}` is `p`-prefix testable. -/
theorem shortLang_isPrefixTestable (p : ℕ) {F : Set (List α)}
    (hF : ∀ w ∈ F, w.length < p) : IsPrefixTestable p F := by
  intro x y z hz
  have h1 : z ++ x ∉ F := fun h => by
    have := hF _ h; simp [hz] at this
  have h2 : z ++ y ∉ F := fun h => by
    have := hF _ h; simp [hz] at this
  exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩

/-- Shifting a regular length language by `p` (`Σ^p L_u = { w | |w| ≥ p ∧ w.drop p ∈ L_u }`)
preserves both regularity and the length-language property. -/
theorem shift_lengthLang_regular_and_length {p : ℕ} {M : Set (List α)}
    (hreg : Language.IsRegular M) (hlen : IsLengthLang M) :
    Language.IsRegular { w : List α | p ≤ w.length ∧ w.drop p ∈ M } ∧
    IsLengthLang { w : List α | p ≤ w.length ∧ w.drop p ∈ M } := by
  refine ⟨?_, ?_⟩
  · obtain ⟨Q, hFinQ, D, hD⟩ := hreg
    -- Track exact length up to `p`, then run `D` on remaining symbols.
    let S := Sum (Fin p) Q
    let stepS : S → α → S := fun s a =>
      match s with
      | Sum.inl k =>
          if hk : k.val + 1 < p then Sum.inl ⟨k.val + 1, hk⟩ else Sum.inr D.start
      | Sum.inr q => Sum.inr (D.step q a)
    let startS : S := if hp : 0 < p then Sum.inl ⟨0, hp⟩ else Sum.inr D.start
    let M' : DFA α S := {
      start := startS
      step := stepS
      accept := { s | match s with | Sum.inl _ => False | Sum.inr q => q ∈ D.accept }
    }
    have heval : ∀ (w : List α),
        M'.eval w = if hw : w.length < p then Sum.inl ⟨w.length, hw⟩
          else Sum.inr (D.eval (w.drop p)) := by
      intro w
      induction w using List.reverseRecOn with
      | nil =>
          change startS = _
          simp only [startS, List.length_nil, List.drop_nil]
          rfl
      | append_singleton w a ih =>
          have hstep : M'.eval (w ++ [a]) = M'.step (M'.eval w) a := by
            simp [DFA.eval, DFA.evalFrom_of_append]
          rw [hstep, ih]
          by_cases hw : w.length < p
          · simp only [hw, ↓reduceDIte]
            dsimp only [M', stepS]
            by_cases hw1 : w.length + 1 < p
            · have hlen1 : (w ++ [a]).length < p := by simp; omega
              simp only [hw1, hlen1, ↓reduceDIte]
              simp
            · have hlen1 : ¬ (w ++ [a]).length < p := by simp; omega
              simp only [hw1, hlen1, ↓reduceDIte]
              have heq : (w ++ [a]).length = p := by simp; omega
              have hdrop : (w ++ [a]).drop p = [] := List.drop_eq_nil_of_le (by omega)
              rw [hdrop]
              rfl
          · have hlen1 : ¬ (w ++ [a]).length < p := by simp; omega
            simp only [hw, hlen1, ↓reduceDIte]
            have hdrop : (w ++ [a]).drop p = w.drop p ++ [a] := by
              rw [List.drop_append]
              have h0 : p - w.length = 0 := by omega
              rw [h0, List.drop_zero]
            rw [hdrop]
            change Sum.inr (D.step (D.eval (w.drop p)) a) = Sum.inr (D.eval (w.drop p ++ [a]))
            simp [DFA.eval, DFA.evalFrom_of_append]
    refine ⟨S, inferInstance, M', ?_⟩
    ext w
    change M'.eval w ∈ M'.accept ↔ p ≤ w.length ∧ w.drop p ∈ M
    rw [heval w]
    split_ifs with hw
    · simp only [M', Set.mem_ofPred_eq, false_iff, not_and]
      intro hge; omega
    · simp only [M', Set.mem_ofPred_eq]
      have hge : p ≤ w.length := by omega
      rw [← hD]
      exact ⟨fun h => ⟨hge, h⟩, fun h => h.2⟩
  · intro u v huv
    simp only [Set.mem_ofPred_eq, huv]
    exact and_congr_right fun _ => hlen (u.drop p) (v.drop p) (by simp [huv])

/-- **Theorem 4 (Prefix Version, GJL18):** Every `f`-prefix definable context-free language
(`f ∈ o(n)`) is a finite Boolean combination of prefix-testable languages and regular length
languages. -/
theorem gjl18_theorem4_prefix [Fintype α] [DecidableEq α]
    {L : Language α} (hL : IsCFL L) {f : ℕ → ℕ} (ho : IsLittleO f)
    (hdef : IsPrefixDefinable f L) :
    BoolComb (fun M : Set (List α) =>
      PrefixTestable M ∨ (Language.IsRegular M ∧ IsLengthLang M)) L := by
  let Gen : Set (List α) → Prop :=
    fun M => PrefixTestable M ∨ (Language.IsRegular M ∧ IsLengthLang M)
  have hEmpty : BoolComb Gen ∅ :=
    .base (Or.inl ⟨0, fun _ _ _ _ => Iff.rfl⟩)
  obtain ⟨p, hp⟩ := gjl18_lemma8_prefix_indistinguishable hL ho hdef
  let shortL : Set (List α) := { w | w.length < p ∧ w ∈ L }
  let piece : (Fin p → α) → Set (List α) := fun v =>
    let u := List.ofFn v
    prefixIdeal u ∩ { w | p ≤ w.length ∧ w.drop p ∈ leftQuot u L }
  let Ls : Set (List α) := L
  have hDecomp : Ls =
      shortL ∪ ⋃ v ∈ (Finset.univ : Finset (Fin p → α)), piece v := by
    apply Set.ext
    intro w
    simp only [Set.mem_union, Set.mem_iUnion, shortL, Set.mem_ofPred_eq, Finset.mem_univ, true_and,
      piece, Set.mem_inter_iff, prefixIdeal, leftQuot, exists_prop]
    change w ∈ L ↔ _
    constructor
    · intro hwL
      by_cases hlt : w.length < p
      · exact Or.inl ⟨hlt, hwL⟩
      · right
        push Not at hlt
        let u := w.take p
        have hulen : u.length = p := List.length_take_of_le hlt
        refine ⟨fun i => u.get (Fin.cast hulen.symm i), ?_⟩
        have hof : List.ofFn (fun i : Fin p => u.get (Fin.cast hulen.symm i)) = u := by
          apply List.ext_getElem
          · simp [hulen]
          · intro i h1 h2; simp
        rw [hof]
        refine ⟨⟨w.drop p, (List.take_append_drop p w).symm⟩, hlt, ?_⟩
        have hww : u ++ w.drop p = w := List.take_append_drop p w
        rw [hww]
        exact hwL
    · rintro (⟨_, hwL⟩ | ⟨v, ⟨t, rfl⟩, _, hdrop⟩)
      · exact hwL
      · have hdrop_eq : (List.ofFn v ++ t).drop p = t := by simp
        rw [hdrop_eq] at hdrop
        exact hdrop
  change BoolComb Gen Ls
  rw [hDecomp]
  apply BoolComb.union
  · exact .base (Or.inl ⟨p, shortLang_isPrefixTestable p fun _ h => h.1⟩)
  · apply BoolComb.biUnion Finset.univ piece hEmpty
    intro v _
    let u := List.ofFn v
    have hulen : u.length = p := by simp [u]
    have hLu_cfl : IsCFL (leftQuot u L) := isCFL_leftQuot hL u
    have hLu_len : IsLengthLang (leftQuot u L) := fun x y hxy => hp u x y hulen hxy
    have hLu_reg : Language.IsRegular (leftQuot u L) :=
      isCFL_lengthLang_isRegular hLu_cfl hLu_len
    have hshift := shift_lengthLang_regular_and_length (p := p) hLu_reg hLu_len
    exact BoolComb.inter (.base (Or.inl ⟨u.length, prefixIdeal_isPrefixTestable u⟩))
      (.base (Or.inr hshift))

/-- `BoolComb` commutes with language reversal `revLang`. -/
theorem boolComb_rev {B₁ B₂ : Set (List α) → Prop}
    (hmap : ∀ M, B₁ M → B₂ (revLang M)) {L : Set (List α)} (h : BoolComb B₁ L) :
    BoolComb B₂ (revLang L) := by
  induction h with
  | base hb => exact .base (hmap _ hb)
  | @compl M _ ih =>
      have heq : revLang Mᶜ = (revLang M)ᶜ := by ext w; simp [revLang]
      rw [heq]; exact .compl ih
  | @union M₁ M₂ _ _ ih₁ ih₂ =>
      have heq : revLang (M₁ ∪ M₂) = revLang M₁ ∪ revLang M₂ := by
        ext w; simp [revLang]
      rw [heq]; exact .union ih₁ ih₂

/-- Regularity is preserved under language reversal (via `RS59NFA.reverseDFA`). -/
theorem isRegular_rev {L : Language α} (hL : L.IsRegular) :
    Language.IsRegular (revLang L) := by
  classical
  obtain ⟨Q, hFinQ, M, rfl⟩ := hL
  let D := RS59NFA.reverseDFA (mathlibToRS59DFA M)
  refine ⟨Finset Q, inferInstance, rs59ToMathlibDFA D, ?_⟩
  ext w
  rw [rs59ToMathlibDFA_accepts, RS59NFA.reverseDFA_accepts, mathlibToRS59DFA_accepts]
  rfl

/-- **Theorem 4 (Suffix Version, GJL18):** Every `f`-suffix definable context-free language
(`f ∈ o(n)`) is a finite Boolean combination of suffix-testable languages and regular length
languages. -/
theorem gjl18_theorem4_suffix [Fintype α] [DecidableEq α]
    {L : Language α} (hL : IsCFL L) {f : ℕ → ℕ} (ho : IsLittleO f)
    (hdef : IsSuffixDefinable f L) :
    BoolComb (fun M : Set (List α) =>
      SuffixTestable M ∨ (Language.IsRegular M ∧ IsLengthLang M)) L := by
  have hrev_cfl : IsCFL (revLang L) := isCFL_rev hL
  have hrev_def : IsPrefixDefinable f (revLang L) :=
    (isSuffixDefinable_iff_prefix_rev f L).mp hdef
  have hbc := gjl18_theorem4_prefix hrev_cfl ho hrev_def
  have hrev2 := boolComb_rev (B₂ := fun M =>
      SuffixTestable M ∨ (Language.IsRegular M ∧ IsLengthLang M)) (fun M hM => by
    rcases hM with ⟨k, hk⟩ | ⟨hreg, hlen⟩
    · exact Or.inl ⟨k, (isSuffixTestable_iff_prefix_rev k (revLang M)).mpr
        (by simpa using hk)⟩
    · exact Or.inr ⟨isRegular_rev hreg, isLengthLang_rev hlen⟩) hbc
  have hrr : revLang (revLang (L : Set (List α))) = (L : Set (List α)) :=
    revLang_revLang (L : Set (List α))
  exact hrr ▸ hrev2

end Lemma8AndTheorem4

/-! ## Section 5: Sub-Logarithmic Gap `Theorem 2` and Sharpness Witness -/

section Theorem2AndSharpness

variable {α : Type}

/-- Every `k`-suffix testable language over a finite alphabet is regular. -/
theorem isRegular_of_isSuffixTestable [Fintype α] [DecidableEq α] {k : ℕ} {L : Set (List α)}
    (h : IsSuffixTestable k L) : Language.IsRegular L := by
  classical
  -- Store the suffix of length `min |w| k` (bounded word of length `≤ k`).
  let S := { w : List α // w.length ≤ k }
  let stepS : S → α → S := fun s a =>
    let w' := s.1 ++ [a]
    if hw : w'.length ≤ k then ⟨w', hw⟩
    else ⟨w'.drop (w'.length - k), by simp; omega⟩
  let D : RS59DFA S α := {
    start := ⟨[], Nat.zero_le k⟩
    step := stepS
    accept := fun s => @decide (s.1 ∈ L) (Classical.propDecidable _)
  }
  have heval : ∀ w : List α, (D.eval w).1 =
      if w.length ≤ k then w else w.drop (w.length - k) := by
    intro w
    induction w using List.reverseRecOn with
    | nil => simp [RS59DFA.eval, D]
    | append_singleton w a ih =>
        have hstep : D.eval (w ++ [a]) = stepS (D.eval w) a := by
          simp [RS59DFA.eval, D]
        have hstepVal : ∀ s : S, (stepS s a).1 =
            if (s.1 ++ [a]).length ≤ k then s.1 ++ [a]
            else (s.1 ++ [a]).drop ((s.1 ++ [a]).length - k) := by
          intro s
          dsimp only [stepS]
          split_ifs <;> rfl
        rw [hstep, hstepVal]
        by_cases hwk : w.length ≤ k
        · rw [ite_eq_left_iff.mpr (fun hc => absurd hwk hc)] at ih
          rw [ih]
        · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hwk)] at ih
          rw [ih]
          have hlen_drop : (w.drop (w.length - k) ++ [a]).length = k + 1 := by simp; omega
          have hnot : ¬ (w.drop (w.length - k) ++ [a]).length ≤ k := by omega
          have hnot2 : ¬ (w ++ [a]).length ≤ k := by simp; omega
          rw [ite_eq_right_iff.mpr (fun hc => absurd hc hnot),
            ite_eq_right_iff.mpr (fun hc => absurd hc hnot2)]
          by_cases hk0 : k = 0
          · subst hk0
            simp
          · simp only [hlen_drop, Nat.add_sub_cancel_left]
            rw [List.drop_append, List.drop_append, List.drop_drop]
            have h1 : 1 - (w.drop (w.length - k)).length = 0 := by simp; omega
            have h2 : (w ++ [a]).length - k - w.length = 0 := by simp; omega
            have h3 : w.length - k + 1 = (w ++ [a]).length - k := by simp; omega
            rw [h1, h2, h3, List.drop_zero]
  -- `S` is finite because `BoundedWord α k` surjects onto `S`.
  let surj : BoundedWord α k → S := fun bw => ⟨bw.toList, bw.toList_length_le⟩
  have hsurj : Function.Surjective surj := by
    intro ⟨w, hw⟩
    refine ⟨⟨⟨w.length, by omega⟩, fun i => w.get i⟩, ?_⟩
    apply Subtype.ext
    apply List.ext_getElem <;> simp [surj, BoundedWord.toList]
  let hFinS : Fintype S := Fintype.ofSurjective surj hsurj
  refine ⟨S, hFinS, rs59ToMathlibDFA D, ?_⟩
  ext w
  rw [rs59ToMathlibDFA_accepts]
  unfold RS59DFA.accepts
  change (@decide ((D.eval w).1 ∈ L) (Classical.propDecidable _)) = true ↔ w ∈ L
  rw [decide_eq_true_iff, heval w]
  by_cases hwk : w.length ≤ k
  · rw [ite_eq_left_iff.mpr (fun hc => absurd hwk hc)]
  · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hwk)]
    have hsplit : w = w.take (w.length - k) ++ w.drop (w.length - k) :=
      (List.take_append_drop _ _).symm
    have hlen : (w.drop (w.length - k)).length = k := by simp; omega
    conv_rhs => rw [hsplit]
    exact h [] (w.take (w.length - k)) (w.drop (w.length - k)) hlen

/-- Every `k`-suffix testable language has uniformly bounded `fixedMinStates ≤ |α|^k`. -/
theorem fixedMinStates_le_of_isSuffixTestable [Fintype α] (a₀ : α) {k : ℕ} {L : Set (List α)}
    (hst : IsSuffixTestable k L) (n : ℕ) :
    fixedMinStates a₀ L n ≤ Fintype.card α ^ k := by
  have hpos : 1 ≤ Fintype.card α := Fintype.card_pos_iff.mpr ⟨a₀⟩
  by_cases hnk : n ≤ k
  · exact le_trans (fixedMinStates_le_card_pow a₀ L n) (Nat.pow_le_pow_right hpos hnk)
  · push Not at hnk
    -- When `k < n`, membership of `lastN a₀ n (w ++ z)` in `L` depends only on its
    -- length-`k` suffix `lastN a₀ k (w ++ z) = lastN a₀ k (lastN a₀ k w ++ z)`.
    let f : (Fin k → α) → FixedMNQuot a₀ L n := fun v =>
      Quotient.mk (fixedMNSetoid a₀ L n) (List.ofFn v)
    have hsurj : Function.Surjective f := by
      intro q
      induction q using Quotient.inductionOn with
      | h w =>
          let u := lastN a₀ k w
          have hu : u.length = k := lastN_length a₀ k w
          refine ⟨fun i => u.get (Fin.cast hu.symm i), ?_⟩
          have hof : List.ofFn (fun i : Fin k => u.get (Fin.cast hu.symm i)) = u := by
            apply List.ext_getElem
            · simp [hu]
            · intro i h1 h2; simp
          change Quotient.mk (fixedMNSetoid a₀ L n) _ = _
          rw [hof]
          apply Quotient.sound
          intro z
          change lastN a₀ n (u ++ z) ∈ L ↔ lastN a₀ n (w ++ z) ∈ L
          have hdrop_eq : ∀ x : List α,
              (lastN a₀ n x).drop (n - k) = lastN a₀ k x := by
            intro x
            by_cases hxn : n ≤ x.length
            · unfold lastN
              rw [ite_eq_left_iff.mpr (fun hc => absurd hxn hc),
                ite_eq_left_iff.mpr (fun hc => absurd (by omega : k ≤ x.length) hc),
                List.drop_drop]
              congr 1; omega
            · push Not at hxn
              by_cases hxk : k ≤ x.length
              · unfold lastN
                rw [ite_eq_right_iff.mpr (fun hc => absurd hc (not_le.mpr hxn)),
                  ite_eq_left_iff.mpr (fun hc => absurd hxk hc), List.drop_append]
                have hrep : (List.replicate (n - x.length) a₀).drop (n - k) = [] :=
                  List.drop_eq_nil_of_le (by simp; omega)
                rw [hrep, List.nil_append, List.length_replicate]
                congr 1; omega
              · push Not at hxk
                unfold lastN
                rw [ite_eq_right_iff.mpr (fun hc => absurd hc (not_le.mpr hxn)),
                  ite_eq_right_iff.mpr (fun hc => absurd hc (not_le.mpr hxk)),
                  List.drop_append, List.length_replicate, List.drop_replicate]
                have h0 : n - k - (n - x.length) = 0 := by omega
                rw [h0, List.drop_zero]
                have heq : n - x.length - (n - k) = k - x.length := by omega
                rw [heq]
          have h1 : lastN a₀ n (u ++ z) =
              (lastN a₀ n (u ++ z)).take (n - k) ++ lastN a₀ k (u ++ z) := by
            rw [← hdrop_eq (u ++ z), List.take_append_drop]
          have h2 : lastN a₀ n (w ++ z) =
              (lastN a₀ n (w ++ z)).take (n - k) ++ lastN a₀ k (w ++ z) := by
            rw [← hdrop_eq (w ++ z), List.take_append_drop]
          have hlastk : lastN a₀ k (u ++ z) = lastN a₀ k (w ++ z) :=
            (lastN_append_left a₀ k w z).symm
          rw [h1, h2, hlastk]
          exact hst _ _ (lastN a₀ k (w ++ z)) (lastN_length a₀ k (w ++ z))
    simpa [fixedMinStates] using Fintype.card_le_of_surjective f hsurj

/-- Every length language has `fixedMinStates a₀ L n = 1` for all `n`. -/
theorem fixedMinStates_eq_one_of_isLengthLang [Fintype α] (a₀ : α) {L : Set (List α)}
    (hlen : IsLengthLang L) (n : ℕ) :
    fixedMinStates a₀ L n = 1 := by
  classical
  let D : RS59DFA Unit α := {
    start := ()
    step := fun _ _ => ()
    accept := fun _ => @decide (List.replicate n a₀ ∈ L) (Classical.propDecidable _)
  }
  have hD : ∀ w : List α, D.accepts w ↔ w ∈ fixedLang a₀ L n := by
    intro w
    change (@decide (List.replicate n a₀ ∈ L) (Classical.propDecidable _)) = true ↔
      lastN a₀ n w ∈ L
    rw [decide_eq_true_iff]
    exact hlen (List.replicate n a₀) (lastN a₀ n w) (by simp)
  have hle : fixedMinStates a₀ L n ≤ 1 := by
    simpa using fixedMinStates_le_of_dfa a₀ L n D hD
  have h1 := one_le_fixedMinStates a₀ L n
  omega

/-- Union bound on `fixedMinStates`: `a_n(L₁ ∪ L₂) ≤ a_n(L₁) · a_n(L₂)`. -/
theorem fixedMinStates_union_le [Fintype α] (a₀ : α) (L₁ L₂ : Set (List α)) (n : ℕ) :
    fixedMinStates a₀ (L₁ ∪ L₂) n ≤ fixedMinStates a₀ L₁ n * fixedMinStates a₀ L₂ n := by
  let D := RS59DFA.unionDFA (fixedMinDFA a₀ L₁ n) (fixedMinDFA a₀ L₂ n)
  have hD : ∀ w : List α, D.accepts w ↔ w ∈ fixedLang a₀ (L₁ ∪ L₂) n := by
    intro w
    rw [RS59DFA.unionDFA_accepts, fixedMinDFA_accepts, fixedMinDFA_accepts]
    rfl
  simpa [fixedMinStates, Fintype.card_prod] using
    fixedMinStates_le_of_dfa a₀ (L₁ ∪ L₂) n D hD

/-- Any finite Boolean combination of suffix-testable languages and regular length languages is
regular and has constant fixed-size sliding-window space complexity (`FL(n) ∈ O(1)`). -/
theorem regular_and_const_FL_of_boolComb [Fintype α] [DecidableEq α] (a₀ : α)
    {L : Set (List α)}
    (hbc : BoolComb (fun M : Set (List α) =>
      SuffixTestable M ∨ (Language.IsRegular M ∧ IsLengthLang M)) L) :
    Language.IsRegular L ∧ ∃ C : ℕ, ∀ n : ℕ, FL a₀ L n ≤ C := by
  have hstates : ∃ S : ℕ, ∀ n : ℕ, fixedMinStates a₀ L n ≤ S := by
    induction hbc with
    | base hb =>
        rcases hb with ⟨k, hk⟩ | ⟨_, hlen⟩
        · exact ⟨Fintype.card α ^ k, fun n => fixedMinStates_le_of_isSuffixTestable a₀ hk n⟩
        · exact ⟨1, fun n => le_of_eq (fixedMinStates_eq_one_of_isLengthLang a₀ hlen n)⟩
    | compl _ ih =>
        obtain ⟨S, hS⟩ := ih
        exact ⟨S, fun n => by rw [fixedMinStates_compl]; exact hS n⟩
    | union _ _ ih₁ ih₂ =>
        obtain ⟨S₁, hS₁⟩ := ih₁
        obtain ⟨S₂, hS₂⟩ := ih₂
        exact ⟨S₁ * S₂, fun n =>
          le_trans (fixedMinStates_union_le a₀ _ _ n) (Nat.mul_le_mul (hS₁ n) (hS₂ n))⟩
  have hreg : Language.IsRegular L :=
    isRegular_of_boolComb (fun M hM => by
      rcases hM with ⟨k, hk⟩ | ⟨hr, _⟩
      · exact isRegular_of_isSuffixTestable hk
      · exact hr) hbc
  obtain ⟨S, hS⟩ := hstates
  exact ⟨hreg, Nat.log 2 S, fun n => Nat.log_mono_right (hS n)⟩

/-- **Theorem 2 (GJL18, Flagship Sub-Logarithmic Gap Theorem, inline `0`-BB):**
If `L` is a context-free language with `FL(n) ∈ log₂(n) - ω(1)`, then `L` is regular and
`FL(n) ∈ O(1)` (specifically, `L` is a finite Boolean combination of suffix-testable languages
and regular length languages). -/
theorem gjl18_theorem2_sublog_regular_and_const_space [Fintype α] [DecidableEq α]
    (a₀ : α) {L : Language α} (hL : IsCFL L) (hsub : Log2MinusOmega1 (FL a₀ L)) :
    Language.IsRegular L ∧
    (∃ C : ℕ, ∀ n : ℕ, FL a₀ L n ≤ C) ∧
    BoolComb (fun M : Set (List α) =>
      SuffixTestable M ∨ (Language.IsRegular M ∧ IsLengthLang M)) L := by
  have hdef : IsSuffixDefinable (fun n => 2 ^ (FL a₀ L n + 1) - 1) L :=
    gjl18_theorem3_suffix_definable a₀ L
  have ho : IsLittleO (fun n => 2 ^ (FL a₀ L n + 1) - 1) :=
    isLittleO_two_pow_of_log2MinusOmega1 hsub
  have hbc := gjl18_theorem4_suffix hL ho hdef
  obtain ⟨hreg, hconst⟩ := regular_and_const_FL_of_boolComb a₀ hbc
  exact ⟨hreg, hconst, hbc⟩

/-- Sharpness family from GJL18 Section 3.2 (p. 15:6):
`sharpLang k = { x ++ a :: y | |x| = k * |a :: y| }` (`true = a`, `false = b`). -/
def sharpLang (k : ℕ) : Language Bool :=
  { w | ∃ x y : List Bool, w = x ++ true :: y ∧ x.length = k * (y.length + 1) }

/-- Explicit CFG generating `sharpLang k` (`S → X^k S X | X^k a`, `X → a | b`). -/
def sharpCFG (k : ℕ) : CS63CFG Bool (Fin 2) where
  start := 0
  rules :=
    [ (1, [Sum.inl true]),
      (1, [Sum.inl false]),
      (0, List.replicate k (Sum.inr 1) ++ [Sum.inl true]),
      (0, List.replicate k (Sum.inr 1) ++ [Sum.inr 0, Sum.inr 1]) ]

/-- `sharpLang k` is context-free for every `k ≥ 1`. -/
theorem sharpLang_isCFL (k : ℕ) : IsCFL (sharpLang k) := by
  refine ⟨Fin 2, inferInstance, inferInstance, sharpCFG k, ?_⟩
  have hX : ∀ w : List Bool, Generates (sharpCFG k) 1 w ↔ w.length = 1 := by
    intro w; rw [generates_iff_exists_rule]; constructor
    · rintro ⟨rhs, hr, hgen⟩
      simp only [sharpCFG, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hr
      rcases hr with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨h01, _⟩ | ⟨h01, _⟩
      · cases hgen with | cons_term hnil => cases hnil; rfl
      · cases hgen with | cons_term hnil => cases hnil; rfl
      · cases h01
      · cases h01
    · intro hlen
      match w with
      | [false] => exact ⟨[Sum.inl false], by simp [sharpCFG], Gen.cons_term Gen.nil⟩
      | [true] => exact ⟨[Sum.inl true], by simp [sharpCFG], Gen.cons_term Gen.nil⟩
      | [] => simp at hlen
      | _ :: _ :: _ => simp at hlen
  have hXk : ∀ m : ℕ, ∀ w : List Bool,
      Gen (sharpCFG k) (List.replicate m (Sum.inr 1)) w ↔ w.length = m := by
    intro m; induction m with
    | zero =>
        intro w; constructor
        · intro h; cases h; rfl
        · intro h; rw [List.eq_nil_of_length_eq_zero h]; exact Gen.nil
    | succ m ih =>
        intro w; rw [List.replicate_succ]
        rw [show (Sum.inr (1 : Fin 2) :: List.replicate m (Sum.inr 1) :
            List (CS63DyckAndCFGCore.Symbol Bool (Fin 2))) =
            [Sum.inr 1] ++ List.replicate m (Sum.inr 1) from rfl,
          CS63DyckAndCFGCore.gen_append_iff]
        constructor
        · rintro ⟨w₁, w₂, rfl, h₁, h₂⟩
          simp [(hX w₁).mp h₁, (ih w₂).mp h₂]; omega
        · intro hlen; cases w with
          | nil => simp at hlen
          | cons c w' => exact ⟨[c], w', rfl, (hX [c]).mpr rfl, (ih w').mpr (by simpa using hlen)⟩
  have hgen0 : ∀ w : List Bool, Generates (sharpCFG k) 0 w ↔ w ∈ sharpLang k := by
    intro w; constructor
    · intro h
      have hstr : ∀ n : ℕ, ∀ w : List Bool, w.length = n →
          Generates (sharpCFG k) 0 w → w ∈ sharpLang k := by
        intro n; induction n using Nat.strong_induction_on with
        | h n ih =>
            intro w hwn hg
            obtain ⟨rhs, hr, hgen⟩ := generates_iff_exists_rule.mp hg
            simp only [sharpCFG, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hr
            rcases hr with ⟨h10, _⟩ | ⟨h10, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
            · cases h10
            · cases h10
            · obtain ⟨x, t, rfl, hx, ht⟩ := CS63DyckAndCFGCore.gen_append_iff.mp hgen
              cases ht with | cons_term hnil => cases hnil; exact ⟨x, [], rfl, by rw [(hXk k x).mp hx]; simp⟩
            · obtain ⟨x₁, rest, rfl, hx₁, hrest⟩ := CS63DyckAndCFGCore.gen_append_iff.mp hgen
              rw [show ([Sum.inr (0 : Fin 2), Sum.inr 1] :
                  List (CS63DyckAndCFGCore.Symbol Bool (Fin 2))) =
                  [Sum.inr 0] ++ [Sum.inr 1] from rfl] at hrest
              obtain ⟨mid, c, rfl, hmid, hc⟩ := CS63DyckAndCFGCore.gen_append_iff.mp hrest
              have hx1len : x₁.length = k := (hXk k x₁).mp hx₁
              have hclen : c.length = 1 := (hX c).mp hc
              obtain ⟨x₂, y₂, rfl, hlen2⟩ := ih mid.length (by simp [hclen] at hwn; omega) mid rfl hmid
              refine ⟨x₁ ++ x₂, y₂ ++ c, by simp [List.append_assoc], ?_⟩
              simp only [List.length_append, hx1len, hclen, hlen2]; ring
      exact hstr w.length w rfl h
    · rintro ⟨x, y, rfl, hxy⟩
      induction y using List.reverseRecOn generalizing x with
      | nil =>
          exact Generates.rule (by simp [sharpCFG]) (CS63DyckAndCFGCore.gen_append_iff.mpr
            ⟨x, [true], rfl, (hXk k x).mpr (by simpa using hxy), Gen.cons_term Gen.nil⟩)
      | append_singleton y c ih =>
          have hxk : k ≤ x.length := by
            simp only [List.length_append, List.length_singleton] at hxy
            have := Nat.mul_le_mul_left k (by omega : 1 ≤ y.length + 1 + 1); omega
          let x₁ := x.take k; let x₂ := x.drop k
          have hxsplit : x = x₁ ++ x₂ := (List.take_append_drop k x).symm
          have hx1len : x₁.length = k := List.length_take_of_le hxk
          have hx2len : x₂.length = k * (y.length + 1) := by
            simp only [List.length_append, List.length_singleton] at hxy
            have hsum : x₁.length + x₂.length = x.length := by rw [← List.length_append, ← hxsplit]
            rw [Nat.mul_add, Nat.mul_one] at hxy; omega
          have hrest : Gen (sharpCFG k) [Sum.inr 0, Sum.inr 1] ((x₂ ++ true :: y) ++ [c]) := by
            rw [show ([Sum.inr (0 : Fin 2), Sum.inr 1] :
                List (CS63DyckAndCFGCore.Symbol Bool (Fin 2))) =
                [Sum.inr 0] ++ [Sum.inr 1] from rfl]
            exact CS63DyckAndCFGCore.gen_append_iff.mpr ⟨x₂ ++ true :: y, [c], rfl, ih x₂ hx2len, (hX [c]).mpr rfl⟩
          have hfull : Gen (sharpCFG k) (List.replicate k (Sum.inr 1) ++ [Sum.inr 0, Sum.inr 1])
              (x₁ ++ ((x₂ ++ true :: y) ++ [c])) :=
            CS63DyckAndCFGCore.gen_append_iff.mpr ⟨x₁, _, rfl, (hXk k x₁).mpr hx1len, hrest⟩
          rw [show x₁ ++ ((x₂ ++ true :: y) ++ [c]) = x ++ true :: (y ++ [c]) by
            rw [hxsplit]; simp [List.append_assoc]] at hfull
          exact Generates.rule (by simp [sharpCFG]) hfull
  ext w; rw [CS63DyckAndCFGCore.mem_lang_iff_generates]; exact hgen0 w

/-- `sharpLang k` (`k ≥ 1`) is `((n + k) / (k + 1))`-suffix definable (`⌈n / (k + 1)⌉`). -/
theorem sharpLang_isSuffixDefinable (k : ℕ) (hk : 1 ≤ k) :
    IsSuffixDefinable (fun n => (n + k) / (k + 1)) (sharpLang k) := by
  intro n u v w huw hvw hwlen
  have hmem : ∀ p : List Bool, (p ++ w).length = n →
      (p ++ w ∈ sharpLang k ↔
        ∃ y : List Bool, w = true :: y ∧ (p ++ w).length = (k + 1) * (y.length + 1)) := by
    intro p hpw
    constructor
    · rintro ⟨x, y, hEq, hxy⟩
      have htot : (p ++ w).length = (k + 1) * (y.length + 1) := by
        rw [hEq]
        simp only [List.length_append, List.length_cons, hxy]
        ring
      have hw_eq : w.length = y.length + 1 := by
        dsimp only at hwlen
        rw [hwlen, ← hpw, htot]
        rw [Nat.mul_add_div (by omega : 0 < k + 1), Nat.div_eq_of_lt (by omega : k < k + 1),
          Nat.add_zero]
      have hdrop := congrArg (List.drop p.length) hEq
      have hpx : p.length = x.length := by
        have := congrArg List.length hEq
        simp only [List.length_append, List.length_cons, hw_eq] at this
        omega
      rw [List.drop_left, hpx, List.drop_left] at hdrop
      exact ⟨y, hdrop, htot⟩
    · rintro ⟨y, hw_eq, htot⟩
      refine ⟨p, y, by rw [hw_eq], ?_⟩
      simp only [List.length_append, hw_eq, List.length_cons] at htot
      rw [Nat.add_mul, Nat.one_mul] at htot
      omega
  exact Iff.trans (hmem u huw) (by rw [huw, ← hvw]; exact (hmem v hvw).symm)

/-- `sharpLang k` (`k ≥ 1`) is NOT regular (showing `f(n) ∈ o(n)` in Theorem 4 is sharp). -/
theorem sharpLang_not_isRegular (k : ℕ) (hk : 1 ≤ k) :
    ¬ Language.IsRegular (sharpLang k) := by
  rintro ⟨Q, hFinQ, M, hM⟩
  let f : Fin (Fintype.card Q + 1) → Q := fun i => M.eval (List.replicate (k * (i.val + 1)) false)
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  let z : List Bool := true :: List.replicate i.val false
  have h1 : List.replicate (k * (i.val + 1)) false ++ z ∈ sharpLang k :=
    ⟨List.replicate (k * (i.val + 1)) false, List.replicate i.val false, rfl, by simp⟩
  have h2 : List.replicate (k * (j.val + 1)) false ++ z ∉ sharpLang k := by
    rintro ⟨x, y, hEq, hxy⟩
    have hsplit : x = List.replicate (k * (j.val + 1)) false ∧ y = List.replicate i.val false := by
      -- The only `true` in `false^(k*(j+1)) ++ true :: false^i` is at index `k * (j + 1)`.
      have hxlen : x.length = k * (j.val + 1) := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hget := congrArg (fun l => l[x.length]?) hEq
          have hL : (List.replicate (k * (j.val + 1)) false ++ z)[x.length]? = some false := by
            rw [List.getElem?_append_left (by simp; exact hlt), List.getElem?_replicate,
              ite_eq_left_iff.mpr (fun hc => absurd hlt hc)]
          have hR : (x ++ true :: y)[x.length]? = some true := by
            rw [List.getElem?_append_right le_rfl, Nat.sub_self]
            rfl
          rw [hL, hR] at hget
          cases hget
        · have hget2 := congrArg (fun l => l[x.length]?) hEq
          have hxlt : x.length < (List.replicate (k * (j.val + 1)) false ++ z).length := by
            rw [hEq]; simp
          have hL2 : (List.replicate (k * (j.val + 1)) false ++ z)[x.length]? = some false := by
            rw [List.getElem?_append_right (by simp; omega), List.length_replicate]
            obtain ⟨d, hd⟩ : ∃ d, x.length - k * (j.val + 1) = d + 1 :=
              ⟨x.length - k * (j.val + 1) - 1, by omega⟩
            rw [hd]
            simp only [z, List.getElem?_cons_succ, List.getElem?_replicate]
            have hdlt : d < i.val := by
              simp only [z, List.length_append, List.length_replicate, List.length_cons] at hxlt
              omega
            rw [ite_eq_left_iff.mpr (fun hc => absurd hdlt hc)]
          have hR2 : (x ++ true :: y)[x.length]? = some true := by
            rw [List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
          rw [hL2, hR2] at hget2
          cases hget2
      have hpair := List.append_inj hEq (by simp [hxlen])
      exact ⟨hpair.1.symm, (List.cons.inj hpair.2).2.symm⟩
    rw [hsplit.1, hsplit.2] at hxy
    simp only [List.length_replicate] at hxy
    have : j.val + 1 = i.val + 1 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < k) hxy
    exact hij (Fin.ext (by omega))
  rw [← hM] at h1 h2
  have heq_acc : M.eval (List.replicate (k * (i.val + 1)) false ++ z) =
      M.eval (List.replicate (k * (j.val + 1)) false ++ z) := by
    simp only [DFA.eval, DFA.evalFrom_of_append]
    exact congrArg (fun q => M.evalFrom q z) hfeq
  exact h2 (by change M.eval _ ∈ M.accept; rw [← heq_acc]; exact h1)

end Theorem2AndSharpness


/-! ## Section 5: Deterministic One-Counter Streaming Bounds (`Lemma 14`, `Theorems 15–16`) -/

section Section5StreamingBounds

/-- Fixed-size window slide identity for `n ≥ 1`: `lastN a₀ n (u ++ [c]) = (lastN a₀ n u).tail ++ [c]`. -/
theorem lastN_snoc {α : Type} (a₀ : α) {n : ℕ} (hn : 1 ≤ n) (u : List α) (c : α) :
    lastN a₀ n (u ++ [c]) = (lastN a₀ n u).tail ++ [c] := by
  rw [lastN_append_left a₀ n u [c]]
  let w := lastN a₀ n u
  have hw : w.length = n := lastN_length a₀ n u
  change lastN a₀ n (w ++ [c]) = w.tail ++ [c]
  unfold lastN
  have hle : n ≤ (w ++ [c]).length := by simp [hw]
  rw [ite_eq_left_iff.mpr (fun hc => absurd hle hc)]
  have hsub : (w ++ [c]).length - n = 1 := by simp [hw]
  rw [hsub]
  cases hw_c : w with
  | nil => rw [hw_c] at hw; simp at hw; omega
  | cons _ _ => rfl

/-- Length of the unique trailing `a b^*` suffix of `w` (`0` if `w` contains no `a = true`). -/
def trailingAB : List Bool → ℕ
  | [] => 0
  | true :: rest => if trailingAB rest = 0 then rest.length + 1 else trailingAB rest
  | false :: rest => trailingAB rest

/-- `trailingAB w ≤ w.length`. -/
theorem trailingAB_le_length (w : List Bool) : trailingAB w ≤ w.length := by
  induction w with
  | nil => simp [trailingAB]
  | cons c rest ih =>
      cases c with
      | false => simp [trailingAB]; omega
      | true => simp only [trailingAB, List.length_cons]; split_ifs <;> omega

/-- `trailingAB w = 0` iff `w` contains no `true` (`a`). -/
theorem trailingAB_eq_zero_iff (w : List Bool) : trailingAB w = 0 ↔ true ∉ w := by
  induction w with
  | nil => simp [trailingAB]
  | cons c rest ih =>
      cases c with
      | false => simpa [trailingAB] using ih
      | true =>
          simp only [trailingAB, List.mem_cons, true_or, not_true_eq_false]
          constructor
          · intro h; by_cases h0 : trailingAB rest = 0
            · rw [ite_eq_left_iff.mpr (fun hc => absurd h0 hc)] at h; omega
            · rw [ite_eq_right_iff.mpr (fun hc => absurd hc h0)] at h; exact h0 h
          · intro h; cases h

/-- When `trailingAB w > 0`, the suffix of length `trailingAB w` is `true :: b^(trailingAB w - 1)`. -/
theorem trailingAB_drop_spec (w : List Bool) (hpos : 0 < trailingAB w) :
    w.drop (w.length - trailingAB w) = true :: List.replicate (trailingAB w - 1) false := by
  induction w with
  | nil => simp [trailingAB] at hpos
  | cons c rest ih =>
      cases c with
      | false =>
          simp only [trailingAB, List.length_cons] at hpos ⊢
          have hle := trailingAB_le_length rest
          rw [show rest.length + 1 - trailingAB rest = (rest.length - trailingAB rest) + 1 by omega,
            List.drop_succ_cons]
          exact ih hpos
      | true =>
          simp only [trailingAB, List.length_cons] at hpos ⊢
          by_cases h0 : trailingAB rest = 0
          · rw [ite_eq_left_iff.mpr (fun hc => absurd h0 hc), Nat.sub_self, List.drop_zero,
              Nat.add_sub_cancel]
            have hno : true ∉ rest := (trailingAB_eq_zero_iff rest).mp h0
            congr 1
            exact List.eq_replicate_iff.mpr ⟨rfl, fun b hb => by
              cases b with | false => rfl | true => exact absurd hb hno⟩
          · rw [ite_eq_right_iff.mpr (fun hc => absurd hc h0)] at hpos ⊢
            have hle := trailingAB_le_length rest
            rw [show rest.length + 1 - trailingAB rest = (rest.length - trailingAB rest) + 1 by omega,
              List.drop_succ_cons]
            exact ih (by omega)

/-- Exact update of `trailingAB` under `List.tail` (with full-window `s < n` guard). -/
theorem trailingAB_tail (w : List Bool) :
    trailingAB w.tail = if trailingAB w < w.length then trailingAB w else 0 := by
  cases w with
  | nil => rfl
  | cons c rest =>
      have hle := trailingAB_le_length rest
      cases c with
      | false => simp [trailingAB, show trailingAB rest < rest.length + 1 by omega]
      | true =>
          simp only [List.tail_cons, trailingAB, List.length_cons]
          by_cases h0 : trailingAB rest = 0 <;> simp [h0, show trailingAB rest < rest.length + 1 by omega]

/-- Exact update of `trailingAB` under appending `true` (`a`). -/
theorem trailingAB_snoc_true (w : List Bool) : trailingAB (w ++ [true]) = 1 := by
  induction w with | nil => rfl | cons c rest ih => cases c <;> simp [trailingAB, ih]

/-- Exact update of `trailingAB` under appending `false` (`b`). -/
theorem trailingAB_snoc_false (w : List Bool) :
    trailingAB (w ++ [false]) = if trailingAB w = 0 then 0 else trailingAB w + 1 := by
  induction w with
  | nil => rfl
  | cons c rest ih =>
      cases c with
      | false => simp only [List.cons_append, trailingAB, ih]; rfl
      | true =>
          simp only [List.cons_append, trailingAB, ih, List.length_append, List.length_singleton]
          by_cases h0 : trailingAB rest = 0 <;> simp [h0]

/-- Unique position `p < w.length` of a strictly internal long block (`w[p] = a`, closed before
the end of `w`, with `2 * ℓ ≥ n`), if one exists (`Lemma 14`). -/
def internalLongPos (n : ℕ) (w : List Bool) : Option ℕ :=
  (List.range w.length).find? fun p =>
    match w[p]? with
    | some true =>
        let ℓ := 1 + leadingBs (w.drop (p + 1))
        decide (p + ℓ < w.length ∧ n ≤ 2 * ℓ)
    | _ => false

/-- At most one strictly internal block of length `≥ n / 2` can exist in any word `w` (`|w| ≤ n`). -/
theorem internalLongPos_unique {n : ℕ} {w : List Bool} (hw : w.length ≤ n)
    {p₁ p₂ : ℕ} (hp₁ : p₁ < w.length) (hp₂ : p₂ < w.length)
    (ha₁ : w[p₁]? = some true) (ha₂ : w[p₂]? = some true)
    (hint₁ : p₁ + (1 + leadingBs (w.drop (p₁ + 1))) < w.length)
    (hint₂ : p₂ + (1 + leadingBs (w.drop (p₂ + 1))) < w.length)
    (hlong₁ : n ≤ 2 * (1 + leadingBs (w.drop (p₁ + 1))))
    (hlong₂ : n ≤ 2 * (1 + leadingBs (w.drop (p₂ + 1)))) :
    p₁ = p₂ := by
  by_contra hne
  wlog hlt : p₁ < p₂ generalizing p₁ p₂
  · exact this hp₂ hp₁ ha₂ ha₁ hint₂ hint₁ hlong₂ hlong₁ (Ne.symm hne) (by omega)
  have hdrop : (w.drop (p₁ + 1))[p₂ - (p₁ + 1)]? = some true := by
    rw [List.getElem?_drop, show p₁ + 1 + (p₂ - (p₁ + 1)) = p₂ by omega]; exact ha₂
  have hlb := leadingBs_le_of_getElem?_true hdrop; omega

/-- Characterization of `internalLongPos n w = some p` when `w.length ≤ n`. -/
theorem internalLongPos_eq_some_iff {n : ℕ} {w : List Bool} (hw : w.length ≤ n) (p : ℕ) :
    internalLongPos n w = some p ↔
      p < w.length ∧ w[p]? = some true ∧
      p + (1 + leadingBs (w.drop (p + 1))) < w.length ∧
      n ≤ 2 * (1 + leadingBs (w.drop (p + 1))) := by
  unfold internalLongPos
  let pred : ℕ → Bool := fun q =>
    match w[q]? with
    | some true => decide (q + (1 + leadingBs (w.drop (q + 1))) < w.length ∧
        n ≤ 2 * (1 + leadingBs (w.drop (q + 1))))
    | _ => false
  change (List.range w.length).find? pred = some p ↔ _
  constructor
  · intro h
    have hp : p < w.length := List.mem_range.mp (List.mem_of_find?_eq_some h)
    have hpred : pred p = true := List.find?_some h
    dsimp only [pred] at hpred
    cases hget : w[p]? with
    | none => rw [hget] at hpred; cases hpred
    | some c =>
        cases c with
        | false => rw [hget] at hpred; cases hpred
        | true =>
            rw [hget] at hpred; simp only [decide_eq_true_eq] at hpred
            exact ⟨hp, rfl, hpred.1, hpred.2⟩
  · rintro ⟨hp, ha, hint, hlong⟩
    cases hfind : (List.range w.length).find? pred with
    | none =>
        have hfalse := List.find?_eq_none.mp hfind p (List.mem_range.mpr hp)
        exact absurd (by dsimp only [pred]; rw [ha]; simp [hint, hlong]) hfalse
    | some q =>
        have hq := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
        have hqp : pred q = true := List.find?_some hfind
        dsimp only [pred] at hqp
        cases hgq : w[q]? with
        | none => rw [hgq] at hqp; cases hqp
        | some c =>
            cases c with
            | false => rw [hgq] at hqp; cases hqp
            | true =>
                rw [hgq] at hqp; simp only [decide_eq_true_eq] at hqp
                exact congrArg some (internalLongPos_unique hw hq hp hgq ha hqp.1 hint hqp.2 hlong)

/-- Fixed-size `O(log n)` streaming transition for `L5` (`Lemma 14`, with full-window
expiration guard `s_exp := if s < n then s else 0` and dual-block promotion). -/
def lem14Step (n : ℕ) (st : Option ℕ × ℕ) (c : Bool) : Option ℕ × ℕ :=
  let s_exp := if st.2 < n then st.2 else 0
  let p_exp := match st.1 with | none => none | some 0 => none | some (p + 1) => some p
  match c with
  | false => (p_exp, if s_exp = 0 then 0 else s_exp + 1)
  | true => (if 0 < s_exp ∧ n ≤ 2 * s_exp then some (n - 1 - s_exp) else p_exp, 1)

/-- Acceptance predicate for the `Lemma 14` streaming algorithm on fixed window size `n ≥ 1`. -/
def lem14Accept (n : ℕ) (st : Option ℕ × ℕ) : Bool :=
  decide (st.1 = some 0 ∨ st.2 = n)

/-- Exact correctness of `lem14Accept` on `(internalLongPos n w, trailingAB w)` for `|w| = n ≥ 1`. -/
theorem lem14Accept_spec {n : ℕ} (hn : 1 ≤ n) {w : List Bool} (hw : w.length = n) :
    lem14Accept n (internalLongPos n w, trailingAB w) = true ↔ w ∈ L5 := by
  simp only [lem14Accept, decide_eq_true_eq, mem_L5_iff]
  constructor
  · rintro (h0 | hs)
    · obtain ⟨_, hget, _, hlong⟩ := (internalLongPos_eq_some_iff (le_of_eq hw) 0).mp h0
      cases w with
      | nil => simp at hw; omega
      | cons c rest => simp at hget; subst hget; exact ⟨rest, rfl, by simpa [hw] using hlong⟩
    · have hdrop := trailingAB_drop_spec w (by omega)
      rw [hw, hs, Nat.sub_self, List.drop_zero] at hdrop; rw [hdrop]
      exact ⟨List.replicate (n - 1) false, rfl, by rw [leadingBs_replicate_false]; simp; omega⟩
  · rintro ⟨rest, rfl, hlen⟩
    by_cases hall : leadingBs rest = rest.length
    · right
      have hno : true ∉ rest := fun hmem => by
        obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hmem
        have hlb := leadingBs_le_of_getElem?_true (by rw [List.getElem?_eq_getElem hj, hget]); omega
      simp only [trailingAB, (trailingAB_eq_zero_iff rest).mpr hno, ↓reduceIte]; simpa using hw
    · left
      have hlb := leadingBs_le_length rest
      exact (internalLongPos_eq_some_iff (le_of_eq hw) 0).mpr
        ⟨by simp, rfl, by simp; omega, by simpa [hw] using hlen⟩

/-- Exact transition invariant for `lem14Step` on fixed-size window slides `w ↦ w.tail ++ [c]` (`|w| = n ≥ 1`). -/
theorem lem14Step_spec {n : ℕ} (hn : 1 ≤ n) {w : List Bool} (hw : w.length = n) (c : Bool) :
    lem14Step n (internalLongPos n w, trailingAB w) c =
      (internalLongPos n (w.tail ++ [c]), trailingAB (w.tail ++ [c])) := by
  have htail_len : w.tail.length = n - 1 := by simp [hw]
  have hw'Len : (w.tail ++ [c]).length = n := by simp [htail_len]; omega
  have htrail : (lem14Step n (internalLongPos n w, trailingAB w) c).2 =
      trailingAB (w.tail ++ [c]) := by
    cases c <;> simp [lem14Step, trailingAB_snoc_false, trailingAB_snoc_true, trailingAB_tail, hw]
  have hint : (lem14Step n (internalLongPos n w, trailingAB w) c).1 =
      internalLongPos n (w.tail ++ [c]) := by
    have hwt_get : ∀ i, w.tail[i]? = w[i + 1]? := fun i => by
      cases w with | nil => simp at hw; omega | cons _ _ => rfl
    have hwt_drop : ∀ i, w.tail.drop i = w.drop (i + 1) := fun i => by
      cases w with | nil => simp at hw; omega | cons _ _ => rfl
    have hiff : ∀ q, (lem14Step n (internalLongPos n w, trailingAB w) c).1 = some q ↔
        internalLongPos n (w.tail ++ [c]) = some q := by
      intro q
      rw [internalLongPos_eq_some_iff (le_of_eq hw'Len) q]
      cases c with
      | false =>
          simp only [lem14Step, hw'Len]
          constructor
          · intro hp
            have hq1 : internalLongPos n w = some (q + 1) := by
              cases h : internalLongPos n w with
              | none => rw [h] at hp; cases hp
              | some p0 =>
                  cases p0 with
                  | zero => rw [h] at hp; cases hp
                  | succ p' => rw [h] at hp; cases hp; rfl
            obtain ⟨hp1, hget1, hint1, hlong1⟩ :=
              (internalLongPos_eq_some_iff (le_of_eq hw) (q + 1)).mp hq1
            rw [hw] at hp1 hint1
            have hqlt : q < w.tail.length := by omega
            have hdropQ : (w.tail ++ [false]).drop (q + 1) = w.drop (q + 1 + 1) ++ [false] := by
              rw [List.drop_append, Nat.sub_eq_zero_of_le (by omega : q + 1 ≤ w.tail.length),
                List.drop_zero, hwt_drop]
            have hnotOpen : leadingBs (w.drop (q + 1 + 1)) ≠ (w.drop (q + 1 + 1)).length := by
              simp only [List.length_drop, hw]; omega
            refine ⟨by omega, by rw [List.getElem?_append_left hqlt, hwt_get]; exact hget1, ?_, ?_⟩
            · rw [hdropQ, leadingBs_append_false, ite_eq_right_iff.mpr (fun h => absurd h hnotOpen)]; omega
            · rw [hdropQ, leadingBs_append_false, ite_eq_right_iff.mpr (fun h => absurd h hnotOpen)]; exact hlong1
          · rintro ⟨hqlt, hgetQ, hintQ, hlongQ⟩
            have hq_tail : q < w.tail.length := by
              by_contra hge
              have hbad : (w.tail ++ [false])[w.tail.length]? = some true := by
                rw [← show q = w.tail.length by omega]; exact hgetQ
              simp at hbad
            have hget1 : w[q + 1]? = some true := by
              rw [List.getElem?_append_left hq_tail, hwt_get] at hgetQ; exact hgetQ
            have hdropQ : (w.tail ++ [false]).drop (q + 1) = w.drop (q + 1 + 1) ++ [false] := by
              rw [List.drop_append, Nat.sub_eq_zero_of_le (by omega : q + 1 ≤ w.tail.length),
                List.drop_zero, hwt_drop]
            rw [hdropQ, leadingBs_append_false] at hintQ hlongQ
            have hnotOpen : leadingBs (w.drop (q + 1 + 1)) ≠ (w.drop (q + 1 + 1)).length := by
              intro hopen
              rw [ite_eq_left_iff.mpr (fun h => absurd hopen h)] at hintQ
              simp only [List.length_drop, hw] at hintQ; omega
            rw [ite_eq_right_iff.mpr (fun h => absurd h hnotOpen)] at hintQ hlongQ
            have hopen_lt : q + 1 + (1 + leadingBs (w.drop (q + 1 + 1))) < w.length := by
              rw [hw]; simp only [List.length_drop, hw] at hnotOpen; omega
            have hq1 : internalLongPos n w = some (q + 1) :=
              (internalLongPos_eq_some_iff (le_of_eq hw) (q + 1)).mpr
                ⟨by rw [hw]; omega, hget1, hopen_lt, hlongQ⟩
            rw [hq1]
      | true =>
          simp only [lem14Step, hw'Len]
          let s_exp := if trailingAB w < n then trailingAB w else 0
          have hs_eq : s_exp = trailingAB w.tail := by rw [trailingAB_tail, hw]
          have hs_le : s_exp ≤ n - 1 := by rw [hs_eq, ← htail_len]; exact trailingAB_le_length w.tail
          have hprom_valid : 0 < s_exp → n ≤ 2 * s_exp →
              let qp := n - 1 - s_exp
              qp < n ∧ (w.tail ++ [true])[qp]? = some true ∧
              qp + (1 + leadingBs ((w.tail ++ [true]).drop (qp + 1))) < n ∧
              n ≤ 2 * (1 + leadingBs ((w.tail ++ [true]).drop (qp + 1))) := by
            intro hspos hslong
            have hdropT := trailingAB_drop_spec w.tail (by omega)
            rw [htail_len, ← hs_eq] at hdropT
            have hqp_lt : n - 1 - s_exp < w.tail.length := by omega
            have hgetP : (w.tail ++ [true])[n - 1 - s_exp]? = some true := by
              rw [List.getElem?_append_left hqp_lt]
              have h1 := congrArg List.head? hdropT; rw [List.head?_drop] at h1; exact h1
            have hdropP : (w.tail ++ [true]).drop (n - 1 - s_exp + 1) =
                List.replicate (s_exp - 1) false ++ [true] := by
              rw [List.drop_append, Nat.sub_eq_zero_of_le (by omega : n - 1 - s_exp + 1 ≤ w.tail.length),
                List.drop_zero]
              have h1 := congrArg List.tail hdropT; rw [List.tail_drop] at h1
              exact congrArg (· ++ [true]) h1
            refine ⟨by omega, hgetP, ?_, ?_⟩
            · rw [hdropP, leadingBs_append_true, leadingBs_replicate_false]; omega
            · rw [hdropP, leadingBs_append_true, leadingBs_replicate_false]; omega
          constructor
          · intro hp
            by_cases hprom : 0 < s_exp ∧ n ≤ 2 * s_exp
            · rw [ite_eq_left_iff.mpr (fun hc => absurd hprom hc)] at hp
              cases hp; exact hprom_valid hprom.1 hprom.2
            · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hprom)] at hp
              have hq1 : internalLongPos n w = some (q + 1) := by
                cases h : internalLongPos n w with
                | none => rw [h] at hp; cases hp
                | some p0 =>
                    cases p0 with
                    | zero => rw [h] at hp; cases hp
                    | succ p' => rw [h] at hp; cases hp; rfl
              obtain ⟨hp1, hget1, hint1, hlong1⟩ :=
                (internalLongPos_eq_some_iff (le_of_eq hw) (q + 1)).mp hq1
              rw [hw] at hp1 hint1
              have hqlt : q < w.tail.length := by omega
              have hdropQ : (w.tail ++ [true]).drop (q + 1) = w.drop (q + 1 + 1) ++ [true] := by
                rw [List.drop_append, Nat.sub_eq_zero_of_le (by omega : q + 1 ≤ w.tail.length),
                  List.drop_zero, hwt_drop]
              rw [hdropQ, leadingBs_append_true]
              exact ⟨by omega, by rw [List.getElem?_append_left hqlt, hwt_get]; exact hget1,
                by omega, hlong1⟩
          · rintro ⟨hqlt, hgetQ, hintQ, hlongQ⟩
            have hq_tail : q < w.tail.length := by
              by_contra hge
              have hqeq : q = w.tail.length := by omega
              rw [hqeq, List.drop_eq_nil_of_le (by simp)] at hintQ
              simp [leadingBs, htail_len] at hintQ; omega
            have hdropQ : (w.tail ++ [true]).drop (q + 1) = w.drop (q + 1 + 1) ++ [true] := by
              rw [List.drop_append, Nat.sub_eq_zero_of_le (by omega : q + 1 ≤ w.tail.length),
                List.drop_zero, hwt_drop]
            rw [hdropQ, leadingBs_append_true] at hintQ hlongQ
            by_cases hprom : 0 < s_exp ∧ n ≤ 2 * s_exp
            · rw [ite_eq_left_iff.mpr (fun hc => absurd hprom hc)]
              obtain ⟨h1, h2, h3, h4⟩ := hprom_valid hprom.1 hprom.2
              have heq := internalLongPos_unique (le_of_eq hw'Len)
                (by rw [hw'Len]; exact h1) (by rw [hw'Len]; exact hqlt) h2 hgetQ
                (by rw [hw'Len]; exact h3) (by rw [hw'Len, hdropQ, leadingBs_append_true]; exact hintQ)
                h4 (by rw [hdropQ, leadingBs_append_true]; exact hlongQ)
              exact congrArg some heq
            · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hprom)]
              have hget1 : w[q + 1]? = some true := by
                rw [List.getElem?_append_left hq_tail, hwt_get] at hgetQ; exact hgetQ
              have hlb := leadingBs_le_length (w.drop (q + 1 + 1))
              simp only [List.length_drop, hw] at hlb
              have hint1 : q + 1 + (1 + leadingBs (w.drop (q + 1 + 1))) < n := by
                by_contra hge
                have hnoT : true ∉ w.tail.drop (q + 1) := fun hmem => by
                  obtain ⟨j, hj, hgj⟩ := List.mem_iff_getElem.mp hmem
                  have hgj' : (w.drop (q + 1 + 1))[j]? = some true := by
                    rw [← hwt_drop, List.getElem?_eq_getElem hj, hgj]
                  have hlb' := leadingBs_le_of_getElem?_true hgj'
                  rw [hwt_drop] at hj; simp only [List.length_drop, hw] at hj; omega
                have htailAB : ∀ (xs : List Bool) (idx : ℕ), idx < xs.length →
                    xs[idx]? = some true → true ∉ xs.drop (idx + 1) →
                    trailingAB xs = xs.length - idx := by
                  intro xs; induction xs with
                  | nil => intro _ h; simp at h
                  | cons b xs ih =>
                      intro idx hidx hgi hno
                      cases idx with
                      | zero =>
                          simp at hgi; subst hgi
                          simp [trailingAB, (trailingAB_eq_zero_iff xs).mpr (by simpa using hno)]
                      | succ idx' =>
                          simp only [List.getElem?_cons_succ, List.drop_succ_cons] at hgi hno
                          have hidx' : idx' < xs.length := by simp at hidx; omega
                          have hsub := ih idx' hidx' hgi hno
                          have hne : trailingAB xs ≠ 0 := by omega
                          cases b with
                          | false => simp only [trailingAB, List.length_cons, hsub]; omega
                          | true => simp only [trailingAB, hne, ↓reduceIte, List.length_cons]; omega
                have hwt_q : w.tail[q]? = some true := by rw [hwt_get]; exact hget1
                have hsval : s_exp = n - 1 - q := by
                  rw [hs_eq, htailAB w.tail q hq_tail hwt_q hnoT, htail_len]
                exact hprom ⟨by omega, by omega⟩
              have hq1 : internalLongPos n w = some (q + 1) :=
                (internalLongPos_eq_some_iff (le_of_eq hw) (q + 1)).mpr
                  ⟨by rw [hw]; omega, hget1, by rw [hw]; exact hint1, hlongQ⟩
              rw [hq1]
    cases hL : (lem14Step n (internalLongPos n w, trailingAB w) c).1 with
    | none =>
        cases hR : internalLongPos n (w.tail ++ [c]) with
        | none => rfl
        | some q => have := (hiff q).mpr hR; rw [hL] at this; cases this
    | some q => exact ((hiff q).mp hL).symm
  exact Prod.ext hint htrail

/-- **Lemma 14 (GJL18):** `FL a₀ L5 n ∈ O(log₂ n)`. -/
theorem gjl18_lemma14_FL_log_upper_bound (a₀ : Bool) :
    IsBigO (FL a₀ L5) (fun n => Nat.log 2 n) := by
  refine ⟨5, 2, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  let S := Option (Fin n) × Fin (n + 1)
  let toRaw : S → Option ℕ × ℕ := fun st => (st.1.map Fin.val, st.2.val)
  let fromRaw : Option ℕ × ℕ → S := fun st =>
    (match st.1 with | some p => if hp : p < n then some ⟨p, hp⟩ else none | none => none,
     if hs : st.2 ≤ n then ⟨st.2, by omega⟩ else ⟨0, by omega⟩)
  let D : RS59DFA S Bool := {
    start := fromRaw (internalLongPos n (List.replicate n a₀), trailingAB (List.replicate n a₀))
    step := fun st c => fromRaw (lem14Step n (toRaw st) c)
    accept := fun st => lem14Accept n (toRaw st)
  }
  have hround : ∀ w : List Bool, w.length = n →
      toRaw (fromRaw (internalLongPos n w, trailingAB w)) = (internalLongPos n w, trailingAB w) := by
    intro w hw
    have htr : trailingAB w ≤ n := hw ▸ trailingAB_le_length w
    simp only [toRaw, fromRaw, htr, ↓reduceDIte, Prod.mk.injEq, and_true]
    cases h : internalLongPos n w with
    | none => rfl
    | some p =>
        have hp : p < n := by have := (internalLongPos_eq_some_iff (le_of_eq hw) p).mp h; omega
        simp [hp]
  have heval : ∀ u : List Bool, D.eval u =
      fromRaw (internalLongPos n (lastN a₀ n u), trailingAB (lastN a₀ n u)) := by
    intro u; induction u using List.reverseRecOn with
    | nil => rw [show lastN a₀ n [] = List.replicate n a₀ by simp [lastN]]; rfl
    | append_singleton u c ih =>
        have hst : D.eval (u ++ [c]) = D.step (D.eval u) c := by simp [RS59DFA.eval]
        rw [hst, ih]
        let wn := lastN a₀ n u
        change fromRaw (lem14Step n (toRaw (fromRaw (internalLongPos n wn, trailingAB wn))) c) = _
        rw [hround wn (lastN_length a₀ n u), lem14Step_spec hn1 (lastN_length a₀ n u) c,
          lastN_snoc a₀ hn1 u c]
  have hacc : ∀ u : List Bool, D.accepts u ↔ u ∈ fixedLang a₀ L5 n := fun u => by
    unfold RS59DFA.accepts; rw [heval u]
    let wn := lastN a₀ n u
    change lem14Accept n (toRaw (fromRaw (internalLongPos n wn, trailingAB wn))) = true ↔ _
    rw [hround wn (lastN_length a₀ n u)]
    exact lem14Accept_spec hn1 (lastN_length a₀ n u)
  have hcard := fixedMinStates_le_of_dfa a₀ L5 n D hacc
  have hScard : Fintype.card S = (n + 1) * (n + 1) := by
    simp [S, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
  have hFL : FL a₀ L5 n ≤ Nat.log 2 ((n + 1) * (n + 1)) := by
    unfold FL; rw [← hScard]; exact Nat.log_mono_right hcard
  have hlog_n : 1 ≤ Nat.log 2 n := by
    have h := Nat.log_mono_right (b := 2) hn; rw [show Nat.log 2 2 = 1 by decide] at h; exact h
  have h1 := log2_mul_le (n + 1) (n + 1)
  have h2 := log2_succ_le n
  dsimp only; omega

/-- Ternary alphabet `{a, b, c}` for GJL18 Theorem 15 (`K5 = L5 c^*`). -/
inductive TriSym : Type
  -- Letter `a`.
  | a
  -- Letter `b`.
  | b
  -- Padding letter `c`.
  | c
  deriving DecidableEq, Repr

/-- `Fintype` instance on `TriSym`. -/
instance triSymFintype : Fintype TriSym :=
  Fintype.ofList [.a, .b, .c] (by intro x; cases x <;> simp)

/-- Embedding `Bool → TriSym` (`true ↦ a`, `false ↦ b`). -/
def boolToTri : Bool → TriSym
  | true => .a
  | false => .b

/-- Language `K5 = L5 c^*` of GJL18 Theorem 15. -/
def K5 : Set (List TriSym) :=
  { w | ∃ (v : List Bool) (i : ℕ), v ∈ L5 ∧ w = v.map boolToTri ++ List.replicate i TriSym.c }

/-- Single-symbol right-append update for the maximal `{a, b}^* c^*` suffix `(v, i)`. -/
def triAppend (vc : List Bool × ℕ) : TriSym → List Bool × ℕ
  | .c => (vc.1, vc.2 + 1)
  | .a => if vc.2 = 0 then (vc.1 ++ [true], 0) else ([true], 0)
  | .b => if vc.2 = 0 then (vc.1 ++ [false], 0) else ([false], 0)

/-- Maximal `{a, b}^* c^*` suffix `(v, i)` of `w : List TriSym`. -/
def maxTri (w : List TriSym) : List Bool × ℕ :=
  w.foldl triAppend ([], 0)

/-- Exact decomposition produced by `maxTri w`. -/
theorem maxTri_decomp (w : List TriSym) :
    ∃ pre : List TriSym,
      w = pre ++ (maxTri w).1.map boolToTri ++ List.replicate (maxTri w).2 TriSym.c ∧
      (∀ x, pre.getLast? = some x → x = TriSym.c) ∧
      ((maxTri w).1 = [] → pre = []) := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨[], rfl, by simp, fun _ => rfl⟩
  | append_singleton w s ih =>
      obtain ⟨pre, hw, hlast, hnil⟩ := ih
      have hsnoc : maxTri (w ++ [s]) = triAppend (maxTri w) s := by simp [maxTri]
      rw [hsnoc]
      rcases hmw : maxTri w with ⟨v, i⟩
      simp only [hmw] at hw hnil ⊢
      cases s with
      | c =>
          refine ⟨pre, ?_, hlast, hnil⟩
          conv_lhs => rw [hw]
          simp [triAppend, List.append_assoc, List.replicate_succ']
      | a =>
          by_cases hi0 : i = 0
          · subst hi0
            refine ⟨pre, ?_, hlast, by simp [triAppend]⟩
            conv_lhs => rw [hw]
            simp [triAppend, boolToTri, List.append_assoc]
          · refine ⟨w, by simp [triAppend, hi0, boolToTri], ?_, by simp [triAppend, hi0]⟩
            intro x hx
            rw [hw] at hx
            have hne : List.replicate i TriSym.c ≠ [] := by
              intro h; have := congrArg List.length h; simp at this; omega
            rw [List.getLast?_append_of_ne_nil _ hne] at hx
            exact List.eq_of_mem_replicate (List.mem_of_getLast? hx)
      | b =>
          by_cases hi0 : i = 0
          · subst hi0
            refine ⟨pre, ?_, hlast, by simp [triAppend]⟩
            conv_lhs => rw [hw]
            simp [triAppend, boolToTri, List.append_assoc]
          · refine ⟨w, by simp [triAppend, hi0, boolToTri], ?_, by simp [triAppend, hi0]⟩
            intro x hx
            rw [hw] at hx
            have hne : List.replicate i TriSym.c ≠ [] := by
              intro h; have := congrArg List.length h; simp at this; omega
            rw [List.getLast?_append_of_ne_nil _ hne] at hx
            exact List.eq_of_mem_replicate (List.mem_of_getLast? hx)

/-- Evaluating `maxTri` on a canonical decomposition `pre ++ v ++ c^i` returns `(v, i)`. -/
theorem maxTri_eval {pre : List TriSym} {v : List Bool} {i : ℕ}
    (hlast : ∀ x, pre.getLast? = some x → x = TriSym.c)
    (hnil : v = [] → pre = []) :
    maxTri (pre ++ v.map boolToTri ++ List.replicate i TriSym.c) = (v, i) := by
  have hvFold : ∀ (bs : List Bool) (acc : List Bool),
      (bs.map boolToTri).foldl triAppend (acc, 0) = (acc ++ bs, 0) := by
    intro bs; induction bs using List.reverseRecOn with
    | nil => intro acc; simp
    | append_singleton bs b ih =>
        intro acc; cases b <;> simp [boolToTri, triAppend, ih, List.append_assoc]
  have hcFold : ∀ (k : ℕ) (bs : List Bool) (m : ℕ),
      (List.replicate k TriSym.c).foldl triAppend (bs, m) = (bs, m + k) := by
    intro k; induction k with
    | zero => intro _ _; simp
    | succ k ih =>
        intro bs m; rw [List.replicate_succ', List.foldl_append]; simp [triAppend, ih]; omega
  by_cases hp : pre = []
  · subst hp; simp only [maxTri, List.nil_append, List.foldl_append]
    rw [hvFold v [], List.nil_append, hcFold i v 0]; simp
  · cases hv : v with
    | nil => exact absurd (hnil hv) hp
    | cons b₀ v' =>
        have hiPos : 0 < (maxTri pre).2 := by
          obtain ⟨p₀, hpEq, _, _⟩ := maxTri_decomp pre
          rcases hmp : maxTri pre with ⟨vp, ip⟩
          simp only [hmp] at hpEq ⊢
          by_contra hi0
          have hip0 : ip = 0 := by omega
          subst hip0; simp only [List.replicate_zero, List.append_nil] at hpEq
          have hgl := List.getLast?_isSome.mpr hp
          obtain ⟨lastS, hls⟩ := Option.isSome_iff_exists.mp hgl
          have hsc := hlast lastS hls
          rw [hpEq] at hls
          cases hvp : vp.reverse with
          | nil =>
              have hvpn : vp = [] := List.reverse_eq_nil_iff.mp hvp
              have hmp1 : (maxTri pre).1 = [] := by rw [hmp]; exact hvpn
              obtain ⟨p1, hp1Eq, _, hp1Nil⟩ := maxTri_decomp pre
              rw [hp1Nil hmp1, hmp, hvpn] at hp1Eq; simp at hp1Eq; exact hp hp1Eq
          | cons lb _ =>
              have hneM : vp.map boolToTri ≠ [] := by
                intro h; simp at h; subst h; simp at hvp
              rw [List.getLast?_append_of_ne_nil _ hneM] at hls
              obtain ⟨b, _, hbEq⟩ := List.mem_map.mp (List.mem_of_getLast? hls)
              rw [hsc] at hbEq; cases b <;> cases hbEq
        have hiNe : (maxTri pre).2 ≠ 0 := by omega
        simp only [maxTri, List.foldl_append, List.map_cons, List.foldl_cons]
        have hstep0 : triAppend (maxTri pre) (boolToTri b₀) = ([b₀], 0) := by
          cases b₀ <;> simp [boolToTri, triAppend, hiNe]
        change (List.replicate i TriSym.c).foldl triAppend
          ((v'.map boolToTri).foldl triAppend (triAppend (maxTri pre) (boolToTri b₀))) = _
        rw [hstep0, hvFold v' [b₀], hcFold i ([b₀] ++ v') 0]; simp

/-- Summary `(v.length, i, relBlocks v)` for `K5` (`Theorem 15`). -/
def k5Summary (w : List TriSym) : ℕ × ℕ × List (ℕ × ℕ) :=
  let (v, i) := maxTri w
  (v.length, i, relBlocks v)

/-- Fixed-size streaming transition on `(vLen, cLen, relBlocks v)` for `K5` (`Theorem 15`). -/
def k5Step (n : ℕ) (st : ℕ × ℕ × List (ℕ × ℕ)) (sym : TriSym) : ℕ × ℕ × List (ℕ × ℕ) :=
  let (vLen₁, cLen₁, rb₁) :=
    if st.1 + st.2.1 < n then st
    else if 0 < st.1 then (st.1 - 1, st.2.1, relBlocksTail st.2.2)
    else (0, st.2.1 - 1, [])
  match sym with
  | .c => (vLen₁, cLen₁ + 1, rb₁)
  | .a => if cLen₁ = 0 then (vLen₁ + 1, 0, relBlocksSnocTrue vLen₁ rb₁) else (1, 0, [(0, 1)])
  | .b => if cLen₁ = 0 then (vLen₁ + 1, 0, relBlocksSnocFalse vLen₁ rb₁) else (1, 0, [])

/-- Exact step invariant for `k5Step n` on fixed-size window slides `w ↦ w.tail ++ [sym]` (`|w| = n ≥ 1`). -/
theorem k5Step_spec {n : ℕ} (hn : 1 ≤ n) {w : List TriSym} (hw : w.length = n) (sym : TriSym) :
    k5Step n (k5Summary w) sym = k5Summary (w.tail ++ [sym]) := by
  obtain ⟨pre, hdecomp, hpreC, hvNil⟩ := maxTri_decomp w
  rcases hms : maxTri w with ⟨v, i⟩
  simp only [hms] at hdecomp hvNil
  have hlenEq : pre.length + v.length + i = n := by
    have := congrArg List.length hdecomp
    simp only [hw, List.length_append, List.length_map, List.length_replicate] at this; omega
  have htailMax : ∃ v₁ i₁, maxTri w.tail = (v₁, i₁) ∧
      (v₁.length, i₁, relBlocks v₁) =
        (if v.length + i < n then (v.length, i, relBlocks v)
         else if 0 < v.length then (v.length - 1, i, relBlocksTail (relBlocks v))
         else (0, i - 1, [])) := by
    by_cases hprePos : v.length + i < n
    · cases pre with
      | nil => simp at hlenEq; omega
      | cons p0 pre' =>
          have hwt : w.tail = pre' ++ v.map boolToTri ++ List.replicate i TriSym.c := by
            rw [hdecomp]; rfl
          have hmt : maxTri w.tail = (v, i) := by
            rw [hwt]
            refine maxTri_eval (fun x hx => hpreC x ?_) (fun hv0 => by cases hvNil hv0)
            cases pre' with | nil => simp at hx | cons _ _ => rw [List.getLast?_cons_cons]; exact hx
          exact ⟨v, i, hmt, by simp [hprePos]⟩
    · have hpre0 : pre = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hpre0
      by_cases hvPos : 0 < v.length
      · cases v with
        | nil => simp at hvPos
        | cons b v' =>
            have hwt : w.tail = [] ++ v'.map boolToTri ++ List.replicate i TriSym.c := by
              rw [hdecomp]; rfl
            have hnp : ¬ (v'.length + 1 + i < n) := by simpa using hprePos
            exact ⟨v', i, hwt ▸ maxTri_eval (by simp) (fun _ => rfl),
              by simp [hnp]; exact relBlocks_tail (b :: v')⟩
      · have hv0 : v = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hv0
        obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        have hwt : w.tail = [] ++ ([] : List Bool).map boolToTri ++ List.replicate i' TriSym.c := by
          rw [hdecomp]; simp [List.replicate_succ]
        have hnp : ¬ (i' + 1 < n) := by simpa using hprePos
        exact ⟨[], i', hwt ▸ maxTri_eval (by simp) (fun _ => rfl), by simp [hnp, relBlocks]⟩
  obtain ⟨v₁, i₁, hmt1, hst1⟩ := htailMax
  have hsnoc : maxTri (w.tail ++ [sym]) = triAppend (v₁, i₁) sym := by simp [maxTri, ← hmt1]
  simp only [k5Summary, hms, k5Step, ← hst1, hsnoc]
  cases sym with
  | c => simp [triAppend]
  | a =>
      by_cases hi0 : i₁ = 0
      · subst hi0; simp [triAppend, relBlocks_snoc_true]
      · simp [triAppend, hi0, relBlocks, leadingBs]
  | b =>
      by_cases hi0 : i₁ = 0
      · subst hi0; simp [triAppend, relBlocks_snoc_false]
      · simp [triAppend, hi0, relBlocks]

/-- **Theorem 15 (Fixed-Window Streaming Upper Bound, GJL18):** `FL a₀ K5 n ∈ O((log₂ n)^2)`. -/
theorem gjl18_theorem15_FL_upper_bound (a₀ : TriSym) :
    IsBigO (FL a₀ K5) (fun n => (Nat.log 2 n) ^ 2) := by
  refine ⟨15, 2, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  let S := Fin (n + 1) × Fin (n + 1) × RelBlocksCode n
  let toRaw : S → ℕ × ℕ × List (ℕ × ℕ) := fun st =>
    (st.1.val, st.2.1.val, decodeRelBlocks n st.2.2)
  let fromRaw : ℕ × ℕ × List (ℕ × ℕ) → S := fun st =>
    (if h1 : st.1 ≤ n then ⟨st.1, by omega⟩ else ⟨0, by omega⟩,
     if h2 : st.2.1 ≤ n then ⟨st.2.1, by omega⟩ else ⟨0, by omega⟩,
     encodeRelBlocks n st.2.2)
  have hround : ∀ w : List TriSym, w.length = n → toRaw (fromRaw (k5Summary w)) = k5Summary w := by
    intro w hw
    obtain ⟨pre, hdecomp, _, _⟩ := maxTri_decomp w
    rcases hms : maxTri w with ⟨v, i⟩
    simp only [hms] at hdecomp
    have hlen : pre.length + v.length + i = n := by
      have := congrArg List.length hdecomp
      simp only [hw, List.length_append, List.length_map, List.length_replicate] at this; omega
    have hvle : v.length ≤ n := by omega
    have hile : i ≤ n := by omega
    have hrbLen : (relBlocks v).length ≤ Nat.log 2 n + 1 :=
      le_trans (relBlocks_length_le v) (Nat.add_le_add_right (Nat.log_mono_right hvle) 1)
    have hrbBnd : ∀ x ∈ relBlocks v, x.1 ≤ n ∧ x.2 ≤ n := fun x hx => by
      have h := relBlocks_coords_le hx; exact ⟨le_trans h.1 hvle, le_trans h.2 hvle⟩
    simp only [toRaw, fromRaw, k5Summary, hms, hvle, hile, ↓reduceDIte,
      decodeRelBlocks_encodeRelBlocks n hrbLen hrbBnd]
  let D : RS59DFA S TriSym := {
    start := fromRaw (k5Summary (List.replicate n a₀))
    step := fun st sym => fromRaw (k5Step n (toRaw st) sym)
    accept := fun st =>
      let r := toRaw st
      decide (r.1 + r.2.1 = n ∧ r.2.2.any (fun p => decide (p.1 = 0)))
  }
  have heval : ∀ u : List TriSym, D.eval u = fromRaw (k5Summary (lastN a₀ n u)) := by
    intro u; induction u using List.reverseRecOn with
    | nil => rw [show lastN a₀ n [] = List.replicate n a₀ by simp [lastN]]; rfl
    | append_singleton u sym ih =>
        have hst : D.eval (u ++ [sym]) = D.step (D.eval u) sym := by simp [RS59DFA.eval]
        rw [hst, ih]
        change fromRaw (k5Step n (toRaw (fromRaw (k5Summary (lastN a₀ n u)))) sym) = _
        rw [hround _ (lastN_length a₀ n u), k5Step_spec hn1 (lastN_length a₀ n u) sym,
          lastN_snoc a₀ hn1 u sym]
  have hacc : ∀ u : List TriSym, D.accepts u ↔ u ∈ fixedLang a₀ K5 n := fun u => by
    unfold RS59DFA.accepts; rw [heval u]
    let wn := lastN a₀ n u
    change decide ((toRaw (fromRaw (k5Summary wn))).1 + (toRaw (fromRaw (k5Summary wn))).2.1 = n ∧
      (toRaw (fromRaw (k5Summary wn))).2.2.any (fun p => decide (p.1 = 0))) = true ↔ wn ∈ K5
    rw [hround wn (lastN_length a₀ n u)]
    obtain ⟨pre, hdecomp, _, _⟩ := maxTri_decomp wn
    rcases hms : maxTri wn with ⟨v, i⟩
    simp only [hms] at hdecomp
    have hlen : pre.length + v.length + i = n := by
      have := congrArg List.length hdecomp
      simp only [wn, lastN_length, List.length_append, List.length_map, List.length_replicate] at this
      omega
    simp only [k5Summary, hms, decide_eq_true_eq, List.any_eq_true]
    constructor
    · rintro ⟨heqN, ⟨⟨p0, ℓ⟩, hmem, hp0⟩⟩
      have hpre0 : pre = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hpre0; simp at hp0; subst hp0
      exact ⟨v, i, (mem_L5_iff_exists_relBlocks_zero v).mpr ⟨ℓ, hmem⟩, by simpa using hdecomp⟩
    · rintro ⟨v', i', hv', hw'⟩
      have hmt : maxTri wn = (v', i') := by
        rw [show wn = [] ++ v'.map boolToTri ++ List.replicate i' TriSym.c by simpa using hw']
        exact maxTri_eval (by simp) (fun _ => rfl)
      rw [hms] at hmt; rcases Prod.mk.inj hmt with ⟨rfl, rfl⟩
      obtain ⟨ℓ, hrel⟩ := (mem_L5_iff_exists_relBlocks_zero v).mp hv'
      have hlen' : v.length + i = n := by
        have := congrArg List.length hw'
        simp only [wn, lastN_length, List.length_append, List.length_map, List.length_replicate] at this
        exact this.symm
      exact ⟨hlen', ⟨(0, ℓ), hrel, rfl⟩⟩
  have hcard := fixedMinStates_le_of_dfa a₀ K5 n D hacc
  have hScard : Fintype.card S = (n + 1) * (n + 1) * ((n + 1) * (n + 1) + 1) ^ (Nat.log 2 n + 1) := by
    simp [S, RelBlocksCode, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, mul_assoc]
  have hFL : FL a₀ K5 n ≤ Nat.log 2 ((n + 1) * (n + 1) * ((n + 1) * (n + 1) + 1) ^ (Nat.log 2 n + 1)) := by
    unfold FL; rw [← hScard]; exact Nat.log_mono_right hcard
  have hlog_n : 1 ≤ Nat.log 2 n := by
    have h := Nat.log_mono_right (b := 2) hn; rw [show Nat.log 2 2 = 1 by decide] at h; exact h
  have hsucc := log2_succ_le n
  have hlog_base := log2_sq_succ_add_one_le n
  have h1 := log2_mul_le ((n + 1) * (n + 1)) (((n + 1) * (n + 1) + 1) ^ (Nat.log 2 n + 1))
  have h1b := log2_mul_le (n + 1) (n + 1)
  have h2 := log2_pow_le ((n + 1) * (n + 1) + 1) (Nat.log 2 n + 1)
  have h3 : (Nat.log 2 n + 1) * (Nat.log 2 ((n + 1) * (n + 1) + 1) + 1) ≤
      (Nat.log 2 n + 1) * (2 * Nat.log 2 n + 5) := Nat.mul_le_mul_left _ (by omega)
  dsimp only; nlinarith

/-- Four-letter alphabet `{#, a, b, $}` for GJL18 Theorem 16 (`L'`). -/
inductive QuadSym : Type
  -- Left marker `#`.
  | hash
  -- Letter `a`.
  | a
  -- Letter `b`.
  | b
  -- Right marker `$`.
  | dollar
  deriving DecidableEq, Repr

/-- `Fintype` instance on `QuadSym`. -/
instance quadSymFintype : Fintype QuadSym :=
  Fintype.ofList [.hash, .a, .b, .dollar] (by intro x; cases x <;> simp)

/-- Embedding `Bool → QuadSym` (`true ↦ a`, `false ↦ b`). -/
def boolToQuad : Bool → QuadSym
  | true => .a
  | false => .b

/-- Language `L' = { #^j rev(u) v $^i | u ∈ L5, i ≥ 0, v ∈ {a,b}^i, j ≥ 1 }` of GJL18 Theorem 16. -/
def LPrime : Set (List QuadSym) :=
  { x | ∃ (j i : ℕ) (u v : List Bool), 1 ≤ j ∧ u ∈ L5 ∧ v.length = i ∧
    x = List.replicate j QuadSym.hash ++ (u.reverse ++ v).map boolToQuad ++
      List.replicate i QuadSym.dollar }

/-- Number of trailing `false` (`b`) symbols at the end of `w` (`= leadingBs w.reverse`). -/
def trailingBs (w : List Bool) : ℕ :=
  leadingBs w.reverse

/-- Prepending `false` to `u` shifts all relevant blocks right by `1`. -/
theorem relBlocks_cons_false (u : List Bool) :
    relBlocks (false :: u) = (relBlocks u).map (fun p => (p.1 + 1, p.2)) := by
  have hpw : ((relBlocks u).map (fun p => (p.1 + 1, p.2))).Pairwise (fun a b => a.1 < b.1) := by
    rw [List.pairwise_map]; exact (relBlocks_pairwise_lt u).imp (by intro a b h; dsimp only; omega)
  apply list_eq_of_pairwise_fst_lt (relBlocks_pairwise_lt (false :: u)) hpw
  rintro ⟨p, ℓ⟩; rw [mem_relBlocks_iff, List.mem_map]
  constructor
  · rintro ⟨hp, hget, rfl, hle⟩
    cases p with
    | zero => simp at hget
    | succ p' =>
        exact ⟨(p', 1 + leadingBs (u.drop (p' + 1))),
          mem_relBlocks_iff.mpr ⟨by simp at hp; omega, hget, rfl, by simp at hle; omega⟩, rfl⟩
  · rintro ⟨⟨p', ℓ'⟩, hmem, heq⟩
    simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
    obtain ⟨hp', hget, rfl, hle⟩ := mem_relBlocks_iff.mp hmem
    exact ⟨by simp; omega, hget, rfl, by simp; omega⟩

/-- Prepending `true` to `u` shifts all old relevant blocks right by `1` and prepends `(0, 1 + leadingBs u)`
iff `u.length + 1 ≤ 2 * (1 + leadingBs u)`. -/
theorem relBlocks_cons_true (u : List Bool) :
    relBlocks (true :: u) =
      (if u.length + 1 ≤ 2 * (1 + leadingBs u) then [(0, 1 + leadingBs u)] else []) ++
        (relBlocks u).map (fun p => (p.1 + 1, p.2)) := by
  have hpwR : ((relBlocks u).map (fun p => (p.1 + 1, p.2))).Pairwise (fun a b => a.1 < b.1) := by
    rw [List.pairwise_map]; exact (relBlocks_pairwise_lt u).imp (by intro a b h; dsimp only; omega)
  have hpw : ((if u.length + 1 ≤ 2 * (1 + leadingBs u) then [(0, 1 + leadingBs u)] else ([] : List (ℕ × ℕ))) ++
      (relBlocks u).map (fun p : ℕ × ℕ => (p.1 + 1, p.2))).Pairwise (fun a b : ℕ × ℕ => a.1 < b.1) := by
    by_cases h0 : u.length + 1 ≤ 2 * (1 + leadingBs u)
    · rw [ite_eq_left_iff.mpr (fun hc => absurd h0 hc), List.singleton_append]
      refine List.pairwise_cons.mpr ⟨fun b hb => ?_, hpwR⟩
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb; dsimp only; omega
    · rw [ite_eq_right_iff.mpr (fun hc => absurd hc h0), List.nil_append]; exact hpwR
  apply list_eq_of_pairwise_fst_lt (relBlocks_pairwise_lt (true :: u)) hpw
  rintro ⟨p, ℓ⟩; rw [mem_relBlocks_iff, List.mem_append, List.mem_map]
  constructor
  · rintro ⟨hp, hget, rfl, hle⟩
    cases p with
    | zero =>
        left
        have h0 : u.length + 1 ≤ 2 * (1 + leadingBs u) := by simpa using hle
        rw [ite_eq_left_iff.mpr (fun hc => absurd h0 hc)]; simp
    | succ p' =>
        right
        exact ⟨(p', 1 + leadingBs (u.drop (p' + 1))),
          mem_relBlocks_iff.mpr ⟨by simp at hp; omega, hget, rfl, by simp at hle; omega⟩, rfl⟩
  · rintro (hL | ⟨⟨p', ℓ'⟩, hmem, heq⟩)
    · by_cases h0 : u.length + 1 ≤ 2 * (1 + leadingBs u)
      · rw [ite_eq_left_iff.mpr (fun hc => absurd h0 hc), List.mem_singleton, Prod.mk.injEq] at hL
        rcases hL with ⟨rfl, rfl⟩; exact ⟨by simp, rfl, rfl, by simpa using h0⟩
      · rw [ite_eq_right_iff.mpr (fun hc => absurd hc h0)] at hL; cases hL
    · simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
      obtain ⟨hp', hget, rfl, hle⟩ := mem_relBlocks_iff.mp hmem
      exact ⟨by simp; omega, hget, rfl, by simp; omega⟩

/-- Single-symbol right-append update for the maximal `#^j w $^i` suffix `(j, w, i)`. -/
def quadAppend (jwi : ℕ × List Bool × ℕ) : QuadSym → ℕ × List Bool × ℕ
  | .dollar => (jwi.1, jwi.2.1, jwi.2.2 + 1)
  | .hash => if jwi.2.1 = [] ∧ jwi.2.2 = 0 then (jwi.1 + 1, [], 0) else (1, [], 0)
  | .a => if jwi.2.2 = 0 then (jwi.1, jwi.2.1 ++ [true], 0) else (0, [true], 0)
  | .b => if jwi.2.2 = 0 then (jwi.1, jwi.2.1 ++ [false], 0) else (0, [false], 0)

/-- Maximal `#^j w $^i` suffix `(j, w, i)` of `x : List QuadSym`. -/
def maxQuad (x : List QuadSym) : ℕ × List Bool × ℕ :=
  x.foldl quadAppend (0, [], 0)

/-- Structural decomposition produced by `maxQuad x`. -/
theorem maxQuad_decomp (x : List QuadSym) :
    ∃ pre : List QuadSym,
      x = pre ++ List.replicate (maxQuad x).1 QuadSym.hash ++
        (maxQuad x).2.1.map boolToQuad ++ List.replicate (maxQuad x).2.2 QuadSym.dollar ∧
      ((maxQuad x).1 = 0 → (maxQuad x).2.1 = [] → pre = []) ∧
      (∀ s, pre.getLast? = some s → s ≠ QuadSym.hash ∧ ((maxQuad x).1 = 0 → s = QuadSym.dollar)) := by
  induction x using List.reverseRecOn with
  | nil => exact ⟨[], rfl, fun _ _ => rfl, by simp⟩
  | append_singleton x s ih =>
      obtain ⟨pre, hx, hnil, hlast⟩ := ih
      have hsnoc : maxQuad (x ++ [s]) = quadAppend (maxQuad x) s := by simp [maxQuad]
      rw [hsnoc]
      rcases hmx : maxQuad x with ⟨j, w, i⟩
      simp only [hmx] at hx hnil hlast
      cases s with
      | dollar =>
          refine ⟨pre, ?_, hnil, hlast⟩
          conv_lhs => rw [hx]
          simp [quadAppend, List.append_assoc, List.replicate_succ']
      | hash =>
          by_cases hwi : w = [] ∧ i = 0
          · rcases hwi with ⟨rfl, rfl⟩
            refine ⟨pre, ?_, by simp [quadAppend], fun s' hs' => ⟨(hlast s' hs').1, by simp [quadAppend]⟩⟩
            conv_lhs => rw [hx]
            simp [quadAppend, List.append_assoc, List.replicate_succ']
          · refine ⟨x, by simp [quadAppend, hwi], by simp [quadAppend, hwi],
              fun s' hs' => ⟨?_, by simp [quadAppend, hwi]⟩⟩
            rw [hx] at hs'
            by_cases hi0 : 0 < i
            · have hne : List.replicate i QuadSym.dollar ≠ [] := by
                intro h; have := congrArg List.length h; simp at this; omega
              rw [List.getLast?_append_of_ne_nil _ hne] at hs'
              rw [List.eq_of_mem_replicate (List.mem_of_getLast? hs')]; decide
            · have hiEq : i = 0 := by omega
              subst hiEq; simp only [List.replicate_zero, List.append_nil] at hs'
              have hwne : w.map boolToQuad ≠ [] := fun h =>
                hwi ⟨List.eq_nil_of_length_eq_zero (by simpa using congrArg List.length h), rfl⟩
              rw [List.getLast?_append_of_ne_nil _ hwne] at hs'
              obtain ⟨b, _, rfl⟩ := List.mem_map.mp (List.mem_of_getLast? hs')
              cases b <;> decide
      | a =>
          by_cases hi0 : i = 0
          · subst hi0
            refine ⟨pre, ?_, by simp [quadAppend], hlast⟩
            conv_lhs => rw [hx]
            simp [quadAppend, boolToQuad, List.append_assoc]
          · refine ⟨x, by simp [quadAppend, hi0, boolToQuad], by simp [quadAppend, hi0], fun s' hs' => ?_⟩
            rw [hx] at hs'
            have hne : List.replicate i QuadSym.dollar ≠ [] := by
              intro h; have := congrArg List.length h; simp at this; omega
            rw [List.getLast?_append_of_ne_nil _ hne] at hs'
            have hsd := List.eq_of_mem_replicate (List.mem_of_getLast? hs')
            exact ⟨by rw [hsd]; decide, fun _ => hsd⟩
      | b =>
          by_cases hi0 : i = 0
          · subst hi0
            refine ⟨pre, ?_, by simp [quadAppend], hlast⟩
            conv_lhs => rw [hx]
            simp [quadAppend, boolToQuad, List.append_assoc]
          · refine ⟨x, by simp [quadAppend, hi0, boolToQuad], by simp [quadAppend, hi0], fun s' hs' => ?_⟩
            rw [hx] at hs'
            have hne : List.replicate i QuadSym.dollar ≠ [] := by
              intro h; have := congrArg List.length h; simp at this; omega
            rw [List.getLast?_append_of_ne_nil _ hne] at hs'
            have hsd := List.eq_of_mem_replicate (List.mem_of_getLast? hs')
            exact ⟨by rw [hsd]; decide, fun _ => hsd⟩

/-- Evaluating `maxQuad` on a canonical decomposition `pre ++ #^j ++ w ++ $^i` returns `(j, w, i)`. -/
theorem maxQuad_eval {pre : List QuadSym} {j i : ℕ} {w : List Bool}
    (hnil : j = 0 → w = [] → pre = [])
    (hlast : ∀ s, pre.getLast? = some s → s ≠ QuadSym.hash ∧ (j = 0 → s = QuadSym.dollar)) :
    maxQuad (pre ++ List.replicate j QuadSym.hash ++ w.map boolToQuad ++
      List.replicate i QuadSym.dollar) = (j, w, i) := by
  have hhFold : ∀ (k m : ℕ),
      (List.replicate k QuadSym.hash).foldl quadAppend (m, [], 0) = (m + k, [], 0) := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih => intro m; rw [List.replicate_succ', List.foldl_append]; simp [quadAppend, ih]; omega
  have hwFold : ∀ (bs : List Bool) (m : ℕ) (acc : List Bool),
      (bs.map boolToQuad).foldl quadAppend (m, acc, 0) = (m, acc ++ bs, 0) := by
    intro bs; induction bs using List.reverseRecOn with
    | nil => intro _ _; simp
    | append_singleton bs b ih => intro m acc; cases b <;> simp [boolToQuad, quadAppend, ih, List.append_assoc]
  have hdFold : ∀ (k m : ℕ) (bs : List Bool) (d : ℕ),
      (List.replicate k QuadSym.dollar).foldl quadAppend (m, bs, d) = (m, bs, d + k) := by
    intro k; induction k with
    | zero => intro _ _ _; simp
    | succ k ih => intro m bs d; rw [List.replicate_succ', List.foldl_append]; simp [quadAppend, ih]; omega
  by_cases hp : pre = []
  · subst hp; simp only [maxQuad, List.nil_append, List.foldl_append]
    rw [hhFold j 0, Nat.zero_add, hwFold w j [], List.nil_append, hdFold i j w 0]; simp
  · obtain ⟨lastS, hls⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hp)
    obtain ⟨hnh, hjd⟩ := hlast lastS hls
    obtain ⟨p₀, hpEq, hpNil, _⟩ := maxQuad_decomp pre
    rcases hmp : maxQuad pre with ⟨jp, wp, ip⟩
    simp only [hmp] at hpEq hpNil
    cases hj : j with
    | succ j' =>
        have hnotWI : ¬ (wp = [] ∧ ip = 0) := by
          rintro ⟨rfl, rfl⟩
          by_cases hjp0 : jp = 0
          · subst hjp0; rw [hpNil rfl rfl] at hpEq; simp at hpEq; exact hp hpEq
          · have hneH : List.replicate jp QuadSym.hash ≠ [] := by
              intro h; have := congrArg List.length h; simp at this; exact hjp0 this
            simp only [List.map_nil, List.replicate_zero, List.append_nil] at hpEq
            rw [hpEq, List.getLast?_append_of_ne_nil _ hneH] at hls
            exact hnh (List.eq_of_mem_replicate (List.mem_of_getLast? hls))
        simp only [maxQuad, List.foldl_append, List.replicate_succ, List.foldl_cons]
        change (List.replicate i QuadSym.dollar).foldl quadAppend
          ((w.map boolToQuad).foldl quadAppend
            ((List.replicate j' QuadSym.hash).foldl quadAppend
              (quadAppend (maxQuad pre) QuadSym.hash))) = _
        rw [hmp]; simp only [quadAppend, hnotWI, ↓reduceIte]
        rw [hhFold j' 1, show 1 + j' = j' + 1 by omega, hwFold w (j' + 1) [], List.nil_append,
          hdFold i (j' + 1) w 0]; simp
    | zero =>
        cases hw : w with
        | nil => exact absurd (hnil hj hw) hp
        | cons b₀ w' =>
            have hlsD : lastS = QuadSym.dollar := hjd hj
            have hipNe : ip ≠ 0 := by
              intro hip0; subst hip0
              simp only [List.replicate_zero, List.append_nil] at hpEq
              cases hwp : wp with
              | nil =>
                  by_cases hjp0 : jp = 0
                  · subst hjp0; rw [hpNil rfl hwp, hwp] at hpEq; simp at hpEq; exact hp hpEq
                  · have hneH : List.replicate jp QuadSym.hash ≠ [] := by
                      intro h; have := congrArg List.length h; simp at this; exact hjp0 this
                    rw [hwp] at hpEq; simp only [List.map_nil, List.append_nil] at hpEq
                    rw [hpEq, List.getLast?_append_of_ne_nil _ hneH] at hls
                    have := List.eq_of_mem_replicate (List.mem_of_getLast? hls)
                    rw [hlsD] at this; cases this
              | cons bw wps =>
                  have hneW : (bw :: wps).map boolToQuad ≠ [] := by simp
                  rw [hwp] at hpEq
                  rw [hpEq, List.getLast?_append_of_ne_nil _ hneW] at hls
                  obtain ⟨b, _, hbEq⟩ := List.mem_map.mp (List.mem_of_getLast? hls)
                  rw [hlsD] at hbEq; cases b <;> cases hbEq
            simp only [maxQuad, List.replicate_zero, List.append_nil, List.foldl_append,
              List.map_cons, List.foldl_cons]
            change (List.replicate i QuadSym.dollar).foldl quadAppend
              ((w'.map boolToQuad).foldl quadAppend (quadAppend (maxQuad pre) (boolToQuad b₀))) = _
            rw [hmp]
            have hst0 : quadAppend (jp, wp, ip) (boolToQuad b₀) = (0, [b₀], 0) := by
              cases b₀ <;> simp [boolToQuad, quadAppend, hipNe]
            rw [hst0, hwFold w' 0 [b₀], hdFold i 0 ([b₀] ++ w') 0]; simp

/-- Variable-size streaming summary for `L'` (`Theorem 16`, with `[GJL18-E9]` `$`-reset). -/
def t16Summary (x : List QuadSym) : ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ) :=
  let (j, w, i) := maxQuad x
  if j = 0 then (x.length, 0, w.length, i, 0, [])
  else (x.length, j, w.length, i, trailingBs w, relBlocks w.reverse)

/-- One-step transition on `t16Summary` under `wndStep` (`Theorem 16`, including `[GJL18-E9]`). -/
def t16Step (st : ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ)) :
    Option QuadSym → ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ)
  | none =>
      let (len, j, wLen, i, tb, rb) := st
      if len = 0 then (0, 0, 0, 0, 0, [])
      else if j + wLen + i < len then (len - 1, j, wLen, i, tb, rb)
      else if 2 ≤ j then (len - 1, j - 1, wLen, i, tb, rb)
      else if j = 1 then (len - 1, 0, wLen, i, 0, [])
      else if 0 < wLen then (len - 1, 0, wLen - 1, i, 0, [])
      else (len - 1, 0, 0, i - 1, 0, [])
  | some .dollar =>
      let (len, j, wLen, i, tb, rb) := st
      (len + 1, j, wLen, i + 1, tb, rb)
  | some .hash =>
      let (len, j, wLen, i, _, _) := st
      if wLen = 0 ∧ i = 0 then (len + 1, j + 1, 0, 0, 0, []) else (len + 1, 1, 0, 0, 0, [])
  | some .a =>
      let (len, j, wLen, i, tb, rb) := st
      if 0 < i then (len + 1, 0, 1, 0, 0, [])
      else if j = 0 then (len + 1, 0, wLen + 1, 0, 0, [])
      else
        let rb' := (if wLen + 1 ≤ 2 * (1 + tb) then [(0, 1 + tb)] else []) ++
          rb.map (fun p => (p.1 + 1, p.2))
        (len + 1, j, wLen + 1, 0, 0, rb')
  | some .b =>
      let (len, j, wLen, i, tb, rb) := st
      if 0 < i then (len + 1, 0, 1, 0, 0, [])
      else if j = 0 then (len + 1, 0, wLen + 1, 0, 0, [])
      else (len + 1, j, wLen + 1, 0, tb + 1, rb.map (fun p => (p.1 + 1, p.2)))

/-- Exact congruence of `t16Step` with `t16Summary ∘ wndStep` (`Theorem 16` + `[GJL18-E9]`). -/
theorem t16Step_spec (x : List QuadSym) (sym : Option QuadSym) :
    t16Step (t16Summary x) sym = t16Summary (wndStep x sym) := by
  obtain ⟨pre, hdecomp, hpreNil, hpreLast⟩ := maxQuad_decomp x
  rcases hms : maxQuad x with ⟨j, w, i⟩
  simp only [hms] at hdecomp hpreNil hpreLast
  have hpreLast' : ∀ s, pre.getLast? = some s → s ≠ QuadSym.hash ∧ (j = 0 → s = QuadSym.dollar) :=
    hpreLast
  have hlenEq : pre.length + j + w.length + i = x.length := by
    have := congrArg List.length hdecomp
    simp only [List.length_append, List.length_replicate, List.length_map] at this; omega
  cases sym with
  | none =>
      simp only [wndStep, t16Summary, hms, t16Step]
      cases x with
      | nil =>
          simp only [List.length_nil] at hlenEq
          have hj0 : j = 0 := by omega
          have hw0 : w = [] := List.eq_nil_of_length_eq_zero (by omega)
          have hi0 : i = 0 := by omega
          subst hj0; subst hw0; subst hi0; simp [maxQuad]
      | cons s0 x' =>
          simp only [List.length_cons] at hlenEq
          by_cases hprePos : j + w.length + i < x'.length + 1
          · cases pre with
            | nil => simp at hlenEq; omega
            | cons p0 pre' =>
                have htail : x' = pre' ++ List.replicate j QuadSym.hash ++ w.map boolToQuad ++
                    List.replicate i QuadSym.dollar := by
                  simp only [List.cons_append, List.cons.injEq] at hdecomp; exact hdecomp.2
                have hmt : maxQuad x' = (j, w, i) := by
                  rw [htail]
                  refine maxQuad_eval (fun hj0 hw0 => by cases hpreNil hj0 hw0) (fun s hs => hpreLast' s ?_)
                  cases pre' with | nil => simp at hs | cons _ _ => rw [List.getLast?_cons_cons]; exact hs
                by_cases hj0 : j = 0 <;> (simp [hj0, hmt]; try omega)
          · have hpre0 : pre = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst hpre0
            by_cases hj2 : 2 ≤ j
            · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
              have htail : x' = [] ++ List.replicate j' QuadSym.hash ++ w.map boolToQuad ++
                  List.replicate i QuadSym.dollar := by
                simp only [List.nil_append, List.replicate_succ, List.cons_append, List.cons.injEq] at hdecomp
                simpa using hdecomp.2
              have hmt : maxQuad x' = (j', w, i) := htail ▸ maxQuad_eval (fun _ _ => rfl) (by simp)
              have hj'ne : j' ≠ 0 := by omega
              simp [hj'ne, hj2, hmt]; omega
            · by_cases hj1 : j = 1
              · subst hj1
                have htail : x' = [] ++ List.replicate 0 QuadSym.hash ++ w.map boolToQuad ++
                    List.replicate i QuadSym.dollar := by
                  simp only [List.nil_append, List.replicate_one, List.cons_append, List.cons.injEq] at hdecomp
                  simpa using hdecomp.2
                have hmt : maxQuad x' = (0, w, i) := htail ▸ maxQuad_eval (fun _ _ => rfl) (by simp)
                have hnp : ¬ (1 + w.length + i < x'.length + 1) := by simpa using hprePos
                simp [hmt]; omega
              · have hj0 : j = 0 := by omega
                subst hj0
                by_cases hwPos : 0 < w.length
                · cases w with
                  | nil => simp at hwPos
                  | cons b w' =>
                      have htail : x' = [] ++ List.replicate 0 QuadSym.hash ++ w'.map boolToQuad ++
                          List.replicate i QuadSym.dollar := by
                        simp only [List.nil_append, List.replicate_zero, List.map_cons,
                          List.cons_append, List.cons.injEq] at hdecomp; simpa using hdecomp.2
                      have hmt : maxQuad x' = (0, w', i) := htail ▸ maxQuad_eval (fun _ _ => rfl) (by simp)
                      have hnp : ¬ (w'.length + 1 + i < x'.length + 1) := by simpa using hprePos
                      simp [hmt]; omega
                · have hw0 : w = [] := List.eq_nil_of_length_eq_zero (by omega)
                  subst hw0
                  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by simp at hlenEq; omega⟩
                  have htail : x' = [] ++ List.replicate 0 QuadSym.hash ++ ([] : List Bool).map boolToQuad ++
                      List.replicate i' QuadSym.dollar := by
                    simp only [List.nil_append, List.replicate_zero, List.map_nil,
                      List.replicate_succ, List.cons.injEq] at hdecomp; simpa using hdecomp.2
                  have hmt : maxQuad x' = (0, [], i') := htail ▸ maxQuad_eval (fun _ _ => rfl) (by simp)
                  have hnp : ¬ (i' + 1 < x'.length + 1) := by simpa using hprePos
                  simp [hmt]; omega
  | some s =>
      have hsnoc : maxQuad (x ++ [s]) = quadAppend (j, w, i) s := by simp [maxQuad, ← hms]
      simp only [wndStep, t16Summary, hms, hsnoc, List.length_append, List.length_singleton]
      cases s with
      | dollar => by_cases hj0 : j = 0 <;> simp [hj0, t16Step, quadAppend]
      | hash =>
          by_cases hwi : w = [] ∧ i = 0
          · rcases hwi with ⟨rfl, rfl⟩
            by_cases hj0 : j = 0 <;> simp [hj0, t16Step, quadAppend, trailingBs, leadingBs, relBlocks]
          · by_cases hj0 : j = 0 <;> simp [hj0, hwi, t16Step, quadAppend, trailingBs, leadingBs, relBlocks]
      | a =>
          by_cases hi0 : 0 < i
          · have hiNe : i ≠ 0 := by omega
            by_cases hj0 : j = 0 <;> simp [hj0, hi0, hiNe, t16Step, quadAppend]
          · have hiEq : i = 0 := by omega
            subst hiEq
            by_cases hj0 : j = 0
            · simp [hj0, t16Step, quadAppend]
            · simp [hj0, t16Step, quadAppend, trailingBs, leadingBs, relBlocks_cons_true]
      | b =>
          by_cases hi0 : 0 < i
          · have hiNe : i ≠ 0 := by omega
            by_cases hj0 : j = 0 <;> simp [hj0, hi0, hiNe, t16Step, quadAppend]
          · have hiEq : i = 0 := by omega
            subst hiEq
            by_cases hj0 : j = 0
            · simp [hj0, t16Step, quadAppend]
            · simp [hj0, t16Step, quadAppend, trailingBs, leadingBs, relBlocks_cons_false]; omega

/-- Exact acceptance characterization of `LPrime` from `t16Summary x`. -/
theorem mem_LPrime_iff_t16Summary (x : List QuadSym) :
    x ∈ LPrime ↔
      let st := t16Summary x
      1 ≤ st.2.1 ∧ st.2.1 + st.2.2.1 + st.2.2.2.1 = st.1 ∧
      ∃ ℓ, (st.2.2.2.1, ℓ) ∈ st.2.2.2.2.2 := by
  obtain ⟨pre, hdecomp, _, _⟩ := maxQuad_decomp x
  rcases hms : maxQuad x with ⟨j, w, i⟩
  simp only [hms] at hdecomp
  have hlen : pre.length + j + w.length + i = x.length := by
    have := congrArg List.length hdecomp
    simp only [List.length_append, List.length_replicate, List.length_map] at this; omega
  constructor
  · rintro ⟨j', i', u, v, hj', huL5, hvLen, hxEq⟩
    have hmt : maxQuad x = (j', u.reverse ++ v, i') := by
      rw [show x = [] ++ List.replicate j' QuadSym.hash ++ (u.reverse ++ v).map boolToQuad ++
        List.replicate i' QuadSym.dollar by simpa using hxEq]
      exact maxQuad_eval (fun _ _ => rfl) (by simp)
    rw [hms] at hmt
    rcases Prod.mk.inj hmt with ⟨rfl, hwiEq⟩
    rcases Prod.mk.inj hwiEq with ⟨rfl, rfl⟩
    subst hvLen
    simp only [List.length_append, List.length_reverse] at hlen
    have hpre0 : pre = [] := List.eq_nil_of_length_eq_zero (by
      have hc := congrArg List.length hxEq
      simp only [List.length_append, List.length_replicate, List.length_map, List.length_reverse] at hc
      omega)
    have hne0 : j ≠ 0 := by omega
    simp only [t16Summary, hms, hne0, ↓reduceIte]
    refine ⟨hj', by simp [hpre0] at hlen ⊢; omega, ?_⟩
    obtain ⟨rest, huEq, huLen⟩ := (mem_L5_iff u).mp huL5
    refine ⟨1 + leadingBs rest, mem_relBlocks_iff.mpr ?_⟩
    rw [show (u.reverse ++ v).reverse = v.reverse ++ u by simp]
    refine ⟨by simp [huEq], ?_, ?_, ?_⟩
    · rw [List.getElem?_append_right (by simp), List.length_reverse, Nat.sub_self, huEq]; rfl
    · rw [List.drop_append, List.length_reverse,
        List.drop_eq_nil_of_le (as := v.reverse) (by simp), List.nil_append,
        show v.length + 1 - v.length = 1 by omega, huEq]; rfl
    · simp only [List.length_append, List.length_reverse, huEq, List.length_cons] at huLen ⊢; omega
  · intro h
    by_cases hj0 : j = 0
    · simp [t16Summary, hms, hj0] at h
    · simp only [t16Summary, hms, hj0, ↓reduceIte] at h
      obtain ⟨hj1, hsum, ℓ, hrel⟩ := h
      have hpre0 : pre = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hpre0
      obtain ⟨hiLt, hgetI, rfl, hleI⟩ := mem_relBlocks_iff.mp hrel
      let u := w.reverse.drop i
      let v := (w.reverse.take i).reverse
      have huL5 : u ∈ L5 := by
        rw [mem_L5_iff]
        have hget' : w.reverse[i]'hiLt = true := by
          rw [List.getElem?_eq_getElem hiLt] at hgetI; exact Option.some.inj hgetI
        have huCons : u = true :: w.reverse.drop (i + 1) := by
          rw [← hget']; exact List.drop_eq_getElem_cons hiLt
        exact ⟨w.reverse.drop (i + 1), huCons, by simpa [u, List.length_drop] using hleI⟩
      refine ⟨j, i, u, v, hj1, huL5, by simp [v, List.length_take_of_le (Nat.le_of_lt hiLt)], ?_⟩
      have hwEq : u.reverse ++ v = w := by
        simp [u, v, ← List.reverse_append, List.take_append_drop]
      rw [hwEq]; simpa using hdecomp

/-- **Theorem 16 (Variable-Window Streaming Upper Bound, GJL18):**
`VL LPrime n ∈ O((log₂ n)^2)`. -/
theorem gjl18_theorem16_VL_upper_bound :
    IsBigO (VL LPrime) (fun n => (Nat.log 2 n) ^ 2) := by
  classical
  refine ⟨20, 2, fun n hn => ?_⟩
  let Code := Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × RelBlocksCode n
  let decode : Code → ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ) := fun c =>
    (c.1.val, c.2.1.val, c.2.2.1.val, c.2.2.2.1.val, c.2.2.2.2.1.val, decodeRelBlocks n c.2.2.2.2.2)
  let T : Finset (ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ)) := Finset.univ.image decode
  have hfold : ∀ u : List (Option QuadSym), u.foldl t16Step (0, 0, 0, 0, 0, []) = t16Summary (wnd u) := by
    intro u; induction u using List.reverseRecOn with
    | nil => simp [t16Summary, maxQuad]
    | append_singleton u sym ih =>
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih, t16Step_spec]
        cases sym <;> simp [wndStep]
  have hmemT : ∀ u : List (Option QuadSym), BoundedStream n u →
      u.foldl t16Step (0, 0, 0, 0, 0, []) ∈ T := by
    intro u hu; rw [hfold]
    let x := wnd u
    have hxLen : x.length ≤ n := hu u (List.prefix_refl u)
    obtain ⟨pre, hdecomp, _, _⟩ := maxQuad_decomp x
    rcases hms : maxQuad x with ⟨j, w, i⟩
    simp only [hms] at hdecomp
    have hsum : pre.length + j + w.length + i = x.length := by
      have := congrArg List.length hdecomp
      simp only [List.length_append, List.length_replicate, List.length_map] at this; omega
    by_cases hj0 : j = 0
    · refine Finset.mem_image.mpr ⟨(⟨x.length, by omega⟩, ⟨0, by omega⟩, ⟨w.length, by omega⟩,
        ⟨i, by omega⟩, ⟨0, by omega⟩, encodeRelBlocks n []), Finset.mem_univ _, ?_⟩
      change decode _ = t16Summary x
      simp only [decode, t16Summary, hms, hj0, ↓reduceIte]
      rw [decodeRelBlocks_encodeRelBlocks n (by simp) (by simp)]
    · have htb : trailingBs w ≤ n := by
        have := leadingBs_le_length w.reverse; simp [trailingBs] at this ⊢; omega
      have hrbLen : (relBlocks w.reverse).length ≤ Nat.log 2 n + 1 :=
        le_trans (relBlocks_length_le w.reverse)
          (Nat.add_le_add_right (Nat.log_mono_right (by simp; omega)) 1)
      have hrbBnd : ∀ p ∈ relBlocks w.reverse, p.1 ≤ n ∧ p.2 ≤ n := fun p hp => by
        have h := relBlocks_coords_le hp; simp at h; omega
      refine Finset.mem_image.mpr ⟨(⟨x.length, by omega⟩, ⟨j, by omega⟩, ⟨w.length, by omega⟩,
        ⟨i, by omega⟩, ⟨trailingBs w, by omega⟩, encodeRelBlocks n (relBlocks w.reverse)),
        Finset.mem_univ _, ?_⟩
      change decode _ = t16Summary x
      simp only [decode, t16Summary, hms, hj0, ↓reduceIte,
        decodeRelBlocks_encodeRelBlocks n hrbLen hrbBnd]
  have hcard := varReachCard_le_of_state_map LPrime n t16Step (0, 0, 0, 0, 0, [])
    (fun st => 1 ≤ st.2.1 ∧ st.2.1 + st.2.2.1 + st.2.2.2.1 = st.1 ∧
      ∃ ℓ, (st.2.2.2.1, ℓ) ∈ st.2.2.2.2.2)
    (fun u => by rw [hfold]; exact (mem_LPrime_iff_t16Summary (wnd u)).symm) hmemT
  have hCodeCard : Fintype.card Code =
      (n + 1) ^ 5 * ((n + 1) * (n + 1) + 1) ^ (Nat.log 2 n + 1) := by
    simp [Code, RelBlocksCode, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]; ring
  have hTcard : T.card ≤ Fintype.card Code := le_trans Finset.card_image_le (le_of_eq Finset.card_univ)
  have hVL : VL LPrime n ≤
      Nat.log 2 ((n + 1) ^ 5 * ((n + 1) * (n + 1) + 1) ^ (Nat.log 2 n + 1)) := by
    unfold VL; rw [← hCodeCard]; exact Nat.log_mono_right (le_trans hcard hTcard)
  have hlog_n : 1 ≤ Nat.log 2 n := by
    have h := Nat.log_mono_right (b := 2) hn; rw [show Nat.log 2 2 = 1 by decide] at h; exact h
  have hsucc := log2_succ_le n
  have hlog_base := log2_sq_succ_add_one_le n
  have h1 := log2_mul_le ((n + 1) ^ 5) (((n + 1) * (n + 1) + 1) ^ (Nat.log 2 n + 1))
  have h1b := log2_pow_le (n + 1) 5
  have h2 := log2_pow_le ((n + 1) * (n + 1) + 1) (Nat.log 2 n + 1)
  have h3 : (Nat.log 2 n + 1) * (Nat.log 2 ((n + 1) * (n + 1) + 1) + 1) ≤
      (Nat.log 2 n + 1) * (2 * Nat.log 2 n + 5) := Nat.mul_le_mul_left _ (by omega)
  dsimp only; nlinarith

end Section5StreamingBounds

end PNP.GJL18SubLogSpaceRegularityTheorem
