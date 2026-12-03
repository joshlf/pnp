/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PNP.DeterministicQueryLiftingCore
import PNP.CommunicationComplexityClassesCore
import PNP.LovettDiscrepancyAndRankCore
import PNP.LovettRootRankProtocolTheorem
import PNP.NW95RankHalvingProtocolCore
import PNP.NW95IteratedBaseFunctionCore

/-!
# Nisan–Wigderson (1995) Unconditional `Ω(3^k)` Communication Lower Bound & Superlinear Log-Rank Separation

This module proves the second main theorem of Noam Nisan and Avi Wigderson, *On rank vs.
communication complexity* (*Combinatorica* 15(4):557–565, 1995, `doi:10.1007/bf01192527`;
preliminary version in *FOCS 1994*, `doi:10.1109/sfcs.1994.365711`): an explicit family of Boolean
communication matrices `M_k = nwMatrix k` satisfying `D^{cc}(M_k) = Ω((log₂ rank_ℝ(M_k))^{\log_2 3})`,
refuting the linear Log-Rank Conjecture `D^{cc}(M) = O(log₂ rank_ℝ(M))`.

## Main Results

1. **Disjoint-Pair Measure Decay for `0`-Monochromatic Rectangles (`Section 1`):**
   - Constructs the exact list `disjPairs n` of all `3 ^ n` disjoint Boolean input pairs
     `(x, y) ∈ {0, 1}^n × {0, 1}^n` (`overlapCount x y = 0`), defines the rectangle count
     `disjRectCount n A B` and normalized disjoint-pair measure `disjMeasure n A B = count / 3^n`.
   - Proves by elementary coordinate induction (`disjRectCount_le_two_pow`) that every rectangle
     `A × B` avoiding weight-`1` overlaps (`overlapCount x y ≠ 1`) captures at most `2 ^ n`
     disjoint pairs, hence has `μ`-measure `disjMeasure n A B ≤ (2 / 3) ^ n`.
   - Specializes to `nwMatrix k` (`n = 3 ^ k`): because `nwBase k 0 = false` and
     `nwBase k e_i = true` for all `i`, every `0`-monochromatic rectangle of `nwMatrix k` has
     disjoint-pair `μ`-measure at most `(2 / 3) ^ (3 ^ k)` (`nw95_zero_mono_rect_measure_decay`).
2. **Unconditional `Ω(3^k)` Co-Nondeterministic & Deterministic Lower Bounds (`Section 2`):**
   - Proves `nw95_iterated_n0_lb`: every `0`-monochromatic rectangle cover `C` of `nwMatrix k`
     satisfies `3 ^ (3 ^ k) ≤ C.size * 2 ^ (3 ^ k)` and
     `Real.logb 2 (3 / 2) * 3 ^ k ≤ Real.logb 2 C.size` (so `N⁰(nwMatrix k) ≥ log₂(3/2) · 3^k`).
   - Proves `nw95_iterated_comm_lb`: every deterministic protocol `π` computing `nwMatrix k`
     satisfies `3 ^ (3 ^ k) ≤ 2 ^ (π.ccCost + 3 ^ k)`, `Real.logb 2 (3 / 2) * 3 ^ k ≤ π.ccCost`,
     `3 ^ k ≤ 2 * π.ccCost`, and `4 * 3 ^ k ≤ 7 * π.ccCost`.
   - Matches with the trivial protocol upper bound `HasCCCost (nwMatrix k) (3 ^ k + 1)`
     (`nw95_iterated_comm_ub`), establishing `D^{cc}(nwMatrix k) = Θ(3^k)`.
3. **Nisan–Wigderson Main Theorem 2: Superlinear `log₂ 3` Separation (`Section 3`):**
   - Combines `nwMatrix_real_logb_rank_le` (`log₂ rank_ℝ(M_k) ≤ (log₂ 6) · 2^k ≤ 3 · 2^k`) with
     `nw95_iterated_comm_lb` to prove `nw95_superlinear_log_rank_separation`:
     - Sharp real-power inequality:
       `nwSepConstSharp * (Real.logb 2 (matRank (nwMatrix k) : ℝ)) ^ (Real.logb 2 3) ≤ π.ccCost`,
     - Explicit rational-constant inequality:
       `(1 / 18 : ℝ) * (Real.logb 2 (matRank (nwMatrix k) : ℝ)) ^ (Real.logb 2 3) ≤ π.ccCost`,
     - Uniform pure-`ℕ` power witness:
       `(Nat.clog 2 (matRank (nwMatrix k))) ^ 3 ≤ 108 * π.ccCost ^ 2`.
   - Proves `nw95_rational_power_separation` for every rational `q / p < log₂ 3` (`2 ^ q < 3 ^ p`),
     and unconditionally refutes both discrete and real linear Log-Rank bounds
     (`not_linear_log_rank_bound`, `not_real_linear_log_rank_bound`).
4. **Landscape Contrast (`Section 4`):**
   - Unites Mehlhorn–Schmidt (`log₂ rank ≤ D^{cc}`), `EQ_n` tightness (`D^{cc} = Θ(log rank)`),
     Nisan–Wigderson (`D^{cc} = Ω((log rank)^{\log_2 3})`), and published Lovett (2016)
     (`D^{cc} ≤ O(√rank · log rank)`) in `nw95_log_rank_landscape_contrast`.

## References

- Noam Nisan and Avi Wigderson (1995), *On rank vs. communication complexity*, *Combinatorica*
  15(4):557–565, `doi:10.1007/bf01192527`; preliminary version in *FOCS 1994*,
  `doi:10.1109/sfcs.1994.365711`.
- Volker Kaibel and Stefan Weltge (2015), *A short proof that the extension complexity of the
  correlation polytope grows exponentially*, *Discrete & Computational Geometry* 53(2):397–401.
- Shachar Lovett (2016), *Communication is Bounded by Root of Rank*, *J. ACM* 63(1):1–9,
  `doi:10.1145/2724704`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.NW95SuperlinearLogRankSepTheorem

open scoped BigOperators
open PNP.DeterministicQueryLiftingCore (DetCommProtocol HasCCCost MonoRect MonoRectPartition
  rectPartition_le_two_pow_ccCost)
open PNP.CommunicationComplexityClassesCore (BoolRect MonoRectCover HasN0Cost)
open PNP.LovettDiscrepancyAndRankCore (matRank mehlhorn_schmidt_clog2_rank_le_ccCost)
open PNP.LovettRootRankProtocolTheorem (lovettCCConst lovett_root_rank_upper_bound
  eqMatrix eqMatrix_rank_eq eqMatrix_comm_bounds hasCCCost_of_nat_encoding
  assignToNat natToAssign assignToNat_lt natToAssign_assignToNat)
open PNP.NW95RankHalvingProtocolCore (mehlhorn_schmidt_real_logb_le_ccCost)
open PNP.NW95IteratedBaseFunctionCore (nwBase nwBase_all_false nwBase_singleBit singleBit
  nwMatrix nwMatrix_rank_ge_three_pow nwMatrix_rank_le_six_pow nwMatrix_rank_sandwich
  nwMatrix_clog2_rank_le nwMatrix_real_logb_rank_le)

/-! ## Section 1: Disjoint-Pair Measure Decay for `0`-Monochromatic Rectangles -/

/-- Exact intersection cardinality `|{ i : Fin n | x i = true ∧ y i = true }|`. -/
def bitOverlap {n : Nat} (x y : Fin n → Bool) : Nat :=
  ((List.finRange n).filter fun i => x i && y i).length

private theorem bitOverlap_cons {n : Nat} (b c : Bool) (x y : Fin n → Bool) :
    bitOverlap (Fin.cons b x) (Fin.cons c y) =
      (if b && c then 1 else 0) + bitOverlap x y := by
  dsimp only [bitOverlap]
  rw [List.finRange_succ, List.filter_cons]
  have hmap : ∀ (l : List (Fin n)),
      ((l.map Fin.succ).filter fun i =>
        (@Fin.cons n (fun _ => Bool) b x i) && (@Fin.cons n (fun _ => Bool) c y i)) =
      (l.filter fun i => x i && y i).map Fin.succ := by
    intro l
    induction l with
    | nil => rfl
    | cons a as ih =>
        simp only [List.map_cons, List.filter_cons, Fin.cons_succ]
        cases ha : x a && y a <;> simp [ih]
  have hmap0 := hmap (List.finRange n)
  have h0x : (@Fin.cons n (fun _ => Bool) b x 0) = b := rfl
  have h0y : (@Fin.cons n (fun _ => Bool) c y 0) = c := rfl
  rw [hmap0, h0x, h0y]
  cases hbc : b && c <;> simp [Nat.add_comm]

/-- Complete list of all `3 ^ n` disjoint Boolean input pairs `(x, y)` on `Fin n → Bool`. -/
def disjPairs : (n : Nat) → List ((Fin n → Bool) × (Fin n → Bool))
  | 0 => [(fun i => Fin.elim0 i, fun i => Fin.elim0 i)]
  | n + 1 =>
      (disjPairs n).map (fun p => (Fin.cons false p.1, Fin.cons false p.2)) ++
      (disjPairs n).map (fun p => (Fin.cons true p.1, Fin.cons false p.2)) ++
      (disjPairs n).map (fun p => (Fin.cons false p.1, Fin.cons true p.2))

/-- Exact length `(disjPairs n).length = 3 ^ n`. -/
theorem disjPairs_length : ∀ n : Nat, (disjPairs n).length = 3 ^ n
  | 0 => rfl
  | n + 1 => by
      dsimp only [disjPairs]
      simp only [List.length_append, List.length_map, disjPairs_length n]
      rw [Nat.pow_succ]
      ring

/-- Every pair `(x, y) ∈ disjPairs n` is disjoint (`bitOverlap x y = 0`). -/
theorem disjPairs_bitOverlap_zero : ∀ {n : Nat} {p : (Fin n → Bool) × (Fin n → Bool)},
    p ∈ disjPairs n → bitOverlap p.1 p.2 = 0
  | 0, _, _ => by simp [bitOverlap]
  | n + 1, p, hp => by
      dsimp only [disjPairs] at hp
      rcases List.mem_append.mp hp with hp12 | hp3
      · rcases List.mem_append.mp hp12 with hp1 | hp2
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp1
          rw [bitOverlap_cons, disjPairs_bitOverlap_zero hq]; rfl
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp2
          rw [bitOverlap_cons, disjPairs_bitOverlap_zero hq]; rfl
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp3
        rw [bitOverlap_cons, disjPairs_bitOverlap_zero hq]; rfl

/-- Number of disjoint pairs from `disjPairs n` contained in rectangle `A × B`. -/
def disjRectCount (n : Nat) (A B : (Fin n → Bool) → Bool) : Nat :=
  ((disjPairs n).filter fun p => A p.1 && B p.2).length

/-- Normalized measure `μ_n(A × B) = disjRectCount n A B / 3 ^ n` of rectangle `A × B` under the
uniform distribution `μ_n` on disjoint pairs. -/
noncomputable def disjMeasure (n : Nat) (A B : (Fin n → Bool) → Bool) : ℝ :=
  (disjRectCount n A B : ℝ) / (3 : ℝ) ^ n

private theorem disjRectCount_succ_le (n : Nat) (A B : (Fin (n + 1) → Bool) → Bool)
    (havoid : ∀ x y, A x = true → B y = true → bitOverlap x y ≠ 1) :
    let A₀ : (Fin n → Bool) → Bool := fun x => A (Fin.cons false x)
    let A₁ : (Fin n → Bool) → Bool := fun x => A (Fin.cons true x)
    let B₀ : (Fin n → Bool) → Bool := fun y => B (Fin.cons false y)
    let B₁ : (Fin n → Bool) → Bool := fun y => B (Fin.cons true y)
    disjRectCount (n + 1) A B ≤
      disjRectCount n A₀ (fun y => B₀ y || B₁ y) +
      disjRectCount n (fun x => A₀ x || A₁ x) B₀ := by
  intro A₀ A₁ B₀ B₁
  have hpoint : ∀ (l : List ((Fin n → Bool) × (Fin n → Bool))),
      (∀ q ∈ l, bitOverlap q.1 q.2 = 0) →
      (l.filter fun q => A₀ q.1 && B₀ q.2).length +
      (l.filter fun q => A₁ q.1 && B₀ q.2).length +
      (l.filter fun q => A₀ q.1 && B₁ q.2).length ≤
      (l.filter fun q => A₀ q.1 && (B₀ q.2 || B₁ q.2)).length +
      (l.filter fun q => (A₀ q.1 || A₁ q.1) && B₀ q.2).length := by
    intro l hl
    induction l with
    | nil => simp
    | cons q qs ih =>
        have hq0 : bitOverlap q.1 q.2 = 0 := hl q List.mem_cons_self
        have ih' := ih fun q' hq' => hl q' (List.mem_cons_of_mem q hq')
        have hnot11 : ¬ (A₁ q.1 = true ∧ B₁ q.2 = true) := fun ⟨hA1, hB1⟩ => by
          have hov := havoid (Fin.cons true q.1) (Fin.cons true q.2) hA1 hB1
          rw [bitOverlap_cons, hq0] at hov
          exact hov rfl
        simp only [List.filter_cons]
        cases ha0 : A₀ q.1 <;> cases ha1 : A₁ q.1 <;>
        cases hb0 : B₀ q.2 <;> cases hb1 : B₁ q.2 <;>
        simp_all <;> omega
  dsimp only [disjRectCount, disjPairs]
  have hmap_len : ∀ {α β : Type} (l : List α) (φ : α → β) (P : β → Bool),
      ((l.map φ).filter P).length = (l.filter fun a => P (φ a)).length := by
    intro α β l φ P
    induction l with
    | nil => rfl
    | cons a as ih => simp only [List.map_cons, List.filter_cons]; cases P (φ a) <;> simp [ih]
  rw [List.filter_append, List.filter_append, List.length_append, List.length_append,
      hmap_len, hmap_len, hmap_len]
  exact hpoint (disjPairs n) fun q hq => disjPairs_bitOverlap_zero hq

/-- **Disjoint-Pair Rectangle Bound (`disjRectCount_le_two_pow`):**
Every rectangle `A × B ⊆ {0, 1}^n × {0, 1}^n` containing no pair with `bitOverlap x y = 1`
contains at most `2 ^ n` disjoint pairs. -/
theorem disjRectCount_le_two_pow :
    ∀ (n : Nat) (A B : (Fin n → Bool) → Bool),
      (∀ x y, A x = true → B y = true → bitOverlap x y ≠ 1) →
      disjRectCount n A B ≤ 2 ^ n
  | 0, A, B, _ => by
      dsimp only [disjRectCount, disjPairs]
      cases h : (A fun i => i.elim0) && (B fun i => i.elim0) <;> simp [h]
  | n + 1, A, B, havoid => by
      let A₀ : (Fin n → Bool) → Bool := fun x => A (Fin.cons false x)
      let A₁ : (Fin n → Bool) → Bool := fun x => A (Fin.cons true x)
      let B₀ : (Fin n → Bool) → Bool := fun y => B (Fin.cons false y)
      let B₁ : (Fin n → Bool) → Bool := fun y => B (Fin.cons true y)
      have hif0 : (if false = true then 1 else 0) = 0 := by decide
      have hL : disjRectCount n A₀ (fun y => B₀ y || B₁ y) ≤ 2 ^ n := by
        refine disjRectCount_le_two_pow n A₀ (fun y => B₀ y || B₁ y) fun x y hA hB => ?_
        rcases Bool.or_eq_true_iff.mp hB with hB0 | hB1
        · have h := havoid (Fin.cons false x) (Fin.cons false y) hA hB0
          rwa [bitOverlap_cons, Bool.false_and, hif0, Nat.zero_add] at h
        · have h := havoid (Fin.cons false x) (Fin.cons true y) hA hB1
          rwa [bitOverlap_cons, Bool.false_and, hif0, Nat.zero_add] at h
      have hR : disjRectCount n (fun x => A₀ x || A₁ x) B₀ ≤ 2 ^ n := by
        refine disjRectCount_le_two_pow n (fun x => A₀ x || A₁ x) B₀ fun x y hA hB => ?_
        rcases Bool.or_eq_true_iff.mp hA with hA0 | hA1
        · have h := havoid (Fin.cons false x) (Fin.cons false y) hA0 hB
          rwa [bitOverlap_cons, Bool.false_and, hif0, Nat.zero_add] at h
        · have h := havoid (Fin.cons true x) (Fin.cons false y) hA1 hB
          rwa [bitOverlap_cons, Bool.and_false, hif0, Nat.zero_add] at h
      have hstep := disjRectCount_succ_le n A B havoid
      rw [Nat.pow_succ, Nat.mul_two]
      exact le_trans hstep (Nat.add_le_add hL hR)

/-- Characterization of `bitOverlap x y = 0`: `fun i => x i && y i` is identically `false`. -/
theorem and_eq_all_false_of_bitOverlap_zero {n : Nat} {x y : Fin n → Bool}
    (h0 : bitOverlap x y = 0) :
    (fun i => x i && y i) = fun _ => false := by
  funext i
  dsimp only [bitOverlap] at h0
  have hnil : ((List.finRange n).filter fun j => x j && y j) = [] :=
    List.eq_nil_of_length_eq_zero h0
  by_contra hne
  have htrue : (x i && y i) = true := Bool.eq_true_of_not_eq_false hne
  have hmem : i ∈ (List.finRange n).filter (fun j => x j && y j) :=
    List.mem_filter.mpr ⟨List.mem_finRange i, htrue⟩
  rw [hnil] at hmem
  cases hmem

/-- Characterization of `bitOverlap x y = 1`: `fun i => x i && y i` equals `singleBit i₀` for a
unique index `i₀ : Fin n`. -/
theorem exists_singleBit_of_bitOverlap_one {n : Nat} {x y : Fin n → Bool}
    (h1 : bitOverlap x y = 1) :
    ∃ i₀ : Fin n, (fun i => x i && y i) = singleBit i₀ := by
  dsimp only [bitOverlap] at h1
  set l := (List.finRange n).filter (fun j => x j && y j)
  cases hl : l with
  | nil => rw [hl] at h1; simp at h1
  | cons i₀ rest =>
      rw [hl] at h1
      have hrest : rest = [] := List.eq_nil_of_length_eq_zero (by simpa using h1)
      subst hrest
      have hi₀_mem : i₀ ∈ l := by rw [hl]; exact List.mem_cons_self
      have hi₀_true : (x i₀ && y i₀) = true := (List.mem_filter.mp hi₀_mem).2
      refine ⟨i₀, ?_⟩
      funext i
      dsimp only [singleBit]
      by_cases hi : i = i₀
      · subst hi; simp [hi₀_true]
      · simp only [hi, decide_false]
        by_contra hne
        have htrue : (x i && y i) = true := Bool.eq_true_of_not_eq_false hne
        have hmem : i ∈ l := List.mem_filter.mpr ⟨List.mem_finRange i, htrue⟩
        rw [hl] at hmem
        simp only [List.mem_singleton] at hmem
        exact hi hmem

/-- Every disjoint pair `(x, y)` evaluates `nwMatrix k` to `false`. -/
theorem nwMatrix_eq_false_of_bitOverlap_zero {k : Nat} {x y : Fin (3 ^ k) → Bool}
    (h0 : bitOverlap x y = 0) :
    nwMatrix k x y = false := by
  unfold nwMatrix
  rw [and_eq_all_false_of_bitOverlap_zero h0]
  exact nwBase_all_false k

/-- Every weight-`1` intersecting pair `(x, y)` evaluates `nwMatrix k` to `true`. -/
theorem nwMatrix_eq_true_of_bitOverlap_one {k : Nat} {x y : Fin (3 ^ k) → Bool}
    (h1 : bitOverlap x y = 1) :
    nwMatrix k x y = true := by
  obtain ⟨i₀, hi₀⟩ := exists_singleBit_of_bitOverlap_one h1
  unfold nwMatrix
  rw [hi₀]
  exact nwBase_singleBit k i₀

/-- **Nisan–Wigderson `0`-Monochromatic Rectangle Measure Decay
(`nw95_zero_mono_rect_measure_decay`):**
Every `0`-monochromatic rectangle `A × B` of `nwMatrix k` satisfies
`disjRectCount (3 ^ k) A B ≤ 2 ^ (3 ^ k)` and
`disjMeasure (3 ^ k) A B ≤ ((2 : ℝ) / 3) ^ (3 ^ k)`. -/
theorem nw95_zero_mono_rect_measure_decay (k : Nat) (A B : (Fin (3 ^ k) → Bool) → Bool)
    (hmono : ∀ x y, A x = true → B y = true → nwMatrix k x y = false) :
    disjRectCount (3 ^ k) A B ≤ 2 ^ (3 ^ k) ∧
    disjMeasure (3 ^ k) A B ≤ ((2 : ℝ) / 3) ^ (3 ^ k) := by
  have havoid : ∀ x y, A x = true → B y = true → bitOverlap x y ≠ 1 := by
    intro x y hA hB h1
    have ht := nwMatrix_eq_true_of_bitOverlap_one h1
    have hf := hmono x y hA hB
    rw [ht] at hf
    cases hf
  have hcnt := disjRectCount_le_two_pow (3 ^ k) A B havoid
  refine ⟨hcnt, ?_⟩
  unfold disjMeasure
  rw [div_pow]
  have hpos : (0 : ℝ) < (3 : ℝ) ^ (3 ^ k) := by positivity
  refine div_le_div_of_nonneg_right ?_ hpos.le
  exact_mod_cast hcnt

/-! ## Section 2: Unconditional `Ω(3^k)` Co-Nondeterministic & Deterministic Lower Bounds -/

private theorem list_length_le_sum_filter_list {α β : Type} (rs : List β) (P : β → α → Bool) :
    ∀ (l : List α), (∀ a ∈ l, ∃ r ∈ rs, P r a = true) →
      l.length ≤ (rs.map fun r => (l.filter (P r)).length).sum
  | [], _ => Nat.zero_le _
  | a :: as, hcov => by
      obtain ⟨r₀, hr₀_mem, hr₀_true⟩ := hcov a List.mem_cons_self
      have ih := list_length_le_sum_filter_list rs P as fun b hb =>
        hcov b (List.mem_cons_of_mem a hb)
      have hinc : ∀ (ms : List β), r₀ ∈ ms →
          (ms.map fun r => (as.filter (P r)).length).sum + 1 ≤
          (ms.map fun r => ((a :: as).filter (P r)).length).sum := by
        intro ms hmem
        induction ms with
        | nil => cases hmem
        | cons m ms' ihm =>
            simp only [List.map_cons, List.sum_cons]
            rcases List.mem_cons.mp hmem with rfl | htail
            · have hhead : ((a :: as).filter (P r₀)).length = (as.filter (P r₀)).length + 1 := by
                simp [List.filter_cons, hr₀_true]
              have htail_le : ∀ (ks : List β),
                  (ks.map fun r => (as.filter (P r)).length).sum ≤
                  (ks.map fun r => ((a :: as).filter (P r)).length).sum := by
                intro ks
                induction ks with
                | nil => exact Nat.le_refl 0
                | cons k ks' ihk =>
                    simp only [List.map_cons, List.sum_cons]
                    have h1 : (as.filter (P k)).length ≤ ((a :: as).filter (P k)).length := by
                      simp only [List.filter_cons]
                      cases P k a <;> simp
                    exact Nat.add_le_add h1 ihk
              have ht := htail_le ms'
              omega
            · have htail_inc := ihm htail
              have hhead_le : (as.filter (P m)).length ≤ ((a :: as).filter (P m)).length := by
                simp only [List.filter_cons]
                cases P m a <;> simp
              omega
      exact (Nat.add_le_add_right ih 1).trans (hinc rs hr₀_mem)

private theorem list_map_sum_le_length_mul {α : Type*} (l : List α) (f : α → Nat) (M : Nat)
    (hle : ∀ a ∈ l, f a ≤ M) :
    (l.map f).sum ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have ha := hle a List.mem_cons_self
      have has := ih fun b hb => hle b (List.mem_cons_of_mem a hb)
      have hmul : (as.length + 1) * M = M + as.length * M := by ring
      omega

/-- **Unconditional Co-Nondeterministic Lower Bound (`nw95_iterated_n0_lb`):**
Every `0`-monochromatic rectangle cover `C` of `nwMatrix k` satisfies
`3 ^ (3 ^ k) ≤ C.size * 2 ^ (3 ^ k)` and
`Real.logb 2 (3 / 2) * (3 ^ k : ℝ) ≤ Real.logb 2 (C.size : ℝ)`. -/
theorem nw95_iterated_n0_lb (k : Nat) (C : MonoRectCover (nwMatrix k) false) :
    3 ^ (3 ^ k) ≤ C.size * 2 ^ (3 ^ k) ∧
    Real.logb 2 (3 / 2) * (3 ^ k : ℝ) ≤ Real.logb 2 (C.size : ℝ) := by
  have hcov : ∀ p ∈ disjPairs (3 ^ k),
      ∃ r ∈ C.rects, (r.A p.1 && r.B p.2) = true := by
    intro p hp
    have h0 := disjPairs_bitOverlap_zero hp
    have hf := nwMatrix_eq_false_of_bitOverlap_zero h0
    obtain ⟨r, hr, hmem⟩ := C.covers p.1 p.2 hf
    exact ⟨r, hr, hmem⟩
  have hsum := list_length_le_sum_filter_list C.rects (fun r p => r.A p.1 && r.B p.2)
    (disjPairs (3 ^ k)) hcov
  rw [disjPairs_length] at hsum
  have hper : ∀ r ∈ C.rects, disjRectCount (3 ^ k) r.A r.B ≤ 2 ^ (3 ^ k) := by
    intro r hr
    refine (nw95_zero_mono_rect_measure_decay k r.A r.B fun x y hA hB => ?_).1
    exact C.mono r hr x y (by simp [BoolRect.mem, hA, hB])
  have hub := list_map_sum_le_length_mul C.rects (fun r => disjRectCount (3 ^ k) r.A r.B)
    (2 ^ (3 ^ k)) hper
  have hnat : 3 ^ (3 ^ k) ≤ C.size * 2 ^ (3 ^ k) := hsum.trans hub
  refine ⟨hnat, ?_⟩
  have hpos3 : (0 : ℝ) < (3 : ℝ) ^ (3 ^ k) := by positivity
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (3 ^ k) := by positivity
  have hCpos : 0 < C.size := by
    by_contra h0
    have hCz : C.size = 0 := by omega
    rw [hCz, zero_mul] at hnat
    have : 0 < 3 ^ (3 ^ k) := Nat.pow_pos (by decide)
    omega
  have hR : (3 : ℝ) ^ (3 ^ k) ≤ (C.size : ℝ) * (2 : ℝ) ^ (3 ^ k) := by exact_mod_cast hnat
  have hdiv : ((3 : ℝ) / 2) ^ (3 ^ k) ≤ (C.size : ℝ) := by
    rw [div_pow]
    exact (div_le_iff₀ hpos2).mpr hR
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by positivity : (0 : ℝ) < ((3 : ℝ) / 2) ^ (3 ^ k)) hdiv
  rw [Real.logb_pow] at hlog
  simpa [mul_comm] using hlog

/-- Converting a `MonoRectPartition M` into a `0`-monochromatic cover `MonoRectCover M false`. -/
def monoRectPartition_to_zeroCover {X Y : Type} {M : X → Y → Bool}
    (P : MonoRectPartition M) :
    MonoRectCover M false where
  rects := (P.parts.filter fun r => !r.val).map fun r => ⟨r.A, r.B⟩
  mono := by
    intro r hr x y hmem
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    obtain ⟨hp_mem, hp_val⟩ := List.mem_filter.mp hp
    have hvalf : p.val = false := by
      cases hv : p.val <;> simp [hv] at hp_val ⊢
    rw [← hvalf]
    exact P.monochromatic p hp_mem x y hmem
  covers := by
    intro x y hM
    obtain ⟨p, hp_mem, hp_in⟩ := P.covers x y
    have hvalf : p.val = false := (P.monochromatic p hp_mem x y hp_in).symm.trans hM
    refine ⟨⟨p.A, p.B⟩, ?_, hp_in⟩
    exact List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp_mem, by simp [hvalf]⟩, rfl⟩

/-- Size bound `(monoRectPartition_to_zeroCover P).size ≤ P.size`. -/
theorem monoRectPartition_to_zeroCover_size_le {X Y : Type} {M : X → Y → Bool}
    (P : MonoRectPartition M) :
    (monoRectPartition_to_zeroCover P).size ≤ P.size := by
  unfold monoRectPartition_to_zeroCover MonoRectCover.size MonoRectPartition.size
  rw [List.length_map]
  exact List.length_filter_le _ _

/-- **Unconditional `Ω(3^k)` Deterministic Communication Lower Bound (`nw95_iterated_comm_lb`):**
For every `k : Nat` and every deterministic communication protocol `π` computing `nwMatrix k`:
1. `3 ^ (3 ^ k) ≤ 2 ^ (π.ccCost + 3 ^ k)`,
2. `Real.logb 2 (3 / 2) * (3 ^ k : ℝ) ≤ (π.ccCost : ℝ)`,
3. `3 ^ k ≤ 2 * π.ccCost`, and
4. `4 * 3 ^ k ≤ 7 * π.ccCost`. -/
theorem nw95_iterated_comm_lb (k : Nat)
    (π : DetCommProtocol (Fin (3 ^ k) → Bool) (Fin (3 ^ k) → Bool) Bool)
    (hcomp : π.ComputesFn (nwMatrix k)) :
    3 ^ (3 ^ k) ≤ 2 ^ (π.ccCost + 3 ^ k) ∧
    Real.logb 2 (3 / 2) * (3 ^ k : ℝ) ≤ (π.ccCost : ℝ) ∧
    3 ^ k ≤ 2 * π.ccCost ∧
    4 * 3 ^ k ≤ 7 * π.ccCost := by
  obtain ⟨P, hP⟩ := rectPartition_le_two_pow_ccCost π hcomp
  let C := monoRectPartition_to_zeroCover P
  have hC_le : C.size ≤ 2 ^ π.ccCost := (monoRectPartition_to_zeroCover_size_le P).trans hP
  obtain ⟨hnatC, hrealC⟩ := nw95_iterated_n0_lb k C
  have hexp : 3 ^ (3 ^ k) ≤ 2 ^ (π.ccCost + 3 ^ k) := by
    calc 3 ^ (3 ^ k)
        ≤ C.size * 2 ^ (3 ^ k) := hnatC
      _ ≤ 2 ^ π.ccCost * 2 ^ (3 ^ k) := Nat.mul_le_mul_right _ hC_le
      _ = 2 ^ (π.ccCost + 3 ^ k) := (Nat.pow_add 2 _ _).symm
  have hreal : Real.logb 2 (3 / 2) * (3 ^ k : ℝ) ≤ (π.ccCost : ℝ) := by
    have hCpos : (0 : ℝ) < (C.size : ℝ) := by
      have hpos : 0 < C.size := by
        by_contra h0
        have hCz : C.size = 0 := by omega
        rw [hCz, zero_mul] at hnatC
        have : 0 < 3 ^ (3 ^ k) := Nat.pow_pos (by decide)
        omega
      exact Nat.cast_pos.mpr hpos
    have hCleR : (C.size : ℝ) ≤ (2 : ℝ) ^ π.ccCost := by exact_mod_cast hC_le
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hCpos hCleR
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog
    exact hrealC.trans hlog
  have hhalf : 3 ^ k ≤ 2 * π.ccCost := by
    have hpow2 : 2 ^ (3 * 3 ^ k) ≤ 2 ^ (2 * (π.ccCost + 3 ^ k)) := by
      calc 2 ^ (3 * 3 ^ k)
          = (2 ^ 3) ^ (3 ^ k) := Nat.pow_mul 2 3 (3 ^ k)
        _ ≤ (3 ^ 2) ^ (3 ^ k) := Nat.pow_le_pow_left (by decide) (3 ^ k)
        _ = (3 ^ (3 ^ k)) ^ 2 := by rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
        _ ≤ (2 ^ (π.ccCost + 3 ^ k)) ^ 2 := Nat.pow_le_pow_left hexp 2
        _ = 2 ^ (2 * (π.ccCost + 3 ^ k)) := by rw [← Nat.pow_mul, Nat.mul_comm]
    have hle : 3 * 3 ^ k ≤ 2 * (π.ccCost + 3 ^ k) :=
      (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow2
    omega
  have hfour7 : 4 * 3 ^ k ≤ 7 * π.ccCost := by
    have hpow7 : 2 ^ (11 * 3 ^ k) ≤ 2 ^ (7 * (π.ccCost + 3 ^ k)) := by
      calc 2 ^ (11 * 3 ^ k)
          = (2 ^ 11) ^ (3 ^ k) := Nat.pow_mul 2 11 (3 ^ k)
        _ ≤ (3 ^ 7) ^ (3 ^ k) := Nat.pow_le_pow_left (by decide) (3 ^ k)
        _ = (3 ^ (3 ^ k)) ^ 7 := by rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
        _ ≤ (2 ^ (π.ccCost + 3 ^ k)) ^ 7 := Nat.pow_le_pow_left hexp 7
        _ = 2 ^ (7 * (π.ccCost + 3 ^ k)) := by rw [← Nat.pow_mul, Nat.mul_comm]
    have hle : 11 * 3 ^ k ≤ 7 * (π.ccCost + 3 ^ k) :=
      (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow7
    omega
  exact ⟨hexp, hreal, hhalf, hfour7⟩

/-- Trivial deterministic protocol upper bound `HasCCCost (nwMatrix k) (3 ^ k + 1)` obtained by
Alice transmitting her `3 ^ k`-bit input to Bob. -/
theorem nw95_iterated_comm_ub (k : Nat) :
    HasCCCost (nwMatrix k) (3 ^ k + 1) :=
  hasCCCost_of_nat_encoding (nwMatrix k) (3 ^ k) assignToNat (natToAssign (3 ^ k))
    assignToNat_lt natToAssign_assignToNat

/-! ## Section 3: Nisan–Wigderson Main Theorem 2 — Superlinear `log₂ 3` Separation -/

/-- Exact positive constant `log₂(3/2) / (log₂ 6)^{log₂ 3}` in Nisan–Wigderson's real-power
superlinear log-rank separation for `nwMatrix k`. -/
noncomputable def nwSepConstSharp : ℝ :=
  Real.logb 2 (3 / 2) / (Real.logb 2 6) ^ (Real.logb 2 3)

/-- Positivity of `nwSepConstSharp`. -/
theorem nwSepConstSharp_pos : 0 < nwSepConstSharp := by
  unfold nwSepConstSharp
  have h1 : 0 < Real.logb 2 (3 / 2) :=
    Real.logb_pos (by norm_num : (1 : ℝ) < 2) (by norm_num : (1 : ℝ) < 3 / 2)
  have h2 : 0 < Real.logb 2 6 :=
    Real.logb_pos (by norm_num : (1 : ℝ) < 2) (by norm_num : (1 : ℝ) < 6)
  have h3 : 0 < (Real.logb 2 6) ^ (Real.logb 2 3) := Real.rpow_pos_of_pos h2 _
  exact div_pos h1 h3

private theorem two_pow_rpow_logb2_three (k : Nat) :
    ((2 : ℝ) ^ k) ^ (Real.logb 2 3) = (3 : ℝ) ^ k := by
  calc ((2 : ℝ) ^ k) ^ (Real.logb 2 3)
      = ((2 : ℝ) ^ (k : ℝ)) ^ (Real.logb 2 3) := by rw [Real.rpow_natCast]
    _ = (2 : ℝ) ^ ((k : ℝ) * Real.logb 2 3) := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    _ = (2 : ℝ) ^ (Real.logb 2 3 * (k : ℝ)) := by rw [mul_comm]
    _ = ((2 : ℝ) ^ (Real.logb 2 3)) ^ (k : ℝ) := by
        rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    _ = (3 : ℝ) ^ (k : ℝ) := by
        rw [Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
          (by norm_num : (0 : ℝ) < 3)]
    _ = (3 : ℝ) ^ k := Real.rpow_natCast 3 k

/-- **Nisan–Wigderson (1995) Main Theorem 2 (`nw95_superlinear_log_rank_separation`):**
For every `k : Nat` and every deterministic communication protocol `π` computing `nwMatrix k`:
1. Exact real-power separation with sharp constant `nwSepConstSharp > 0`:
   `nwSepConstSharp * (Real.logb 2 (matRank (nwMatrix k) : ℝ)) ^ (Real.logb 2 3) ≤ π.ccCost`,
2. Concrete rational-constant real-power separation:
   `(1 / 18 : ℝ) * (Real.logb 2 (matRank (nwMatrix k) : ℝ)) ^ (Real.logb 2 3) ≤ π.ccCost`,
3. Pure-`ℕ` uniform superlinear power witness (`3 / 2 < log₂ 3`):
   `(Nat.clog 2 (matRank (nwMatrix k))) ^ 3 ≤ 108 * π.ccCost ^ 2`. -/
theorem nw95_superlinear_log_rank_separation (k : Nat)
    (π : DetCommProtocol (Fin (3 ^ k) → Bool) (Fin (3 ^ k) → Bool) Bool)
    (hcomp : π.ComputesFn (nwMatrix k)) :
    nwSepConstSharp * (Real.logb 2 (matRank (nwMatrix k) : ℝ)) ^ (Real.logb 2 3) ≤ (π.ccCost : ℝ) ∧
    (1 / 18 : ℝ) * (Real.logb 2 (matRank (nwMatrix k) : ℝ)) ^ (Real.logb 2 3) ≤ (π.ccCost : ℝ) ∧
    (Nat.clog 2 (matRank (nwMatrix k))) ^ 3 ≤ 108 * π.ccCost ^ 2 := by
  obtain ⟨_, hreal_lb, hhalf_lb, _⟩ := nw95_iterated_comm_lb k π hcomp
  obtain ⟨hlog6, hlog3⟩ := nwMatrix_real_logb_rank_le k
  have hge1 : (1 : ℝ) ≤ (matRank (nwMatrix k) : ℝ) := by
    have h1 : 1 ≤ matRank (nwMatrix k) :=
      (Nat.one_le_pow k 3 (by decide)).trans (nwMatrix_rank_ge_three_pow k)
    exact_mod_cast h1
  set L : ℝ := Real.logb 2 (matRank (nwMatrix k) : ℝ)
  set α : ℝ := Real.logb 2 3
  have hL_nn : 0 ≤ L := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hge1
  have hα_pos : 0 < α := Real.logb_pos (by norm_num : (1 : ℝ) < 2) (by norm_num : (1 : ℝ) < 3)
  have hlog2_6_pos : 0 < Real.logb 2 6 :=
    Real.logb_pos (by norm_num : (1 : ℝ) < 2) (by norm_num : (1 : ℝ) < 6)
  have hsharp : nwSepConstSharp * L ^ α ≤ (π.ccCost : ℝ) := by
    have hdiv_le : L / Real.logb 2 6 ≤ (2 : ℝ) ^ k :=
      (div_le_iff₀ hlog2_6_pos).mpr (by simpa [mul_comm] using hlog6)
    have hrpow := Real.rpow_le_rpow (div_nonneg hL_nn hlog2_6_pos.le) hdiv_le hα_pos.le
    rw [Real.div_rpow hL_nn hlog2_6_pos.le, two_pow_rpow_logb2_three k] at hrpow
    have hlog32_nn : 0 ≤ Real.logb 2 (3 / 2) :=
      (Real.logb_pos (by norm_num : (1 : ℝ) < 2) (by norm_num : (1 : ℝ) < 3 / 2)).le
    have hmul := mul_le_mul_of_nonneg_left hrpow hlog32_nn
    have hlhs : nwSepConstSharp * L ^ α =
        Real.logb 2 (3 / 2) * (L ^ α / (Real.logb 2 6) ^ α) := by
      unfold nwSepConstSharp
      ring
    rw [hlhs]
    exact hmul.trans hreal_lb
  have h18 : (1 / 18 : ℝ) * L ^ α ≤ (π.ccCost : ℝ) := by
    have hdiv3 : L / 3 ≤ (2 : ℝ) ^ k := by linarith
    have hrpow := Real.rpow_le_rpow (by linarith) hdiv3 hα_pos.le
    rw [Real.div_rpow hL_nn (by norm_num : (0 : ℝ) ≤ 3), two_pow_rpow_logb2_three k] at hrpow
    have h3α_pos : (0 : ℝ) < (3 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
    have hLα_le : L ^ α ≤ (3 : ℝ) ^ α * (3 : ℝ) ^ k := by
      have := (div_le_iff₀ h3α_pos).mp hrpow
      simpa [mul_comm] using this
    have hα_le_two : α ≤ 2 := by
      have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
        (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) ≤ (2 : ℝ) ^ (2 : Nat))
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h
      simpa [α] using h
    have h3α_le9 : (3 : ℝ) ^ α ≤ 9 := by
      have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hα_le_two
      have h9 : (3 : ℝ) ^ (2 : ℝ) = 9 := by
        rw [show (2 : ℝ) = ((2 : Nat) : ℝ) by norm_num, Real.rpow_natCast]
        norm_num
      exact h.trans_eq h9
    have h3k_le : (3 : ℝ) ^ k ≤ 2 * (π.ccCost : ℝ) := by exact_mod_cast hhalf_lb
    have hstep : L ^ α ≤ 18 * (π.ccCost : ℝ) := by
      calc L ^ α ≤ (3 : ℝ) ^ α * (3 : ℝ) ^ k := hLα_le
        _ ≤ 9 * (3 : ℝ) ^ k := mul_le_mul_of_nonneg_right h3α_le9 (by positivity)
        _ ≤ 9 * (2 * (π.ccCost : ℝ)) := mul_le_mul_of_nonneg_left h3k_le (by norm_num)
        _ = 18 * (π.ccCost : ℝ) := by ring
    linarith
  have hnat : (Nat.clog 2 (matRank (nwMatrix k))) ^ 3 ≤ 108 * π.ccCost ^ 2 := by
    have hclog := nwMatrix_clog2_rank_le k
    calc (Nat.clog 2 (matRank (nwMatrix k))) ^ 3
        ≤ (3 * 2 ^ k) ^ 3 := Nat.pow_le_pow_left hclog 3
      _ = 27 * (2 ^ 3) ^ k := by
          rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm k 3, Nat.pow_mul]
      _ ≤ 27 * (3 ^ 2) ^ k := Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left (by decide) k)
      _ = 27 * (3 ^ k) ^ 2 := by rw [← Nat.pow_mul, Nat.mul_comm 2 k, Nat.pow_mul]
      _ ≤ 27 * (2 * π.ccCost) ^ 2 := Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left hhalf_lb 2)
      _ = 108 * π.ccCost ^ 2 := by ring
  exact ⟨hsharp, h18, hnat⟩

private theorem exists_mul_pow_lt_pow {a b : Nat} (ha : 0 < a) (hab : a < b) (K : Nat) :
    ∃ k : Nat, K * a ^ k < b ^ k := by
  have hstep : ∀ k : Nat, (a + 1) ^ k ≥ a ^ k + k * a ^ (k - 1) := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
        cases m with
        | zero => simp
        | succ j =>
            simp only [Nat.add_sub_cancel] at ih ⊢
            have hmul : (a + 1) * (a ^ (j + 1) + (j + 1) * a ^ j) ≤ (a + 1) ^ (j + 2) := by
              rw [pow_succ' (a + 1)]
              exact Nat.mul_le_mul_left (a + 1) ih
            have hexp : (a + 1) * (a ^ (j + 1) + (j + 1) * a ^ j) =
                a ^ (j + 2) + (j + 2) * a ^ (j + 1) + (j + 1) * a ^ j := by
              rw [Nat.pow_succ', Nat.pow_succ']
              ring
            have hle : a ^ (j + 2) + (j + 2) * a ^ (j + 1) ≤
                (a + 1) * (a ^ (j + 1) + (j + 1) * a ^ j) := by
              rw [hexp]; exact Nat.le_add_right _ _
            exact hle.trans hmul
  refine ⟨K * a + 1, ?_⟩
  have hle_b : (a + 1) ^ (K * a + 1) ≤ b ^ (K * a + 1) := Nat.pow_le_pow_left hab _
  have hbin := hstep (K * a + 1)
  simp only [Nat.add_sub_cancel] at hbin
  have hka : K * a ^ (K * a + 1) < (K * a + 1) * a ^ (K * a) := by
    have hpow : a ^ (K * a + 1) = a * a ^ (K * a) := by rw [Nat.pow_succ']
    rw [hpow]
    have hpos : 0 < a ^ (K * a) := Nat.pow_pos ha
    calc K * (a * a ^ (K * a)) = (K * a) * a ^ (K * a) := by ring
      _ < (K * a + 1) * a ^ (K * a) := by nlinarith
  have hstrict : K * a ^ (K * a + 1) < a ^ (K * a + 1) + (K * a + 1) * a ^ (K * a) :=
    lt_of_lt_of_le hka (Nat.le_add_left _ _)
  exact lt_of_lt_of_le hstrict (hbin.trans hle_b)

/-- **Arbitrary Rational Exponent `< log₂ 3` Separation (`nw95_rational_power_separation`):**
For every `p q : Nat` with `2 ^ q < 3 ^ p` and every constant `C : Nat`, there exists `k : Nat`
such that every deterministic protocol `π` computing `nwMatrix k` satisfies
`(C * (Nat.clog 2 (matRank (nwMatrix k)) + 1)) ^ q < π.ccCost ^ p`. -/
theorem nw95_rational_power_separation {p q : Nat} (hexp : 2 ^ q < 3 ^ p) (C : Nat) :
    ∃ k : Nat, ∀ (π : DetCommProtocol (Fin (3 ^ k) → Bool) (Fin (3 ^ k) → Bool) Bool),
      π.ComputesFn (nwMatrix k) →
      (C * (Nat.clog 2 (matRank (nwMatrix k)) + 1)) ^ q < π.ccCost ^ p := by
  let K : Nat := 2 ^ p * (4 * C) ^ q
  obtain ⟨k, hk⟩ := exists_mul_pow_lt_pow (a := 2 ^ q) (b := 3 ^ p)
    (Nat.pow_pos (by decide)) hexp K
  refine ⟨k, fun π hcomp => ?_⟩
  obtain ⟨_, _, hhalf, _⟩ := nw95_iterated_comm_lb k π hcomp
  have hclog := nwMatrix_clog2_rank_le k
  have hclog1 : Nat.clog 2 (matRank (nwMatrix k)) + 1 ≤ 4 * 2 ^ k := by
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    omega
  have hlhs : 2 ^ p * (C * (Nat.clog 2 (matRank (nwMatrix k)) + 1)) ^ q ≤ K * (2 ^ q) ^ k := by
    calc 2 ^ p * (C * (Nat.clog 2 (matRank (nwMatrix k)) + 1)) ^ q
        ≤ 2 ^ p * (C * (4 * 2 ^ k)) ^ q :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left C hclog1) q)
      _ = 2 ^ p * ((4 * C) * 2 ^ k) ^ q := by congr 2; ring
      _ = 2 ^ p * ((4 * C) ^ q * (2 ^ k) ^ q) := by rw [Nat.mul_pow]
      _ = K * (2 ^ q) ^ k := by
          dsimp only [K]
          rw [← Nat.pow_mul, Nat.mul_comm k q, Nat.pow_mul, Nat.mul_assoc]
  have hrhs : (3 ^ p) ^ k ≤ 2 ^ p * π.ccCost ^ p := by
    calc (3 ^ p) ^ k = (3 ^ k) ^ p := by rw [← Nat.pow_mul, Nat.mul_comm p k, Nat.pow_mul]
      _ ≤ (2 * π.ccCost) ^ p := Nat.pow_le_pow_left hhalf p
      _ = 2 ^ p * π.ccCost ^ p := Nat.mul_pow 2 π.ccCost p
  have hstrict : 2 ^ p * (C * (Nat.clog 2 (matRank (nwMatrix k)) + 1)) ^ q <
      2 ^ p * π.ccCost ^ p :=
    lt_of_le_of_lt hlhs (lt_of_lt_of_le hk hrhs)
  exact (Nat.mul_lt_mul_left (Nat.pow_pos (by decide))).mp hstrict

/-- Linear Log-Rank hypothesis in discrete form (`D^{cc}(M) ≤ C * (⌈log₂ rank(M)⌉ + 1) + C`). -/
def LinearLogRankBound : Prop :=
  ∃ C : Nat, ∀ (X Y : Type) [Fintype X] [Fintype Y] (M : X → Y → Bool),
    HasCCCost M (C * (Nat.clog 2 (matRank M) + 1) + C)

/-- **Unconditional Refutation of the Linear Log-Rank Bound (`not_linear_log_rank_bound`):**
No constant `C : Nat` satisfies `D^{cc}(M) ≤ C * (Nat.clog 2 (matRank M) + 1) + C` for all finite
Boolean communication matrices `M`. -/
theorem not_linear_log_rank_bound : ¬ LinearLogRankBound := by
  rintro ⟨C, hC⟩
  obtain ⟨k, hk⟩ := nw95_rational_power_separation (p := 1) (q := 1) (by decide) (2 * C)
  obtain ⟨π, hcost, hcomp⟩ := hC (Fin (3 ^ k) → Bool) (Fin (3 ^ k) → Bool) (nwMatrix k)
  have hlt := hk π hcomp
  simp only [pow_one] at hlt
  have hbound : C * (Nat.clog 2 (matRank (nwMatrix k)) + 1) + C ≤
      2 * C * (Nat.clog 2 (matRank (nwMatrix k)) + 1) := by
    have h1 : 1 ≤ Nat.clog 2 (matRank (nwMatrix k)) + 1 := Nat.succ_le_succ (Nat.zero_le _)
    have hC1 : C ≤ C * (Nat.clog 2 (matRank (nwMatrix k)) + 1) := Nat.le_mul_of_pos_right C h1
    have hring : 2 * C * (Nat.clog 2 (matRank (nwMatrix k)) + 1) =
        C * (Nat.clog 2 (matRank (nwMatrix k)) + 1) +
        C * (Nat.clog 2 (matRank (nwMatrix k)) + 1) := by ring
    omega
  omega

/-- Linear Log-Rank hypothesis in real-logarithm form (`D^{cc}(M) ≤ C * log₂ rank(M) + C`). -/
def RealLinearLogRankBound : Prop :=
  ∃ C : ℝ, ∀ (X Y : Type) [Fintype X] [Fintype Y] (M : X → Y → Bool),
    ∃ π : DetCommProtocol X Y Bool,
      π.ComputesFn M ∧ (π.ccCost : ℝ) ≤ C * Real.logb 2 (matRank M : ℝ) + C

/-- **Unconditional Refutation of the Real Linear Log-Rank Bound
(`not_real_linear_log_rank_bound`):**
No real constant `C : ℝ` satisfies `D^{cc}(M) ≤ C * Real.logb 2 (matRank M) + C` for all finite
Boolean communication matrices `M`. -/
theorem not_real_linear_log_rank_bound : ¬ RealLinearLogRankBound := by
  rintro ⟨C, hC⟩
  let Cnat : Nat := Nat.ceil (max C 0)
  have hCle : C ≤ (Cnat : ℝ) := (le_max_left C 0).trans (Nat.le_ceil (max C 0))
  obtain ⟨k, hk⟩ := nw95_rational_power_separation (p := 1) (q := 1) (by decide) (2 * Cnat)
  obtain ⟨π, hcomp, hcost⟩ := hC (Fin (3 ^ k) → Bool) (Fin (3 ^ k) → Bool) (nwMatrix k)
  have hlt := hk π hcomp
  simp only [pow_one] at hlt
  have hltR : ((2 * Cnat * (Nat.clog 2 (matRank (nwMatrix k)) + 1) : Nat) : ℝ) < (π.ccCost : ℝ) := by
    exact_mod_cast hlt
  have hlog_le_clog : Real.logb 2 (matRank (nwMatrix k) : ℝ) ≤
      (Nat.clog 2 (matRank (nwMatrix k)) : ℝ) := by
    have hge1 : 1 ≤ matRank (nwMatrix k) :=
      (Nat.one_le_pow k 3 (by decide)).trans (nwMatrix_rank_ge_three_pow k)
    have hpos : (0 : ℝ) < (matRank (nwMatrix k) : ℝ) := Nat.cast_pos.mpr hge1
    have hpow : (matRank (nwMatrix k) : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 (matRank (nwMatrix k))) := by
      exact_mod_cast Nat.le_pow_clog (by decide) (matRank (nwMatrix k))
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos hpow
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h
    exact h
  have hlog_nn : 0 ≤ Real.logb 2 (matRank (nwMatrix k) : ℝ) := by
    have hge1 : (1 : ℝ) ≤ (matRank (nwMatrix k) : ℝ) := by
      exact_mod_cast (Nat.one_le_pow k 3 (by decide)).trans (nwMatrix_rank_ge_three_pow k)
    exact Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hge1
  have hCnat_nn : (0 : ℝ) ≤ (Cnat : ℝ) := Nat.cast_nonneg Cnat
  have hub : C * Real.logb 2 (matRank (nwMatrix k) : ℝ) + C ≤
      ((2 * Cnat * (Nat.clog 2 (matRank (nwMatrix k)) + 1) : Nat) : ℝ) := by
    push_cast
    have h1 : C * Real.logb 2 (matRank (nwMatrix k) : ℝ) ≤
        (Cnat : ℝ) * (Nat.clog 2 (matRank (nwMatrix k)) : ℝ) :=
      (mul_le_mul_of_nonneg_right hCle hlog_nn).trans
        (mul_le_mul_of_nonneg_left hlog_le_clog hCnat_nn)
    have hclog_nn : (0 : ℝ) ≤ (Nat.clog 2 (matRank (nwMatrix k)) : ℝ) := Nat.cast_nonneg _
    nlinarith
  linarith

/-! ## Section 4: Contrast with Mehlhorn–Schmidt, `EQ_n`, and Lovett (2016) -/

/-- **Log-Rank Landscape Contrast (`nw95_log_rank_landscape_contrast`):**
Packages side-by-side:
1. **Mehlhorn–Schmidt (1982):** `Nat.clog 2 (matRank M) ≤ c` and
   `Real.logb 2 (matRank M) ≤ c` for every `HasCCCost M c`,
2. **Equality `EQ_n` Tightness:** `matRank (eqMatrix n) = 2 ^ n` with `n ≤ D^{cc} ≤ n + 1`,
3. **Nisan–Wigderson (1995) Superlinear Separation:** `nwMatrix k` achieves
   `D^{cc}(M_k) ≥ (1/18) * (log₂ rank_ℝ(M_k))^{log₂ 3}` and `(⌈log₂ rank⌉)^3 ≤ 108 * (D^{cc})^2`,
   refuting `LinearLogRankBound` and `RealLinearLogRankBound`,
4. **Lovett (2016) Unconditional Upper Bound:** every finite Boolean matrix `M` has
   `HasCCCost M (lovettCCConst * (Nat.sqrt (matRank M) + 1) * (Nat.clog 2 (matRank M + 2) + 1))`. -/
theorem nw95_log_rank_landscape_contrast :
    (∀ (X Y : Type) [Fintype X] [Fintype Y] (M : X → Y → Bool) (c : Nat),
      HasCCCost M c →
        Nat.clog 2 (matRank M) ≤ c ∧ Real.logb 2 (matRank M : ℝ) ≤ (c : ℝ)) ∧
    (∀ n : Nat,
      matRank (eqMatrix n) = 2 ^ n ∧
      (∀ π : DetCommProtocol (Fin n → Bool) (Fin n → Bool) Bool,
        π.ComputesFn (eqMatrix n) → n ≤ π.ccCost) ∧
      HasCCCost (eqMatrix n) (n + 1)) ∧
    ((∀ k : Nat, ∀ π : DetCommProtocol (Fin (3 ^ k) → Bool) (Fin (3 ^ k) → Bool) Bool,
        π.ComputesFn (nwMatrix k) →
          (1 / 18 : ℝ) * (Real.logb 2 (matRank (nwMatrix k) : ℝ)) ^ (Real.logb 2 3) ≤
            (π.ccCost : ℝ) ∧
          (Nat.clog 2 (matRank (nwMatrix k))) ^ 3 ≤ 108 * π.ccCost ^ 2) ∧
      ¬ LinearLogRankBound ∧ ¬ RealLinearLogRankBound) ∧
    (∀ (X Y : Type) [Fintype X] [Fintype Y] (M : X → Y → Bool),
      HasCCCost M (lovettCCConst * (Nat.sqrt (matRank M) + 1) *
        (Nat.clog 2 (matRank M + 2) + 1))) := by
  refine ⟨fun X Y _ _ M c hcc =>
      ⟨mehlhorn_schmidt_clog2_rank_le_ccCost hcc, mehlhorn_schmidt_real_logb_le_ccCost hcc⟩,
    fun n => ⟨eqMatrix_rank_eq n, (eqMatrix_comm_bounds n).1, (eqMatrix_comm_bounds n).2⟩,
    ⟨fun k π hcomp =>
      ⟨(nw95_superlinear_log_rank_separation k π hcomp).2.1,
       (nw95_superlinear_log_rank_separation k π hcomp).2.2⟩,
     not_linear_log_rank_bound, not_real_linear_log_rank_bound⟩,
    fun X Y _ _ M => lovett_root_rank_upper_bound M⟩

end PNP.NW95SuperlinearLogRankSepTheorem
