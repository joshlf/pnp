/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BDS22FibonacciDiophantineCore
import PNP.LSTSetMultilinearImbalancedCore

/-!
# Dirichlet Fractional Cost, Partitioning, & Set-Multilinear Word Formulas (`BDS '22` §5 & App. B)

This module formalizes the rational Dirichlet approximation bounds, fractional-cost schedule,
greedy index partitioning, rank-maximal set-multilinear word formulas, and multi-weight reduction
underlying Section 5 and Appendix B of C. S. Bhargav, Sagnik Dutta, and Nitin Saxena (*Improved
Lower Bound, and Proof Barrier, for Constant Depth Algebraic Circuits*, *MFCS 2022*, LIPIcs
Vol. 241, Art. 18, `https://doi.org/10.4230/LIPIcs.MFCS.2022.18`):

1. **Exact Rational Floors, Rounding, & Dirichlet Pigeonhole (`Section 1`):**
   - Formalizes `bdsRatFloor`, `bdsNatFloor`, `bdsRound`, `bdsDist`, and `bdsCost`, and proves
     the exact non-strict rational Dirichlet approximation bound `bds22_dirichlet_rational`
     yielding `1 ≤ q' ≤ ⌊B⌋` and strict `bdsDist α q' < 1 / B`.
2. **Fractional Cost Sequence & Repaired Claims 19–20 (`Section 2`, `[BDS22-E5]`):**
   - Uses non-strict candidate intervals `1 ≤ q ≤ ⌊R / fc(δ - 1)⌋` with early exact-denominator
     guard `fc(δ - 1) = 0`, proves the Fibonacci exponential decay `fc(δ) ≤ 1 / R ^ (G(δ + 1) - 1)`
     for `δ ≥ 1` (`Claim 19`, guarded against `fc(-1)`), and establishes monotonicity
     `p_{δ-1} ≤ p_δ` and `n_{δ-1} ≤ n_δ` for all `2 ≤ δ ≤ Δ_0 + 1` (`Claim 20`).
3. **Partitioning (`Claim 13`), Rank-Maximal Word Polynomials `(P1)–(P3)`, & `Claim 12` (`Section 3`,
   `[BDS22-E5,E7]`):**
   - Formalizes `bds22_claim13_partition` (covering both `n_{δ-1} ≥ 1` leftover splitting and the
     pure-positive `n_{δ-1} = 0` regime), proves `(P1)–(P3)` for `rankMaxWordPoly` on `WordVar w`,
     compiles inductive `BDS22Formula R w` trees into live `SetMultilinAlgCircuit R w` DAGs, and
     proves `bds22_claim12_formula` with `[BDS22-E7]` invariants `|S_+| ≤ p_δ, |S_-| ≤ n_δ` and
     depth-1 base bound `|S| · 2 ^ (4 k R)`.
4. **Two-Weight & Multi-Weight Upper Bounds (`Lemma 11`, `Lemma 14`, `Claim 15`, `Claim 21`,
   `Section 4`, `[BDS22-E4,E5,E6,E7]`):**
   - Proves `Lemma 11` (`±w` two-weight upper bound), `Lemma 14` (`γ` distinct weights reduced to
     `≤ 6 γ` two-weight pieces), `Claim 15` (`P_Δ` for `Δ ≥ 1`, `Q_Δ` guarded strictly to `Δ ≥ 2`,
     handling single-sign pieces directly at depth 1), and `Claim 21` base-4 rounding bounds.
-/

set_option autoImplicit false

namespace PNP.BDS22DirichletFractionalCostCore

open scoped BigOperators
open Matrix
open PNP.BDS22FibonacciDiophantineCore
open PNP.LSTSetMultilinearImbalancedCore
open PNP.PartialDerivMatrixRankBounds

/-! ## Section 1: Exact Rational Floors, Nearest Integer, & Dirichlet Pigeonhole -/

/-- Rational floor wrapper `⌊x⌋`. -/
def bdsRatFloor (x : ℚ) : ℤ :=
  Int.floor x

/-- Lower bound `(bdsRatFloor x : ℚ) ≤ x`. -/
theorem bdsRatFloor_le (x : ℚ) : (bdsRatFloor x : ℚ) ≤ x :=
  Int.floor_le x

/-- Strict upper bound `x < (bdsRatFloor x : ℚ) + 1`. -/
theorem lt_bdsRatFloor_add_one (x : ℚ) : x < (bdsRatFloor x : ℚ) + 1 :=
  Int.lt_floor_add_one x

/-- Characterization of `bdsRatFloor` via unit-interval brackets. -/
theorem bdsRatFloor_eq_of_bounds {x : ℚ} {m : ℤ} (h1 : (m : ℚ) ≤ x) (h2 : x < (m : ℚ) + 1) :
    bdsRatFloor x = m := by
  exact Int.floor_eq_iff.mpr ⟨h1, h2⟩

/-- Monotonicity of `bdsRatFloor`. -/
theorem bdsRatFloor_mono {x y : ℚ} (h : x ≤ y) : bdsRatFloor x ≤ bdsRatFloor y :=
  Int.floor_mono h

/-- Nonnegativity of `bdsRatFloor` on nonnegative rationals. -/
theorem bdsRatFloor_nonneg {x : ℚ} (hx : 0 ≤ x) : 0 ≤ bdsRatFloor x :=
  Int.floor_nonneg.mpr hx

/-- Integer-shift equivariance `bdsRatFloor (x + m) = bdsRatFloor x + m`. -/
theorem bdsRatFloor_add_int (x : ℚ) (m : ℤ) : bdsRatFloor (x + (m : ℚ)) = bdsRatFloor x + m := by
  apply bdsRatFloor_eq_of_bounds
  · push_cast; linarith [bdsRatFloor_le x]
  · push_cast; linarith [lt_bdsRatFloor_add_one x]

/-- Natural-number floor `(bdsRatFloor x).toNat` for nonnegative rationals. -/
def bdsNatFloor (x : ℚ) : Nat :=
  (bdsRatFloor x).toNat

/-- Lower bound `(bdsNatFloor x : ℚ) ≤ x` for `0 ≤ x`. -/
theorem bdsNatFloor_le {x : ℚ} (hx : 0 ≤ x) : (bdsNatFloor x : ℚ) ≤ x := by
  unfold bdsNatFloor
  have hnn := bdsRatFloor_nonneg hx
  have hcast : (((bdsRatFloor x).toNat : Nat) : ℤ) = bdsRatFloor x := Int.toNat_of_nonneg hnn
  have hq : ((bdsRatFloor x).toNat : ℚ) = (bdsRatFloor x : ℚ) := by exact_mod_cast hcast
  rw [hq]
  exact bdsRatFloor_le x

/-- Strict upper bound `x < (bdsNatFloor x : ℚ) + 1` for all `x : ℚ`. -/
theorem lt_bdsNatFloor_add_one (x : ℚ) : x < (bdsNatFloor x : ℚ) + 1 := by
  unfold bdsNatFloor
  by_cases hx : 0 ≤ bdsRatFloor x
  · have hcast : (((bdsRatFloor x).toNat : Nat) : ℤ) = bdsRatFloor x := Int.toNat_of_nonneg hx
    have hq : ((bdsRatFloor x).toNat : ℚ) = (bdsRatFloor x : ℚ) := by exact_mod_cast hcast
    rw [hq]
    exact lt_bdsRatFloor_add_one x
  · have hlt : bdsRatFloor x < 0 := by omega
    have hz : (bdsRatFloor x).toNat = 0 := by omega
    rw [hz]
    have hxq : x < (bdsRatFloor x : ℚ) + 1 := lt_bdsRatFloor_add_one x
    have hfp : (bdsRatFloor x : ℚ) + 1 ≤ 0 := by
      have : bdsRatFloor x + 1 ≤ 0 := by omega
      exact_mod_cast this
    linarith

/-- If `0 ≤ x` and `x < (m : ℚ)`, then `bdsNatFloor x < m`. -/
theorem bdsNatFloor_lt_of_lt {x : ℚ} {m : Nat} (hx : 0 ≤ x) (hlt : x < (m : ℚ)) :
    bdsNatFloor x < m := by
  have hle := bdsNatFloor_le hx
  have hq : (bdsNatFloor x : ℚ) < (m : ℚ) := hle.trans_lt hlt
  exact_mod_cast hq

/-- Monotonicity of `bdsNatFloor`. -/
theorem bdsNatFloor_mono {x y : ℚ} (h : x ≤ y) : bdsNatFloor x ≤ bdsNatFloor y := by
  unfold bdsNatFloor
  have hm := bdsRatFloor_mono h
  omega

/-- Positivity `1 ≤ bdsNatFloor x` whenever `1 ≤ x`. -/
theorem bdsNatFloor_pos {x : ℚ} (hx : 1 ≤ x) : 1 ≤ bdsNatFloor x := by
  have hle : (1 : ℚ) ≤ x := hx
  have h1 : 1 ≤ bdsRatFloor x := by
    have : (1 : ℤ) ≤ bdsRatFloor x := by
      have hlt : (0 : ℚ) < (bdsRatFloor x : ℚ) := by linarith [lt_bdsRatFloor_add_one x]
      have hz : (0 : ℤ) < bdsRatFloor x := by exact_mod_cast hlt
      omega
    exact this
  unfold bdsNatFloor
  omega

/-- Fractional part `{x} = x - ⌊x⌋ ∈ [0, 1)`. -/
def bdsFrac (x : ℚ) : ℚ :=
  x - (bdsRatFloor x : ℚ)

/-- Bounds `0 ≤ bdsFrac x < 1`. -/
theorem bdsFrac_bounds (x : ℚ) : 0 ≤ bdsFrac x ∧ bdsFrac x < 1 := by
  unfold bdsFrac
  constructor
  · linarith [bdsRatFloor_le x]
  · linarith [lt_bdsRatFloor_add_one x]

/-- Fractional part of `0` is `0`. -/
@[simp] theorem bdsFrac_zero : bdsFrac 0 = 0 := by
  have hf : bdsRatFloor 0 = 0 := bdsRatFloor_eq_of_bounds (by norm_num) (by norm_num)
  simp [bdsFrac, hf]

/-- Deterministic nearest integer `bdsRound x := ⌊x + 1/2⌋` (monotone and nonneg on `0 ≤ x`). -/
def bdsRound (x : ℚ) : ℤ :=
  bdsRatFloor (x + 1 / 2)

/-- Monotonicity of `bdsRound`. -/
theorem bdsRound_mono {x y : ℚ} (h : x ≤ y) : bdsRound x ≤ bdsRound y :=
  bdsRatFloor_mono (add_le_add h le_rfl)

/-- Nonnegativity `0 ≤ bdsRound x` when `0 ≤ x`. -/
theorem bdsRound_nonneg {x : ℚ} (hx : 0 ≤ x) : 0 ≤ bdsRound x :=
  bdsRatFloor_nonneg (by linarith)

/-- Natural nearest integer `(bdsRound x).toNat`. -/
def bdsNatRound (x : ℚ) : Nat :=
  (bdsRound x).toNat

/-- Monotonicity of `bdsNatRound`. -/
theorem bdsNatRound_mono {x y : ℚ} (h : x ≤ y) : bdsNatRound x ≤ bdsNatRound y := by
  unfold bdsNatRound
  have hm := bdsRound_mono h
  omega

/-- Natural nearest integer of `x ≥ 0` agrees in `ℚ` with `bdsRound x`. -/
theorem bdsNatRound_cast {x : ℚ} (hx : 0 ≤ x) : (bdsNatRound x : ℤ) = bdsRound x := by
  unfold bdsNatRound
  exact Int.toNat_of_nonneg (bdsRound_nonneg hx)

/-- Distance from `q * α` to the nearest integer `bdsRound (q * α)`. -/
def bdsDist (α : ℚ) (q : Nat) : ℚ :=
  |(q : ℚ) * α - (bdsRound ((q : ℚ) * α) : ℚ)|

/-- `bdsDist α q` is nonnegative. -/
theorem bdsDist_nonneg (α : ℚ) (q : Nat) : 0 ≤ bdsDist α q :=
  abs_nonneg _

/-- `bdsDist α q ≤ 1 / 2` for every `α` and `q`. -/
theorem bdsDist_le_half (α : ℚ) (q : Nat) : bdsDist α q ≤ 1 / 2 := by
  unfold bdsDist bdsRound
  have h1 := bdsRatFloor_le ((q : ℚ) * α + 1 / 2)
  have h2 := lt_bdsRatFloor_add_one ((q : ℚ) * α + 1 / 2)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Nearest-integer optimality: `bdsDist α q ≤ |(q : ℚ) * α - (k : ℚ)|` for every `k : ℤ`. -/
theorem bdsDist_le_abs (α : ℚ) (q : Nat) (k : ℤ) :
    bdsDist α q ≤ |(q : ℚ) * α - (k : ℚ)| := by
  unfold bdsDist
  set n := bdsRound ((q : ℚ) * α)
  have h1 : (n : ℚ) ≤ (q : ℚ) * α + 1 / 2 := bdsRatFloor_le ((q : ℚ) * α + 1 / 2)
  have h2 : (q : ℚ) * α + 1 / 2 < (n : ℚ) + 1 := lt_bdsRatFloor_add_one ((q : ℚ) * α + 1 / 2)
  rcases Int.lt_trichotomy k n with hlt | rfl | hgt
  · have hkn : (k : ℚ) ≤ (n : ℚ) - 1 := by exact_mod_cast (by omega : k ≤ n - 1)
    have hdiff : |(q : ℚ) * α - (n : ℚ)| ≤ (q : ℚ) * α - (k : ℚ) := by
      rw [abs_le]; constructor <;> linarith
    exact hdiff.trans (le_abs_self _)
  · exact le_rfl
  · have hnk : (n : ℚ) + 1 ≤ (k : ℚ) := by exact_mod_cast (by omega : n + 1 ≤ k)
    have hdiff : |(q : ℚ) * α - (n : ℚ)| ≤ (k : ℚ) - (q : ℚ) * α := by
      rw [abs_le]; constructor <;> linarith
    have hneg : (k : ℚ) - (q : ℚ) * α = -((q : ℚ) * α - (k : ℚ)) := by ring
    rw [hneg] at hdiff
    exact hdiff.trans (neg_le_abs _)

/-- Fractional cost `|q α - round(q α)| / q` for `q ≥ 1`. -/
def bdsCost (α : ℚ) (q : Nat) : ℚ :=
  bdsDist α q / (q : ℚ)

/-- `bdsCost α q ≥ 0`. -/
theorem bdsCost_nonneg (α : ℚ) (q : Nat) : 0 ≤ bdsCost α q :=
  div_nonneg (bdsDist_nonneg α q) (Nat.cast_nonneg q)

/-- `bdsCost α q ≤ bdsDist α q` for `1 ≤ q`. -/
theorem bdsCost_le_dist (α : ℚ) {q : Nat} (hq : 1 ≤ q) : bdsCost α q ≤ bdsDist α q := by
  unfold bdsCost
  exact div_le_self (bdsDist_nonneg α q) (by exact_mod_cast hq)

/-- `bdsCost α q ≤ 1 / 2` for `1 ≤ q`. -/
theorem bdsCost_le_half (α : ℚ) {q : Nat} (hq : 1 ≤ q) : bdsCost α q ≤ 1 / 2 :=
  (bdsCost_le_dist α hq).trans (bdsDist_le_half α q)

/-- **Exact Rational Dirichlet Approximation (`bds22_dirichlet_rational`, `[BDS22-E5]`):**
For any `α : ℚ` and rational threshold `B ≥ 1`, there exists `1 ≤ q' ≤ bdsNatFloor B` and `k' : ℤ`
with `|(q' : ℚ) * α - (k' : ℚ)| ≤ 1 / ((bdsNatFloor B : ℚ) + 1)`, hence strictly
`bdsDist α q' < 1 / B`. -/
theorem bds22_dirichlet_rational (α : ℚ) {B : ℚ} (hB : 1 ≤ B) :
    ∃ q' : Nat, 1 ≤ q' ∧ q' ≤ bdsNatFloor B ∧ bdsDist α q' < 1 / B := by
  let M : Nat := bdsNatFloor B
  have hM_pos : 1 ≤ M := bdsNatFloor_pos hB
  have hB_lt : B < (M : ℚ) + 1 := lt_bdsNatFloor_add_one B
  have hM1_pos : (0 : ℚ) < (M : ℚ) + 1 := by positivity
  by_cases htop : ∃ j : Fin (M + 1), (M : ℚ) / ((M : ℚ) + 1) ≤ bdsFrac ((j.val : ℚ) * α)
  · obtain ⟨j, hj⟩ := htop
    have hj_pos : 1 ≤ j.val := by
      by_contra h0
      have hj0 : j.val = 0 := by omega
      rw [hj0, Nat.cast_zero, zero_mul, bdsFrac_zero] at hj
      have : (0 : ℚ) < (M : ℚ) / ((M : ℚ) + 1) := by positivity
      linarith
    have hj_le : j.val ≤ M := by omega
    let k' : ℤ := bdsRatFloor ((j.val : ℚ) * α) + 1
    have hfrac_lt : bdsFrac ((j.val : ℚ) * α) < 1 := (bdsFrac_bounds _).2
    have hdist_eq : |(j.val : ℚ) * α - (k' : ℚ)| = 1 - bdsFrac ((j.val : ℚ) * α) := by
      dsimp only [k', bdsFrac]
      push_cast
      rw [abs_of_nonpos (by linarith [bdsRatFloor_le ((j.val : ℚ) * α),
        lt_bdsRatFloor_add_one ((j.val : ℚ) * α)])]
      ring
    have hsub_le : 1 - bdsFrac ((j.val : ℚ) * α) ≤ 1 / ((M : ℚ) + 1) := by
      have : 1 - (M : ℚ) / ((M : ℚ) + 1) = 1 / ((M : ℚ) + 1) := by
        field_simp [hM1_pos.ne']
        ring
      linarith
    have hstrict : (1 : ℚ) / ((M : ℚ) + 1) < 1 / B :=
      one_div_lt_one_div_of_lt (by linarith) hB_lt
    exact ⟨j.val, hj_pos, hj_le, (bdsDist_le_abs α j.val k').trans_lt
      (by linarith)⟩
  · push Not at htop
    let bucket : Fin (M + 1) → Fin M := fun j =>
      ⟨bdsNatFloor (bdsFrac ((j.val : ℚ) * α) * ((M : ℚ) + 1)), by
        apply bdsNatFloor_lt_of_lt
        · exact mul_nonneg (bdsFrac_bounds _).1 hM1_pos.le
        · have hj := htop j
          have hmul := (lt_div_iff₀ hM1_pos).mp hj
          exact hmul⟩
    have hcard : Fintype.card (Fin M) < Fintype.card (Fin (M + 1)) := by simp
    obtain ⟨a, b, hab_ne, hbucket⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hcard
    have hval_ne : a.val ≠ b.val := fun h => hab_ne (Fin.ext h)
    suffices hpair : ∀ (i j : Fin (M + 1)), i.val < j.val → bucket i = bucket j →
        ∃ q' : Nat, 1 ≤ q' ∧ q' ≤ M ∧ bdsDist α q' < 1 / B by
      rcases lt_or_gt_of_ne hval_ne with hlt | hgt
      · exact hpair a b hlt hbucket
      · exact hpair b a hgt hbucket.symm
    intro i j hij hbeq
    have hm_eq : (bucket i).val = (bucket j).val := congrArg Fin.val hbeq
    let m := (bucket i).val
    have hm1 : (m : ℚ) ≤ bdsFrac ((i.val : ℚ) * α) * ((M : ℚ) + 1) :=
      bdsNatFloor_le (mul_nonneg (bdsFrac_bounds _).1 hM1_pos.le)
    have hm2 : bdsFrac ((i.val : ℚ) * α) * ((M : ℚ) + 1) < (m : ℚ) + 1 :=
      lt_bdsNatFloor_add_one _
    have hn1 : (m : ℚ) ≤ bdsFrac ((j.val : ℚ) * α) * ((M : ℚ) + 1) := by
      dsimp only [m]; rw [hm_eq]; exact bdsNatFloor_le (mul_nonneg (bdsFrac_bounds _).1 hM1_pos.le)
    have hn2 : bdsFrac ((j.val : ℚ) * α) * ((M : ℚ) + 1) < (m : ℚ) + 1 := by
      dsimp only [m]; rw [hm_eq]; exact lt_bdsNatFloor_add_one _
    have hdiff_lt : |bdsFrac ((j.val : ℚ) * α) - bdsFrac ((i.val : ℚ) * α)| <
        1 / ((M : ℚ) + 1) := by
      have habs : |bdsFrac ((j.val : ℚ) * α) * ((M : ℚ) + 1) -
          bdsFrac ((i.val : ℚ) * α) * ((M : ℚ) + 1)| < 1 :=
        abs_lt.mpr ⟨by linarith, by linarith⟩
      rw [← sub_mul, abs_mul, abs_of_pos hM1_pos] at habs
      exact (lt_div_iff₀ hM1_pos).mpr habs
    let q' : Nat := j.val - i.val
    let k' : ℤ := bdsRatFloor ((j.val : ℚ) * α) - bdsRatFloor ((i.val : ℚ) * α)
    have hq_pos : 1 ≤ q' := by omega
    have hq_le : q' ≤ M := by omega
    have hcast_q : (q' : ℚ) = (j.val : ℚ) - (i.val : ℚ) := by
      rw [Nat.cast_sub (Nat.le_of_lt hij)]
    have heq_diff : (q' : ℚ) * α - (k' : ℚ) =
        bdsFrac ((j.val : ℚ) * α) - bdsFrac ((i.val : ℚ) * α) := by
      rw [hcast_q]
      dsimp only [k', bdsFrac]
      push_cast
      ring
    have hstrict : (1 : ℚ) / ((M : ℚ) + 1) < 1 / B :=
      one_div_lt_one_div_of_lt (by linarith) hB_lt
    refine ⟨q', hq_pos, hq_le, ?_⟩
    exact (bdsDist_le_abs α q' k').trans_lt (by rw [heq_diff]; exact hdiff_lt.trans hstrict)

/-- Minimum-cost denominator `q ∈ [1, N]` attaining the least `bdsCost α q` (breaking ties by
choosing the smallest `q`). -/
def bdsBestQ (α : ℚ) (N : Nat) : Nat :=
  if hN : 1 ≤ N then
    let S := Finset.Icc 1 N
    let costs := S.image (bdsCost α)
    have hne : costs.Nonempty := ⟨bdsCost α 1, Finset.mem_image.mpr
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩, rfl⟩⟩
    let cmin := costs.min' hne
    let cands := S.filter (fun q => bdsCost α q = cmin)
    have hne_c : cands.Nonempty := by
      have hm := Finset.min'_mem costs hne
      rcases Finset.mem_image.mp hm with ⟨q0, hq0, hq0eq⟩
      exact ⟨q0, Finset.mem_filter.mpr ⟨hq0, hq0eq⟩⟩
    cands.min' hne_c
  else 1

/-- Range, optimality, and least-minimizer properties of `bdsBestQ α N` for `1 ≤ N`. -/
theorem bdsBestQ_spec (α : ℚ) {N : Nat} (hN : 1 ≤ N) :
    1 ≤ bdsBestQ α N ∧ bdsBestQ α N ≤ N ∧
    (∀ q, 1 ≤ q → q ≤ N → bdsCost α (bdsBestQ α N) ≤ bdsCost α q) ∧
    (∀ q, 1 ≤ q → q ≤ N → bdsCost α q = bdsCost α (bdsBestQ α N) → bdsBestQ α N ≤ q) := by
  classical
  unfold bdsBestQ
  rw [dite_eq_left hN]
  dsimp only
  set S := Finset.Icc 1 N
  set costs := S.image (bdsCost α)
  have hne : costs.Nonempty := ⟨bdsCost α 1, Finset.mem_image.mpr
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩, rfl⟩⟩
  set cmin := costs.min' hne
  set cands := S.filter (fun q => bdsCost α q = cmin)
  have hne_c : cands.Nonempty := by
    have hm := Finset.min'_mem costs hne
    rcases Finset.mem_image.mp hm with ⟨q0, hq0, hq0eq⟩
    exact ⟨q0, Finset.mem_filter.mpr ⟨hq0, hq0eq⟩⟩
  have hmem := Finset.min'_mem cands hne_c
  have hfilt := Finset.mem_filter.mp hmem
  have hS := Finset.mem_Icc.mp hfilt.1
  refine ⟨hS.1, hS.2, ?_, ?_⟩
  · intro q hq1 hqN
    rw [hfilt.2]
    exact Finset.min'_le costs (bdsCost α q)
      (Finset.mem_image.mpr ⟨q, Finset.mem_Icc.mpr ⟨hq1, hqN⟩, rfl⟩)
  · intro q hq1 hqN hqeq
    have hmem_q : q ∈ cands := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hq1, hqN⟩, hqeq.trans hfilt.2⟩
    exact Finset.min'_le cands q hmem_q

/-! ## Section 2: Fractional Cost Sequence, Minimizers, & Claims 19–20 (`[BDS22-E5]`) -/

/-- Fractional cost sequence `fc(δ)` with early exact-denominator guard `prev = 0`. -/
def bdsFc (R α : ℚ) : Nat → ℚ
  | 0 => 1
  | δ + 1 =>
      let prev := bdsFc R α δ
      if prev = 0 then 0 else bdsCost α (bdsBestQ α (bdsNatFloor (R / prev)))

/-- Minimizing denominator `p_δ` before the `Δ_0` cutoff (`p_0 := 1`). -/
def bdsPMin (R α : ℚ) : Nat → Nat
  | 0 => 1
  | δ + 1 =>
      let prev := bdsFc R α δ
      if prev = 0 then 1 else bdsBestQ α (bdsNatFloor (R / prev))

/-- Nonnegativity `0 ≤ bdsFc R α δ`. -/
theorem bdsFc_nonneg (R α : ℚ) : ∀ δ : Nat, 0 ≤ bdsFc R α δ
  | 0 => by simp [bdsFc]
  | δ + 1 => by
      simp only [bdsFc]
      split_ifs
      · exact le_rfl
      · exact bdsCost_nonneg α _

/-- Upper bound `bdsFc R α δ ≤ 1` for all `δ` and `R ≥ 2`. -/
theorem bdsFc_le_one {R : ℚ} (hR : 2 ≤ R) (α : ℚ) : ∀ δ : Nat, bdsFc R α δ ≤ 1
  | 0 => by simp [bdsFc]
  | δ + 1 => by
      have ih := bdsFc_le_one hR α δ
      have hnn := bdsFc_nonneg R α δ
      simp only [bdsFc]
      split_ifs with h0
      · norm_num
      · have hprev_pos : 0 < bdsFc R α δ := lt_of_le_of_ne hnn (Ne.symm h0)
        have hdiv_ge : 1 ≤ R / bdsFc R α δ := by
          rw [one_le_div hprev_pos]
          linarith
        have hspec := bdsBestQ_spec α (bdsNatFloor_pos hdiv_ge)
        exact (bdsCost_le_half α hspec.1).trans (by norm_num)

/-- Monotonicity `bdsFc R α (δ + 1) ≤ bdsFc R α δ` for `2 ≤ R`. -/
theorem bdsFc_succ_le {R : ℚ} (hR : 2 ≤ R) (α : ℚ) : ∀ δ : Nat,
    bdsFc R α (δ + 1) ≤ bdsFc R α δ
  | 0 => by
      change (if bdsFc R α 0 = 0 then 0 else
        bdsCost α (bdsBestQ α (bdsNatFloor (R / bdsFc R α 0)))) ≤ bdsFc R α 0
      rw [show bdsFc R α 0 = 1 from rfl]
      split_ifs with h0
      · norm_num at h0
      · have hN : 1 ≤ bdsNatFloor (R / 1) := bdsNatFloor_pos (by linarith)
        exact (bdsCost_le_half α (bdsBestQ_spec α hN).1).trans (by norm_num)
  | δ + 1 => by
      have ih := bdsFc_succ_le hR α δ
      have hprev1 := bdsFc_le_one hR α δ
      have hprev2 := bdsFc_le_one hR α (δ + 1)
      have hnn1 := bdsFc_nonneg R α δ
      have hnn2 := bdsFc_nonneg R α (δ + 1)
      by_cases h02 : bdsFc R α (δ + 1) = 0
      · change (if bdsFc R α (δ + 1) = 0 then 0 else _) ≤ bdsFc R α (δ + 1)
        rw [ite_eq_left h02]
        exact le_of_eq h02.symm
      · have h01 : bdsFc R α δ ≠ 0 := fun h => by
          rw [h] at ih; exact h02 (le_antisymm ih hnn2)
        have hpos1 : 0 < bdsFc R α δ := lt_of_le_of_ne hnn1 (Ne.symm h01)
        have hpos2 : 0 < bdsFc R α (δ + 1) := lt_of_le_of_ne hnn2 (Ne.symm h02)
        have hN1 : 1 ≤ bdsNatFloor (R / bdsFc R α δ) :=
          bdsNatFloor_pos ((one_le_div hpos1).mpr (by linarith))
        have hN2 : 1 ≤ bdsNatFloor (R / bdsFc R α (δ + 1)) :=
          bdsNatFloor_pos ((one_le_div hpos2).mpr (by linarith))
        have hN_le : bdsNatFloor (R / bdsFc R α δ) ≤ bdsNatFloor (R / bdsFc R α (δ + 1)) :=
          bdsNatFloor_mono (div_le_div_of_nonneg_left (by linarith) hpos2 ih)
        have hq1 := (bdsBestQ_spec α hN1).1
        have hq1N := (bdsBestQ_spec α hN1).2.1
        have hq2 := (bdsBestQ_spec α hN2).2.2.1 _ hq1 (hq1N.trans hN_le)
        have hfc1 : bdsFc R α (δ + 1) = bdsCost α (bdsBestQ α (bdsNatFloor (R / bdsFc R α δ))) := by
          change (if bdsFc R α δ = 0 then 0 else _) = _
          exact ite_eq_right h01
        have hfc2 : bdsFc R α (δ + 2) =
            bdsCost α (bdsBestQ α (bdsNatFloor (R / bdsFc R α (δ + 1)))) := by
          change (if bdsFc R α (δ + 1) = 0 then 0 else _) = _
          exact ite_eq_right h02
        rw [hfc2]
        exact hfc1 ▸ hq2

/-- Monotonicity `bdsFc R α δ₂ ≤ bdsFc R α δ₁` whenever `δ₁ ≤ δ₂`. -/
theorem bdsFc_antitone {R : ℚ} (hR : 2 ≤ R) (α : ℚ) {δ₁ δ₂ : Nat} (hle : δ₁ ≤ δ₂) :
    bdsFc R α δ₂ ≤ bdsFc R α δ₁ := by
  induction hle with
  | refl => exact le_rfl
  | step _ ih => exact (bdsFc_succ_le hR α _).trans ih

/-- Recurrence inequality `fc(δ + 2) ≤ fc(δ + 1) * fc(δ) / R ^ 2` when `fc(δ + 1) > 0`. -/
theorem bdsFc_step_mul_le {R : ℚ} (hR : 2 ≤ R) (α : ℚ) (δ : Nat)
    (hpos : bdsFc R α (δ + 1) ≠ 0) :
    bdsFc R α (δ + 2) ≤ bdsFc R α (δ + 1) * bdsFc R α δ / R ^ 2 := by
  have hprev1 := bdsFc_le_one hR α δ
  have hprev2 := bdsFc_le_one hR α (δ + 1)
  have hnn1 := bdsFc_nonneg R α δ
  have hnn2 := bdsFc_nonneg R α (δ + 1)
  have hpos2 : 0 < bdsFc R α (δ + 1) := lt_of_le_of_ne hnn2 (Ne.symm hpos)
  have h01 : bdsFc R α δ ≠ 0 := by
    intro h0
    have hle := bdsFc_succ_le hR α δ
    rw [h0] at hle
    exact hpos (le_antisymm hle hnn2)
  have hpos1 : 0 < bdsFc R α δ := lt_of_le_of_ne hnn1 (Ne.symm h01)
  have hB1 : 1 ≤ R / bdsFc R α δ := (one_le_div hpos1).mpr (by linarith)
  have hB2 : 1 ≤ R / bdsFc R α (δ + 1) := (one_le_div hpos2).mpr (by linarith)
  obtain ⟨q', hq'1, hq'N, hq'dist⟩ := bds22_dirichlet_rational α hB2
  have hN2 : 1 ≤ bdsNatFloor (R / bdsFc R α (δ + 1)) := bdsNatFloor_pos hB2
  have hfc2_le : bdsFc R α (δ + 2) ≤ bdsCost α q' := by
    change (if bdsFc R α (δ + 1) = 0 then 0 else _) ≤ _
    rw [ite_eq_right hpos]
    exact (bdsBestQ_spec α hN2).2.2.1 q' hq'1 hq'N
  have hfc1_eq : bdsFc R α (δ + 1) = bdsCost α (bdsBestQ α (bdsNatFloor (R / bdsFc R α δ))) := by
    change (if bdsFc R α δ = 0 then 0 else _) = _
    rw [ite_eq_right h01]
  have hN1 : 1 ≤ bdsNatFloor (R / bdsFc R α δ) := bdsNatFloor_pos hB1
  have hq'_big : bdsNatFloor (R / bdsFc R α δ) < q' := by
    by_contra hle
    have hq'N1 : q' ≤ bdsNatFloor (R / bdsFc R α δ) := Nat.le_of_not_lt hle
    have hmin1 : bdsFc R α (δ + 1) ≤ bdsCost α q' := by
      rw [hfc1_eq]
      exact (bdsBestQ_spec α hN1).2.2.1 q' hq'1 hq'N1
    have hq'cost : bdsCost α q' < 1 / (R / bdsFc R α (δ + 1)) :=
      (bdsCost_le_dist α hq'1).trans_lt hq'dist
    have hdiv_lt : 1 / (R / bdsFc R α (δ + 1)) < bdsFc R α (δ + 1) := by
      rw [one_div_div]
      exact div_lt_self hpos2 (by linarith)
    linarith
  have hq'_real_gt : R / bdsFc R α δ < (q' : ℚ) := by
    have h1 : R / bdsFc R α δ < (bdsNatFloor (R / bdsFc R α δ) : ℚ) + 1 :=
      lt_bdsNatFloor_add_one _
    have h2 : (bdsNatFloor (R / bdsFc R α δ) : ℚ) + 1 ≤ (q' : ℚ) := by exact_mod_cast hq'_big
    exact h1.trans_le h2
  have hq'dist' : bdsDist α q' < bdsFc R α (δ + 1) / R := by
    rwa [one_div_div] at hq'dist
  have hcost_le : bdsCost α q' ≤ (bdsFc R α (δ + 1) / R) / (R / bdsFc R α δ) := by
    unfold bdsCost
    have hnum : bdsDist α q' ≤ bdsFc R α (δ + 1) / R := hq'dist'.le
    have hden : 0 < R / bdsFc R α δ := div_pos (by linarith) hpos1
    exact div_le_div₀ (by positivity) hnum hden hq'_real_gt.le
  have hrew : (bdsFc R α (δ + 1) / R) / (R / bdsFc R α δ) =
      bdsFc R α (δ + 1) * bdsFc R α δ / R ^ 2 := by
    have hR0 : R ≠ 0 := by linarith
    field_simp [hR0, hpos1.ne']
  exact hfc2_le.trans (hcost_le.trans (le_of_eq hrew))

/-- **Claim 19 (`bds22_claim19_fc_decay`, `[BDS22-E5]`):**
For `2 ≤ R` and all `δ`, `bdsFc R α δ ≤ 1 / R ^ (bdsG (δ + 1) - 1)` (guarded with `δ = 0` base
case `fc(0) = 1`, `δ = 1` base `fc(1) ≤ 1 / R`, never indexing `fc(-1)`). -/
theorem bds22_claim19_fc_decay {R : ℚ} (hR : 2 ≤ R) (α : ℚ) :
    ∀ δ : Nat, bdsFc R α δ ≤ 1 / R ^ (bdsG (δ + 1) - 1) := by
  have hstrong : ∀ δ : Nat, bdsFc R α δ ≤ 1 / R ^ (bdsG (δ + 1) - 1) := by
    intro δ
    induction δ using Nat.strong_induction_on with
    | _ δ ih =>
        match δ with
        | 0 =>
            simp [bdsFc, bdsG_one]
        | 1 =>
            have hB1 : 1 ≤ R / bdsFc R α 0 := by simp [bdsFc]; linarith
            obtain ⟨q', hq'1, hq'N, hq'dist⟩ := bds22_dirichlet_rational α hB1
            have hfc1 : bdsFc R α 1 ≤ bdsCost α q' := by
              change (if (1 : ℚ) = 0 then 0 else _) ≤ _
              rw [ite_eq_right one_ne_zero]
              have hN1 : 1 ≤ bdsNatFloor (R / 1) := bdsNatFloor_pos (by simp [bdsFc] at hB1; linarith)
              exact (bdsBestQ_spec α hN1).2.2.1 q' hq'1 (by simpa [bdsFc] using hq'N)
            have hq'dist' : bdsDist α q' < 1 / R := by simpa [bdsFc] using hq'dist
            have hle : bdsFc R α 1 ≤ 1 / R :=
              hfc1.trans ((bdsCost_le_dist α hq'1).trans hq'dist'.le)
            simpa [bdsG_two] using hle
        | k + 2 =>
            by_cases h0 : bdsFc R α (k + 1) = 0
            · have hfc2 : bdsFc R α (k + 2) = 0 := by
                change (if bdsFc R α (k + 1) = 0 then 0 else _) = 0
                rw [ite_eq_left h0]
              rw [hfc2]
              positivity
            · have ih1 := ih (k + 1) (by omega)
              have ih0 := ih k (by omega)
              have hstep := bdsFc_step_mul_le hR α k h0
              have hmul_le : bdsFc R α (k + 1) * bdsFc R α k / R ^ 2 ≤
                  (1 / R ^ (bdsG (k + 2) - 1)) * (1 / R ^ (bdsG (k + 1) - 1)) / R ^ 2 := by
                refine div_le_div_of_nonneg_right ?_ (by positivity)
                exact mul_le_mul ih1 ih0 (bdsFc_nonneg R α k) (by positivity)
              have hg1 : 1 ≤ bdsG (k + 2) := (by omega : 1 ≤ k + 2).trans (le_bdsG (k + 2))
              have hg0 : 1 ≤ bdsG (k + 1) := (by omega : 1 ≤ k + 1).trans (le_bdsG (k + 1))
              have hexp : (bdsG (k + 2) - 1) + (bdsG (k + 1) - 1) + 2 = bdsG (k + 3) - 1 := by
                have hrec := bdsG_add_two (k + 1)
                have h3 : k + 1 + 2 = k + 3 := rfl
                have h2 : k + 1 + 1 = k + 2 := rfl
                rw [h3, h2] at hrec
                omega
              have hRpos : R ≠ 0 := by linarith
              have heq : (1 / R ^ (bdsG (k + 2) - 1)) * (1 / R ^ (bdsG (k + 1) - 1)) / R ^ 2 =
                  1 / R ^ (bdsG (k + 3) - 1) := by
                rw [← hexp, pow_add, pow_add]
                field_simp [hRpos]
              exact hstep.trans (hmul_le.trans (le_of_eq heq))
  exact hstrong

/-- **Claim 19 Top-Depth Consequence (`bds22_claim19_top`):**
If `2 ≤ Δ`, `2 ≤ R`, `1 ≤ pΔ`, `(pΔ : ℚ) ≤ (d : ℚ)`, and `(d : ℚ) ≤ R ^ bdsG Δ`, then
`bdsFc R α (Δ - 1) ≤ 2 * R / (pΔ : ℚ)`. -/
theorem bds22_claim19_top {Δ pΔ d : Nat} (hΔ : 2 ≤ Δ) {R : ℚ} (hR : 2 ≤ R) (α : ℚ)
    (hpΔ : 1 ≤ pΔ) (hpd : (pΔ : ℚ) ≤ (d : ℚ)) (hdR : (d : ℚ) ≤ R ^ bdsG Δ) :
    bdsFc R α (Δ - 1) ≤ 2 * R / (pΔ : ℚ) := by
  have h19 := bds22_claim19_fc_decay hR α (Δ - 1)
  have heq : Δ - 1 + 1 = Δ := by omega
  rw [heq] at h19
  have hg : 1 ≤ bdsG Δ := (by omega : 1 ≤ Δ).trans (le_bdsG Δ)
  have hpow : R ^ bdsG Δ = R * R ^ (bdsG Δ - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hp_pos : (0 : ℚ) < (pΔ : ℚ) := by exact_mod_cast hpΔ
  have hRpos : (0 : ℚ) < R := by linarith
  have hle1 : 1 / R ^ (bdsG Δ - 1) ≤ R / (d : ℚ) := by
    have hd_pos : (0 : ℚ) < (d : ℚ) := hp_pos.trans_le hpd
    rw [div_le_div_iff₀ (by positivity) hd_pos, one_mul, ← hpow]
    exact hdR
  have hle2 : R / (d : ℚ) ≤ 2 * R / (pΔ : ℚ) := by
    have : R / (d : ℚ) ≤ R / (pΔ : ℚ) := div_le_div_of_nonneg_left hRpos.le hp_pos hpd
    have : R / (pΔ : ℚ) ≤ 2 * R / (pΔ : ℚ) :=
      div_le_div_of_nonneg_right (by linarith) hp_pos.le
    linarith
  exact h19.trans (hle1.trans hle2)

/-- Smallest depth `Δ_0 ≤ Δ - 1` where `bdsFc R α Δ_0 ≤ 2 * R / p_Δ` holds. -/
def bdsDelta0 (R α : ℚ) (pΔ Δ : Nat) : Nat :=
  let s := (Finset.range Δ).filter (fun m => bdsFc R α m ≤ 2 * R / (pΔ : ℚ))
  if h : s.Nonempty then s.min' h else Δ - 1

/-- Properties of `bdsDelta0`: `bdsDelta0 ≤ Δ - 1`, `fc(Δ_0) ≤ 2 R / p_Δ` (under `bds22_claim19_top`
hypotheses), and minimality `∀ m < bdsDelta0, 2 R / p_Δ < fc(m)`. -/
theorem bdsDelta0_spec {Δ pΔ d : Nat} (hΔ : 2 ≤ Δ) {R : ℚ} (hR : 2 ≤ R) (α : ℚ)
    (hpΔ : 1 ≤ pΔ) (hpd : (pΔ : ℚ) ≤ (d : ℚ)) (hdR : (d : ℚ) ≤ R ^ bdsG Δ) :
    bdsDelta0 R α pΔ Δ ≤ Δ - 1 ∧
    bdsFc R α (bdsDelta0 R α pΔ Δ) ≤ 2 * R / (pΔ : ℚ) ∧
    (∀ m, m < bdsDelta0 R α pΔ Δ → 2 * R / (pΔ : ℚ) < bdsFc R α m) := by
  classical
  have htop := bds22_claim19_top hΔ hR α hpΔ hpd hdR
  unfold bdsDelta0
  set s := (Finset.range Δ).filter (fun m => bdsFc R α m ≤ 2 * R / (pΔ : ℚ))
  have hne : s.Nonempty := ⟨Δ - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), htop⟩⟩
  rw [dite_eq_left hne]
  have hmem := Finset.min'_mem s hne
  have hfilt := Finset.mem_filter.mp hmem
  have hlt : s.min' hne < Δ := Finset.mem_range.mp hfilt.1
  refine ⟨by omega, hfilt.2, ?_⟩
  intro m hm
  by_contra hle
  push Not at hle
  have hm_mem : m ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩
  have hmin_le := Finset.min'_le s m hm_mem
  omega

/-- Combined `p_δ` sequence incorporating the top-depth override `p_{Δ_0+1} := p_Δ`. -/
def bdsPDelta (R α : ℚ) (pΔ Δ0 δ : Nat) : Nat :=
  if Δ0 < δ then pΔ else bdsPMin R α δ

/-- Combined `n_δ` sequence incorporating the top-depth override `n_{Δ_0+1} := n_Δ`. -/
def bdsNDelta (R α : ℚ) (nΔ Δ0 δ : Nat) : Nat :=
  if Δ0 < δ then nΔ else bdsNatRound ((bdsPMin R α δ : ℚ) * α)

/-- Positivity `1 ≤ bdsPMin R α δ` for `2 ≤ R`. -/
theorem bdsPMin_pos {R : ℚ} (hR : 2 ≤ R) (α : ℚ) : ∀ δ : Nat, 1 ≤ bdsPMin R α δ
  | 0 => le_rfl
  | δ + 1 => by
      simp only [bdsPMin]
      split_ifs with h0
      · exact le_rfl
      · have hpos : 0 < bdsFc R α δ := lt_of_le_of_ne (bdsFc_nonneg R α δ) (Ne.symm h0)
        have h1 := bdsFc_le_one hR α δ
        have hB : 1 ≤ R / bdsFc R α δ := (one_le_div hpos).mpr (by linarith)
        exact (bdsBestQ_spec α (bdsNatFloor_pos hB)).1

/-- Positivity `1 ≤ bdsPDelta R α pΔ Δ0 δ` when `1 ≤ pΔ` and `2 ≤ R`. -/
theorem bdsPDelta_pos {R : ℚ} (hR : 2 ≤ R) (α : ℚ) {pΔ : Nat} (hpΔ : 1 ≤ pΔ) (Δ0 δ : Nat) :
    1 ≤ bdsPDelta R α pΔ Δ0 δ := by
  unfold bdsPDelta
  split_ifs
  · exact hpΔ
  · exact bdsPMin_pos hR α δ

/-- Upper bound `bdsPMin R α δ ≤ bdsNatFloor (R / bdsFc R α (δ - 1))` when `1 ≤ δ` and
`bdsFc R α (δ - 1) ≠ 0`. -/
theorem bdsPMin_le_floor {R : ℚ} (hR : 2 ≤ R) (α : ℚ) {δ : Nat} (hδ : 1 ≤ δ)
    (hprev : bdsFc R α (δ - 1) ≠ 0) :
    bdsPMin R α δ ≤ bdsNatFloor (R / bdsFc R α (δ - 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, δ = k + 1 := ⟨δ - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hprev ⊢
  simp only [bdsPMin, ite_eq_right hprev]
  have hpos : 0 < bdsFc R α k := lt_of_le_of_ne (bdsFc_nonneg R α k) (Ne.symm hprev)
  have h1 := bdsFc_le_one hR α k
  have hB : 1 ≤ R / bdsFc R α k := (one_le_div hpos).mpr (by linarith)
  exact (bdsBestQ_spec α (bdsNatFloor_pos hB)).2.1

/-- Product bound `bdsPDelta R α pΔ Δ0 δ * bdsFc R α (δ - 1) ≤ 2 * R` for all
`1 ≤ δ ≤ Δ_0 + 1` (and `≤ R` when `δ ≤ Δ_0`), `[BDS22-E5]`. -/
theorem bdsPDelta_mul_fc_le {Δ pΔ d : Nat} (hΔ : 2 ≤ Δ) {R : ℚ} (hR : 2 ≤ R) (α : ℚ)
    (hpΔ : 1 ≤ pΔ) (hpd : (pΔ : ℚ) ≤ (d : ℚ)) (hdR : (d : ℚ) ≤ R ^ bdsG Δ)
    {δ : Nat} (hδ1 : 1 ≤ δ) (hδtop : δ ≤ bdsDelta0 R α pΔ Δ + 1) :
    (bdsPDelta R α pΔ (bdsDelta0 R α pΔ Δ) δ : ℚ) * bdsFc R α (δ - 1) ≤ 2 * R := by
  let Δ0 := bdsDelta0 R α pΔ Δ
  have hΔ0 := bdsDelta0_spec hΔ hR α hpΔ hpd hdR
  by_cases htop : Δ0 < δ
  · have hdeq : δ = Δ0 + 1 := by omega
    unfold bdsPDelta
    rw [ite_eq_left htop, hdeq, Nat.add_sub_cancel]
    have hp_pos : (0 : ℚ) < (pΔ : ℚ) := by exact_mod_cast hpΔ
    have hmul : (pΔ : ℚ) * bdsFc R α Δ0 ≤ (pΔ : ℚ) * (2 * R / (pΔ : ℚ)) :=
      mul_le_mul_of_nonneg_left hΔ0.2.1 hp_pos.le
    rwa [mul_div_cancel₀ _ hp_pos.ne'] at hmul
  · have hle : δ ≤ Δ0 := Nat.le_of_not_lt htop
    unfold bdsPDelta
    rw [ite_eq_right htop]
    have hprev_gt : 2 * R / (pΔ : ℚ) < bdsFc R α (δ - 1) := hΔ0.2.2 (δ - 1) (by omega)
    have hprev_pos : 0 < bdsFc R α (δ - 1) := lt_of_le_of_lt (by positivity) hprev_gt
    have hp_le := bdsPMin_le_floor hR α hδ1 hprev_pos.ne'
    have hfl_le : (bdsNatFloor (R / bdsFc R α (δ - 1)) : ℚ) ≤ R / bdsFc R α (δ - 1) :=
      bdsNatFloor_le (div_nonneg (by linarith) hprev_pos.le)
    have hp_q : (bdsPMin R α δ : ℚ) ≤ R / bdsFc R α (δ - 1) :=
      (by exact_mod_cast hp_le : (bdsPMin R α δ : ℚ) ≤ _).trans hfl_le
    have hmul : (bdsPMin R α δ : ℚ) * bdsFc R α (δ - 1) ≤ R :=
      (le_div_iff₀ hprev_pos).mp hp_q
    linarith

/-- **Claim 20 (`bds22_claim20_monotone`, `[BDS22-E5]`):**
For `2 ≤ Δ`, `2 ≤ R`, `0 ≤ α ≤ 1`, `1 ≤ pΔ ≤ d ≤ R ^ G(Δ)`, and `|(pΔ : ℚ) * α - (nΔ : ℚ)| ≤ 1`,
the minimizing sequences are monotone for every `2 ≤ δ ≤ bdsDelta0 R α pΔ Δ + 1`:
`p_{δ-1} ≤ p_δ` and `n_{δ-1} ≤ n_δ`. -/
theorem bds22_claim20_monotone {Δ pΔ nΔ d : Nat} (hΔ : 2 ≤ Δ) {R : ℚ} (hR : 2 ≤ R)
    {α : ℚ} (hα0 : 0 ≤ α) (_hα1 : α ≤ 1)
    (hpΔ : 1 ≤ pΔ) (hbal : |(pΔ : ℚ) * α - (nΔ : ℚ)| ≤ 1)
    (hpd : (pΔ : ℚ) ≤ (d : ℚ)) (hdR : (d : ℚ) ≤ R ^ bdsG Δ) :
    ∀ δ : Nat, 2 ≤ δ → δ ≤ bdsDelta0 R α pΔ Δ + 1 →
      bdsPDelta R α pΔ (bdsDelta0 R α pΔ Δ) (δ - 1) ≤
        bdsPDelta R α pΔ (bdsDelta0 R α pΔ Δ) δ ∧
      bdsNDelta R α nΔ (bdsDelta0 R α pΔ Δ) (δ - 1) ≤
        bdsNDelta R α nΔ (bdsDelta0 R α pΔ Δ) δ := by
  let Δ0 := bdsDelta0 R α pΔ Δ
  have hΔ0 := bdsDelta0_spec hΔ hR α hpΔ hpd hdR
  intro δ hδ2 hδtop
  by_cases htop : δ = Δ0 + 1
  · subst htop
    have hprev_gt : 2 * R / (pΔ : ℚ) < bdsFc R α (Δ0 - 1) := hΔ0.2.2 (Δ0 - 1) (by omega)
    have hprev_pos : 0 < bdsFc R α (Δ0 - 1) := lt_of_le_of_lt (by positivity) hprev_gt
    have hΔ0_pos : 1 ≤ Δ0 := by omega
    have hp_le := bdsPMin_le_floor hR α hΔ0_pos hprev_pos.ne'
    have hfl_le : (bdsNatFloor (R / bdsFc R α (Δ0 - 1)) : ℚ) ≤ R / bdsFc R α (Δ0 - 1) :=
      bdsNatFloor_le (div_nonneg (by linarith) hprev_pos.le)
    have hp_lt_half : (bdsPMin R α Δ0 : ℚ) < (pΔ : ℚ) / 2 := by
      have hdiv_lt : R / bdsFc R α (Δ0 - 1) < (pΔ : ℚ) / 2 := by
        have hp_pos : (0 : ℚ) < (pΔ : ℚ) := by exact_mod_cast hpΔ
        rw [div_lt_iff₀ hprev_pos]
        have hmul : (pΔ : ℚ) / 2 * (2 * R / (pΔ : ℚ)) = R := by
          field_simp [hp_pos.ne']
        have hlt_mul := mul_lt_mul_of_pos_left hprev_gt (by positivity : 0 < (pΔ : ℚ) / 2)
        linarith
      have hp_leq : (bdsPMin R α Δ0 : ℚ) ≤ (bdsNatFloor (R / bdsFc R α (Δ0 - 1)) : ℚ) :=
        Nat.cast_le.mpr hp_le
      exact hp_leq.trans_lt (hfl_le.trans_lt hdiv_lt)
    have hp_mono : bdsPDelta R α pΔ Δ0 Δ0 ≤ bdsPDelta R α pΔ Δ0 (Δ0 + 1) := by
      unfold bdsPDelta
      rw [ite_eq_right (Nat.not_lt.mpr le_rfl), ite_eq_left (Nat.lt_succ_self Δ0)]
      have hq : (bdsPMin R α Δ0 : ℚ) ≤ (pΔ : ℚ) := by linarith
      exact_mod_cast hq
    have hn_mono : bdsNDelta R α nΔ Δ0 Δ0 ≤ bdsNDelta R α nΔ Δ0 (Δ0 + 1) := by
      unfold bdsNDelta
      rw [ite_eq_right (Nat.not_lt.mpr le_rfl), ite_eq_left (Nat.lt_succ_self Δ0)]
      have hn_upper : (pΔ : ℚ) * α ≤ (nΔ : ℚ) + 1 := by
        linarith [(abs_le.mp hbal).2]
      have hlt_n1 : (bdsPMin R α Δ0 : ℚ) * α + 1 / 2 < (nΔ : ℚ) + 1 := by
        by_cases hαz : α = 0
        · rw [hαz, mul_zero, zero_add]
          have hnn : (0 : ℚ) ≤ (nΔ : ℚ) := Nat.cast_nonneg nΔ
          linarith
        · have hα_pos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hαz)
          have h1 : (bdsPMin R α Δ0 : ℚ) * α < (pΔ : ℚ) / 2 * α :=
            mul_lt_mul_of_pos_right hp_lt_half hα_pos
          have h2 : (pΔ : ℚ) / 2 * α ≤ ((nΔ : ℚ) + 1) / 2 := by linarith
          have h3 : ((nΔ : ℚ) + 1) / 2 + 1 / 2 ≤ (nΔ : ℚ) + 1 := by
            have : (0 : ℚ) ≤ (nΔ : ℚ) := Nat.cast_nonneg nΔ
            linarith
          linarith
      have hround_lt : bdsRound ((bdsPMin R α Δ0 : ℚ) * α) < (nΔ : ℤ) + 1 := by
        unfold bdsRound
        have hle := bdsRatFloor_le ((bdsPMin R α Δ0 : ℚ) * α + 1 / 2)
        have hq : (bdsRatFloor ((bdsPMin R α Δ0 : ℚ) * α + 1 / 2) : ℚ) < ((nΔ + 1 : ℤ) : ℚ) := by
          push_cast; linarith
        exact_mod_cast hq
      unfold bdsNatRound
      omega
    simpa [Nat.add_sub_cancel] using And.intro hp_mono hn_mono
  · have hδΔ0 : δ ≤ Δ0 := by omega
    have hgt1 : 2 * R / (pΔ : ℚ) < bdsFc R α (δ - 2) := hΔ0.2.2 (δ - 2) (by omega)
    have hgt2 : 2 * R / (pΔ : ℚ) < bdsFc R α (δ - 1) := hΔ0.2.2 (δ - 1) (by omega)
    have hpos1 : 0 < bdsFc R α (δ - 2) := lt_of_le_of_lt (by positivity) hgt1
    have hpos2 : 0 < bdsFc R α (δ - 1) := lt_of_le_of_lt (by positivity) hgt2
    have h1_le1 := bdsFc_le_one hR α (δ - 2)
    have h1_le2 := bdsFc_le_one hR α (δ - 1)
    have hB1 : 1 ≤ R / bdsFc R α (δ - 2) := (one_le_div hpos1).mpr (by linarith)
    have hB2 : 1 ≤ R / bdsFc R α (δ - 1) := (one_le_div hpos2).mpr (by linarith)
    obtain ⟨q', hq'1, hq'N, hq'dist⟩ := bds22_dirichlet_rational α hB2
    have hq'cost : bdsCost α q' < bdsFc R α (δ - 1) := by
      have hq1 : bdsCost α q' < 1 / (R / bdsFc R α (δ - 1)) :=
        (bdsCost_le_dist α hq'1).trans_lt hq'dist
      rw [one_div_div] at hq1
      exact hq1.trans (div_lt_self hpos2 (by linarith))
    have hN2 : 1 ≤ bdsNatFloor (R / bdsFc R α (δ - 1)) := bdsNatFloor_pos hB2
    have hspec2 := bdsBestQ_spec α hN2
    obtain ⟨k, hk_eq⟩ : ∃ k, δ = k + 2 := ⟨δ - 2, by omega⟩
    subst hk_eq
    have hs1 : k + 2 - 1 = k + 1 := by omega
    have hs2 : k + 2 - 2 = k := by omega
    rw [hs2] at hpos1 hB1
    rw [hs1] at hpos2 hB2 hq'N hq'dist hq'cost hN2 hspec2 ⊢
    have hp_succ : bdsPMin R α (k + 2) = bdsBestQ α (bdsNatFloor (R / bdsFc R α (k + 1))) := by
      change (if bdsFc R α (k + 1) = 0 then 1 else _) = _
      split_ifs with h0
      · exact absurd h0 hpos2.ne'
      · rfl
    have hfc_succ : bdsFc R α (k + 1) = bdsCost α (bdsBestQ α (bdsNatFloor (R / bdsFc R α k))) := by
      change (if bdsFc R α k = 0 then 0 else _) = _
      split_ifs with h0
      · exact absurd h0 hpos1.ne'
      · rfl
    have hcost_succ : bdsCost α (bdsPMin R α (k + 2)) < bdsFc R α (k + 1) := by
      rw [hp_succ]
      exact (hspec2.2.2.1 q' hq'1 hq'N).trans_lt hq'cost
    have hp_prev_le : bdsPMin R α (k + 1) ≤ bdsNatFloor (R / bdsFc R α k) :=
      bdsPMin_le_floor hR α (by omega) hpos1.ne'
    have hnot_in : bdsNatFloor (R / bdsFc R α k) < bdsPMin R α (k + 2) := by
      by_contra hle
      have hmem : bdsPMin R α (k + 2) ≤ bdsNatFloor (R / bdsFc R α k) := Nat.le_of_not_lt hle
      have hN1 : 1 ≤ bdsNatFloor (R / bdsFc R α k) := bdsNatFloor_pos hB1
      have hp_pos2 := bdsPMin_pos hR α (k + 2)
      have hmin1 := (bdsBestQ_spec α hN1).2.2.1 (bdsPMin R α (k + 2)) hp_pos2 hmem
      rw [← hfc_succ] at hmin1
      linarith
    have hp_lt : bdsPMin R α (k + 1) < bdsPMin R α (k + 2) := lt_of_le_of_lt hp_prev_le hnot_in
    have hp_mono : bdsPDelta R α pΔ Δ0 (k + 1) ≤ bdsPDelta R α pΔ Δ0 (k + 2) := by
      unfold bdsPDelta
      rw [ite_eq_right (by dsimp only [Δ0] at hδΔ0 ⊢; omega),
        ite_eq_right (by dsimp only [Δ0] at hδΔ0 ⊢; omega)]
      exact Nat.le_of_lt hp_lt
    have hn_mono : bdsNDelta R α nΔ Δ0 (k + 1) ≤ bdsNDelta R α nΔ Δ0 (k + 2) := by
      unfold bdsNDelta
      rw [ite_eq_right (by dsimp only [Δ0] at hδΔ0 ⊢; omega),
        ite_eq_right (by dsimp only [Δ0] at hδΔ0 ⊢; omega)]
      exact bdsNatRound_mono (mul_le_mul_of_nonneg_right (by exact_mod_cast hp_lt.le) hα0)
    exact ⟨hp_mono, hn_mono⟩

/-- Witness for `[BDS22-E5]` exact denominator at `α = 1 / 2`: `bdsFc 3 (1 / 2) 1 = 0`, so
depth-1 denominators vanish once rational exactness is reached (`bdsBestQ (1/2) 3 = 2`). -/
theorem bds22_erratum_e5_rational_fc_zero :
    bdsFc 3 (1 / 2) 1 = 0 := by
  have hfl : bdsNatFloor ((3 : ℚ) / 1) = 3 := by
    have hfr : bdsRatFloor (3 : ℚ) = 3 := bdsRatFloor_eq_of_bounds (by norm_num) (by norm_num)
    simp [bdsNatFloor, hfr]
  have hdist2 : bdsDist (1 / 2) 2 = 0 := by
    have hfr : bdsRatFloor ((2 : ℚ) * (1 / 2) + 1 / 2) = 1 :=
      bdsRatFloor_eq_of_bounds (by norm_num) (by norm_num)
    have hsum : (2 : ℚ) * (1 / 2) + 1 / 2 = 1 + 2⁻¹ := by norm_num
    rw [hsum] at hfr
    have hmul : (((2 : ℕ) : ℚ) * (1 / 2)) = 1 := by norm_num
    unfold bdsDist bdsRound
    rw [show (((2 : ℕ) : ℚ) * (1 / 2) + 1 / 2) = 1 + 2⁻¹ by norm_num, hfr, hmul]
    norm_num
  have hcost2 : bdsCost (1 / 2) 2 = 0 := by
    unfold bdsCost
    rw [hdist2, zero_div]
  have hfc1 : bdsFc 3 (1 / 2) 1 = bdsCost (1 / 2) (bdsBestQ (1 / 2) 3) := by
    change (if bdsFc 3 (1 / 2) 0 = 0 then 0 else _) = _
    rw [show bdsFc 3 (1 / 2) 0 = 1 from rfl, hfl]
    split_ifs with h0
    · norm_num at h0
    · rfl
  rw [hfc1]
  have hspec := bdsBestQ_spec (1 / 2) (N := 3) (by decide)
  have hle := hspec.2.2.1 2 (by decide) (by decide)
  rw [hcost2] at hle
  exact le_antisymm hle (bdsCost_nonneg _ _)

/-! ## Section 3: Partitioning (`Claim 13`), Rank-Maximal Word Polynomials, & `Claim 12` -/

/-- Exact rational equality `w S = k * (|S_+| * α - |S_-|)` for a two-weight word `w` with positive
entries `wpos` and negative entries `-k` (`α = wpos / k`). -/
theorem twoWeight_signedWeight_eq {d wpos k : Nat} {w : WordSig d}
    (hw : ∀ i : Fin d, w i = (wpos : ℤ) ∨ w i = -((k : ℤ)))
    (hwpos : 1 ≤ wpos) (hk : 1 ≤ k) (S : Finset (Fin d)) :
    (signedWeight w S : ℚ) =
      (k : ℚ) * (((posIndices w S).card : ℚ) * ((wpos : ℚ) / (k : ℚ)) -
        ((negIndices w S).card : ℚ)) := by
  have hnz : IsNonzeroWord w := by
    intro i
    rcases hw i with h | h <;> omega
  have hsw := signedWeight_eq_pos_sub_neg hnz S
  have hP : posWeight w S = (posIndices w S).card * wpos := by
    unfold posWeight
    have hc : ∀ i ∈ posIndices w S, (w i).natAbs = wpos := by
      intro i hi
      have hgt : 0 < w i := (Finset.mem_filter.mp hi).2
      rcases hw i with h | h <;> omega
    rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul]
  have hN : negWeight w S = (negIndices w S).card * k := by
    unfold negWeight
    have hc : ∀ i ∈ negIndices w S, (w i).natAbs = k := by
      intro i hi
      have hlt : w i < 0 := (Finset.mem_filter.mp hi).2
      rcases hw i with h | h <;> omega
    rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul]
  have hk_ne : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hq : (signedWeight w S : ℚ) =
      ((posIndices w S).card : ℚ) * (wpos : ℚ) - ((negIndices w S).card : ℚ) * (k : ℚ) := by
    rw [hsw, hP, hN]
    push_cast
    ring
  rw [hq]
  field_simp [hk_ne]

/-- Greedy subset extraction: given `A : Finset ι` and `m ≤ A.card`, returns a subset `B ⊆ A` of
exact cardinality `m`. -/
theorem exists_subset_card {ι : Type*} (A : Finset ι) :
    ∀ m : Nat, m ≤ A.card → ∃ B : Finset ι, B ⊆ A ∧ B.card = m := by
  classical
  intro m hm
  induction A using Finset.induction_on generalizing m with
  | empty =>
      simp only [Finset.card_empty] at hm
      have hm0 : m = 0 := by omega
      subst hm0
      exact ⟨∅, Finset.Subset.refl _, rfl⟩
  | @insert x s hxs ih =>
      by_cases hm0 : m = 0
      · subst hm0; exact ⟨∅, Finset.empty_subset _, rfl⟩
      · have hcard : (insert x s).card = s.card + 1 := Finset.card_insert_of_notMem hxs
        obtain ⟨B, hBs, hBc⟩ := ih (m - 1) (by omega)
        have hxB : x ∉ B := fun h => hxs (hBs h)
        refine ⟨insert x B, Finset.insert_subset_insert x hBs, ?_⟩
        rw [Finset.card_insert_of_notMem hxB, hBc]; omega

/-- Partition any `A : Finset ι` into nonempty subsets of cardinality `≤ p` (`1 ≤ p`). -/
theorem partition_chunks_le {ι : Type*} [DecidableEq ι] (p : Nat) (hp : 1 ≤ p) (A : Finset ι) :
    ∃ parts : List (Finset ι),
      (∀ T ∈ parts, T.Nonempty ∧ T.card ≤ p) ∧
      parts.Pairwise Disjoint ∧
      parts.foldr (fun T acc => T ∪ acc) ∅ = A := by
  induction hcard : A.card using Nat.strong_induction_on generalizing A with
  | _ n ih =>
      by_cases hn0 : n = 0
      · have hA0 : A = ∅ := Finset.card_eq_zero.mp (by omega)
        subst hA0
        refine ⟨[], by simp, List.Pairwise.nil, rfl⟩
      · by_cases hnp : n ≤ p
        · have hne : A.Nonempty := Finset.card_pos.mp (by omega)
          refine ⟨[A], fun T hT => ?_, List.pairwise_singleton _ _, by simp⟩
          simp only [List.mem_singleton] at hT
          subst hT
          exact ⟨hne, by omega⟩
        · have hpn : p ≤ A.card := by omega
          obtain ⟨B, hBA, hBp⟩ := exists_subset_card A p hpn
          have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
          let rest := A \ B
          have hrest_card : rest.card = A.card - B.card := by
            dsimp only [rest]
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hBA]
          have hlt : rest.card < n := by omega
          obtain ⟨tl, htl_mem, htl_pw, htl_fold⟩ := ih rest.card hlt rest rfl
          refine ⟨B :: tl, ?_, ?_, ?_⟩
          · intro T hT
            rcases List.mem_cons.mp hT with rfl | hTtl
            · exact ⟨hBne, by omega⟩
            · exact htl_mem T hTtl
          · refine List.pairwise_cons.mpr ⟨?_, htl_pw⟩
            intro T hT
            have hT_sub : T ⊆ rest := by
              rw [← htl_fold]
              clear htl_mem htl_pw htl_fold
              induction tl with
              | nil => cases hT
              | cons u us ihu =>
                  rcases List.mem_cons.mp hT with rfl | hTu
                  · exact Finset.subset_union_left
                  · exact (ihu hTu).trans Finset.subset_union_right
            exact Finset.disjoint_left.mpr fun x hxB hxT =>
              (Finset.mem_sdiff.mp (hT_sub hxT)).2 hxB
          · simp only [List.foldr_cons, htl_fold]
            exact Finset.union_sdiff_of_subset hBA

/-- Partition any `A : Finset ι` into `A.card` singletons `{x}`. -/
theorem partition_singletons {ι : Type*} [DecidableEq ι] (A : Finset ι) :
    ∃ parts : List (Finset ι),
      (∀ T ∈ parts, T.Nonempty ∧ T.card = 1) ∧
      parts.Pairwise Disjoint ∧
      parts.foldr (fun T acc => T ∪ acc) ∅ = A := by
  induction A using Finset.induction_on with
  | empty =>
      refine ⟨[], by simp, List.Pairwise.nil, rfl⟩
  | @insert x s hxs ih =>
      obtain ⟨tl, htl_mem, htl_pw, htl_fold⟩ := ih
      refine ⟨{x} :: tl, ?_, ?_, ?_⟩
      · intro T hT
        rcases List.mem_cons.mp hT with rfl | hTtl
        · exact ⟨⟨x, Finset.mem_singleton_self x⟩, Finset.card_singleton x⟩
        · exact htl_mem T hTtl
      · refine List.pairwise_cons.mpr ⟨?_, htl_pw⟩
        intro T hT
        have hT_sub : T ⊆ s := by
          rw [← htl_fold]
          clear htl_mem htl_pw htl_fold
          induction tl with
          | nil => cases hT
          | cons u us ihu =>
              rcases List.mem_cons.mp hT with rfl | hTu
              · exact Finset.subset_union_left
              · exact (ihu hTu).trans Finset.subset_union_right
        exact Finset.disjoint_singleton_left.mpr (fun hx => hxs (hT_sub hx))
      · simp only [List.foldr_cons, htl_fold, Finset.singleton_union]

/-- Helper: extracting `m` disjoint `(p', n')`-blocks plus remainder `(A', B')` from `(A, B)`. -/
private theorem extract_pn_blocks {ι : Type*} [DecidableEq ι] (A B : Finset ι) (hdisj : Disjoint A B)
    (p' n' : Nat) (_hp' : 1 ≤ p') (_hn' : 1 ≤ n') :
    ∀ m : Nat, m * p' ≤ A.card → m * n' ≤ B.card →
      ∃ blocks : List (Finset ι), ∃ A' B' : Finset ι,
        blocks.length = m ∧
        A' ⊆ A ∧ B' ⊆ B ∧
        A'.card = A.card - m * p' ∧ B'.card = B.card - m * n' ∧
        (∀ T ∈ blocks, (T ∩ A).card = p' ∧ (T ∩ B).card = n' ∧ T ⊆ A ∪ B) ∧
        blocks.Pairwise Disjoint ∧
        Disjoint (A' ∪ B') (blocks.foldr (· ∪ ·) ∅) ∧
        blocks.foldr (· ∪ ·) ∅ ∪ (A' ∪ B') = A ∪ B := by
  intro m hmA hmB
  induction m generalizing A B with
  | zero =>
      refine ⟨[], A, B, rfl, Finset.Subset.refl _, Finset.Subset.refl _, by simp, by simp,
        by simp, List.Pairwise.nil, by simp, by simp⟩
  | succ k ih =>
      have hk_mulA : (k + 1) * p' = k * p' + p' := by ring
      have hk_mulB : (k + 1) * n' = k * n' + n' := by ring
      have hpA : p' ≤ A.card := by omega
      have hnB : n' ≤ B.card := by omega
      obtain ⟨Ap, hApA, hApc⟩ := exists_subset_card A p' hpA
      obtain ⟨Bn, hBnB, hBnc⟩ := exists_subset_card B n' hnB
      have hdisj_rest : Disjoint (A \ Ap) (B \ Bn) :=
        hdisj.mono Finset.sdiff_subset Finset.sdiff_subset
      have hcA : k * p' ≤ (A \ Ap).card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hApA, hApc]; omega
      have hcB : k * n' ≤ (B \ Bn).card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hBnB, hBnc]; omega
      obtain ⟨bl, A', B', hlen_bl, hA's, hB's, hA'c, hB'c, hbl_m, hbl_pw, hbl_disj, hbl_eq⟩ :=
        ih (A \ Ap) (B \ Bn) hdisj_rest hcA hcB
      have hcardA' : A'.card = A.card - (k + 1) * p' := by
        rw [hA'c, Finset.card_sdiff, Finset.inter_eq_left.mpr hApA, hApc]; ring_nf; omega
      have hcardB' : B'.card = B.card - (k + 1) * n' := by
        rw [hB'c, Finset.card_sdiff, Finset.inter_eq_left.mpr hBnB, hBnc]; ring_nf; omega
      let blk := Ap ∪ Bn
      have hblk_sub : blk ⊆ A ∪ B := Finset.union_subset_union hApA hBnB
      have hblk_disj_ApB : Disjoint Ap Bn := hdisj.mono hApA hBnB
      have hblk_interA : (blk ∩ A) = Ap := by
        ext x; simp only [blk, Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hx1 | hx2, hxA⟩
          · exact hx1
          · exact absurd hxA (Finset.disjoint_right.mp hdisj (hBnB hx2))
        · intro hx; exact ⟨Or.inl hx, hApA hx⟩
      have hblk_interB : (blk ∩ B) = Bn := by
        ext x; simp only [blk, Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hx1 | hx2, hxB⟩
          · exact absurd hxB (Finset.disjoint_left.mp hdisj (hApA hx1))
          · exact hx2
        · intro hx; exact ⟨Or.inr hx, hBnB hx⟩
      have hdisj_blk_sub : ∀ U, U ⊆ (A \ Ap) ∪ (B \ Bn) → Disjoint blk U := by
        intro U hU
        refine Finset.disjoint_left.mpr fun x hx hxu => ?_
        have hxU := hU hxu
        rcases Finset.mem_union.mp hx with hx1 | hx2
        · rcases Finset.mem_union.mp hxU with hxA | hxB
          · exact (Finset.mem_sdiff.mp hxA).2 hx1
          · exact Finset.disjoint_left.mp hdisj (hApA hx1) (Finset.mem_sdiff.mp hxB).1
        · rcases Finset.mem_union.mp hxU with hxA | hxB
          · exact Finset.disjoint_right.mp hdisj (hBnB hx2) (Finset.mem_sdiff.mp hxA).1
          · exact (Finset.mem_sdiff.mp hxB).2 hx2
      refine ⟨blk :: bl, A', B', by simp [hlen_bl], hA's.trans Finset.sdiff_subset,
        hB's.trans Finset.sdiff_subset, hcardA', hcardB', ?_, ?_, ?_, ?_⟩
      · intro T hT
        rcases List.mem_cons.mp hT with rfl | hTbl
        · exact ⟨by rw [hblk_interA, hApc], by rw [hblk_interB, hBnc], hblk_sub⟩
        · have ht := hbl_m T hTbl
          have hT_interA : T ∩ A = T ∩ (A \ Ap) := by
            ext x; simp only [Finset.mem_inter, Finset.mem_sdiff]
            refine ⟨fun ⟨hxT, hxA⟩ => ⟨hxT, hxA, fun hxAp => ?_⟩,
              fun ⟨hxT, hxA, _⟩ => ⟨hxT, hxA⟩⟩
            have hTsub := ht.2.2 hxT
            rcases Finset.mem_union.mp hTsub with h1 | h2
            · exact (Finset.mem_sdiff.mp h1).2 hxAp
            · exact Finset.disjoint_left.mp hdisj (hApA hxAp) (Finset.mem_sdiff.mp h2).1
          have hT_interB : T ∩ B = T ∩ (B \ Bn) := by
            ext x; simp only [Finset.mem_inter, Finset.mem_sdiff]
            refine ⟨fun ⟨hxT, hxB⟩ => ⟨hxT, hxB, fun hxBn => ?_⟩,
              fun ⟨hxT, hxB, _⟩ => ⟨hxT, hxB⟩⟩
            have hTsub := ht.2.2 hxT
            rcases Finset.mem_union.mp hTsub with h1 | h2
            · exact Finset.disjoint_right.mp hdisj (hBnB hxBn) (Finset.mem_sdiff.mp h1).1
            · exact (Finset.mem_sdiff.mp h2).2 hxBn
          rw [hT_interA, hT_interB]
          exact ⟨ht.1, ht.2.1, ht.2.2.trans (Finset.union_subset_union Finset.sdiff_subset
            Finset.sdiff_subset)⟩
      · refine List.pairwise_cons.mpr ⟨fun T hT => ?_, hbl_pw⟩
        exact hdisj_blk_sub T (hbl_m T hT).2.2
      · simp only [List.foldr_cons]
        rw [Finset.disjoint_union_right]
        refine ⟨(hdisj_blk_sub (A' ∪ B') (Finset.union_subset_union hA's hB's)).symm, hbl_disj⟩
      · simp only [List.foldr_cons]
        have heq1 : blk ∪ (bl.foldr (· ∪ ·) ∅ ∪ (A' ∪ B')) =
            blk ∪ ((A \ Ap) ∪ (B \ Bn)) := by rw [hbl_eq]
        rw [Finset.union_assoc, heq1]
        ext x
        simp only [blk, Finset.mem_union, Finset.mem_sdiff]
        tauto

/-- Disjointness from `foldr (· ∪ ·) ∅` given elementwise disjointness. -/
theorem disjoint_foldr_of_forall {ι : Type*} [DecidableEq ι] {x : Finset ι} :
    ∀ {xs : List (Finset ι)}, (∀ y ∈ xs, Disjoint x y) → Disjoint x (xs.foldr (· ∪ ·) ∅)
  | [], _ => Finset.disjoint_empty_right x
  | y :: ys, hxy =>
      Finset.disjoint_union_right.mpr
        ⟨hxy y (by simp), disjoint_foldr_of_forall (fun z hz => hxy z (List.mem_cons_of_mem y hz))⟩

/-- Disjointness of head from fold-union tail under `List.Pairwise Disjoint`. -/
theorem disjoint_foldr_of_pairwise {ι : Type*} [DecidableEq ι] {x : Finset ι}
    {xs : List (Finset ι)} (h : (x :: xs).Pairwise Disjoint) :
    Disjoint x (xs.foldr (· ∪ ·) ∅) :=
  disjoint_foldr_of_forall (List.pairwise_cons.mp h).1

/-- Card-to-length sum helper for singleton partitions. -/
private theorem card_eq_length_of_singletons {ι : Type*} [DecidableEq ι]
    {A : Finset ι} {sings : List (Finset ι)}
    (hs_mem : ∀ T ∈ sings, T.Nonempty ∧ T.card = 1)
    (hs_pw : sings.Pairwise Disjoint)
    (hs_fold : sings.foldr (fun T acc => T ∪ acc) ∅ = A) :
    sings.length = A.card := by
  have hcard : A.card = (sings.map Finset.card).sum := by
    rw [← hs_fold]
    clear hs_fold hs_mem
    induction sings with
    | nil => simp
    | cons u us ihu =>
        have hdu := disjoint_foldr_of_pairwise hs_pw
        simp only [List.foldr_cons, Finset.card_union_of_disjoint hdu, List.map_cons, List.sum_cons]
        rw [ihu (List.pairwise_cons.mp hs_pw).2]
  have hmap1 : sings.map Finset.card = sings.map (fun _ => 1) :=
    List.map_congr_left fun T hT => (hs_mem T hT).2
  rw [hcard, hmap1, List.map_const', List.sum_replicate, smul_eq_mul, mul_one]

/-- Integer cast distributes over `(xs.map f).sum`. -/
private theorem nat_list_sum_cast {α : Type*} (f : α → Nat) (xs : List α) :
    ((xs.map f).sum : ℤ) = (xs.map (fun a => (f a : ℤ))).sum := by
  induction xs with
  | nil => simp
  | cons u us ihu => simp only [List.map_cons, List.sum_cons, Nat.cast_add, ihu]

/-- Rational cast distributes over `(xs.map f).sum`. -/
private theorem nat_list_sum_qcast {α : Type*} (f : α → Nat) (xs : List α) :
    ((xs.map f).sum : ℚ) = (xs.map (fun a => (f a : ℚ))).sum := by
  induction xs with
  | nil => simp
  | cons u us ihu => simp only [List.map_cons, List.sum_cons, Nat.cast_add, ihu]

/-- Every element of a list of finsets is a subset of its `foldr (· ∪ ·) ∅`. -/
theorem subset_foldr_of_mem {ι : Type*} [DecidableEq ι] {T : Finset ι}
    {xs : List (Finset ι)} (hT : T ∈ xs) :
    T ⊆ xs.foldr (· ∪ ·) ∅ := by
  induction xs with
  | nil => cases hT
  | cons y ys ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hT with rfl | hTys
      · exact Finset.subset_union_left
      · exact (ih hTys).trans Finset.subset_union_right

/-- Signed weight sums over a pairwise-disjoint list of index blocks equal the signed weight of
their union. -/
theorem signedWeight_foldr_union {d : Nat} (w : WordSig d) {xs : List (Finset (Fin d))}
    (hpw : xs.Pairwise Disjoint) :
    (xs.map (signedWeight w)).sum = signedWeight w (xs.foldr (· ∪ ·) ∅) := by
  induction xs with
  | nil => simp [signedWeight]
  | cons x xs ih =>
      have hdisj := disjoint_foldr_of_pairwise hpw
      have ih' := ih (List.pairwise_cons.mp hpw).2
      simp only [List.map_cons, List.sum_cons, List.foldr_cons, ih']
      unfold signedWeight
      exact (Finset.sum_union hdisj).symm

/-- **Pure-Positive Case of `Claim 13` (`[BDS22-E5]` (c)):**
When `(negIndices w S) = ∅` and `1 ≤ p'`, `S` splits into chunks of size `≤ p'` with total weight
sum `= |w S| ≤ k ≤ 5 * k * R`. -/
theorem bds22_claim13_pure_pos_partition {d wpos k p' R : Nat} {w : WordSig d}
    (hw : ∀ i : Fin d, w i = (wpos : ℤ) ∨ w i = -((k : ℤ)))
    (hwpos : 1 ≤ wpos) (hk : 1 ≤ k) (hp' : 1 ≤ p') (hR : 1 ≤ R)
    (S : Finset (Fin d)) (hneg0 : negIndices w S = ∅)
    (hwS : (signedWeight w S).natAbs ≤ k) :
    ∃ parts : List (Finset (Fin d)),
      (∀ T ∈ parts, T.Nonempty ∧ (posIndices w T).card ≤ p' ∧
        (negIndices w T).card = 0 ∧ (signedWeight w T).natAbs ≤ k) ∧
      parts.Pairwise Disjoint ∧
      parts.foldr (fun T acc => T ∪ acc) ∅ = S ∧
      (parts.map (fun T => (signedWeight w T).natAbs)).sum ≤ 5 * k * R := by
  have hnz : IsNonzeroWord w := by
    intro i; rcases hw i with h | h <;> omega
  have hS_pos : posIndices w S = S := by
    have hu := posIndices_union_negIndices hnz S
    rwa [hneg0, Finset.union_empty] at hu
  obtain ⟨parts, hpm, hpw, hfold⟩ := partition_chunks_le p' hp' S
  have hT_sub : ∀ T ∈ parts, T ⊆ S := by
    intro T hT
    rw [← hfold]
    exact subset_foldr_of_mem hT
  have hsum_eq : (parts.map (fun T => (signedWeight w T).natAbs)).sum =
      (signedWeight w S).natAbs := by
    have hall_pos : ∀ T : Finset (Fin d), T ⊆ S →
        ((signedWeight w T).natAbs : ℤ) = signedWeight w T := by
      intro T hTS
      have hsw_pos : 0 ≤ signedWeight w T := by
        refine Finset.sum_nonneg fun i hi => ?_
        have hiS : i ∈ S := hTS hi
        rw [← hS_pos] at hiS
        exact le_of_lt (Finset.mem_filter.mp hiS).2
      omega
    have hmap_eq : parts.map (fun T => ((signedWeight w T).natAbs : ℤ)) =
        parts.map (signedWeight w) := by
      refine List.map_congr_left fun T hT => hall_pos T (hT_sub T hT)
    have hsum_z : ((parts.map (fun T => (signedWeight w T).natAbs)).sum : ℤ) =
        signedWeight w S := by
      have hcast : ((parts.map (fun T => (signedWeight w T).natAbs)).sum : ℤ) =
          (parts.map (fun T => ((signedWeight w T).natAbs : ℤ))).sum :=
        nat_list_sum_cast (fun T => (signedWeight w T).natAbs) parts
      rw [hcast, hmap_eq, signedWeight_foldr_union w hpw, hfold]
    have hS_eq := hall_pos S (Finset.Subset.refl S)
    exact_mod_cast (hsum_z.trans hS_eq.symm)
  refine ⟨parts, fun T hT => ?_, hpw, hfold, ?_⟩
  · have ht := hpm T hT
    have hTS := hT_sub T hT
    have hnegT : negIndices w T = ∅ := by
      ext x; simp only [negIndices, Finset.mem_filter, Finset.notMem_empty, iff_false]
      intro ⟨hx1, hx2⟩
      have : x ∈ negIndices w S := Finset.mem_filter.mpr ⟨hTS hx1, hx2⟩
      rw [hneg0] at this; simp at this
    have hposT : posIndices w T = T := by
      have := posIndices_union_negIndices hnz T
      rwa [hnegT, Finset.union_empty] at this
    have hwT_le : (signedWeight w T).natAbs ≤ (signedWeight w S).natAbs := by
      have hpos_t : 0 ≤ signedWeight w T := Finset.sum_nonneg fun i hi => by
        have := hTS hi; rw [← hS_pos] at this; exact le_of_lt (Finset.mem_filter.mp this).2
      have hpos_s : signedWeight w T ≤ signedWeight w S := by
        unfold signedWeight
        refine Finset.sum_le_sum_of_subset_of_nonneg hTS fun i hi _ => ?_
        rw [← hS_pos] at hi; exact le_of_lt (Finset.mem_filter.mp hi).2
      omega
    exact ⟨ht.1, by rw [hposT]; exact ht.2, by rw [hnegT]; rfl, hwT_le.trans hwS⟩
  · rw [hsum_eq]
    nlinarith

/-- Helper: `posIndices w T = T ∩ posIndices w S` and `negIndices w T = T ∩ negIndices w S` when
`T ⊆ S`. -/
theorem pos_neg_inter_of_subset {d : Nat} (w : WordSig d) {T S : Finset (Fin d)} (hTS : T ⊆ S) :
    posIndices w T = T ∩ posIndices w S ∧ negIndices w T = T ∩ negIndices w S := by
  constructor <;> {
    ext x
    simp only [posIndices, negIndices, Finset.mem_inter, Finset.mem_filter]
    exact ⟨fun ⟨hx1, hx2⟩ => ⟨hx1, hTS hx1, hx2⟩, fun ⟨hx1, _, hx2⟩ => ⟨hx1, hx2⟩⟩
  }

/-- Fold-union distributes over an arbitrary initial accumulator `U`. -/
theorem foldr_union_init {ι : Type*} [DecidableEq ι] :
    ∀ (xs : List (Finset ι)) (U : Finset ι),
      xs.foldr (· ∪ ·) U = xs.foldr (· ∪ ·) ∅ ∪ U
  | [], U => by simp
  | x :: xs, U => by simp only [List.foldr_cons, foldr_union_init xs U, Finset.union_assoc]

/-- Pos/neg index restriction onto `T ⊆ A' ∪ B'` for `A' ⊆ posIndices w S`, `B' ⊆ negIndices w S`. -/
private theorem pos_neg_inter_disjoint {d : Nat} {w : WordSig d}
    {S A' B' T : Finset (Fin d)} (hA'P : A' ⊆ posIndices w S) (hB'N : B' ⊆ negIndices w S)
    (hT : T ⊆ A' ∪ B') :
    posIndices w T = T ∩ A' ∧ negIndices w T = T ∩ B' := by
  refine ⟨?_, ?_⟩
  · ext x; simp only [posIndices, Finset.mem_inter, Finset.mem_filter]
    exact ⟨fun ⟨hxT, hgx⟩ => ⟨hxT, Or.elim (Finset.mem_union.mp (hT hxT)) id
        fun hB => absurd hgx (by have : w x < 0 := (Finset.mem_filter.mp (hB'N hB)).2; omega)⟩,
      fun ⟨hxT, hxA⟩ => ⟨hxT, (Finset.mem_filter.mp (hA'P hxA)).2⟩⟩
  · ext x; simp only [negIndices, Finset.mem_inter, Finset.mem_filter]
    exact ⟨fun ⟨hxT, hlx⟩ => ⟨hxT, Or.elim (Finset.mem_union.mp (hT hxT))
        (fun hA => absurd hlx (by have : 0 < w x := (Finset.mem_filter.mp (hA'P hA)).2; omega)) id⟩,
      fun ⟨hxT, hxB⟩ => ⟨hxT, (Finset.mem_filter.mp (hB'N hxB)).2⟩⟩

/-- Helper: `(z.natAbs : ℚ) = |(z : ℚ)|`. -/
private theorem rat_natAbs_eq_abs (z : ℤ) : ((z.natAbs : ℕ) : ℚ) = |(z : ℚ)| := by
  have h : (z.natAbs : ℤ) = |z| := (Int.abs_eq_natAbs z).symm
  have hq : ((z.natAbs : ℕ) : ℚ) = ((|z| : ℤ) : ℚ) := congrArg Int.cast h
  rwa [Int.cast_abs] at hq

/-- Helper: remainder partition when `|A'| * α ≤ |B'|`. -/
private theorem claim13_rem_le {d wpos k p' n' m : Nat} {w : WordSig d}
    (hw : ∀ i : Fin d, w i = (wpos : ℤ) ∨ w i = -((k : ℤ)))
    (hwpos : 1 ≤ wpos) (hk : 1 ≤ k) (_hp' : 1 ≤ p') (hn'_pos : 1 ≤ n')
    (S A' B' : Finset (Fin d)) (hA'P : A' ⊆ posIndices w S) (hB'N : B' ⊆ negIndices w S)
    (hcase_split : A'.card < p' ∨ B'.card < n')
    (ha'b'_diff : |(A'.card : ℚ) * ((wpos : ℚ) / (k : ℚ)) - (B'.card : ℚ)| ≤
      1 + (m : ℚ) * |(p' : ℚ) * ((wpos : ℚ) / (k : ℚ)) - (n' : ℚ)|)
    (hn'_cast : (n' : ℤ) = bdsRound ((p' : ℚ) * ((wpos : ℚ) / (k : ℚ))))
    (hle_ab : (A'.card : ℚ) * ((wpos : ℚ) / (k : ℚ)) ≤ (B'.card : ℚ)) :
    ∃ remParts : List (Finset (Fin d)),
      (∀ T ∈ remParts, T.Nonempty ∧
        (posIndices w T).card ≤ p' ∧ (negIndices w T).card ≤ n' ∧
        (signedWeight w T).natAbs ≤ k) ∧
      remParts.Pairwise Disjoint ∧
      remParts.foldr (fun T acc => T ∪ acc) ∅ = A' ∪ B' ∧
      ((remParts.map (fun T => (signedWeight w T).natAbs)).sum : ℚ) ≤
        (k : ℚ) * ((m : ℚ) * |(p' : ℚ) * ((wpos : ℚ) / (k : ℚ)) - (n' : ℚ)| + 3) := by
  classical
  let α : ℚ := (wpos : ℚ) / (k : ℚ)
  have hα_pos : 0 < α := by positivity
  have hdisj_AB : Disjoint A' B' := (disjoint_posIndices_negIndices w S).mono hA'P hB'N
  have ha_lt_p : A'.card < p' := by
    by_cases ha : A'.card < p'
    · exact ha
    · exfalso
      rcases hcase_split with h1 | h2
      · exact ha h1
      · have hb_le : (B'.card : ℚ) + 1 ≤ (n' : ℚ) := by exact_mod_cast (by omega : B'.card + 1 ≤ n')
        have hn_ub : (n' : ℚ) ≤ (p' : ℚ) * α + 1 / 2 := by
          have hfl := bdsRatFloor_le ((p' : ℚ) * α + 1 / 2)
          have hrf : bdsRatFloor ((p' : ℚ) * α + 1 / 2) = (n' : ℤ) := hn'_cast.symm
          rw [hrf] at hfl; push_cast at hfl; exact hfl
        have hp_le_a : (p' : ℚ) ≤ (A'.card : ℚ) := Nat.cast_le.mpr (Nat.le_of_not_lt ha)
        have : (p' : ℚ) * α ≤ (A'.card : ℚ) * α := mul_le_mul_of_nonneg_right hp_le_a hα_pos.le
        linarith [hle_ab]
  let pMatch := bdsNatFloor ((A'.card : ℚ) * α)
  have hpMatch_le_B' : pMatch ≤ B'.card := by
    have hq : (pMatch : ℚ) ≤ (A'.card : ℚ) * α :=
      bdsNatFloor_le (mul_nonneg (Nat.cast_nonneg _) hα_pos.le)
    exact_mod_cast hq.trans hle_ab
  have hpMatch_le_n' : pMatch ≤ n' := by
    have h1 : (pMatch : ℚ) ≤ (A'.card : ℚ) * α :=
      bdsNatFloor_le (mul_nonneg (Nat.cast_nonneg _) hα_pos.le)
    have h2 : (A'.card : ℚ) * α < (p' : ℚ) * α :=
      mul_lt_mul_of_pos_right (Nat.cast_lt.mpr ha_lt_p) hα_pos
    have h3 : (p' : ℚ) * α < (n' : ℚ) + 1 / 2 := by
      have hlt := lt_bdsRatFloor_add_one ((p' : ℚ) * α + 1 / 2)
      have hrf : bdsRatFloor ((p' : ℚ) * α + 1 / 2) = (n' : ℤ) := hn'_cast.symm
      rw [hrf] at hlt; push_cast at hlt; linarith
    have hq : (pMatch : ℚ) < (n' : ℚ) + 1 := by linarith
    have hn1 : pMatch < n' + 1 := by exact_mod_cast hq
    omega
  obtain ⟨B1, hB1B', hB1c⟩ := exists_subset_card B' pMatch hpMatch_le_B'
  let mid := A' ∪ B1
  let B2 := B' \ B1
  obtain ⟨sings, hs_mem, hs_pw, hs_fold⟩ := partition_singletons B2
  have hmid_pn := pos_neg_inter_disjoint hA'P hB'N
    (Finset.union_subset_union (Finset.Subset.refl A') hB1B')
  have hmid_pos_eq : mid ∩ A' = A' := by
    ext x; simp only [mid, Finset.mem_inter, Finset.mem_union]
    exact ⟨fun h => h.2, fun hx => ⟨Or.inl hx, hx⟩⟩
  have hmid_neg_eq : mid ∩ B' = B1 := by
    ext x; simp only [mid, Finset.mem_inter, Finset.mem_union]
    exact ⟨fun ⟨hx, hxB'⟩ => hx.elim (fun hxA => absurd hxB' (Finset.disjoint_left.mp hdisj_AB hxA)) id,
      fun hx => ⟨Or.inr hx, hB1B' hx⟩⟩
  have hmid_w : (signedWeight w mid).natAbs ≤ k := by
    have hsw := twoWeight_signedWeight_eq hw hwpos hk mid
    rw [hmid_pn.1, hmid_pn.2, hmid_pos_eq, hmid_neg_eq, hB1c] at hsw
    have h1 : (pMatch : ℚ) ≤ (A'.card : ℚ) * α :=
      bdsNatFloor_le (mul_nonneg (Nat.cast_nonneg _) hα_pos.le)
    have h2 : (A'.card : ℚ) * α < (pMatch : ℚ) + 1 := lt_bdsNatFloor_add_one _
    have habs : |(A'.card : ℚ) * α - (pMatch : ℚ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hq : ((signedWeight w mid).natAbs : ℚ) ≤ (k : ℚ) := by
      rw [rat_natAbs_eq_abs, hsw, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
      exact mul_le_of_le_one_right (Nat.cast_nonneg k) habs
    exact_mod_cast hq
  let remParts : List (Finset (Fin d)) := if mid.Nonempty then mid :: sings else sings
  have hB2_card : B2.card = B'.card - pMatch := by
    dsimp only [B2]; rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hB1B', hB1c]
  have hB2_le : (B2.card : ℚ) ≤ (m : ℚ) * |(p' : ℚ) * α - (n' : ℚ)| + 2 := by
    have hsub : (B2.card : ℚ) = (B'.card : ℚ) - (pMatch : ℚ) := by
      rw [hB2_card, Nat.cast_sub hpMatch_le_B']
    have hfl : (A'.card : ℚ) * α - (pMatch : ℚ) ≤ 1 := by
      linarith [lt_bdsNatFloor_add_one ((A'.card : ℚ) * α)]
    have hle_diff : (B'.card : ℚ) - (A'.card : ℚ) * α ≤ |(A'.card : ℚ) * α - (B'.card : ℚ)| :=
      neg_sub ((A'.card : ℚ) * α) (B'.card : ℚ) ▸ neg_le_abs _
    rw [hsub]; linarith [ha'b'_diff]
  have hs_props : ∀ T ∈ sings, T.Nonempty ∧ (posIndices w T).card ≤ p' ∧
      (negIndices w T).card ≤ n' ∧ (signedWeight w T).natAbs ≤ k ∧
      (signedWeight w T).natAbs = k := by
    intro T hT
    have ht := hs_mem T hT
    obtain ⟨x, hxT⟩ := ht.1
    have hT_sing : T = {x} := Finset.card_eq_one.mp ht.2 |> fun ⟨y, hy⟩ => by
      have hxy : x = y := Finset.mem_singleton.mp (hy ▸ hxT); subst hxy; exact hy
    have hTB2 : T ⊆ B2 := by rw [← hs_fold]; exact subset_foldr_of_mem hT
    have hxB' : x ∈ B' := (Finset.mem_sdiff.mp (hTB2 hxT)).1
    have hwx : w x = -((k : ℤ)) := by
      have hlt := (Finset.mem_filter.mp (hB'N hxB')).2
      rcases hw x with h | h <;> omega
    have hsw : signedWeight w T = -((k : ℤ)) := by rw [hT_sing, signedWeight, Finset.sum_singleton, hwx]
    have habs_eq : (signedWeight w T).natAbs = k := by rw [hsw]; simp
    have hTpn := pos_neg_inter_disjoint hA'P hB'N
      (hTB2.trans (Finset.sdiff_subset.trans Finset.subset_union_right))
    have hTp : posIndices w T = ∅ := by
      rw [hTpn.1, hT_sing]
      ext z; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨rfl, hzA⟩; exact Finset.disjoint_left.mp hdisj_AB hzA hxB'
    have hTn : (negIndices w T).card = 1 := by
      rw [hTpn.2, hT_sing, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hxB'), Finset.card_singleton]
    exact ⟨ht.1, by rw [hTp]; simp, by rw [hTn]; exact hn'_pos, by omega, habs_eq⟩
  have hdisj_mid_sings : ∀ T ∈ sings, Disjoint mid T := by
    intro T hT
    have hTB2 : T ⊆ B2 := by rw [← hs_fold]; exact subset_foldr_of_mem hT
    refine Finset.disjoint_left.mpr fun x hxm hxT => ?_
    have hxB2 := hTB2 hxT
    rcases Finset.mem_union.mp hxm with hxA | hxB1
    · exact Finset.disjoint_left.mp hdisj_AB hxA (Finset.mem_sdiff.mp hxB2).1
    · exact (Finset.mem_sdiff.mp hxB2).2 hxB1
  have hsings_sum : (sings.map (fun T => (signedWeight w T).natAbs)).sum = B2.card * k := by
    have hmap : sings.map (fun T => (signedWeight w T).natAbs) = sings.map (fun _ => k) :=
      List.map_congr_left fun T hT => (hs_props T hT).2.2.2.2
    have hlen : sings.length = B2.card := card_eq_length_of_singletons hs_mem hs_pw hs_fold
    rw [hmap, List.map_const', List.sum_replicate, smul_eq_mul, hlen]
  refine ⟨remParts, ?_, ?_, ?_, ?_⟩
  · intro T hT
    dsimp only [remParts] at hT
    split_ifs at hT
    · rcases List.mem_cons.mp hT with rfl | hTs
      · exact ⟨‹_›, by rw [hmid_pn.1, hmid_pos_eq]; exact ha_lt_p.le,
          by rw [hmid_pn.2, hmid_neg_eq, hB1c]; exact hpMatch_le_n', hmid_w⟩
      · exact ⟨(hs_props T hTs).1, (hs_props T hTs).2.1, (hs_props T hTs).2.2.1, (hs_props T hTs).2.2.2.1⟩
    · exact ⟨(hs_props T hT).1, (hs_props T hT).2.1, (hs_props T hT).2.2.1, (hs_props T hT).2.2.2.1⟩
  · dsimp only [remParts]; split_ifs
    · exact List.pairwise_cons.mpr ⟨hdisj_mid_sings, hs_pw⟩
    · exact hs_pw
  · dsimp only [remParts]; split_ifs with hne
    · simp only [List.foldr_cons, hs_fold, mid, B2]
      rw [Finset.union_assoc, Finset.union_sdiff_of_subset hB1B']
    · have hmid_empty : A' ∪ B1 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      obtain ⟨hA'0, hB10⟩ := Finset.union_eq_empty.mp hmid_empty
      rw [hs_fold, hA'0, Finset.empty_union]; simp [B2, hB10]
  · dsimp only [remParts]
    have hsings_q : ((sings.map (fun T => (signedWeight w T).natAbs)).sum : ℚ) ≤
        (k : ℚ) * ((m : ℚ) * |(p' : ℚ) * α - (n' : ℚ)| + 2) := by
      rw [hsings_sum]; push_cast
      calc (B2.card : ℚ) * (k : ℚ) = (k : ℚ) * (B2.card : ℚ) := by ring
        _ ≤ (k : ℚ) * ((m : ℚ) * |(p' : ℚ) * α - (n' : ℚ)| + 2) :=
            mul_le_mul_of_nonneg_left hB2_le (Nat.cast_nonneg k)
    split_ifs
    · simp only [List.map_cons, List.sum_cons, Nat.cast_add]
      have : ((signedWeight w mid).natAbs : ℚ) ≤ (k : ℚ) := by exact_mod_cast hmid_w
      linarith
    · linarith

/-- Helper: remainder partition when `|B'| < |A'| * α`. -/
private theorem claim13_rem_gt {d wpos k p' n' m : Nat} {w : WordSig d}
    (hw : ∀ i : Fin d, w i = (wpos : ℤ) ∨ w i = -((k : ℤ)))
    (hwpos : 1 ≤ wpos) (hk : 1 ≤ k) (hw_le : wpos ≤ k) (hp' : 1 ≤ p')
    (S A' B' : Finset (Fin d)) (hA'P : A' ⊆ posIndices w S) (hB'N : B' ⊆ negIndices w S)
    (hcase_split : A'.card < p' ∨ B'.card < n')
    (ha'b'_diff : |(A'.card : ℚ) * ((wpos : ℚ) / (k : ℚ)) - (B'.card : ℚ)| ≤
      1 + (m : ℚ) * |(p' : ℚ) * ((wpos : ℚ) / (k : ℚ)) - (n' : ℚ)|)
    (hn'_cast : (n' : ℤ) = bdsRound ((p' : ℚ) * ((wpos : ℚ) / (k : ℚ))))
    (hgt_ab : (B'.card : ℚ) < (A'.card : ℚ) * ((wpos : ℚ) / (k : ℚ))) :
    ∃ remParts : List (Finset (Fin d)),
      (∀ T ∈ remParts, T.Nonempty ∧
        (posIndices w T).card ≤ p' ∧ (negIndices w T).card ≤ n' ∧
        (signedWeight w T).natAbs ≤ k) ∧
      remParts.Pairwise Disjoint ∧
      remParts.foldr (fun T acc => T ∪ acc) ∅ = A' ∪ B' ∧
      ((remParts.map (fun T => (signedWeight w T).natAbs)).sum : ℚ) ≤
        (k : ℚ) * ((m : ℚ) * |(p' : ℚ) * ((wpos : ℚ) / (k : ℚ)) - (n' : ℚ)| + 3) := by
  classical
  let α : ℚ := (wpos : ℚ) / (k : ℚ)
  have hα_pos : 0 < α := by positivity
  have hdisj_AB : Disjoint A' B' := (disjoint_posIndices_negIndices w S).mono hA'P hB'N
  have hB'_le_n : B'.card ≤ n' := by
    rcases hcase_split with h1 | h2
    · have hq : (B'.card : ℚ) < (p' : ℚ) * α :=
        hgt_ab.trans (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h1) hα_pos)
      have hn_ub : (p' : ℚ) * α < (n' : ℚ) + 1 / 2 := by
        have hlt := lt_bdsRatFloor_add_one ((p' : ℚ) * α + 1 / 2)
        have hrf : bdsRatFloor ((p' : ℚ) * α + 1 / 2) = (n' : ℤ) := hn'_cast.symm
        rw [hrf] at hlt; push_cast at hlt; linarith
      have hlt_n1 : (B'.card : ℚ) < (n' : ℚ) + 1 := by linarith
      have hb1 : B'.card < n' + 1 := by exact_mod_cast hlt_n1
      omega
    · exact h2.le
  let qMatch := bdsNatFloor ((B'.card : ℚ) / α)
  have hqMatch_lt_p' : qMatch < p' := by
    have hle1 : (qMatch : ℚ) ≤ (B'.card : ℚ) / α :=
      bdsNatFloor_le (div_nonneg (Nat.cast_nonneg _) hα_pos.le)
    rcases hcase_split with h1 | h2
    · have hlt2 : (B'.card : ℚ) / α < (A'.card : ℚ) := (div_lt_iff₀ hα_pos).mpr hgt_ab
      exact_mod_cast (hle1.trans_lt (hlt2.trans (Nat.cast_lt.mpr h1)))
    · have hb_le : (B'.card : ℚ) + 1 ≤ (n' : ℚ) := by exact_mod_cast (by omega : B'.card + 1 ≤ n')
      have hn_ub : (n' : ℚ) ≤ (p' : ℚ) * α + 1 / 2 := by
        have hfl := bdsRatFloor_le ((p' : ℚ) * α + 1 / 2)
        have hrf : bdsRatFloor ((p' : ℚ) * α + 1 / 2) = (n' : ℤ) := hn'_cast.symm
        rw [hrf] at hfl; push_cast at hfl; exact hfl
      have hlt2 : (B'.card : ℚ) < (p' : ℚ) * α := by linarith
      exact_mod_cast (hle1.trans_lt ((div_lt_iff₀ hα_pos).mpr hlt2))
  have hqMatch_lt_A' : qMatch < A'.card := by
    have hle1 : (qMatch : ℚ) ≤ (B'.card : ℚ) / α :=
      bdsNatFloor_le (div_nonneg (Nat.cast_nonneg _) hα_pos.le)
    exact_mod_cast (hle1.trans_lt ((div_lt_iff₀ hα_pos).mpr hgt_ab))
  obtain ⟨A1, hA1A', hA1c⟩ := exists_subset_card A' qMatch hqMatch_lt_A'.le
  let mid := A1 ∪ B'
  let A2 := A' \ A1
  obtain ⟨sings, hs_mem, hs_pw, hs_fold⟩ := partition_singletons A2
  have hmid_pn := pos_neg_inter_disjoint hA'P hB'N
    (Finset.union_subset_union hA1A' (Finset.Subset.refl B'))
  have hmid_pos_eq : mid ∩ A' = A1 := by
    ext x; simp only [mid, Finset.mem_inter, Finset.mem_union]
    exact ⟨fun ⟨hx, hxA'⟩ => hx.elim id (fun hxB => absurd hxA' (Finset.disjoint_right.mp hdisj_AB hxB)),
      fun hx => ⟨Or.inl hx, hA1A' hx⟩⟩
  have hmid_neg_eq : mid ∩ B' = B' := by
    ext x; simp only [mid, Finset.mem_inter, Finset.mem_union]
    exact ⟨fun h => h.2, fun hx => ⟨Or.inr hx, hx⟩⟩
  have hmid_w : (signedWeight w mid).natAbs ≤ k := by
    have hsw := twoWeight_signedWeight_eq hw hwpos hk mid
    rw [hmid_pn.1, hmid_pn.2, hmid_pos_eq, hmid_neg_eq, hA1c] at hsw
    have h1 : (qMatch : ℚ) ≤ (B'.card : ℚ) / α :=
      bdsNatFloor_le (div_nonneg (Nat.cast_nonneg _) hα_pos.le)
    have h2 : (B'.card : ℚ) / α < (qMatch : ℚ) + 1 := lt_bdsNatFloor_add_one _
    have hq1 : (qMatch : ℚ) * α ≤ (B'.card : ℚ) := (le_div_iff₀ hα_pos).mp h1
    have hq2 : (B'.card : ℚ) - (qMatch : ℚ) * α < α := by
      have := (div_lt_iff₀ hα_pos).mp h2; linarith
    have habs : |(qMatch : ℚ) * α - (B'.card : ℚ)| ≤ 1 := by
      have hα_le1 : α ≤ 1 := by
        dsimp only [α]; rw [div_le_one (by positivity)]; exact_mod_cast hw_le
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    exact_mod_cast (by
      rw [rat_natAbs_eq_abs, hsw, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
      exact mul_le_of_le_one_right (Nat.cast_nonneg k) habs : ((signedWeight w mid).natAbs : ℚ) ≤ (k : ℚ))
  let remParts : List (Finset (Fin d)) := if mid.Nonempty then mid :: sings else sings
  have hA2_card : A2.card = A'.card - qMatch := by
    dsimp only [A2]; rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hA1A', hA1c]
  have hA2_le : (A2.card : ℚ) * α ≤ (m : ℚ) * |(p' : ℚ) * α - (n' : ℚ)| + 2 := by
    have hsub : (A2.card : ℚ) = (A'.card : ℚ) - (qMatch : ℚ) := by
      rw [hA2_card, Nat.cast_sub hqMatch_lt_A'.le]
    have h2 : (B'.card : ℚ) / α < (qMatch : ℚ) + 1 := lt_bdsNatFloor_add_one _
    have hq2 : (B'.card : ℚ) - (qMatch : ℚ) * α < α := by
      have := (div_lt_iff₀ hα_pos).mp h2; linarith
    have hα_le1 : α ≤ 1 := by
      dsimp only [α]; rw [div_le_one (by positivity)]; exact_mod_cast hw_le
    rw [hsub, sub_mul]
    have hle_diff : (A'.card : ℚ) * α - (B'.card : ℚ) ≤ |(A'.card : ℚ) * α - (B'.card : ℚ)| :=
      le_abs_self _
    linarith [ha'b'_diff]
  have hs_props : ∀ T ∈ sings, T.Nonempty ∧ (posIndices w T).card ≤ p' ∧
      (negIndices w T).card ≤ n' ∧ (signedWeight w T).natAbs ≤ k ∧
      (signedWeight w T).natAbs = wpos := by
    intro T hT
    have ht := hs_mem T hT
    obtain ⟨x, hxT⟩ := ht.1
    have hT_sing : T = {x} := Finset.card_eq_one.mp ht.2 |> fun ⟨y, hy⟩ => by
      have hxy : x = y := Finset.mem_singleton.mp (hy ▸ hxT); subst hxy; exact hy
    have hTA2 : T ⊆ A2 := by rw [← hs_fold]; exact subset_foldr_of_mem hT
    have hxA' : x ∈ A' := (Finset.mem_sdiff.mp (hTA2 hxT)).1
    have hwx : w x = (wpos : ℤ) := by
      have hgt := (Finset.mem_filter.mp (hA'P hxA')).2
      rcases hw x with h | h <;> omega
    have hsw : signedWeight w T = (wpos : ℤ) := by rw [hT_sing, signedWeight, Finset.sum_singleton, hwx]
    have habs_eq : (signedWeight w T).natAbs = wpos := by rw [hsw]; simp
    have hTpn := pos_neg_inter_disjoint hA'P hB'N
      (hTA2.trans (Finset.sdiff_subset.trans Finset.subset_union_left))
    have hTp : (posIndices w T).card = 1 := by
      rw [hTpn.1, hT_sing, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hxA'), Finset.card_singleton]
    have hTn : negIndices w T = ∅ := by
      rw [hTpn.2, hT_sing]
      ext z; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨rfl, hzB⟩; exact Finset.disjoint_right.mp hdisj_AB hzB hxA'
    exact ⟨ht.1, by rw [hTp]; exact hp', by rw [hTn]; simp, by omega, habs_eq⟩
  have hdisj_mid_sings : ∀ T ∈ sings, Disjoint mid T := by
    intro T hT
    have hTA2 : T ⊆ A2 := by rw [← hs_fold]; exact subset_foldr_of_mem hT
    refine Finset.disjoint_left.mpr fun x hxm hxT => ?_
    have hxA2 := hTA2 hxT
    rcases Finset.mem_union.mp hxm with hxA1 | hxB'
    · exact (Finset.mem_sdiff.mp hxA2).2 hxA1
    · exact Finset.disjoint_right.mp hdisj_AB hxB' (Finset.mem_sdiff.mp hxA2).1
  have hsings_sum : (sings.map (fun T => (signedWeight w T).natAbs)).sum = A2.card * wpos := by
    have hmap : sings.map (fun T => (signedWeight w T).natAbs) = sings.map (fun _ => wpos) :=
      List.map_congr_left fun T hT => (hs_props T hT).2.2.2.2
    have hlen : sings.length = A2.card := card_eq_length_of_singletons hs_mem hs_pw hs_fold
    rw [hmap, List.map_const', List.sum_replicate, smul_eq_mul, hlen]
  refine ⟨remParts, ?_, ?_, ?_, ?_⟩
  · intro T hT
    dsimp only [remParts] at hT
    split_ifs at hT
    · rcases List.mem_cons.mp hT with rfl | hTs
      · exact ⟨‹_›, by rw [hmid_pn.1, hmid_pos_eq, hA1c]; exact hqMatch_lt_p'.le,
          by rw [hmid_pn.2, hmid_neg_eq]; exact hB'_le_n, hmid_w⟩
      · exact ⟨(hs_props T hTs).1, (hs_props T hTs).2.1, (hs_props T hTs).2.2.1, (hs_props T hTs).2.2.2.1⟩
    · exact ⟨(hs_props T hT).1, (hs_props T hT).2.1, (hs_props T hT).2.2.1, (hs_props T hT).2.2.2.1⟩
  · dsimp only [remParts]; split_ifs
    · exact List.pairwise_cons.mpr ⟨hdisj_mid_sings, hs_pw⟩
    · exact hs_pw
  · dsimp only [remParts]; split_ifs with hne
    · simp only [List.foldr_cons, hs_fold, mid, A2]
      have hrew : (A1 ∪ B') ∪ (A' \ A1) = (A1 ∪ (A' \ A1)) ∪ B' := by ext x; simp only [Finset.mem_union]; tauto
      rw [hrew, Finset.union_sdiff_of_subset hA1A']
    · have hmid_empty : A1 ∪ B' = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      obtain ⟨hA10, hB'0⟩ := Finset.union_eq_empty.mp hmid_empty
      rw [hs_fold, hB'0, Finset.union_empty]; simp [A2, hA10]
  · dsimp only [remParts]
    have hsings_q : ((sings.map (fun T => (signedWeight w T).natAbs)).sum : ℚ) ≤
        (k : ℚ) * ((m : ℚ) * |(p' : ℚ) * α - (n' : ℚ)| + 2) := by
      rw [hsings_sum]; push_cast
      have hmul_eq : (A2.card : ℚ) * (wpos : ℚ) = (k : ℚ) * ((A2.card : ℚ) * α) := by
        dsimp only [α]
        have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
        field_simp [hk0]
      rw [hmul_eq]
      exact mul_le_mul_of_nonneg_left hA2_le (Nat.cast_nonneg k)
    split_ifs
    · simp only [List.map_cons, List.sum_cons, Nat.cast_add]
      have : ((signedWeight w mid).natAbs : ℚ) ≤ (k : ℚ) := by exact_mod_cast hmid_w
      linarith
    · linarith

/-- **Claim 13 (`bds22_claim13_partition`, `[BDS22-E5]` (c)):**
Whenever `1 ≤ n_{δ-1}`, `2 ≤ δ ≤ Δ_0 + 1`, `3 ≤ R`, `|w S| ≤ k`, `|S_+| ≤ p_δ`, and `|S_-| ≤ n_δ`,
any subset `S` partitions into pairwise-disjoint nonempty pieces `{S_i}` with `|S_{i,+}| ≤ p_{δ-1}`,
`|S_{i,-}| ≤ n_{δ-1}`, `|w S_i| ≤ k`, and `∑_i |w S_i| ≤ 5 k R`. -/
theorem bds22_claim13_partition {Δ pΔ nΔ d wpos k R δ : Nat} (hΔ : 2 ≤ Δ) (hR : 3 ≤ R)
    {w : WordSig d} (hw : ∀ i : Fin d, w i = (wpos : ℤ) ∨ w i = -((k : ℤ)))
    (hwpos : 1 ≤ wpos) (hk : 1 ≤ k) (hw_le : wpos ≤ k)
    (hpΔ : 1 ≤ pΔ) (_hbal : |(pΔ : ℚ) * ((wpos : ℚ) / (k : ℚ)) - (nΔ : ℚ)| ≤ 1)
    (hpd : (pΔ : ℚ) ≤ (d : ℚ)) (hdR : (d : ℚ) ≤ (R : ℚ) ^ bdsG Δ)
    (hδ2 : 2 ≤ δ) (hδtop : δ ≤ bdsDelta0 (R : ℚ) ((wpos : ℚ) / (k : ℚ)) pΔ Δ + 1)
    (hn'_pos : 1 ≤ bdsNDelta (R : ℚ) ((wpos : ℚ) / (k : ℚ)) nΔ
      (bdsDelta0 (R : ℚ) ((wpos : ℚ) / (k : ℚ)) pΔ Δ) (δ - 1))
    (S : Finset (Fin d)) (hwS : (signedWeight w S).natAbs ≤ k)
    (hSpos : (posIndices w S).card ≤ bdsPDelta (R : ℚ) ((wpos : ℚ) / (k : ℚ)) pΔ
      (bdsDelta0 (R : ℚ) ((wpos : ℚ) / (k : ℚ)) pΔ Δ) δ)
    (_hSneg : (negIndices w S).card ≤ bdsNDelta (R : ℚ) ((wpos : ℚ) / (k : ℚ)) nΔ
      (bdsDelta0 (R : ℚ) ((wpos : ℚ) / (k : ℚ)) pΔ Δ) δ) :
    ∃ parts : List (Finset (Fin d)),
      (∀ T ∈ parts, T.Nonempty ∧
        (posIndices w T).card ≤ bdsPDelta (R : ℚ) ((wpos : ℚ) / (k : ℚ)) pΔ
          (bdsDelta0 (R : ℚ) ((wpos : ℚ) / (k : ℚ)) pΔ Δ) (δ - 1) ∧
        (negIndices w T).card ≤ bdsNDelta (R : ℚ) ((wpos : ℚ) / (k : ℚ)) nΔ
          (bdsDelta0 (R : ℚ) ((wpos : ℚ) / (k : ℚ)) pΔ Δ) (δ - 1) ∧
        (signedWeight w T).natAbs ≤ k) ∧
      parts.Pairwise Disjoint ∧
      parts.foldr (fun T acc => T ∪ acc) ∅ = S ∧
      (parts.map (fun T => (signedWeight w T).natAbs)).sum ≤ 5 * k * R := by
  classical
  let α : ℚ := (wpos : ℚ) / (k : ℚ)
  let Rq : ℚ := (R : ℚ)
  have hRq2 : (2 : ℚ) ≤ Rq := Nat.cast_le.mpr (by omega : 2 ≤ R)
  have hRq3 : (3 : ℚ) ≤ Rq := Nat.cast_le.mpr hR
  have hα_pos : 0 < α := by positivity
  have hα_le1 : α ≤ 1 := by
    dsimp only [α]; rw [div_le_one (by positivity)]; exact_mod_cast hw_le
  let Δ0 := bdsDelta0 Rq α pΔ Δ
  have hΔ0 := bdsDelta0_spec hΔ hRq2 α hpΔ hpd hdR
  let p' := bdsPDelta Rq α pΔ Δ0 (δ - 1)
  let n' := bdsNDelta Rq α nΔ Δ0 (δ - 1)
  have hp' : 1 ≤ p' := bdsPDelta_pos hRq2 α hpΔ Δ0 (δ - 1)
  have hnz : IsNonzeroWord w := by
    intro i; rcases hw i with h | h <;> omega
  have hδ1_le : δ - 1 ≤ Δ0 := by
    dsimp only [Δ0, Rq, α] at *; omega
  have hprev_gt : 2 * Rq / (pΔ : ℚ) < bdsFc Rq α (δ - 2) := hΔ0.2.2 (δ - 2) (by omega)
  have hprev_pos : 0 < bdsFc Rq α (δ - 2) := lt_of_le_of_lt (by positivity) hprev_gt
  have hp'_eq : p' = bdsPMin Rq α (δ - 1) := by
    dsimp only [p', bdsPDelta]
    exact ite_eq_right (by omega)
  have hn'_eq : n' = bdsNatRound ((p' : ℚ) * α) := by
    dsimp only [n', bdsNDelta]
    rw [ite_eq_right (by omega), hp'_eq]
  have hfc_eq : bdsFc Rq α (δ - 1) = bdsCost α p' := by
    obtain ⟨t, ht⟩ : ∃ t, δ - 1 = t + 1 := ⟨δ - 2, by omega⟩
    rw [hp'_eq, ht]
    have hneq : bdsFc Rq α t ≠ 0 := by
      rw [show t = δ - 2 by omega]
      exact hprev_pos.ne'
    change (if bdsFc Rq α t = 0 then 0 else _) = _
    split_ifs
    · contradiction
    · have hpm : bdsPMin Rq α (t + 1) = bdsBestQ α (bdsNatFloor (Rq / bdsFc Rq α t)) := by
        change (if bdsFc Rq α t = 0 then 1 else _) = _
        exact ite_eq_right hneq
      exact congrArg (bdsCost α) hpm.symm
  have hn'_cast : (n' : ℤ) = bdsRound ((p' : ℚ) * α) := by
    rw [hn'_eq]; exact bdsNatRound_cast (mul_nonneg (Nat.cast_nonneg _) hα_pos.le)
  have hfc_dist : (p' : ℚ) * bdsFc Rq α (δ - 1) = |(p' : ℚ) * α - (n' : ℚ)| := by
    rw [hfc_eq, bdsCost, bdsDist, ← hn'_cast]
    have hpq : (p' : ℚ) ≠ 0 := by exact_mod_cast (by omega : p' ≠ 0)
    rw [mul_div_cancel₀ _ hpq]
    push_cast
    rfl
  let P := posIndices w S
  let N := negIndices w S
  let m := min (P.card / p') (N.card / n')
  have hmP : m * p' ≤ P.card :=
    (Nat.mul_le_mul_right p' (min_le_left _ _)).trans (Nat.div_mul_le_self _ _)
  have hmN : m * n' ≤ N.card :=
    (Nat.mul_le_mul_right n' (min_le_right _ _)).trans (Nat.div_mul_le_self _ _)
  obtain ⟨blocks, A', B', hlen_blk, hA'P, hB'N, hA'c, hB'c, hbl_m, hbl_pw, hbl_disj, hbl_eq⟩ :=
    extract_pn_blocks P N (disjoint_posIndices_negIndices w S) p' n' hp' hn'_pos m hmP hmN
  have hPN_eq : P ∪ N = S := posIndices_union_negIndices hnz S
  rw [hPN_eq] at hbl_eq hbl_m
  have hdisj_mid : Disjoint (blocks.foldr (· ∪ ·) ∅) (A' ∪ B') := hbl_disj.symm
  have hblk_props : ∀ T ∈ blocks, T.Nonempty ∧
      (posIndices w T).card ≤ p' ∧ (negIndices w T).card ≤ n' ∧
      ((signedWeight w T).natAbs : ℚ) = (k : ℚ) * |(p' : ℚ) * α - (n' : ℚ)| := by
    intro T hT
    have ht := hbl_m T hT
    have hpn := pos_neg_inter_of_subset w ht.2.2
    have hPc : (posIndices w T).card = p' := by rw [hpn.1]; exact ht.1
    have hNc : (negIndices w T).card = n' := by rw [hpn.2]; exact ht.2.1
    have hne : T.Nonempty := by
      have : 0 < (posIndices w T).card := by rw [hPc]; exact hp'
      obtain ⟨x, hx⟩ := Finset.card_pos.mp this
      exact ⟨x, (Finset.mem_filter.mp hx).1⟩
    have hsw := twoWeight_signedWeight_eq hw hwpos hk T
    rw [hPc, hNc] at hsw
    rw [rat_natAbs_eq_abs, hsw, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
    exact ⟨hne, le_of_eq hPc, le_of_eq hNc, rfl⟩
  have hblk_le_k : ∀ T ∈ blocks, (signedWeight w T).natAbs ≤ k := by
    intro T hT
    have hq := (hblk_props T hT).2.2.2
    have hd : |(p' : ℚ) * α - (n' : ℚ)| ≤ 1 := by
      have hn'_q : (n' : ℚ) = (bdsRound ((p' : ℚ) * α) : ℚ) := by exact_mod_cast hn'_cast
      rw [hn'_q]
      exact (bdsDist_le_half α p').trans (by norm_num)
    have hle : ((signedWeight w T).natAbs : ℚ) ≤ (k : ℚ) := by
      rw [hq]; exact mul_le_of_le_one_right (Nat.cast_nonneg k) hd
    exact_mod_cast hle
  have hblk_sum : ((blocks.map (fun T => (signedWeight w T).natAbs)).sum : ℚ) =
      (m : ℚ) * (k : ℚ) * |(p' : ℚ) * α - (n' : ℚ)| := by
    have hmap : blocks.map (fun T => ((signedWeight w T).natAbs : ℚ)) =
        blocks.map (fun _ => (k : ℚ) * |(p' : ℚ) * α - (n' : ℚ)|) :=
      List.map_congr_left fun T hT => (hblk_props T hT).2.2.2
    have hcast := nat_list_sum_qcast (fun T => (signedWeight w T).natAbs) blocks
    rw [hcast, hmap, List.map_const', List.sum_replicate, nsmul_eq_mul, hlen_blk]
    ring
  have hm_cost_le : (m : ℚ) * |(p' : ℚ) * α - (n' : ℚ)| ≤ 2 * Rq := by
    have hm_le_p : (m : ℚ) * (p' : ℚ) ≤ (bdsPDelta Rq α pΔ Δ0 δ : ℚ) := by
      exact_mod_cast hmP.trans hSpos
    have hfc_mul := bdsPDelta_mul_fc_le hΔ hRq2 α hpΔ hpd hdR (by omega : 1 ≤ δ) hδtop
    have hfc_nn : 0 ≤ bdsFc Rq α (δ - 1) := bdsFc_nonneg Rq α (δ - 1)
    calc (m : ℚ) * |(p' : ℚ) * α - (n' : ℚ)|
        = (m : ℚ) * ((p' : ℚ) * bdsFc Rq α (δ - 1)) := by rw [hfc_dist]
      _ = ((m : ℚ) * (p' : ℚ)) * bdsFc Rq α (δ - 1) := by ring
      _ ≤ (bdsPDelta Rq α pΔ Δ0 δ : ℚ) * bdsFc Rq α (δ - 1) :=
          mul_le_mul_of_nonneg_right hm_le_p hfc_nn
      _ ≤ 2 * Rq := hfc_mul
  have ha'b'_diff : |(A'.card : ℚ) * α - (B'.card : ℚ)| ≤
      1 + (m : ℚ) * |(p' : ℚ) * α - (n' : ℚ)| := by
    have hPc_eq : (A'.card : ℚ) = (P.card : ℚ) - (m : ℚ) * (p' : ℚ) := by
      have hadd : A'.card + m * p' = P.card := by rw [hA'c, Nat.sub_add_cancel hmP]
      have : (A'.card : ℚ) + (m : ℚ) * (p' : ℚ) = (P.card : ℚ) := by exact_mod_cast hadd
      linarith
    have hNc_eq : (B'.card : ℚ) = (N.card : ℚ) - (m : ℚ) * (n' : ℚ) := by
      have hadd : B'.card + m * n' = N.card := by rw [hB'c, Nat.sub_add_cancel hmN]
      have : (B'.card : ℚ) + (m : ℚ) * (n' : ℚ) = (N.card : ℚ) := by exact_mod_cast hadd
      linarith
    have hS_bound : |(P.card : ℚ) * α - (N.card : ℚ)| ≤ 1 := by
      have hsw := twoWeight_signedWeight_eq hw hwpos hk S
      have hk_pos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hk
      have hwS_q : |(signedWeight w S : ℚ)| ≤ (k : ℚ) := by
        rw [← rat_natAbs_eq_abs]; exact_mod_cast hwS
      rw [hsw, abs_mul, abs_of_pos hk_pos] at hwS_q
      have hmul : (k : ℚ) * |(P.card : ℚ) * α - (N.card : ℚ)| ≤ (k : ℚ) * 1 := by linarith
      exact le_of_mul_le_mul_left hmul hk_pos
    have hid : (A'.card : ℚ) * α - (B'.card : ℚ) =
        ((P.card : ℚ) * α - (N.card : ℚ)) - (m : ℚ) * ((p' : ℚ) * α - (n' : ℚ)) := by
      rw [hPc_eq, hNc_eq]; ring
    rw [hid]
    calc |((P.card : ℚ) * α - (N.card : ℚ)) - (m : ℚ) * ((p' : ℚ) * α - (n' : ℚ))|
        ≤ |(P.card : ℚ) * α - (N.card : ℚ)| + |((m : ℚ) * ((p' : ℚ) * α - (n' : ℚ)))| :=
          abs_sub _ _
      _ ≤ 1 + (m : ℚ) * |(p' : ℚ) * α - (n' : ℚ)| := by
          have hm_nn : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
          rw [abs_mul, abs_of_nonneg hm_nn]; linarith
  have hcase_split : A'.card < p' ∨ B'.card < n' := by
    by_contra hboth
    have h1 : p' ≤ A'.card := Nat.le_of_not_lt fun h => hboth (Or.inl h)
    have h2 : n' ≤ B'.card := Nat.le_of_not_lt fun h => hboth (Or.inr h)
    have hm1 : (m + 1) * p' ≤ P.card := by
      have : A'.card + m * p' = P.card := by rw [hA'c, Nat.sub_add_cancel hmP]
      rw [Nat.add_mul, one_mul]; omega
    have hm2 : (m + 1) * n' ≤ N.card := by
      have : B'.card + m * n' = N.card := by rw [hB'c, Nat.sub_add_cancel hmN]
      rw [Nat.add_mul, one_mul]; omega
    have h1' : m + 1 ≤ P.card / p' := (Nat.le_div_iff_mul_le hp').mpr hm1
    have h2' : m + 1 ≤ N.card / n' := (Nat.le_div_iff_mul_le hn'_pos).mpr hm2
    have hm_le : m + 1 ≤ min (P.card / p') (N.card / n') := le_min h1' h2'
    change m + 1 ≤ m at hm_le
    omega
  have hrem_split : ∃ remParts : List (Finset (Fin d)),
      (∀ T ∈ remParts, T.Nonempty ∧
        (posIndices w T).card ≤ p' ∧ (negIndices w T).card ≤ n' ∧
        (signedWeight w T).natAbs ≤ k) ∧
      remParts.Pairwise Disjoint ∧
      remParts.foldr (fun T acc => T ∪ acc) ∅ = A' ∪ B' ∧
      ((remParts.map (fun T => (signedWeight w T).natAbs)).sum : ℚ) ≤
        (k : ℚ) * ((m : ℚ) * |(p' : ℚ) * α - (n' : ℚ)| + 3) := by
    by_cases hle_ab : (A'.card : ℚ) * α ≤ (B'.card : ℚ)
    · exact claim13_rem_le hw hwpos hk hp' hn'_pos S A' B' hA'P hB'N hcase_split
        ha'b'_diff hn'_cast hle_ab
    · exact claim13_rem_gt hw hwpos hk hw_le hp' S A' B' hA'P hB'N hcase_split
        ha'b'_diff hn'_cast (lt_of_not_ge hle_ab)
  obtain ⟨remParts, hrem_m, hrem_pw, hrem_fold, hrem_sum⟩ := hrem_split
  refine ⟨blocks ++ remParts, ?_, ?_, ?_, ?_⟩
  · intro T hT
    rcases List.mem_append.mp hT with hTb | hTr
    · exact ⟨(hblk_props T hTb).1, (hblk_props T hTb).2.1, (hblk_props T hTb).2.2.1, hblk_le_k T hTb⟩
    · exact hrem_m T hTr
  · rw [List.pairwise_append]
    refine ⟨hbl_pw, hrem_pw, fun T₁ hT₁ T₂ hT₂ => ?_⟩
    have h1 : T₁ ⊆ blocks.foldr (· ∪ ·) ∅ := subset_foldr_of_mem hT₁
    have h2 : T₂ ⊆ A' ∪ B' := by rw [← hrem_fold]; exact subset_foldr_of_mem hT₂
    exact hdisj_mid.mono h1 h2
  · rw [List.foldr_append, hrem_fold, foldr_union_init, hbl_eq]
  · have htot_q : (((blocks ++ remParts).map (fun T => (signedWeight w T).natAbs)).sum : ℚ) ≤
        ((5 * k * R : Nat) : ℚ) := by
      simp only [List.map_append, List.sum_append, Nat.cast_add]
      calc ((blocks.map (fun T => (signedWeight w T).natAbs)).sum : ℚ) +
            ((remParts.map (fun T => (signedWeight w T).natAbs)).sum : ℚ)
          ≤ (m : ℚ) * (k : ℚ) * |(p' : ℚ) * α - (n' : ℚ)| +
              (k : ℚ) * ((m : ℚ) * |(p' : ℚ) * α - (n' : ℚ)| + 3) := by
            linarith [hblk_sum, hrem_sum]
        _ = (k : ℚ) * (2 * ((m : ℚ) * |(p' : ℚ) * α - (n' : ℚ)|) + 3) := by ring
        _ ≤ (k : ℚ) * (4 * Rq + 3) := by
            refine mul_le_mul_of_nonneg_left (by linarith [hm_cost_le]) (Nat.cast_nonneg k)
        _ ≤ (k : ℚ) * (5 * Rq) := by
            refine mul_le_mul_of_nonneg_left (by linarith [hRq3]) (Nat.cast_nonneg k)
        _ = ((5 * k * R : Nat) : ℚ) := by dsimp only [Rq]; push_cast; ring
    exact_mod_cast htot_q

/-! ## Section 3b: Bit-Level Pairings `(P1)–(P3)`, `rankMaxWordPoly`, & Set-Multilinear `BDS22Formula` -/

/-- Bit coordinate `(i, j)` for word variable block `i` (`2 * |(w i)|` Boolean bits). -/
abbrev WordBit {d : Nat} (w : WordSig d) : Type :=
  (i : Fin d) × Fin (2 * (w i).natAbs)

/-- Positive-index bit positions in `S`. -/
def posBitSet {d : Nat} (w : WordSig d) (S : Finset (Fin d)) : Finset (WordBit w) :=
  Finset.univ.filter fun b => b.1 ∈ posIndices w S

/-- Negative-index bit positions in `S`. -/
def negBitSet {d : Nat} (w : WordSig d) (S : Finset (Fin d)) : Finset (WordBit w) :=
  Finset.univ.filter fun b => b.1 ∈ negIndices w S

/-- Membership characterization for `posBitSet`. -/
@[simp] theorem mem_posBitSet {d : Nat} (w : WordSig d) (S : Finset (Fin d)) (b : WordBit w) :
    b ∈ posBitSet w S ↔ b.1 ∈ posIndices w S := by
  simp [posBitSet]

/-- Membership characterization for `negBitSet`. -/
@[simp] theorem mem_negBitSet {d : Nat} (w : WordSig d) (S : Finset (Fin d)) (b : WordBit w) :
    b ∈ negBitSet w S ↔ b.1 ∈ negIndices w S := by
  simp [negBitSet]

/-- `posBitSet w S` and `negBitSet w S` are disjoint. -/
theorem disjoint_posBitSet_negBitSet {d : Nat} (w : WordSig d) (S : Finset (Fin d)) :
    Disjoint (posBitSet w S) (negBitSet w S) := by
  refine Finset.disjoint_left.mpr fun b hb1 hb2 => ?_
  exact Finset.disjoint_left.mp (disjoint_posIndices_negIndices w S)
    ((mem_posBitSet w S b).mp hb1) ((mem_negBitSet w S b).mp hb2)

/-- `posBitSet` distributes over `Finset.union`. -/
theorem posBitSet_union {d : Nat} (w : WordSig d) (S₁ S₂ : Finset (Fin d)) :
    posBitSet w (S₁ ∪ S₂) = posBitSet w S₁ ∪ posBitSet w S₂ := by
  ext b; simp only [mem_posBitSet, posIndices, Finset.mem_filter, Finset.mem_union]; tauto

/-- `negBitSet` distributes over `Finset.union`. -/
theorem negBitSet_union {d : Nat} (w : WordSig d) (S₁ S₂ : Finset (Fin d)) :
    negBitSet w (S₁ ∪ S₂) = negBitSet w S₁ ∪ negBitSet w S₂ := by
  ext b; simp only [mem_negBitSet, negIndices, Finset.mem_filter, Finset.mem_union]; tauto

/-- `posBitSet` preserves disjointness across disjoint index sets. -/
theorem disjoint_posBitSet_of_disjoint {d : Nat} (w : WordSig d) {S₁ S₂ : Finset (Fin d)}
    (h : Disjoint S₁ S₂) : Disjoint (posBitSet w S₁) (posBitSet w S₂) := by
  refine Finset.disjoint_left.mpr fun b hb1 hb2 => ?_
  have h1 := (Finset.mem_filter.mp ((mem_posBitSet w S₁ b).mp hb1)).1
  have h2 := (Finset.mem_filter.mp ((mem_posBitSet w S₂ b).mp hb2)).1
  exact Finset.disjoint_left.mp h h1 h2

/-- `negBitSet` preserves disjointness across disjoint index sets. -/
theorem disjoint_negBitSet_of_disjoint {d : Nat} (w : WordSig d) {S₁ S₂ : Finset (Fin d)}
    (h : Disjoint S₁ S₂) : Disjoint (negBitSet w S₁) (negBitSet w S₂) := by
  refine Finset.disjoint_left.mpr fun b hb1 hb2 => ?_
  have h1 := (Finset.mem_filter.mp ((mem_negBitSet w S₁ b).mp hb1)).1
  have h2 := (Finset.mem_filter.mp ((mem_negBitSet w S₂ b).mp hb2)).1
  exact Finset.disjoint_left.mp h h1 h2

/-- `posBitSet w S` has cardinality `2 * posWeight w S`. -/
theorem card_posBitSet {d : Nat} (w : WordSig d) (S : Finset (Fin d)) :
    (posBitSet w S).card = 2 * posWeight w S := by
  let e : ↥(posBitSet w S) ≃ (i : ↥(posIndices w S)) × Fin (2 * (w i.1).natAbs) :=
    { toFun := fun ⟨⟨i, j⟩, h⟩ => ⟨⟨i, (mem_posBitSet w S ⟨i, j⟩).mp h⟩, j⟩
      invFun := fun ⟨⟨i, hi⟩, j⟩ => ⟨⟨i, j⟩, (mem_posBitSet w S ⟨i, j⟩).mpr hi⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_fin, Finset.univ_eq_attach]
  rw [← Finset.mul_sum]
  congr 1
  exact Finset.sum_attach (posIndices w S) (fun i => (w i).natAbs)

/-- `negBitSet w S` has cardinality `2 * negWeight w S`. -/
theorem card_negBitSet {d : Nat} (w : WordSig d) (S : Finset (Fin d)) :
    (negBitSet w S).card = 2 * negWeight w S := by
  let e : ↥(negBitSet w S) ≃ (i : ↥(negIndices w S)) × Fin (2 * (w i.1).natAbs) :=
    { toFun := fun ⟨⟨i, j⟩, h⟩ => ⟨⟨i, (mem_negBitSet w S ⟨i, j⟩).mp h⟩, j⟩
      invFun := fun ⟨⟨i, hi⟩, j⟩ => ⟨⟨i, j⟩, (mem_negBitSet w S ⟨i, j⟩).mpr hi⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_fin, Finset.univ_eq_attach]
  rw [← Finset.mul_sum]
  congr 1
  exact Finset.sum_attach (negIndices w S) (fun i => (w i).natAbs)

/-- Cast equivalence on `Fin` along an equality `a = b`. -/
def finCastEquiv {a b : Nat} (h : a = b) : Fin a ≃ Fin b where
  toFun := Fin.cast h
  invFun := Fin.cast h.symm
  left_inv _ := Fin.ext rfl
  right_inv _ := Fin.ext rfl

/-- Equivalence `Bool ≃ Fin 2`. -/
def boolFin2Equiv : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun x := decide (x.val = 1)
  left_inv b := by cases b <;> decide
  right_inv x := by fin_cases x <;> decide

/-- Splitting equivalence `(Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool)`. -/
def piSuccBoolEquiv (m : Nat) : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) where
  toFun f := (f 0, fun i => f i.succ)
  invFun p := Fin.cases p.1 p.2
  left_inv _f := funext fun i => Fin.cases rfl (fun _ => rfl) i
  right_inv _p := Prod.ext rfl (funext fun _ => rfl)

/-- Recursive equivalence `(Fin m → Bool) ≃ Fin (2 ^ m)`. -/
def bitsFinEquiv : (m : Nat) → (Fin m → Bool) ≃ Fin (2 ^ m)
  | 0 => ⟨fun _ => ⟨0, by simp⟩, fun _ => finZeroElim,
      fun f => funext fun i => i.elim0,
      fun x => Fin.ext (by have := x.isLt; simp at this; omega)⟩
  | m + 1 =>
      (piSuccBoolEquiv m).trans
        ((Equiv.prodCongr boolFin2Equiv (bitsFinEquiv m)).trans
          (finProdFinEquiv.trans (finCastEquiv (by rw [Nat.pow_succ']))))

/-- Equivalence encoding `2 * |w i|` Boolean bits of coordinate `i` into `Fin (4 ^ |w i|)`. -/
def wordBitsEquiv {d : Nat} (w : WordSig d) (i : Fin d) :
    (Fin (2 * (w i).natAbs) → Bool) ≃ Fin (4 ^ (w i).natAbs) :=
  (bitsFinEquiv (2 * (w i).natAbs)).trans (finCastEquiv (by rw [pow_mul]; norm_num))

/-- Equivalence between `PosMono w S` and bit assignments `↥(posBitSet w S) → Bool`. -/
def posMonoBitEquiv {d : Nat} (w : WordSig d) (S : Finset (Fin d)) :
    PosMono w S ≃ (↥(posBitSet w S) → Bool) where
  toFun p b := (wordBitsEquiv w b.1.1).symm (p ⟨b.1.1, (mem_posBitSet w S b.1).mp b.2⟩) b.1.2
  invFun β i := wordBitsEquiv w i.1 fun j =>
    β ⟨⟨i.1, j⟩, (mem_posBitSet w S ⟨i.1, j⟩).mpr i.2⟩
  left_inv p := funext fun i => by
    change wordBitsEquiv w i.1 (fun j => (wordBitsEquiv w i.1).symm (p i) j) = p i
    exact Equiv.apply_symm_apply _ (p i)
  right_inv β := funext fun ⟨⟨i, j⟩, hb⟩ => by
    change (wordBitsEquiv w i).symm (wordBitsEquiv w i fun k =>
      β ⟨⟨i, k⟩, (mem_posBitSet w S ⟨i, k⟩).mpr ((mem_posBitSet w S ⟨i, j⟩).mp hb)⟩) j = _
    rw [Equiv.symm_apply_apply]

/-- Equivalence between `NegMono w S` and bit assignments `↥(negBitSet w S) → Bool`. -/
def negMonoBitEquiv {d : Nat} (w : WordSig d) (S : Finset (Fin d)) :
    NegMono w S ≃ (↥(negBitSet w S) → Bool) where
  toFun q b := (wordBitsEquiv w b.1.1).symm (q ⟨b.1.1, (mem_negBitSet w S b.1).mp b.2⟩) b.1.2
  invFun β i := wordBitsEquiv w i.1 fun j =>
    β ⟨⟨i.1, j⟩, (mem_negBitSet w S ⟨i.1, j⟩).mpr i.2⟩
  left_inv q := funext fun i => by
    change wordBitsEquiv w i.1 (fun j => (wordBitsEquiv w i.1).symm (q i) j) = q i
    exact Equiv.apply_symm_apply _ (q i)
  right_inv β := funext fun ⟨⟨i, j⟩, hb⟩ => by
    change (wordBitsEquiv w i).symm (wordBitsEquiv w i fun k =>
      β ⟨⟨i, k⟩, (mem_negBitSet w S ⟨i, k⟩).mpr ((mem_negBitSet w S ⟨i, j⟩).mp hb)⟩) j = _
    rw [Equiv.symm_apply_apply]

/-- Extract `PosMono w S` from an ambient bit assignment `β : WordBit w → Bool`. -/
def posFromBits {d : Nat} (w : WordSig d) (S : Finset (Fin d)) (β : WordBit w → Bool) :
    PosMono w S :=
  fun i => wordBitsEquiv w i.1 (fun j => β ⟨i.1, j⟩)

/-- Extract `NegMono w S` from an ambient bit assignment `β : WordBit w → Bool`. -/
def negFromBits {d : Nat} (w : WordSig d) (S : Finset (Fin d)) (β : WordBit w → Bool) :
    NegMono w S :=
  fun i => wordBitsEquiv w i.1 (fun j => β ⟨i.1, j⟩)

/-- Bit reading of `posFromBits`: `(posMonoBitEquiv w S (posFromBits w S β)) b = β b.1`. -/
@[simp] theorem posMonoBitEquiv_posFromBits {d : Nat} (w : WordSig d) (S : Finset (Fin d))
    (β : WordBit w → Bool) (b : ↥(posBitSet w S)) :
    posMonoBitEquiv w S (posFromBits w S β) b = β b.1 := by
  rcases b with ⟨⟨i, j⟩, hb⟩
  dsimp only [posMonoBitEquiv, Equiv.coe_fn_mk, posFromBits]
  rw [Equiv.symm_apply_apply]

/-- Bit reading of `negFromBits`: `(negMonoBitEquiv w S (negFromBits w S β)) b = β b.1`. -/
@[simp] theorem negMonoBitEquiv_negFromBits {d : Nat} (w : WordSig d) (S : Finset (Fin d))
    (β : WordBit w → Bool) (b : ↥(negBitSet w S)) :
    negMonoBitEquiv w S (negFromBits w S β) b = β b.1 := by
  rcases b with ⟨⟨i, j⟩, hb⟩
  dsimp only [negMonoBitEquiv, Equiv.coe_fn_mk, negFromBits]
  rw [Equiv.symm_apply_apply]

/-- Monomial induced by an ambient bit assignment `β : WordBit w → Bool` over block subset `S`. -/
noncomputable def bitAssignMono (F : Type) [CommSemiring F] {d : Nat} (w : WordSig d)
    (S : Finset (Fin d)) (β : WordBit w → Bool) : MvPolynomial (WordVar w) F :=
  ∏ i ∈ S, MvPolynomial.X (⟨i, wordBitsEquiv w i (fun j => β ⟨i, j⟩)⟩ : WordVar w)

/-- Injectivity of `combineWordMono w S` in both `(p, q)`. -/
theorem combineWordMono_inj {d : Nat} (w : WordSig d) (S : Finset (Fin d))
    {p₁ p₂ : PosMono w S} {q₁ q₂ : NegMono w S}
    (h : combineWordMono w S p₁ q₁ = combineWordMono w S p₂ q₂) :
    p₁ = p₂ ∧ q₁ = q₂ := by
  have hdisj := disjoint_posIndices_negIndices w S
  refine ⟨funext fun i => ?_, funext fun j => ?_⟩
  · have hpt := DFunLike.congr_fun h ⟨i.1, p₁ i⟩
    have hnin : i.1 ∉ negIndices w S := Finset.disjoint_left.mp hdisj i.2
    simp only [combineWordMono, Finsupp.add_apply, posMonoExp_apply, negMonoExp_apply,
      i.2, ↓reduceDIte, ↓reduceIte, hnin, add_zero] at hpt
    exact (by by_contra hne; simp [hne] at hpt : p₂ i = p₁ i).symm
  · have hpt := DFunLike.congr_fun h ⟨j.1, q₁ j⟩
    have hnin : j.1 ∉ posIndices w S := Finset.disjoint_right.mp hdisj j.2
    simp only [combineWordMono, Finsupp.add_apply, posMonoExp_apply, negMonoExp_apply,
      j.2, ↓reduceDIte, ↓reduceIte, hnin, zero_add] at hpt
    exact (by by_contra hne; simp [hne] at hpt : q₂ j = q₁ j).symm

/-- Monomial representation of `bitAssignMono`: equals `monomial (combineWordMono ...) 1` whenever
`w` is nonzero. -/
theorem bitAssignMono_eq_monomial {F : Type} [CommSemiring F] {d : Nat} {w : WordSig d}
    (hw : IsNonzeroWord w) (S : Finset (Fin d)) (β : WordBit w → Bool) :
    bitAssignMono F w S β =
      MvPolynomial.monomial (combineWordMono w S (posFromBits w S β) (negFromBits w S β)) (1 : F) := by
  classical
  have hpos_sum : posMonoExp w S (posFromBits w S β) =
      ∑ i ∈ posIndices w S, Finsupp.single (⟨i, wordBitsEquiv w i (fun j => β ⟨i, j⟩)⟩ : WordVar w) 1 := by
    unfold posMonoExp posFromBits
    simpa [Finset.univ_eq_attach] using
      Finset.sum_attach (posIndices w S) (fun i =>
        Finsupp.single (⟨i, wordBitsEquiv w i (fun j => β ⟨i, j⟩)⟩ : WordVar w) 1)
  have hneg_sum : negMonoExp w S (negFromBits w S β) =
      ∑ i ∈ negIndices w S, Finsupp.single (⟨i, wordBitsEquiv w i (fun j => β ⟨i, j⟩)⟩ : WordVar w) 1 := by
    unfold negMonoExp negFromBits
    simpa [Finset.univ_eq_attach] using
      Finset.sum_attach (negIndices w S) (fun i =>
        Finsupp.single (⟨i, wordBitsEquiv w i (fun j => β ⟨i, j⟩)⟩ : WordVar w) 1)
  have htot : combineWordMono w S (posFromBits w S β) (negFromBits w S β) =
      ∑ i ∈ S, Finsupp.single (⟨i, wordBitsEquiv w i (fun j => β ⟨i, j⟩)⟩ : WordVar w) 1 := by
    rw [combineWordMono, hpos_sum, hneg_sum, ← Finset.sum_union (disjoint_posIndices_negIndices w S),
      posIndices_union_negIndices hw S]
  rw [htot, MvPolynomial.monomial_sum_one]
  rfl

/-- `bitAssignMono` is set-multilinear on `S`. -/
theorem bitAssignMono_isSetMultilinearOn (F : Type) [CommSemiring F] {d : Nat} (w : WordSig d)
    (S : Finset (Fin d)) (β : WordBit w → Bool) :
    IsSetMultilinearOn w S (bitAssignMono F w S β) := by
  classical
  unfold bitAssignMono
  induction S using Finset.induction_on with
  | empty =>
      simp only [Finset.prod_empty]
      exact isSetMultilinearOn_C w (1 : F)
  | @insert a s has ih =>
      rw [Finset.prod_insert has]
      have hdisj : Disjoint ({a} : Finset (Fin d)) s := Finset.disjoint_singleton_left.mpr has
      rw [Finset.insert_eq a s]
      exact isSetMultilinearOn_mul hdisj (isSetMultilinearOn_X w a _) ih

/-- Coefficient lookup of `bitAssignMono` against `combineWordMono`. -/
theorem coeff_bitAssignMono_combine {F : Type} [CommSemiring F] {d : Nat} {w : WordSig d}
    (hw : IsNonzeroWord w) (S : Finset (Fin d)) (β : WordBit w → Bool)
    (p : PosMono w S) (q : NegMono w S) :
    (bitAssignMono F w S β).coeff (combineWordMono w S p q) =
      if posFromBits w S β = p ∧ negFromBits w S β = q then (1 : F) else 0 := by
  classical
  rw [bitAssignMono_eq_monomial hw, MvPolynomial.coeff_monomial]
  by_cases heq : combineWordMono w S (posFromBits w S β) (negFromBits w S β) = combineWordMono w S p q
  · have hpair := combineWordMono_inj w S heq
    rw [ite_eq_left heq, ite_eq_left hpair]
  · have hnot : ¬ (posFromBits w S β = p ∧ negFromBits w S β = q) := fun h =>
      heq (by rw [h.1, h.2])
    rw [ite_eq_right heq, ite_eq_right hnot]

/-- A valid bit-level pairing `(J_+, J_-, π)` over subset `S` matching the smaller side completely
onto a subset of the larger side. -/
structure WordPairing {d : Nat} (w : WordSig d) (S : Finset (Fin d)) where
  Jplus : Finset (WordBit w)
  Jminus : Finset (WordBit w)
  pi : WordBit w → WordBit w
  piInv : WordBit w → WordBit w
  hJplus_sub : Jplus ⊆ posBitSet w S
  hJminus_sub : Jminus ⊆ negBitSet w S
  hpi_mem : ∀ b ∈ Jplus, pi b ∈ Jminus
  hpiInv_mem : ∀ c ∈ Jminus, piInv c ∈ Jplus
  hpi_left : ∀ b ∈ Jplus, piInv (pi b) = b
  hpi_right : ∀ c ∈ Jminus, pi (piInv c) = c
  hheavy : Jminus = negBitSet w S ∨ Jplus = posBitSet w S

/-- Matched cardinality property of `WordPairing`: `Jplus.card = Jminus.card` and equals
`min (posBitSet w S).card (negBitSet w S).card = 2 * min (posWeight w S) (negWeight w S)`. -/
theorem WordPairing.card_eq {d : Nat} {w : WordSig d} {S : Finset (Fin d)}
    (vp : WordPairing w S) :
    vp.Jplus.card = vp.Jminus.card ∧
    vp.Jplus.card = 2 * min (posWeight w S) (negWeight w S) := by
  let e : ↥vp.Jplus ≃ ↥vp.Jminus :=
    { toFun := fun b => ⟨vp.pi b.1, vp.hpi_mem b.1 b.2⟩
      invFun := fun c => ⟨vp.piInv c.1, vp.hpiInv_mem c.1 c.2⟩
      left_inv := fun b => Subtype.ext (vp.hpi_left b.1 b.2)
      right_inv := fun c => Subtype.ext (vp.hpi_right c.1 c.2) }
  have hcard : vp.Jplus.card = vp.Jminus.card := by
    rw [← Fintype.card_coe, ← Fintype.card_coe, Fintype.card_congr e]
  have hp_le := Finset.card_le_card vp.hJplus_sub
  have hn_le := Finset.card_le_card vp.hJminus_sub
  have hmin : vp.Jplus.card = min (posBitSet w S).card (negBitSet w S).card := by
    rcases vp.hheavy with h | h
    · rw [h] at hcard
      exact le_antisymm (le_min hp_le hcard.le) (by rw [hcard]; exact min_le_right _ _)
    · rw [h] at hcard
      rw [h]
      exact le_antisymm (le_min le_rfl (hcard.symm ▸ hn_le)) (min_le_left _ _)
  refine ⟨hcard, ?_⟩
  rw [hmin, card_posBitSet, card_negBitSet]
  omega

/-- Constructive existence of a `WordPairing w S` for every `(w, S)`. -/
theorem WordPairing.exists_of_set {d : Nat} (w : WordSig d) (S : Finset (Fin d)) :
    Nonempty (WordPairing w S) := by
  classical
  let P := posBitSet w S
  let N := negBitSet w S
  let m := min P.card N.card
  obtain ⟨Jp, hJpP, hJpc⟩ := exists_subset_card P m (min_le_left _ _)
  obtain ⟨Jm, hJmN, hJmc⟩ := exists_subset_card N m (min_le_right _ _)
  have heq_card : Fintype.card ↥Jp = Fintype.card ↥Jm := by
    simp only [Fintype.card_coe, hJpc, hJmc]
  let e : ↥Jp ≃ ↥Jm := Fintype.equivOfCardEq heq_card
  let pi : WordBit w → WordBit w := fun b => if h : b ∈ Jp then (e ⟨b, h⟩).1 else b
  let piInv : WordBit w → WordBit w := fun c => if h : c ∈ Jm then (e.symm ⟨c, h⟩).1 else c
  have hheavy : Jm = N ∨ Jp = P := by
    by_cases h : P.card ≤ N.card
    · right
      have hm : Jp.card = P.card := by dsimp only [m] at hJpc; rw [hJpc, min_eq_left h]
      exact Finset.eq_of_subset_of_card_le hJpP hm.ge
    · left
      have hm : Jm.card = N.card := by
        dsimp only [m] at hJmc
        rw [hJmc, min_eq_right (Nat.le_of_not_ge h)]
      exact Finset.eq_of_subset_of_card_le hJmN hm.ge
  refine ⟨⟨Jp, Jm, pi, piInv, hJpP, hJmN, ?_, ?_, ?_, ?_, hheavy⟩⟩
  · intro b hb; simp only [pi, hb, ↓reduceDIte]; exact (e ⟨b, hb⟩).2
  · intro c hc; simp only [piInv, hc, ↓reduceDIte]; exact (e.symm ⟨c, hc⟩).2
  · intro b hb
    have hmem : (e ⟨b, hb⟩).1 ∈ Jm := (e ⟨b, hb⟩).2
    simp only [pi, piInv, hb, ↓reduceDIte, hmem, Subtype.coe_eta, Equiv.symm_apply_apply]
  · intro c hc
    have hmem : (e.symm ⟨c, hc⟩).1 ∈ Jp := (e.symm ⟨c, hc⟩).2
    simp only [pi, piInv, hc, ↓reduceDIte, hmem, Subtype.coe_eta, Equiv.apply_symm_apply]

/-- Ambient bit-assignment function induced by pairing `vp`, fixed excess assignment `τ`, and
matched assignment `φ : ↥vp.Jplus → Bool`. -/
def pairingBitVal {d : Nat} {w : WordSig d} {S : Finset (Fin d)} (vp : WordPairing w S)
    (τ : WordBit w → Bool) (φ : ↥vp.Jplus → Bool) (b : WordBit w) : Bool :=
  if hb : b ∈ vp.Jplus then φ ⟨b, hb⟩
  else if hc : b ∈ vp.Jminus then φ ⟨vp.piInv b, vp.hpiInv_mem b hc⟩
  else τ b

/-- The **Rank-Maximal Word Polynomial** `P_{(S, J_+, J_-, π, τ)}` over coefficient semiring
`F`. -/
noncomputable def rankMaxWordPoly (F : Type) [CommSemiring F] {d : Nat} (w : WordSig d)
    (S : Finset (Fin d)) (vp : WordPairing w S) (τ : WordBit w → Bool) :
    MvPolynomial (WordVar w) F :=
  ∑ φ : (↥vp.Jplus → Bool), bitAssignMono F w S (pairingBitVal vp τ φ)

/-- `rankMaxWordPoly` is set-multilinear on `S`. -/
theorem rankMaxWordPoly_isSetMultilinearOn (F : Type) [CommSemiring F] {d : Nat} (w : WordSig d)
    (S : Finset (Fin d)) (vp : WordPairing w S) (τ : WordBit w → Bool) :
    IsSetMultilinearOn w S (rankMaxWordPoly F w S vp τ) := by
  classical
  unfold rankMaxWordPoly
  have hsum : ∀ (U : Finset (↥vp.Jplus → Bool)),
      IsSetMultilinearOn w S (∑ φ ∈ U, bitAssignMono F w S (pairingBitVal vp τ φ)) := by
    intro U
    induction U using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact isSetMultilinearOn_zero w S
    | @insert x s hxs ih =>
        rw [Finset.sum_insert hxs]
        exact isSetMultilinearOn_add (bitAssignMono_isSetMultilinearOn F w S _) ih
  exact hsum Finset.univ

/-- Rank of the `α × α` identity matrix equals `Fintype.card α`. -/
private theorem matrix_rank_one (α F : Type) [Fintype α] [DecidableEq α] [Field F] :
    (1 : Matrix α α F).rank = Fintype.card α := by
  rw [Matrix.rank, Matrix.mulVecLin_one, LinearMap.range_id, finrank_top, Module.finrank_pi]

/-- Helper: injectivity of `posFromBits (pairingBitVal vp τ φ)` in `φ`. -/
private theorem posFromBits_pairingBitVal_inj {d : Nat} {w : WordSig d} {S : Finset (Fin d)}
    (vp : WordPairing w S) (τ : WordBit w → Bool) :
    Function.Injective (fun φ : ↥vp.Jplus → Bool => posFromBits w S (pairingBitVal vp τ φ)) := by
  intro φ₁ φ₂ h
  funext b
  have hbS : b.1 ∈ posBitSet w S := vp.hJplus_sub b.2
  have hbit := congrArg (fun p => posMonoBitEquiv w S p ⟨b.1, hbS⟩) h
  simp only [posMonoBitEquiv_posFromBits, pairingBitVal, b.2, ↓reduceDIte, Subtype.coe_eta] at hbit
  exact hbit

/-- Helper: injectivity of `negFromBits (pairingBitVal vp τ φ)` in `φ`. -/
private theorem negFromBits_pairingBitVal_inj {d : Nat} {w : WordSig d} {S : Finset (Fin d)}
    (vp : WordPairing w S) (τ : WordBit w → Bool) :
    Function.Injective (fun φ : ↥vp.Jplus → Bool => negFromBits w S (pairingBitVal vp τ φ)) := by
  intro φ₁ φ₂ h
  funext b
  have hc_mem : vp.pi b.1 ∈ vp.Jminus := vp.hpi_mem b.1 b.2
  have hcS : vp.pi b.1 ∈ negBitSet w S := vp.hJminus_sub hc_mem
  have hnotp : vp.pi b.1 ∉ vp.Jplus := fun hp =>
    Finset.disjoint_left.mp (disjoint_posBitSet_negBitSet w S) (vp.hJplus_sub hp) hcS
  have hbit := congrArg (fun q => negMonoBitEquiv w S q ⟨vp.pi b.1, hcS⟩) h
  simp only [negMonoBitEquiv_negFromBits, pairingBitVal, hnotp, hc_mem, ↓reduceDIte] at hbit
  have hleft : (⟨vp.piInv (vp.pi b.1), vp.hpiInv_mem _ hc_mem⟩ : ↥vp.Jplus) = b :=
    Subtype.ext (vp.hpi_left b.1 b.2)
  rwa [hleft] at hbit

/-- **Property `(P1)` (`bds22_p1_rankMaxWordPoly`):**
Over every field `F`, for any nonzero word `w`, subset `S`, and valid pairing `vp : WordPairing w S`,
`imbalPDMatrix w S (rankMaxWordPoly F w S vp τ)` has full achievable rank
`2 ^ (2 * min (posWeight w S) (negWeight w S))`, and hence relative rank
`evalImbalancedRelRank F w S (rankMaxWordPoly F w S vp τ) = (1 / 2) ^ (signedWeight w S).natAbs`. -/
theorem bds22_p1_rankMaxWordPoly (F : Type) [Field F] {d : Nat} {w : WordSig d}
    (hw : IsNonzeroWord w) (S : Finset (Fin d)) (vp : WordPairing w S) (τ : WordBit w → Bool) :
    (imbalPDMatrix w S (rankMaxWordPoly F w S vp τ)).rank =
      2 ^ (2 * min (posWeight w S) (negWeight w S)) ∧
    evalImbalancedRelRank F w S (rankMaxWordPoly F w S vp τ) =
      (1 / 2 : ℚ) ^ (signedWeight w S).natAbs := by
  classical
  let P := rankMaxWordPoly F w S vp τ
  have hrow_ub : (imbalPDMatrix w S P).rank ≤ 2 ^ (2 * posWeight w S) :=
    (matrix_rank_le_card_height _).trans_eq (card_posMono w S)
  have hcol_ub : (imbalPDMatrix w S P).rank ≤ 2 ^ (2 * negWeight w S) :=
    (Matrix.rank_le_card_width _).trans_eq (card_negMono w S)
  have hub : (imbalPDMatrix w S P).rank ≤ 2 ^ (2 * min (posWeight w S) (negWeight w S)) := by
    by_cases h : posWeight w S ≤ negWeight w S
    · rwa [min_eq_left h]
    · rwa [min_eq_right (Nat.le_of_not_ge h)]
  have hcoeff : ∀ p q, (imbalPDMatrix w S P) p q =
      ∑ φ : (↥vp.Jplus → Bool),
        if posFromBits w S (pairingBitVal vp τ φ) = p ∧
           negFromBits w S (pairingBitVal vp τ φ) = q then (1 : F) else 0 := by
    intro p q
    simp only [imbalPDMatrix, Matrix.of_apply, P, rankMaxWordPoly, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun φ _ => coeff_bitAssignMono_combine hw S (pairingBitVal vp τ φ) p q
  have hlb : 2 ^ (2 * min (posWeight w S) (negWeight w S)) ≤ (imbalPDMatrix w S P).rank := by
    rcases vp.hheavy with hJneg | hJpos
    · let φOfQ : NegMono w S → (↥vp.Jplus → Bool) := fun q b =>
        negMonoBitEquiv w S q ⟨vp.pi b.1, hJneg ▸ vp.hpi_mem b.1 b.2⟩
      let rowOf : NegMono w S → PosMono w S := fun q =>
        posFromBits w S (pairingBitVal vp τ (φOfQ q))
      have hsub : (imbalPDMatrix w S P).submatrix rowOf id =
          (1 : Matrix (NegMono w S) (NegMono w S) F) := by
        ext q₁ q₂
        simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply, hcoeff (rowOf q₁) q₂]
        have heq_neg : negFromBits w S (pairingBitVal vp τ (φOfQ q₁)) = q₁ := by
          apply (negMonoBitEquiv w S).injective
          funext ⟨c, hcS⟩
          have hcJ : c ∈ vp.Jminus := hJneg ▸ hcS
          have hnotp : c ∉ vp.Jplus := fun hp =>
            Finset.disjoint_left.mp (disjoint_posBitSet_negBitSet w S) (vp.hJplus_sub hp) hcS
          simp only [negMonoBitEquiv_negFromBits, pairingBitVal, hnotp, hcJ, ↓reduceDIte, φOfQ]
          exact congrArg (negMonoBitEquiv w S q₁) (Subtype.ext (vp.hpi_right c hcJ))
        rw [Finset.sum_eq_single (φOfQ q₁)]
        · rw [heq_neg]
          dsimp only [rowOf]
          by_cases hq : q₁ = q₂ <;> simp [hq]
        · intro φ _ hne
          rw [ite_eq_right]
          rintro ⟨hp, _⟩
          exact hne (posFromBits_pairingBitVal_inj vp τ hp)
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      have hcard_q : Fintype.card (NegMono w S) = 2 ^ (2 * negWeight w S) := card_negMono w S
      have hp_eq := vp.card_eq.2
      rw [vp.card_eq.1, hJneg, card_negBitSet] at hp_eq
      rw [← hp_eq]
      calc 2 ^ (2 * negWeight w S) = Fintype.card (NegMono w S) := hcard_q.symm
        _ = (1 : Matrix (NegMono w S) (NegMono w S) F).rank := (matrix_rank_one _ F).symm
        _ = ((imbalPDMatrix w S P).submatrix rowOf id).rank := by rw [hsub]
        _ ≤ (imbalPDMatrix w S P).rank := Matrix.rank_submatrix_le _ rowOf id
    · let φOfP : PosMono w S → (↥vp.Jplus → Bool) := fun p b =>
        posMonoBitEquiv w S p ⟨b.1, hJpos ▸ b.2⟩
      let colOf : PosMono w S → NegMono w S := fun p =>
        negFromBits w S (pairingBitVal vp τ (φOfP p))
      have hsub : (imbalPDMatrix w S P).submatrix id colOf =
          (1 : Matrix (PosMono w S) (PosMono w S) F) := by
        ext p₁ p₂
        simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply, hcoeff p₁ (colOf p₂)]
        have heq_pos : posFromBits w S (pairingBitVal vp τ (φOfP p₂)) = p₂ := by
          apply (posMonoBitEquiv w S).injective
          funext ⟨b, hbS⟩
          have hbJ : b ∈ vp.Jplus := hJpos ▸ hbS
          simp only [posMonoBitEquiv_posFromBits, pairingBitVal, hbJ, ↓reduceDIte, φOfP]
        rw [Finset.sum_eq_single (φOfP p₂)]
        · rw [heq_pos]
          dsimp only [colOf]
          by_cases hp : p₁ = p₂ <;> simp [hp, eq_comm]
        · intro φ _ hne
          rw [ite_eq_right]
          rintro ⟨_, hq⟩
          exact hne (negFromBits_pairingBitVal_inj vp τ hq)
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      have hcard_p : Fintype.card (PosMono w S) = 2 ^ (2 * posWeight w S) := card_posMono w S
      have hp_eq := vp.card_eq.2
      rw [hJpos, card_posBitSet] at hp_eq
      rw [← hp_eq]
      calc 2 ^ (2 * posWeight w S) = Fintype.card (PosMono w S) := hcard_p.symm
        _ = (1 : Matrix (PosMono w S) (PosMono w S) F).rank := (matrix_rank_one _ F).symm
        _ = ((imbalPDMatrix w S P).submatrix id colOf).rank := by rw [hsub]
        _ ≤ (imbalPDMatrix w S P).rank := Matrix.rank_submatrix_le _ id colOf
  have hrank : (imbalPDMatrix w S P).rank = 2 ^ (2 * min (posWeight w S) (negWeight w S)) :=
    le_antisymm hub hlb
  refine ⟨hrank, ?_⟩
  unfold evalImbalancedRelRank
  change ((imbalPDMatrix w S P).rank : ℚ) / (2 : ℚ) ^ totalAbsWeight w S = _
  rw [hrank]
  have htot := totalAbsWeight_eq_pos_add_neg hw S
  have hsgn := signedWeight_eq_pos_sub_neg hw S
  have hexp : 2 * min (posWeight w S) (negWeight w S) + (signedWeight w S).natAbs =
      totalAbsWeight w S := by rw [htot, hsgn]; omega
  have hpos_den : (0 : ℚ) < (2 : ℚ) ^ totalAbsWeight w S := by positivity
  rw [div_eq_iff hpos_den.ne', ← hexp, pow_add]
  push_cast
  have hmul : (1 / 2 : ℚ) ^ (signedWeight w S).natAbs * (2 : ℚ) ^ (signedWeight w S).natAbs = 1 := by
    rw [← mul_pow]; norm_num
  calc (2 : ℚ) ^ (2 * min (posWeight w S) (negWeight w S))
      = (2 : ℚ) ^ (2 * min (posWeight w S) (negWeight w S)) * 1 := (mul_one _).symm
    _ = (2 : ℚ) ^ (2 * min (posWeight w S) (negWeight w S)) *
          ((1 / 2 : ℚ) ^ (signedWeight w S).natAbs * (2 : ℚ) ^ (signedWeight w S).natAbs) := by
        rw [hmul]
    _ = (1 / 2 : ℚ) ^ (signedWeight w S).natAbs *
          ((2 : ℚ) ^ (2 * min (posWeight w S) (negWeight w S)) *
            (2 : ℚ) ^ (signedWeight w S).natAbs) := by ring


/-! ## Section 4: Multi-Weight Balanced Partition (`Lemma 14`) -/

/-- Block predicate for `Lemma 14`: `T` is nonempty with `|w T| ≤ k` and either has uniform
positive/negative sign or uses at most two opposite-sign weights `{a, -b}` (`1 ≤ a ≤ b ≤ k`, or
`{b, -a}`) with `|w T| ≤ b`. -/
def IsTwoWeightBlock {d : Nat} (w : WordSig d) (k : Nat) (T : Finset (Fin d)) : Prop :=
  T.Nonempty ∧ (signedWeight w T).natAbs ≤ k ∧
    ((∀ i ∈ T, 0 < w i) ∨ (∀ i ∈ T, w i < 0) ∨
      ∃ a b : Nat, 1 ≤ a ∧ a ≤ b ∧ b ≤ k ∧
        ((∀ i ∈ T, w i = (a : ℤ) ∨ w i = -((b : ℤ))) ∨
         (∀ i ∈ T, w i = (b : ℤ) ∨ w i = -((a : ℤ)))) ∧
        (signedWeight w T).natAbs ≤ b)

/-- Nonempty uniform-weight bin `(val, S)` used in `Lemma 14`. -/
private structure WeightBin {d : Nat} (w : WordSig d) where
  val : ℤ
  S : Finset (Fin d)
  hne : S.Nonempty
  huni : ∀ i ∈ S, w i = val

/-- Folded union of a list of `WeightBin`s. -/
private def binUnion {d : Nat} {w : WordSig d} (ls : List (WeightBin w)) : Finset (Fin d) :=
  ls.foldr (fun b acc => b.S ∪ acc) ∅

/-- Helper: integer division distributes super-additively over `List.sum`. -/
private theorem list_sum_div_le (D : Nat) (hD : 0 < D) :
    ∀ ls : List Nat, (ls.map (· / D)).sum ≤ ls.sum / D
  | [] => by simp
  | x :: xs => by
      have ih := list_sum_div_le D hD xs
      simp only [List.map_cons, List.sum_cons]
      have hmul : (x / D + (xs.map (· / D)).sum) * D ≤ x + xs.sum := by
        rw [Nat.add_mul]
        have hx : x / D * D ≤ x := Nat.div_mul_le_self x D
        have hxs : (xs.map (· / D)).sum * D ≤ xs.sum :=
          (Nat.mul_le_mul_right D ih).trans (Nat.div_mul_le_self xs.sum D)
        omega
      exact (Nat.le_div_iff_mul_le hD).mpr hmul

/-- Helper: partitioning `A : Finset ι` into nonempty chunks of weight `T.card * u ≤ k` uses at
most `1 + (2 * (A.card * u)) / (k + 1)` blocks. -/
private theorem partition_chunks_bounded {ι : Type*} [DecidableEq ι] (u k : Nat)
    (hu : 1 ≤ u) (huk : u ≤ k) (A : Finset ι) :
    ∃ parts : List (Finset ι),
      (∀ T ∈ parts, T.Nonempty ∧ T.card * u ≤ k) ∧
      parts.Pairwise Disjoint ∧
      parts.foldr (fun T acc => T ∪ acc) ∅ = A ∧
      parts.length ≤ 1 + (2 * (A.card * u)) / (k + 1) := by
  let c := k / u
  have hc_pos : 1 ≤ c := Nat.div_pos huk hu
  have hk_lt_cu : k + 1 ≤ 2 * (c * u) := by
    have h1 : k < (c + 1) * u := by simpa [Nat.mul_comm] using Nat.lt_mul_div_succ k hu
    have h2 : (c + 1) * u = c * u + u := by ring
    have h3 : u ≤ c * u := Nat.le_mul_of_pos_left u hc_pos
    omega
  induction hcard : A.card using Nat.strong_induction_on generalizing A with
  | _ n ih =>
      by_cases hn0 : n = 0
      · have hA0 : A = ∅ := Finset.card_eq_zero.mp (by omega)
        subst hA0; exact ⟨[], by simp, List.Pairwise.nil, rfl, by simp⟩
      · by_cases hnc : n ≤ c
        · have hne : A.Nonempty := Finset.card_pos.mp (by omega)
          have hwu : A.card * u ≤ k := by
            calc A.card * u ≤ c * u := Nat.mul_le_mul_right u (by omega)
              _ ≤ k := Nat.div_mul_le_self k u
          refine ⟨[A], fun T hT => ?_, List.pairwise_singleton _ _, by simp, by simp⟩
          rw [List.mem_singleton] at hT; subst hT; exact ⟨hne, hwu⟩
        · have hcn : c ≤ A.card := by omega
          obtain ⟨B, hBA, hBc⟩ := exists_subset_card A c hcn
          have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
          let rest := A \ B
          have hrc : rest.card = A.card - c := by
            dsimp only [rest]; rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hBA, hBc]
          have hlt : rest.card < n := by omega
          obtain ⟨tl, htl_m, htl_pw, htl_f, htl_len⟩ := ih rest.card hlt rest rfl
          refine ⟨B :: tl, ?_, ?_, ?_, ?_⟩
          · intro T hT
            rcases List.mem_cons.mp hT with rfl | hTtl
            · exact ⟨hBne, by rw [hBc]; exact Nat.div_mul_le_self k u⟩
            · exact htl_m T hTtl
          · refine List.pairwise_cons.mpr ⟨fun T hT => ?_, htl_pw⟩
            have hTr : T ⊆ rest := by rw [← htl_f]; exact subset_foldr_of_mem hT
            exact Finset.disjoint_left.mpr fun x hxB hxT => (Finset.mem_sdiff.mp (hTr hxT)).2 hxB
          · simp only [List.foldr_cons, htl_f]; exact Finset.union_sdiff_of_subset hBA
          · have hsplit : 2 * (A.card * u) = 2 * (rest.card * u) + 2 * (c * u) := by
              rw [hrc]; have : A.card = (A.card - c) + c := (Nat.sub_add_cancel hcn).symm
              calc 2 * (A.card * u) = 2 * (((A.card - c) + c) * u) := by rw [← this]
                _ = 2 * ((A.card - c) * u) + 2 * (c * u) := by ring
            have hadd_div : 1 + (2 * (rest.card * u)) / (k + 1) ≤
                (2 * (rest.card * u) + 2 * (c * u)) / (k + 1) := by
              have h1 : 1 + (2 * (rest.card * u)) / (k + 1) =
                  (2 * (rest.card * u) + (k + 1)) / (k + 1) := by
                rw [Nat.add_div_right _ (by omega)]; omega
              rw [h1]
              exact Nat.div_le_div_right (by omega)
            simp only [List.length_cons, ← hcard]
            rw [hsplit]
            omega

/-- Helper: disjointness between uniform-weight bins of opposite signs. -/
private theorem disjoint_of_pos_neg_bin {d : Nat} {w : WordSig d}
    {p q : WeightBin w} (hp : 0 < p.val) (hq : q.val < 0) : Disjoint p.S q.S :=
  Finset.disjoint_left.mpr fun x hxp hxq => by
    have h1 := p.huni x hxp
    have h2 := q.huni x hxq
    omega

/-- Helper: `binUnion` of a list disjoint from `A` is disjoint from `A`. -/
private theorem disjoint_binUnion_of_forall {d : Nat} {w : WordSig d}
    (A : Finset (Fin d)) (ls : List (WeightBin w)) (h : ∀ b ∈ ls, Disjoint A b.S) :
    Disjoint A (binUnion ls) := by
  induction ls with
  | nil => simp [binUnion]
  | cons b bs ih =>
      simp only [binUnion, List.foldr_cons]
      exact Finset.disjoint_union_right.mpr
        ⟨h b List.mem_cons_self, ih fun c hc => h c (List.mem_cons_of_mem _ hc)⟩

/-- Helper: `signedWeight` adds over disjoint subsets. -/
private theorem signedWeight_union_disj {d : Nat} (w : WordSig d) {A B : Finset (Fin d)}
    (h : Disjoint A B) : signedWeight w (A ∪ B) = signedWeight w A + signedWeight w B := by
  unfold signedWeight; exact Finset.sum_union h

/-- Helper: build `IsTwoWeightBlock w k (A ∪ B)` from subsets `A ⊆ p.S`, `B ⊆ q.S`. -/
private theorem twoWeight_block_mk {d k : Nat} {w : WordSig d}
    {p q : WeightBin w} (hp : 0 < p.val ∧ p.val ≤ (k : ℤ))
    (hq : -((k : ℤ)) ≤ q.val ∧ q.val < 0) {A B : Finset (Fin d)}
    (hAp : A ⊆ p.S) (hBq : B ⊆ q.S) (hne : (A ∪ B).Nonempty)
    (hsw : (signedWeight w (A ∪ B)).natAbs ≤ max p.val.natAbs q.val.natAbs) :
    IsTwoWeightBlock w k (A ∪ B) := by
  let u := p.val.natAbs
  let v := q.val.natAbs
  have hu : 1 ≤ u ∧ u ≤ k ∧ p.val = (u : ℤ) := ⟨by omega, by omega, by omega⟩
  have hv : 1 ≤ v ∧ v ≤ k ∧ q.val = -((v : ℤ)) := ⟨by omega, by omega, by omega⟩
  refine ⟨hne, by omega, Or.inr (Or.inr ?_)⟩
  by_cases huv : u ≤ v
  · refine ⟨u, v, hu.1, huv, hv.2.1, Or.inl fun i hi => ?_, by omega⟩
    rcases Finset.mem_union.mp hi with ha | hb
    · left; exact (p.huni i (hAp ha)).trans hu.2.2
    · right; exact (q.huni i (hBq hb)).trans hv.2.2
  · refine ⟨v, u, hv.1, by omega, hu.2.1, Or.inr fun i hi => ?_, by omega⟩
    rcases Finset.mem_union.mp hi with ha | hb
    · left; exact (p.huni i (hAp ha)).trans hu.2.2
    · right; exact (q.huni i (hBq hb)).trans hv.2.2

/-- Helper: single mixing step of `Lemma 14`, consuming `(p :: ps, q :: qs)` into one block `T`
and strictly shorter `(pL', nL')`. -/
private theorem lemma14_mix_one_step {d k : Nat} {w : WordSig d}
    (p q : WeightBin w) (ps qs : List (WeightBin w))
    (hpL : ∀ b ∈ p :: ps, 0 < b.val ∧ b.val ≤ (k : ℤ))
    (hnL : ∀ b ∈ q :: qs, -((k : ℤ)) ≤ b.val ∧ b.val < 0)
    (hpw_p : (p :: ps).Pairwise (fun a b => Disjoint a.S b.S))
    (hpw_n : (q :: qs).Pairwise (fun a b => Disjoint a.S b.S)) :
    ∃ (T : Finset (Fin d)) (pL' nL' : List (WeightBin w)),
      IsTwoWeightBlock w k T ∧
      pL'.length + nL'.length < (p :: ps).length + (q :: qs).length ∧
      (∀ b ∈ pL', 0 < b.val ∧ b.val ≤ (k : ℤ)) ∧
      (∀ b ∈ nL', -((k : ℤ)) ≤ b.val ∧ b.val < 0) ∧
      pL'.Pairwise (fun a b => Disjoint a.S b.S) ∧
      nL'.Pairwise (fun a b => Disjoint a.S b.S) ∧
      (∀ b ∈ pL', Disjoint T b.S) ∧
      (∀ b ∈ nL', Disjoint T b.S) ∧
      T ∪ (binUnion pL' ∪ binUnion nL') = binUnion (p :: ps) ∪ binUnion (q :: qs) := by
  let u := p.val.natAbs
  let v := q.val.natAbs
  have hp_b := hpL p List.mem_cons_self
  have hq_b := hnL q List.mem_cons_self
  have hu_pos : 1 ≤ u := by omega
  have hv_pos : 1 ≤ v := by omega
  have hp_uni : p.val = (u : ℤ) := by omega
  have hq_uni : q.val = -((v : ℤ)) := by omega
  have hp_pw := List.pairwise_cons.mp hpw_p
  have hq_pw := List.pairwise_cons.mp hpw_n
  have hsw_pos : ∀ {A : Finset (Fin d)}, A ⊆ p.S → signedWeight w A = (A.card : ℤ) * (u : ℤ) :=
    fun {A} hA => by
      unfold signedWeight
      calc ∑ i ∈ A, w i = ∑ _i ∈ A, (u : ℤ) := Finset.sum_congr rfl fun i hi =>
            (p.huni i (hA hi)).trans hp_uni
        _ = (A.card : ℤ) * (u : ℤ) := by simp
  have hsw_neg : ∀ {B : Finset (Fin d)}, B ⊆ q.S → signedWeight w B = -((B.card : ℤ) * (v : ℤ)) :=
    fun {B} hB => by
      unfold signedWeight
      calc ∑ i ∈ B, w i = ∑ _i ∈ B, -((v : ℤ)) := Finset.sum_congr rfl fun i hi =>
            (q.huni i (hB hi)).trans hq_uni
        _ = -((B.card : ℤ) * (v : ℤ)) := by simp
  by_cases hcmp : p.S.card * u ≤ q.S.card * v
  · let m := (p.S.card * u) / v
    have hm_le : m ≤ q.S.card :=
      Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self _ _).trans hcmp) hv_pos
    obtain ⟨B1, hB1q, hB1c⟩ := exists_subset_card q.S m hm_le
    let T := p.S ∪ B1
    let B2 := q.S \ B1
    have hdisj_pB1 : Disjoint p.S B1 :=
      (disjoint_of_pos_neg_bin hp_b.1 hq_b.2).mono_right hB1q
    have hsw_T : signedWeight w T = (p.S.card : ℤ) * (u : ℤ) - (m : ℤ) * (v : ℤ) := by
      rw [signedWeight_union_disj w hdisj_pB1, hsw_pos (Finset.Subset.refl _), hsw_neg hB1q,
        hB1c]; ring
    have hrem_lt : (signedWeight w T).natAbs < v := by
      have h1 : (m : ℤ) * (v : ℤ) ≤ (p.S.card : ℤ) * (u : ℤ) := by
        exact_mod_cast Nat.div_mul_le_self (p.S.card * u) v
      have h2 : (p.S.card : ℤ) * (u : ℤ) < (m : ℤ) * (v : ℤ) + (v : ℤ) := by
        have h2' : p.S.card * u < (m + 1) * v := by
          simpa [Nat.mul_comm] using Nat.lt_mul_div_succ (p.S.card * u) hv_pos
        have h2q : (p.S.card : ℤ) * (u : ℤ) < (((m : ℤ) + 1) * (v : ℤ)) := by
          exact_mod_cast h2'
        linarith
      have hlt_z : ((signedWeight w T).natAbs : ℤ) < (v : ℤ) := by
        rw [hsw_T]; omega
      exact_mod_cast hlt_z
    have hT_blk : IsTwoWeightBlock w k T :=
      twoWeight_block_mk hp_b hq_b (Finset.Subset.refl _) hB1q (p.hne.mono Finset.subset_union_left)
        (by dsimp only [u, v] at hrem_lt; exact le_max_of_le_right hrem_lt.le)
    have hdisj_T_ps : ∀ b ∈ ps, Disjoint T b.S := fun b hb =>
      Finset.disjoint_union_left.mpr
        ⟨hp_pw.1 b hb, (disjoint_of_pos_neg_bin (hpL b (List.mem_cons_of_mem _ hb)).1
          hq_b.2).symm.mono_left hB1q⟩
    have hdisj_T_qs : ∀ b ∈ qs, Disjoint T b.S := fun b hb =>
      Finset.disjoint_union_left.mpr
        ⟨disjoint_of_pos_neg_bin hp_b.1 (hnL b (List.mem_cons_of_mem _ hb)).2,
          (hq_pw.1 b hb).mono_left hB1q⟩
    by_cases hB2 : B2.Nonempty
    · let q' : WeightBin w := ⟨q.val, B2, hB2, fun i hi => q.huni i (Finset.sdiff_subset hi)⟩
      refine ⟨T, ps, q' :: qs, hT_blk, by simp,
        fun b hb => hpL b (List.mem_cons_of_mem _ hb),
        fun b hb => (List.mem_cons.mp hb).elim (fun he => he ▸ hq_b)
          (fun hb' => hnL b (List.mem_cons_of_mem _ hb')),
        hp_pw.2,
        List.pairwise_cons.mpr ⟨fun b hb => (hq_pw.1 b hb).mono_left Finset.sdiff_subset, hq_pw.2⟩,
        hdisj_T_ps,
        fun b hb => (List.mem_cons.mp hb).elim (fun he => he ▸ Finset.disjoint_union_left.mpr
          ⟨(disjoint_of_pos_neg_bin hp_b.1 hq_b.2).mono_right Finset.sdiff_subset,
            disjoint_sdiff_self_right⟩) (hdisj_T_qs b), ?_⟩
      simp only [binUnion, List.foldr_cons]
      have hB12 : B1 ∪ B2 = q.S := Finset.union_sdiff_of_subset hB1q
      change p.S ∪ B1 ∪ (binUnion ps ∪ (B2 ∪ binUnion qs)) =
        (p.S ∪ binUnion ps) ∪ (q.S ∪ binUnion qs)
      rw [← hB12]; ext x; simp only [Finset.mem_union]; tauto
    · have hB2_empty : B2 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB2
      have hB1_eq : B1 = q.S := Finset.eq_of_subset_of_card_le hB1q (by
        have hsum : B1.card + B2.card = q.S.card := by
          rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
            Finset.union_sdiff_of_subset hB1q]
        rw [hB2_empty, Finset.card_empty] at hsum; omega)
      refine ⟨T, ps, qs, hT_blk, by simp; omega,
        fun b hb => hpL b (List.mem_cons_of_mem _ hb),
        fun b hb => hnL b (List.mem_cons_of_mem _ hb),
        hp_pw.2, hq_pw.2, hdisj_T_ps, hdisj_T_qs, ?_⟩
      simp only [binUnion, List.foldr_cons]
      change p.S ∪ B1 ∪ (binUnion ps ∪ binUnion qs) = (p.S ∪ binUnion ps) ∪ (q.S ∪ binUnion qs)
      rw [hB1_eq]; ext x; simp only [Finset.mem_union]; tauto
  · have hlt : q.S.card * v < p.S.card * u := Nat.lt_of_not_ge hcmp
    let m := (q.S.card * v) / u
    have hm_lt : m < p.S.card :=
      Nat.lt_of_mul_lt_mul_right ((Nat.div_mul_le_self _ _).trans_lt hlt)
    obtain ⟨A1, hA1p, hA1c⟩ := exists_subset_card p.S m hm_lt.le
    let T := A1 ∪ q.S
    let A2 := p.S \ A1
    have hA2_ne : A2.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h0 => by
      have hsum : A1.card + A2.card = p.S.card := by
        rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
          Finset.union_sdiff_of_subset hA1p]
      rw [h0, Finset.card_empty, hA1c] at hsum; omega
    have hdisj_A1q : Disjoint A1 q.S := (disjoint_of_pos_neg_bin hp_b.1 hq_b.2).mono_left hA1p
    have hsw_T : signedWeight w T = (m : ℤ) * (u : ℤ) - (q.S.card : ℤ) * (v : ℤ) := by
      rw [signedWeight_union_disj w hdisj_A1q, hsw_pos hA1p, hsw_neg (Finset.Subset.refl _),
        hA1c]; ring
    have hrem_lt : (signedWeight w T).natAbs < u := by
      have h1 : (m : ℤ) * (u : ℤ) ≤ (q.S.card : ℤ) * (v : ℤ) := by
        exact_mod_cast Nat.div_mul_le_self (q.S.card * v) u
      have h2 : (q.S.card : ℤ) * (v : ℤ) < (m : ℤ) * (u : ℤ) + (u : ℤ) := by
        have h2' : q.S.card * v < (m + 1) * u := by
          simpa [Nat.mul_comm] using Nat.lt_mul_div_succ (q.S.card * v) hu_pos
        have h2q : (q.S.card : ℤ) * (v : ℤ) < (((m : ℤ) + 1) * (u : ℤ)) := by
          exact_mod_cast h2'
        linarith
      have hlt_z : ((signedWeight w T).natAbs : ℤ) < (u : ℤ) := by
        rw [hsw_T]; omega
      exact_mod_cast hlt_z
    have hT_blk : IsTwoWeightBlock w k T :=
      twoWeight_block_mk hp_b hq_b hA1p (Finset.Subset.refl _) (q.hne.mono Finset.subset_union_right)
        (by dsimp only [u, v] at hrem_lt; exact le_max_of_le_left hrem_lt.le)
    let p' : WeightBin w := ⟨p.val, A2, hA2_ne, fun i hi => p.huni i (Finset.sdiff_subset hi)⟩
    have hdisj_T_ps : ∀ b ∈ ps, Disjoint T b.S := fun b hb =>
      Finset.disjoint_union_left.mpr ⟨(hp_pw.1 b hb).mono_left hA1p,
        (disjoint_of_pos_neg_bin (hpL b (List.mem_cons_of_mem _ hb)).1 hq_b.2).symm⟩
    have hdisj_T_qs : ∀ b ∈ qs, Disjoint T b.S := fun b hb =>
      Finset.disjoint_union_left.mpr ⟨(disjoint_of_pos_neg_bin hp_b.1
        (hnL b (List.mem_cons_of_mem _ hb)).2).mono_left hA1p, hq_pw.1 b hb⟩
    refine ⟨T, p' :: ps, qs, hT_blk, by simp,
      fun b hb => (List.mem_cons.mp hb).elim (fun he => he ▸ hp_b)
        (fun hb' => hpL b (List.mem_cons_of_mem _ hb')),
      fun b hb => hnL b (List.mem_cons_of_mem _ hb),
      List.pairwise_cons.mpr ⟨fun b hb => (hp_pw.1 b hb).mono_left Finset.sdiff_subset, hp_pw.2⟩,
      hq_pw.2,
      fun b hb => (List.mem_cons.mp hb).elim (fun he => he ▸ Finset.disjoint_union_left.mpr
        ⟨disjoint_sdiff_self_right,
          (disjoint_of_pos_neg_bin hp_b.1 hq_b.2).symm.mono_right Finset.sdiff_subset⟩)
        (hdisj_T_ps b),
      hdisj_T_qs, ?_⟩
    simp only [binUnion, List.foldr_cons]
    have hA12 : A1 ∪ A2 = p.S := Finset.union_sdiff_of_subset hA1p
    change A1 ∪ q.S ∪ ((A2 ∪ binUnion ps) ∪ binUnion qs) =
      (p.S ∪ binUnion ps) ∪ (q.S ∪ binUnion qs)
    rw [← hA12]; ext x; simp only [Finset.mem_union]; tauto

/-- Helper: `binUnion ls = (ls.map WeightBin.S).foldr (· ∪ ·) ∅`. -/
private theorem binUnion_eq_map {d : Nat} {w : WordSig d} (ls : List (WeightBin w)) :
    binUnion ls = (ls.map WeightBin.S).foldr (· ∪ ·) ∅ := by
  induction ls with
  | nil => rfl
  | cons b bs ih => simp only [binUnion, List.foldr_cons, List.map_cons]; rw [← ih]; rfl

/-- Helper: phase 1 of `Lemma 14` mixes positive and negative uniform-weight bins into
two-weight blocks of size `≤ max |u| |v| ≤ k`, leaving only single-sign bins. -/
private theorem lemma14_mix_phase {d k : Nat} {w : WordSig d} :
    ∀ (n : Nat) (pL nL : List (WeightBin w)),
      pL.length + nL.length ≤ n →
      (∀ b ∈ pL, 0 < b.val ∧ b.val ≤ (k : ℤ)) →
      (∀ b ∈ nL, -((k : ℤ)) ≤ b.val ∧ b.val < 0) →
      pL.Pairwise (fun a b => Disjoint a.S b.S) →
      nL.Pairwise (fun a b => Disjoint a.S b.S) →
      ∃ (mix : List (Finset (Fin d))) (rem : List (WeightBin w)),
        (∀ T ∈ mix, IsTwoWeightBlock w k T) ∧
        ((∀ b ∈ rem, 0 < b.val ∧ b.val ≤ (k : ℤ)) ∨
          (∀ b ∈ rem, -((k : ℤ)) ≤ b.val ∧ b.val < 0)) ∧
        rem.Pairwise (fun a b => Disjoint a.S b.S) ∧
        mix.length + rem.length ≤ pL.length + nL.length ∧
        (mix ++ rem.map WeightBin.S).Pairwise Disjoint ∧
        mix.foldr (fun T acc => T ∪ acc) ∅ ∪ binUnion rem = binUnion pL ∪ binUnion nL := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      intro pL nL hlen hpL hnL hpw_p hpw_n
      match pL, nL with
      | [], nL =>
          refine ⟨[], nL, by simp, Or.inr hnL, hpw_n, by simp, ?_, by simp [binUnion]⟩
          exact List.pairwise_map.mpr (hpw_n.imp fun h => h)
      | p :: ps, [] =>
          refine ⟨[], p :: ps, by simp, Or.inl hpL, hpw_p, by simp, ?_, by simp [binUnion]⟩
          exact List.pairwise_map.mpr (hpw_p.imp fun h => h)
      | p :: ps, q :: qs =>
          obtain ⟨T, pL', nL', hT, hlt, hpL', hnL', hpw_p', hpw_n', hdp', hdn', heqU⟩ :=
            lemma14_mix_one_step p q ps qs hpL hnL hpw_p hpw_n
          obtain ⟨mix, rem, hmix, hrem_s, hrem_pw, hcnt, hpw_all, hunion⟩ :=
            ih (pL'.length + nL'.length) (by omega) pL' nL' le_rfl hpL' hnL' hpw_p' hpw_n'
          have hdisj_T : ∀ R ∈ mix ++ rem.map WeightBin.S, Disjoint T R := by
            intro R hR
            have hR_sub : R ⊆ binUnion pL' ∪ binUnion nL' := by
              rw [← hunion]
              rcases List.mem_append.mp hR with hR1 | hR2
              · exact (subset_foldr_of_mem hR1).trans Finset.subset_union_left
              · rw [binUnion_eq_map]
                exact (subset_foldr_of_mem hR2).trans Finset.subset_union_right
            exact (Finset.disjoint_union_right.mpr
              ⟨disjoint_binUnion_of_forall T pL' hdp',
                disjoint_binUnion_of_forall T nL' hdn'⟩).mono_right hR_sub
          refine ⟨T :: mix, rem, fun X hX => (List.mem_cons.mp hX).elim (fun he => he ▸ hT)
            (hmix X), hrem_s, hrem_pw, ?_, List.pairwise_cons.mpr ⟨hdisj_T, hpw_all⟩, ?_⟩
          · simp only [List.length_cons] at hcnt hlt ⊢; omega
          · simp only [List.foldr_cons]; rw [Finset.union_assoc, hunion, heqU]

/-- **Lemma 14 (`bds22_lemma14_multiWeight`):**
Any subset `S` on which `w` takes at most `γ` distinct nonzero weights of magnitude `≤ k` with
`|w S| ≤ k` partitions into at most `6 * γ` nonempty pairwise-disjoint blocks `{T}`, each
satisfying `IsTwoWeightBlock w k T` (uniform sign or two opposite-sign weights `{±a, ∓b}` with
`|w T| ≤ max a b ≤ k`). -/
theorem bds22_lemma14_multiWeight {d k γ : Nat} (hk : 1 ≤ k) {w : WordSig d}
    (S : Finset (Fin d)) (hbound : ∀ i ∈ S, 1 ≤ (w i).natAbs ∧ (w i).natAbs ≤ k)
    (hγ : (S.image w).card ≤ γ) (hwS : (signedWeight w S).natAbs ≤ k) :
    ∃ parts : List (Finset (Fin d)),
      parts.length ≤ 6 * γ ∧
      (∀ T ∈ parts, IsTwoWeightBlock w k T) ∧
      parts.Pairwise Disjoint ∧
      parts.foldr (fun T acc => T ∪ acc) ∅ = S := by
  classical
  by_cases hSne : S.Nonempty
  · let pv := ((S.image w).filter fun v : ℤ => 0 < v).toList
    let nv := ((S.image w).filter fun v : ℤ => v < 0).toList
    have mkBin : ∀ (vs : List ℤ), (∀ v ∈ vs, v ∈ S.image w) → vs.Nodup →
        ∃ bins : List (WeightBin w),
          bins.length = vs.length ∧
          (∀ b ∈ bins, b.val ∈ vs) ∧
          bins.Pairwise (fun a b => Disjoint a.S b.S) ∧
          binUnion bins = S.filter (fun i => w i ∈ vs) := by
      intro vs hmem hnod
      induction vs with
      | nil => exact ⟨[], rfl, by simp, List.Pairwise.nil, by simp [binUnion]⟩
      | cons v vs ih =>
          rcases List.nodup_cons.mp hnod with ⟨hv_not, hnod_tl⟩
          obtain ⟨i0, hi0, hwi0⟩ := Finset.mem_image.mp (hmem v List.mem_cons_self)
          let b0 : WeightBin w :=
            ⟨v, S.filter (fun i => w i = v), ⟨i0, Finset.mem_filter.mpr ⟨hi0, hwi0⟩⟩,
              fun _ hx => (Finset.mem_filter.mp hx).2⟩
          obtain ⟨bins, hbl, hbm, hbpw, hbu⟩ :=
            ih (fun x hx => hmem x (List.mem_cons_of_mem _ hx)) hnod_tl
          refine ⟨b0 :: bins, by simp [hbl], fun b hb => ?_, ?_, ?_⟩
          · rcases List.mem_cons.mp hb with rfl | hb'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hbm b hb')
          · refine List.pairwise_cons.mpr ⟨fun b hb => Finset.disjoint_left.mpr fun x h1 h2 => ?_, hbpw⟩
            have hw1 : w x = v := b0.huni x h1
            have hw2 : w x = b.val := b.huni x h2
            exact hv_not (hw1 ▸ hw2 ▸ hbm b hb)
          · change b0.S ∪ binUnion bins = _
            rw [hbu]
            ext x; simp only [Finset.mem_union, Finset.mem_filter, b0, List.mem_cons]
            exact ⟨fun hx => hx.elim (fun h => ⟨h.1, Or.inl h.2⟩) (fun h => ⟨h.1, Or.inr h.2⟩),
              fun ⟨hxS, hxM⟩ => hxM.elim (fun h => Or.inl ⟨hxS, h⟩) (fun h => Or.inr ⟨hxS, h⟩)⟩
    obtain ⟨pL, hpLen, hpVal, hpPw, hpU⟩ :=
      mkBin pv (fun v hv => (Finset.mem_filter.mp ((Finset.mem_toList).mp hv)).1)
        (Finset.nodup_toList _)
    obtain ⟨nL, hnLen, hnVal, hnPw, hnU⟩ :=
      mkBin nv (fun v hv => (Finset.mem_filter.mp ((Finset.mem_toList).mp hv)).1)
        (Finset.nodup_toList _)
    have hp_ok : ∀ b ∈ pL, 0 < b.val ∧ b.val ≤ (k : ℤ) := by
      intro b hb
      have hflt := Finset.mem_filter.mp ((Finset.mem_toList).mp (hpVal b hb))
      obtain ⟨i, hi, hwi⟩ := Finset.mem_image.mp hflt.1
      have hbi := hbound i hi
      rw [← hwi]; exact ⟨by rw [hwi]; exact hflt.2, by omega⟩
    have hn_ok : ∀ b ∈ nL, -((k : ℤ)) ≤ b.val ∧ b.val < 0 := by
      intro b hb
      have hflt := Finset.mem_filter.mp ((Finset.mem_toList).mp (hnVal b hb))
      obtain ⟨i, hi, hwi⟩ := Finset.mem_image.mp hflt.1
      have hbi := hbound i hi
      rw [← hwi]; exact ⟨by omega, by rw [hwi]; exact hflt.2⟩
    have hpn_card : pL.length + nL.length ≤ γ := by
      rw [hpLen, hnLen]
      simp only [pv, nv, Finset.length_toList]
      have hdisj_pn : Disjoint ((S.image w).filter fun v : ℤ => 0 < v)
          ((S.image w).filter fun v : ℤ => v < 0) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
      have hsub : (S.image w).filter (fun v : ℤ => 0 < v) ∪
          (S.image w).filter (fun v : ℤ => v < 0) ⊆ S.image w :=
        Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      calc ((S.image w).filter fun v : ℤ => 0 < v).card +
            ((S.image w).filter fun v : ℤ => v < 0).card
          = ((S.image w).filter (fun v : ℤ => 0 < v) ∪
              (S.image w).filter (fun v : ℤ => v < 0)).card := (Finset.card_union_of_disjoint hdisj_pn).symm
        _ ≤ (S.image w).card := Finset.card_le_card hsub
        _ ≤ γ := hγ
    have hSU : binUnion pL ∪ binUnion nL = S := by
      rw [hpU, hnU]
      ext i; simp only [Finset.mem_union, Finset.mem_filter, pv, nv, Finset.mem_toList]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro hi
        have hbi := hbound i hi
        have hnz : w i ≠ 0 := by omega
        rcases lt_or_gt_of_ne hnz with hneg | hpos
        · exact Or.inr ⟨hi, Finset.mem_image_of_mem w hi, hneg⟩
        · exact Or.inl ⟨hi, Finset.mem_image_of_mem w hi, hpos⟩
    obtain ⟨mix, rem, hmix, hrem_s, hrem_pw, hcnt, hpw_all, hunion⟩ :=
      lemma14_mix_phase (pL.length + nL.length) pL nL le_rfl hp_ok hn_ok hpPw hnPw
    have chopAll : ∀ (bs : List (WeightBin w)),
        (∀ b ∈ bs, 1 ≤ b.val.natAbs ∧ b.val.natAbs ≤ k ∧ (0 < b.val ∨ b.val < 0)) →
        bs.Pairwise (fun a b => Disjoint a.S b.S) →
        ∃ chunks : List (Finset (Fin d)),
          (∀ T ∈ chunks, IsTwoWeightBlock w k T) ∧
          chunks.Pairwise Disjoint ∧
          chunks.foldr (fun T acc => T ∪ acc) ∅ = binUnion bs ∧
          chunks.length ≤ bs.length +
            (2 * (bs.map fun b => b.S.card * b.val.natAbs).sum) / (k + 1) := by
      intro bs hbs hbpw
      induction bs with
      | nil => exact ⟨[], by simp, List.Pairwise.nil, by simp [binUnion], by simp⟩
      | cons b bs ih =>
          rcases List.pairwise_cons.mp hbpw with ⟨hb_disj, hbpw_tl⟩
          have hb_ok := hbs b List.mem_cons_self
          obtain ⟨ch0, hch0_m, hch0_pw, hch0_f, hch0_len⟩ :=
            partition_chunks_bounded b.val.natAbs k hb_ok.1 hb_ok.2.1 b.S
          obtain ⟨cht, hcht_m, hcht_pw, hcht_f, hcht_len⟩ :=
            ih (fun c hc => hbs c (List.mem_cons_of_mem _ hc)) hbpw_tl
          have hch0_blk : ∀ T ∈ ch0, IsTwoWeightBlock w k T := by
            intro T hT
            have hT_info := hch0_m T hT
            have hTb : T ⊆ b.S := by rw [← hch0_f]; exact subset_foldr_of_mem hT
            have hsw_abs : (signedWeight w T).natAbs = T.card * b.val.natAbs := by
              unfold signedWeight
              have hsum : ∑ i ∈ T, w i = (T.card : ℤ) * b.val := by
                calc ∑ i ∈ T, w i = ∑ _i ∈ T, b.val := Finset.sum_congr rfl fun i hi =>
                      b.huni i (hTb hi)
                  _ = (T.card : ℤ) * b.val := by simp
              rw [hsum, Int.natAbs_mul, Int.natAbs_natCast]
            refine ⟨hT_info.1, by omega, ?_⟩
            rcases hb_ok.2.2 with hpos | hneg
            · left; exact fun i hi => by rw [b.huni i (hTb hi)]; exact hpos
            · right; left; exact fun i hi => by rw [b.huni i (hTb hi)]; exact hneg
          have hdisj_cross : ∀ T ∈ ch0, ∀ U ∈ cht, Disjoint T U := by
            intro T hT U hU
            have hTb : T ⊆ b.S := by rw [← hch0_f]; exact subset_foldr_of_mem hT
            have hUb : U ⊆ binUnion bs := by rw [← hcht_f]; exact subset_foldr_of_mem hU
            exact (disjoint_binUnion_of_forall b.S bs hb_disj).mono hTb hUb
          refine ⟨ch0 ++ cht, fun T hT => (List.mem_append.mp hT).elim (hch0_blk T) (hcht_m T),
            List.pairwise_append.mpr ⟨hch0_pw, hcht_pw, hdisj_cross⟩, ?_, ?_⟩
          · rw [List.foldr_append, foldr_union_init, hch0_f, hcht_f]; rfl
          · simp only [List.length_append, List.length_cons, List.map_cons, List.sum_cons]
            have hadd_div : (2 * (b.S.card * b.val.natAbs)) / (k + 1) +
                (2 * (bs.map fun c => c.S.card * c.val.natAbs).sum) / (k + 1) ≤
                (2 * (b.S.card * b.val.natAbs +
                  (bs.map fun c => c.S.card * c.val.natAbs).sum)) / (k + 1) := by
              have hdiv2 : ([2 * (b.S.card * b.val.natAbs),
                  2 * (bs.map fun c => c.S.card * c.val.natAbs).sum].map (· / (k + 1))).sum ≤
                  [2 * (b.S.card * b.val.natAbs),
                    2 * (bs.map fun c => c.S.card * c.val.natAbs).sum].sum / (k + 1) :=
                list_sum_div_le (k + 1) (by omega) _
              simpa [mul_add] using hdiv2
            omega
    have hrem_abs_ok : ∀ b ∈ rem, 1 ≤ b.val.natAbs ∧ b.val.natAbs ≤ k ∧ (0 < b.val ∨ b.val < 0) :=
      fun b hb => hrem_s.elim (fun hp => have h := hp b hb; ⟨by omega, by omega, Or.inl h.1⟩)
        (fun hn => have h := hn b hb; ⟨by omega, by omega, Or.inr h.2⟩)
    obtain ⟨ch, hch_blk, hch_pw, hch_f, hch_len⟩ := chopAll rem hrem_abs_ok hrem_pw
    have hrem_sw : (rem.map fun b => b.S.card * b.val.natAbs).sum =
        (signedWeight w (binUnion rem)).natAbs := by
      have hsign_fn : ∀ (bs : List (WeightBin w)), bs.Pairwise (fun a b => Disjoint a.S b.S) →
          ((∀ b ∈ bs, 0 < b.val) →
            signedWeight w (binUnion bs) = Int.ofNat (bs.map fun b => b.S.card * b.val.natAbs).sum) ∧
          ((∀ b ∈ bs, b.val < 0) →
            signedWeight w (binUnion bs) = -Int.ofNat (bs.map fun b => b.S.card * b.val.natAbs).sum) := by
        intro bs hbpw
        induction bs with
        | nil => simp [binUnion, signedWeight]
        | cons b bs ih =>
            rcases List.pairwise_cons.mp hbpw with ⟨hb_d, hbpw_tl⟩
            have hdb := disjoint_binUnion_of_forall b.S bs hb_d
            have ihb := ih hbpw_tl
            have hsum_cast : Int.ofNat ((b :: bs).map fun x => x.S.card * x.val.natAbs).sum =
                Int.ofNat (b.S.card * b.val.natAbs) +
                  Int.ofNat (bs.map fun x => x.S.card * x.val.natAbs).sum := by
              simp [Int.ofNat_eq_natCast]
            rw [hsum_cast]
            constructor
            · intro hp
              change signedWeight w (b.S ∪ binUnion bs) = _
              rw [signedWeight_union_disj w hdb]
              have hbw : signedWeight w b.S = Int.ofNat (b.S.card * b.val.natAbs) := by
                unfold signedWeight
                calc ∑ i ∈ b.S, w i = ∑ _i ∈ b.S, (b.val.natAbs : ℤ) :=
                      Finset.sum_congr rfl fun i hi => by have := hp b List.mem_cons_self; rw [b.huni i hi]; omega
                  _ = Int.ofNat (b.S.card * b.val.natAbs) := by simp [Int.ofNat_eq_natCast]
              rw [hbw, ihb.1 fun c hc => hp c (List.mem_cons_of_mem _ hc)]
            · intro hn
              change signedWeight w (b.S ∪ binUnion bs) = _
              rw [signedWeight_union_disj w hdb]
              have hbw : signedWeight w b.S = -Int.ofNat (b.S.card * b.val.natAbs) := by
                unfold signedWeight
                calc ∑ i ∈ b.S, w i = ∑ _i ∈ b.S, -((b.val.natAbs : ℤ)) :=
                      Finset.sum_congr rfl fun i hi => by have := hn b List.mem_cons_self; rw [b.huni i hi]; omega
                  _ = -Int.ofNat (b.S.card * b.val.natAbs) := by simp [Int.ofNat_eq_natCast]
              rw [hbw, ihb.2 fun c hc => hn c (List.mem_cons_of_mem _ hc)]; ring
      have hfn := hsign_fn rem hrem_pw
      rcases hrem_s with hp | hn
      · rw [hfn.1 fun b hb => (hp b hb).1, Int.ofNat_eq_natCast, Int.natAbs_natCast]
      · rw [hfn.2 fun b hb => (hn b hb).2, Int.ofNat_eq_natCast, Int.natAbs_neg, Int.natAbs_natCast]
    have hdisj_mix_rem : Disjoint (mix.foldr (fun T acc => T ∪ acc) ∅) (binUnion rem) := by
      have hpw_app := List.pairwise_append.mp hpw_all
      have hall : ∀ T ∈ mix, Disjoint T (binUnion rem) := fun T hT =>
        disjoint_binUnion_of_forall T rem fun b hb =>
          hpw_app.2.2 T hT b.S (List.mem_map.mpr ⟨b, hb, rfl⟩)
      clear hpw_app hpw_all hch_len hrem_sw hSU hunion hcnt hpn_card hrem_s hrem_pw chopAll
        hch_blk hch_pw hch_f hrem_abs_ok hmix
      induction mix with
      | nil => simp
      | cons T ts iht =>
          simp only [List.foldr_cons]
          exact Finset.disjoint_union_left.mpr
            ⟨hall T List.mem_cons_self, iht fun X hX => hall X (List.mem_cons_of_mem _ hX)⟩
    have hsw_mix_rem : (signedWeight w (binUnion rem)).natAbs ≤ (mix.length + 1) * k := by
      have hsum_fold : ∀ (ls : List (Finset (Fin d))), (∀ T ∈ ls, (signedWeight w T).natAbs ≤ k) →
          ls.Pairwise Disjoint →
          (signedWeight w (ls.foldr (fun T acc => T ∪ acc) ∅)).natAbs ≤ ls.length * k := by
        intro ls hls hlpw
        induction ls with
        | nil => simp [signedWeight]
        | cons T ts iht =>
            rcases List.pairwise_cons.mp hlpw with ⟨hdT, hpw_ts⟩
            have hdisj_T := disjoint_foldr_of_forall hdT
            simp only [List.foldr_cons, List.length_cons]
            rw [signedWeight_union_disj w hdisj_T]
            have h1 := hls T List.mem_cons_self
            have h2 := iht (fun X hX => hls X (List.mem_cons_of_mem _ hX)) hpw_ts
            exact (Int.natAbs_add_le _ _).trans (by nlinarith)
      have hmix_pw := (List.pairwise_append.mp hpw_all).1
      have hmix_abs := hsum_fold mix (fun T hT => (hmix T hT).2.1) hmix_pw
      have hS_split : signedWeight w S =
          signedWeight w (mix.foldr (fun T acc => T ∪ acc) ∅) + signedWeight w (binUnion rem) := by
        rw [← hSU, ← hunion, signedWeight_union_disj w hdisj_mix_rem]
      have hrem_eq : signedWeight w (binUnion rem) =
          signedWeight w S - signedWeight w (mix.foldr (fun T acc => T ∪ acc) ∅) := by omega
      rw [hrem_eq]
      exact (Int.natAbs_sub_le _ _).trans (by nlinarith)
    have hγ_pos : 1 ≤ γ := by
      obtain ⟨i0, hi0⟩ := hSne
      have : 1 ≤ (S.image w).card := Finset.card_pos.mpr ⟨w i0, Finset.mem_image_of_mem w hi0⟩
      omega
    have hdiv_le : (2 * (rem.map fun b => b.S.card * b.val.natAbs).sum) / (k + 1) ≤
        2 * (mix.length + 1) := by
      rw [hrem_sw]
      have hlt : 2 * (signedWeight w (binUnion rem)).natAbs < (2 * (mix.length + 1) + 1) * (k + 1) := by
        nlinarith
      exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega : 0 < k + 1)).mpr hlt)
    have hcross_mc : ∀ T ∈ mix, ∀ U ∈ ch, Disjoint T U := by
      intro T hT U hU
      have hUr : U ⊆ binUnion rem := by rw [← hch_f]; exact subset_foldr_of_mem hU
      have hT_d : Disjoint T (binUnion rem) :=
        disjoint_binUnion_of_forall T rem fun b hb =>
          (List.pairwise_append.mp hpw_all).2.2 T hT b.S (List.mem_map.mpr ⟨b, hb, rfl⟩)
      exact hT_d.mono_right hUr
    refine ⟨mix ++ ch, ?_, fun T hT => (List.mem_append.mp hT).elim (hmix T) (hch_blk T),
      List.pairwise_append.mpr ⟨(List.pairwise_append.mp hpw_all).1, hch_pw, hcross_mc⟩, ?_⟩
    · simp only [List.length_append]; omega
    · rw [List.foldr_append, foldr_union_init, hch_f, hunion, hSU]
  · have hS0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
    subst hS0
    exact ⟨[], by simp, fun _ h => by simp at h, List.Pairwise.nil, rfl⟩

/-! ## Section 5: Disjoint Pairing Join `(P2)` & Word Negation -/

/-- Raw signed-weight decomposition `signedWeight w S = posWeight w S - negWeight w S` without
requiring `IsNonzeroWord w`. -/
theorem signedWeight_eq_pos_sub_neg_raw {d : Nat} (w : WordSig d) (S : Finset (Fin d)) :
    signedWeight w S = (posWeight w S : ℤ) - (negWeight w S : ℤ) := by
  have hpoint : ∀ i : Fin d,
      w i = (if 0 < w i then ((w i).natAbs : ℤ) else 0) -
        (if w i < 0 then ((w i).natAbs : ℤ) else 0) := by
    intro i; split_ifs <;> omega
  have hpos_sum : (posWeight w S : ℤ) =
      ∑ i ∈ S, (if 0 < w i then ((w i).natAbs : ℤ) else 0) := by
    unfold posWeight posIndices
    rw [Nat.cast_sum, ← Finset.sum_filter]
  have hneg_sum : (negWeight w S : ℤ) =
      ∑ i ∈ S, (if w i < 0 then ((w i).natAbs : ℤ) else 0) := by
    unfold negWeight negIndices
    rw [Nat.cast_sum, ← Finset.sum_filter]
  rw [hpos_sum, hneg_sum, ← Finset.sum_sub_distrib]
  unfold signedWeight
  exact Finset.sum_congr rfl fun i _ => hpoint i

/-- Signed weight adds over disjoint subsets. -/
theorem signedWeight_union {d : Nat} (w : WordSig d) {S₁ S₂ : Finset (Fin d)}
    (hdisj : Disjoint S₁ S₂) :
    signedWeight w (S₁ ∪ S₂) = signedWeight w S₁ + signedWeight w S₂ := by
  unfold signedWeight
  exact Finset.sum_union hdisj

/-- `posBitSet` on `∅` is empty. -/
theorem posBitSet_empty {d : Nat} (w : WordSig d) : posBitSet w ∅ = ∅ := by
  ext ⟨i, j⟩; simp [posIndices]

/-- `negBitSet` on `∅` is empty. -/
theorem negBitSet_empty {d : Nat} (w : WordSig d) : negBitSet w ∅ = ∅ := by
  ext ⟨i, j⟩; simp [negIndices]

/-- Predicate that `vp : WordPairing w S` is P-heavy (`vp.Jminus = negBitSet w S`). -/
def WordPairingIsPHeavy {d : Nat} {w : WordSig d} {S : Finset (Fin d)}
    (vp : WordPairing w S) : Prop :=
  vp.Jminus = negBitSet w S

/-- Predicate that `vp : WordPairing w S` is N-heavy (`vp.Jplus = posBitSet w S`). -/
def WordPairingIsNHeavy {d : Nat} {w : WordSig d} {S : Finset (Fin d)}
    (vp : WordPairing w S) : Prop :=
  vp.Jplus = posBitSet w S

/-- Every `WordPairing w S` satisfies `WordPairingIsPHeavy` whenever `negWeight w S ≤ posWeight w S`. -/
theorem wordPairingIsPHeavy_of_le {d : Nat} {w : WordSig d} {S : Finset (Fin d)}
    (vp : WordPairing w S) (hle : negWeight w S ≤ posWeight w S) : WordPairingIsPHeavy vp := by
  have hcard : vp.Jminus.card = (negBitSet w S).card := by
    have h1 := vp.card_eq.1
    have h2 := vp.card_eq.2
    rw [card_negBitSet]
    omega
  exact Finset.eq_of_subset_of_card_le vp.hJminus_sub hcard.ge

/-- Every `WordPairing w S` satisfies `WordPairingIsNHeavy` whenever `posWeight w S ≤ negWeight w S`. -/
theorem wordPairingIsNHeavy_of_le {d : Nat} {w : WordSig d} {S : Finset (Fin d)}
    (vp : WordPairing w S) (hle : posWeight w S ≤ negWeight w S) : WordPairingIsNHeavy vp := by
  have hcard : vp.Jplus.card = (posBitSet w S).card := by
    have h2 := vp.card_eq.2
    rw [card_posBitSet]
    omega
  exact Finset.eq_of_subset_of_card_le vp.hJplus_sub hcard.ge

/-- Transport `WordPairing` across a set equality `S₁ = S₂`. -/
def castWordPairing {d : Nat} {w : WordSig d} {S₁ S₂ : Finset (Fin d)}
    (h : S₁ = S₂) (vp : WordPairing w S₁) : WordPairing w S₂ :=
  h ▸ vp

/-- Transporting `WordPairing` across `S₁ = S₂` preserves `rankMaxWordPoly`. -/
theorem rankMaxWordPoly_castSet (F : Type) [CommSemiring F] {d : Nat} (w : WordSig d)
    {S₁ S₂ : Finset (Fin d)} (h : S₁ = S₂) (vp : WordPairing w S₁) (τ : WordBit w → Bool) :
    rankMaxWordPoly F w S₂ (castWordPairing h vp) τ = rankMaxWordPoly F w S₁ vp τ := by
  subst h; rfl

/-- Empty-subset pairing `WordPairing w ∅` (both P-heavy and N-heavy). -/
def emptyWordPairing {d : Nat} (w : WordSig d) : WordPairing w ∅ where
  Jplus := ∅
  Jminus := ∅
  pi := id
  piInv := id
  hJplus_sub := Finset.empty_subset _
  hJminus_sub := Finset.empty_subset _
  hpi_mem := fun _ h => absurd h (Finset.notMem_empty _)
  hpiInv_mem := fun _ h => absurd h (Finset.notMem_empty _)
  hpi_left := fun _ h => absurd h (Finset.notMem_empty _)
  hpi_right := fun _ h => absurd h (Finset.notMem_empty _)
  hheavy := Or.inl (negBitSet_empty w).symm

/-- `rankMaxWordPoly` on `∅` evaluates to `1`. -/
theorem rankMaxWordPoly_empty (F : Type) [CommSemiring F] {d : Nat} (w : WordSig d)
    (τ : WordBit w → Bool) :
    rankMaxWordPoly F w ∅ (emptyWordPairing w) τ = 1 := by
  classical
  unfold rankMaxWordPoly bitAssignMono
  have h0 : (emptyWordPairing w).Jplus = ∅ := rfl
  have hsub : Subsingleton (↥(emptyWordPairing w).Jplus → Bool) :=
    ⟨fun _ _ => funext fun ⟨_, hx⟩ => False.elim (by rw [h0] at hx; simp at hx)⟩
  have huniq : Unique (↥(emptyWordPairing w).Jplus → Bool) :=
    { default := fun ⟨_, hx⟩ => False.elim (by rw [h0] at hx; simp at hx)
      uniq := fun f => Subsingleton.elim f _ }
  simp

/-- `bitAssignMono` is invariant when `β₁`, `β₂` agree on all bits in `S`. -/
theorem bitAssignMono_congr (F : Type) [CommSemiring F] {d : Nat} (w : WordSig d)
    {S : Finset (Fin d)} {β₁ β₂ : WordBit w → Bool}
    (h : ∀ i ∈ S, ∀ j, β₁ ⟨i, j⟩ = β₂ ⟨i, j⟩) :
    bitAssignMono F w S β₁ = bitAssignMono F w S β₂ := by
  unfold bitAssignMono
  refine Finset.prod_congr rfl fun i hi => ?_
  exact congrArg (fun x => MvPolynomial.X (⟨i, wordBitsEquiv w i x⟩ : WordVar w))
    (funext fun j => h i hi j)

/-- `bitAssignMono` factors over disjoint union `S₁ ∪ S₂`. -/
theorem bitAssignMono_union (F : Type) [CommSemiring F] {d : Nat} (w : WordSig d)
    {S₁ S₂ : Finset (Fin d)} (hdisj : Disjoint S₁ S₂) (β : WordBit w → Bool) :
    bitAssignMono F w (S₁ ∪ S₂) β = bitAssignMono F w S₁ β * bitAssignMono F w S₂ β :=
  Finset.prod_union hdisj

/-- **Disjoint Pairing Union (`(P2)` binary step):**
Combine two same-polarity pairings on disjoint subsets `S₁`, `S₂` into a `WordPairing` on
`S₁ ∪ S₂`. -/
def combineDisjointPairings {d : Nat} {w : WordSig d} {S₁ S₂ : Finset (Fin d)}
    (hdisj : Disjoint S₁ S₂) (vp₁ : WordPairing w S₁) (vp₂ : WordPairing w S₂)
    (hsame : (WordPairingIsPHeavy vp₁ ∧ WordPairingIsPHeavy vp₂) ∨
      (WordPairingIsNHeavy vp₁ ∧ WordPairingIsNHeavy vp₂)) :
    WordPairing w (S₁ ∪ S₂) := by
  have hJp_disj : Disjoint vp₁.Jplus vp₂.Jplus :=
    (disjoint_posBitSet_of_disjoint w hdisj).mono vp₁.hJplus_sub vp₂.hJplus_sub
  have hJm_disj : Disjoint vp₁.Jminus vp₂.Jminus :=
    (disjoint_negBitSet_of_disjoint w hdisj).mono vp₁.hJminus_sub vp₂.hJminus_sub
  refine
    { Jplus := vp₁.Jplus ∪ vp₂.Jplus
      Jminus := vp₁.Jminus ∪ vp₂.Jminus
      pi := fun b => if b ∈ vp₁.Jplus then vp₁.pi b else vp₂.pi b
      piInv := fun c => if c ∈ vp₁.Jminus then vp₁.piInv c else vp₂.piInv c
      hJplus_sub := ?_
      hJminus_sub := ?_
      hpi_mem := ?_
      hpiInv_mem := ?_
      hpi_left := ?_
      hpi_right := ?_
      hheavy := ?_ }
  · rw [posBitSet_union]; exact Finset.union_subset_union vp₁.hJplus_sub vp₂.hJplus_sub
  · rw [negBitSet_union]; exact Finset.union_subset_union vp₁.hJminus_sub vp₂.hJminus_sub
  · intro b hb
    rcases Finset.mem_union.mp hb with hb1 | hb2
    · rw [ite_eq_left hb1]; exact Finset.mem_union_left _ (vp₁.hpi_mem b hb1)
    · have hnb : b ∉ vp₁.Jplus := Finset.disjoint_right.mp hJp_disj hb2
      rw [ite_eq_right hnb]; exact Finset.mem_union_right _ (vp₂.hpi_mem b hb2)
  · intro c hc
    rcases Finset.mem_union.mp hc with hc1 | hc2
    · rw [ite_eq_left hc1]; exact Finset.mem_union_left _ (vp₁.hpiInv_mem c hc1)
    · have hnc : c ∉ vp₁.Jminus := Finset.disjoint_right.mp hJm_disj hc2
      rw [ite_eq_right hnc]; exact Finset.mem_union_right _ (vp₂.hpiInv_mem c hc2)
  · intro b hb
    rcases Finset.mem_union.mp hb with hb1 | hb2
    · have hc1 : vp₁.pi b ∈ vp₁.Jminus := vp₁.hpi_mem b hb1
      rw [ite_eq_left hb1, ite_eq_left hc1, vp₁.hpi_left b hb1]
    · have hnb : b ∉ vp₁.Jplus := Finset.disjoint_right.mp hJp_disj hb2
      have hc2 : vp₂.pi b ∈ vp₂.Jminus := vp₂.hpi_mem b hb2
      have hnc : vp₂.pi b ∉ vp₁.Jminus := Finset.disjoint_right.mp hJm_disj hc2
      rw [ite_eq_right hnb, ite_eq_right hnc, vp₂.hpi_left b hb2]
  · intro c hc
    rcases Finset.mem_union.mp hc with hc1 | hc2
    · have hb1 : vp₁.piInv c ∈ vp₁.Jplus := vp₁.hpiInv_mem c hc1
      rw [ite_eq_left hc1, ite_eq_left hb1, vp₁.hpi_right c hc1]
    · have hnc : c ∉ vp₁.Jminus := Finset.disjoint_right.mp hJm_disj hc2
      have hb2 : vp₂.piInv c ∈ vp₂.Jplus := vp₂.hpiInv_mem c hc2
      have hnb : vp₂.piInv c ∉ vp₁.Jplus := Finset.disjoint_right.mp hJp_disj hb2
      rw [ite_eq_right hnc, ite_eq_right hnb, vp₂.hpi_right c hc2]
  · rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; rw [negBitSet_union, h1, h2]
    · right; rw [posBitSet_union, h1, h2]

/-- Polarity preservation for `combineDisjointPairings` (P-heavy case). -/
theorem combineDisjointPairings_isPHeavy {d : Nat} {w : WordSig d} {S₁ S₂ : Finset (Fin d)}
    (hdisj : Disjoint S₁ S₂) (vp₁ : WordPairing w S₁) (vp₂ : WordPairing w S₂)
    (h1 : WordPairingIsPHeavy vp₁) (h2 : WordPairingIsPHeavy vp₂) :
    WordPairingIsPHeavy (combineDisjointPairings hdisj vp₁ vp₂ (Or.inl ⟨h1, h2⟩)) := by
  change vp₁.Jminus ∪ vp₂.Jminus = negBitSet w (S₁ ∪ S₂)
  rw [negBitSet_union, h1, h2]

/-- Polarity preservation for `combineDisjointPairings` (N-heavy case). -/
theorem combineDisjointPairings_isNHeavy {d : Nat} {w : WordSig d} {S₁ S₂ : Finset (Fin d)}
    (hdisj : Disjoint S₁ S₂) (vp₁ : WordPairing w S₁) (vp₂ : WordPairing w S₂)
    (h1 : WordPairingIsNHeavy vp₁) (h2 : WordPairingIsNHeavy vp₂) :
    WordPairingIsNHeavy (combineDisjointPairings hdisj vp₁ vp₂ (Or.inr ⟨h1, h2⟩)) := by
  change vp₁.Jplus ∪ vp₂.Jplus = posBitSet w (S₁ ∪ S₂)
  rw [posBitSet_union, h1, h2]

/-- Read `pairingBitVal` on a matched positive bit `b ∈ vp.Jplus`. -/
theorem pairingBitVal_pos {d : Nat} {w : WordSig d} {S : Finset (Fin d)}
    {vp : WordPairing w S} {τ : WordBit w → Bool} {φ : ↥vp.Jplus → Bool} {b : WordBit w}
    (hb : b ∈ vp.Jplus) : pairingBitVal vp τ φ b = φ ⟨b, hb⟩ :=
  dite_eq_left hb

/-- Read `pairingBitVal` on a matched negative bit `b ∈ vp.Jminus`. -/
theorem pairingBitVal_neg {d : Nat} {w : WordSig d} {S : Finset (Fin d)}
    {vp : WordPairing w S} {τ : WordBit w → Bool} {φ : ↥vp.Jplus → Bool} {b : WordBit w}
    (hb : b ∉ vp.Jplus) (hc : b ∈ vp.Jminus) :
    pairingBitVal vp τ φ b = φ ⟨vp.piInv b, vp.hpiInv_mem b hc⟩ := by
  unfold pairingBitVal; rw [dite_eq_right hb, dite_eq_left hc]

/-- Read `pairingBitVal` on an unmatched ambient bit `b ∉ vp.Jplus ∪ vp.Jminus`. -/
theorem pairingBitVal_none {d : Nat} {w : WordSig d} {S : Finset (Fin d)}
    {vp : WordPairing w S} {τ : WordBit w → Bool} {φ : ↥vp.Jplus → Bool} {b : WordBit w}
    (hb : b ∉ vp.Jplus) (hc : b ∉ vp.Jminus) : pairingBitVal vp τ φ b = τ b := by
  unfold pairingBitVal; rw [dite_eq_right hb, dite_eq_right hc]

/-- Subtype congruence helper for `f : ↥s → β`. -/
theorem subtype_fun_congr {α β : Type*} {s : Finset α} (f : ↥s → β)
    {a b : α} (ha : a ∈ s) (hb : b ∈ s) (h : a = b) : f ⟨a, ha⟩ = f ⟨b, hb⟩ := by
  subst h; rfl

/-- **Property `(P2)` (Binary Product Identity):**
Combining same-polarity pairings on disjoint `S₁`, `S₂` multiplies their `rankMaxWordPoly`s for
every ambient bit assignment `τ`. -/
theorem rankMaxWordPoly_combineDisjoint (F : Type) [CommSemiring F] {d : Nat} {w : WordSig d}
    {S₁ S₂ : Finset (Fin d)} (hdisj : Disjoint S₁ S₂) (vp₁ : WordPairing w S₁)
    (vp₂ : WordPairing w S₂)
    (hsame : (WordPairingIsPHeavy vp₁ ∧ WordPairingIsPHeavy vp₂) ∨
      (WordPairingIsNHeavy vp₁ ∧ WordPairingIsNHeavy vp₂))
    (τ : WordBit w → Bool) :
    rankMaxWordPoly F w (S₁ ∪ S₂) (combineDisjointPairings hdisj vp₁ vp₂ hsame) τ =
      rankMaxWordPoly F w S₁ vp₁ τ * rankMaxWordPoly F w S₂ vp₂ τ := by
  classical
  let vp := combineDisjointPairings hdisj vp₁ vp₂ hsame
  have hJp_disj : Disjoint vp₁.Jplus vp₂.Jplus :=
    (disjoint_posBitSet_of_disjoint w hdisj).mono vp₁.hJplus_sub vp₂.hJplus_sub
  let e : (↥vp.Jplus → Bool) ≃ ((↥vp₁.Jplus → Bool) × (↥vp₂.Jplus → Bool)) :=
    { toFun := fun φ =>
        (fun b => φ ⟨b.1, Finset.mem_union_left _ b.2⟩,
         fun b => φ ⟨b.1, Finset.mem_union_right _ b.2⟩)
      invFun := fun p b =>
        if hb1 : b.1 ∈ vp₁.Jplus then p.1 ⟨b.1, hb1⟩
        else p.2 ⟨b.1, (Finset.mem_union.mp b.2).resolve_left hb1⟩
      left_inv := fun φ => by
        funext ⟨b, hb⟩
        dsimp only
        by_cases hb1 : b ∈ vp₁.Jplus
        · rw [dite_eq_left hb1]
        · rw [dite_eq_right hb1]
      right_inv := fun ⟨φ₁, φ₂⟩ => by
        ext ⟨b, hb⟩
        · dsimp only; rw [dite_eq_left hb]
        · dsimp only
          have hnb1 : b ∉ vp₁.Jplus := Finset.disjoint_right.mp hJp_disj hb
          rw [dite_eq_right hnb1] }
  unfold rankMaxWordPoly
  rw [Fintype.sum_equiv e _ (fun p => bitAssignMono F w S₁ (pairingBitVal vp₁ τ p.1) *
      bitAssignMono F w S₂ (pairingBitVal vp₂ τ p.2))]
  · rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  · intro φ
    rw [bitAssignMono_union F w hdisj]
    congr 1
    · refine bitAssignMono_congr F w fun i hi j => ?_
      have hb_not2 : ⟨i, j⟩ ∉ vp₂.Jplus := fun h2 =>
        Finset.disjoint_left.mp hdisj hi ((Finset.mem_filter.mp
          ((mem_posBitSet w S₂ ⟨i, j⟩).mp (vp₂.hJplus_sub h2))).1)
      have hc_not2 : ⟨i, j⟩ ∉ vp₂.Jminus := fun h2 =>
        Finset.disjoint_left.mp hdisj hi ((Finset.mem_filter.mp
          ((mem_negBitSet w S₂ ⟨i, j⟩).mp (vp₂.hJminus_sub h2))).1)
      by_cases hb1 : (⟨i, j⟩ : WordBit w) ∈ vp₁.Jplus
      · have hbu : (⟨i, j⟩ : WordBit w) ∈ vp.Jplus := Finset.mem_union_left _ hb1
        rw [pairingBitVal_pos hbu, pairingBitVal_pos hb1]
        rfl
      · have hnbu : (⟨i, j⟩ : WordBit w) ∉ vp.Jplus := by simp [vp, combineDisjointPairings, hb1, hb_not2]
        by_cases hc1 : (⟨i, j⟩ : WordBit w) ∈ vp₁.Jminus
        · have hcu : (⟨i, j⟩ : WordBit w) ∈ vp.Jminus := Finset.mem_union_left _ hc1
          rw [pairingBitVal_neg hnbu hcu, pairingBitVal_neg hb1 hc1]
          dsimp only [e]
          refine subtype_fun_congr φ _ _ ?_
          change (if (⟨i, j⟩ : WordBit w) ∈ vp₁.Jminus then vp₁.piInv ⟨i, j⟩ else vp₂.piInv ⟨i, j⟩) = _
          rw [ite_eq_left hc1]
        · have hncu : (⟨i, j⟩ : WordBit w) ∉ vp.Jminus := by
            simp [vp, combineDisjointPairings, hc1, hc_not2]
          rw [pairingBitVal_none hnbu hncu, pairingBitVal_none hb1 hc1]
    · refine bitAssignMono_congr F w fun i hi j => ?_
      have hb_not1 : ⟨i, j⟩ ∉ vp₁.Jplus := fun h1 =>
        Finset.disjoint_right.mp hdisj hi ((Finset.mem_filter.mp
          ((mem_posBitSet w S₁ ⟨i, j⟩).mp (vp₁.hJplus_sub h1))).1)
      have hc_not1 : ⟨i, j⟩ ∉ vp₁.Jminus := fun h1 =>
        Finset.disjoint_right.mp hdisj hi ((Finset.mem_filter.mp
          ((mem_negBitSet w S₁ ⟨i, j⟩).mp (vp₁.hJminus_sub h1))).1)
      by_cases hb2 : (⟨i, j⟩ : WordBit w) ∈ vp₂.Jplus
      · have hbu : (⟨i, j⟩ : WordBit w) ∈ vp.Jplus := Finset.mem_union_right _ hb2
        rw [pairingBitVal_pos hbu, pairingBitVal_pos hb2]
        rfl
      · have hnbu : (⟨i, j⟩ : WordBit w) ∉ vp.Jplus := by
          simp [vp, combineDisjointPairings, hb_not1, hb2]
        by_cases hc2 : (⟨i, j⟩ : WordBit w) ∈ vp₂.Jminus
        · have hcu : (⟨i, j⟩ : WordBit w) ∈ vp.Jminus := Finset.mem_union_right _ hc2
          rw [pairingBitVal_neg hnbu hcu, pairingBitVal_neg hb2 hc2]
          dsimp only [e]
          refine subtype_fun_congr φ _ _ ?_
          change (if (⟨i, j⟩ : WordBit w) ∈ vp₁.Jminus then vp₁.piInv ⟨i, j⟩ else vp₂.piInv ⟨i, j⟩) = _
          rw [ite_eq_right hc_not1]
        · have hncu : (⟨i, j⟩ : WordBit w) ∉ vp.Jminus := by
            simp [vp, combineDisjointPairings, hc_not1, hc2]
          rw [pairingBitVal_none hnbu hncu, pairingBitVal_none hb2 hc2]

/-- Word sign-negation `negateWord w i := -(w i)`. -/
def negateWord {d : Nat} (w : WordSig d) : WordSig d := fun i => -(w i)

/-- Bit bijection `WordBit w ≃ WordBit (negateWord w)`. -/
def wordBitNegEquiv {d : Nat} (w : WordSig d) : WordBit w ≃ WordBit (negateWord w) where
  toFun b := ⟨b.1, Fin.cast (by simp [negateWord]) b.2⟩
  invFun b := ⟨b.1, Fin.cast (by simp [negateWord]) b.2⟩
  left_inv b := by rcases b with ⟨i, j⟩; simp
  right_inv b := by rcases b with ⟨i, j⟩; simp

/-- Variable equivalence `WordVar w ≃ WordVar (negateWord w)`. -/
def wordVarNegEquiv {d : Nat} (w : WordSig d) : WordVar w ≃ WordVar (negateWord w) where
  toFun v := ⟨v.1, Fin.cast (by simp [negateWord]) v.2⟩
  invFun v := ⟨v.1, Fin.cast (by simp [negateWord]) v.2⟩
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun ⟨_, _⟩ => rfl

/-- Polynomial ring isomorphism `MvPolynomial (WordVar w) F ≃+* MvPolynomial (WordVar (negateWord w)) F`. -/
noncomputable def polyNegEquiv (F : Type) [CommSemiring F] {d : Nat} (w : WordSig d) :
    MvPolynomial (WordVar w) F ≃+* MvPolynomial (WordVar (negateWord w)) F :=
  MvPolynomial.renameEquiv F (wordVarNegEquiv w)

/-- Swapped pairing `WordPairing (negateWord w) S` from `WordPairing w S`. -/
def flipWordPairing {d : Nat} {w : WordSig d} {S : Finset (Fin d)}
    (vp : WordPairing w S) : WordPairing (negateWord w) S :=
  let f := wordBitNegEquiv w
  { Jplus := vp.Jminus.map f.toEmbedding
    Jminus := vp.Jplus.map f.toEmbedding
    pi := fun c => f (vp.piInv (f.symm c))
    piInv := fun b => f (vp.pi (f.symm b))
    hJplus_sub := by
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨c, hc, rfl⟩
      have hcN := Finset.mem_filter.mp ((mem_negBitSet w S c).mp (vp.hJminus_sub hc))
      refine (mem_posBitSet (negateWord w) S (f c)).mpr (Finset.mem_filter.mpr ⟨hcN.1, ?_⟩)
      change 0 < -(w c.1); omega
    hJminus_sub := by
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨b, hb, rfl⟩
      have hbP := Finset.mem_filter.mp ((mem_posBitSet w S b).mp (vp.hJplus_sub hb))
      refine (mem_negBitSet (negateWord w) S (f b)).mpr (Finset.mem_filter.mpr ⟨hbP.1, ?_⟩)
      change -(w b.1) < 0; omega
    hpi_mem := fun c hc => by
      rcases Finset.mem_map.mp hc with ⟨c0, hc0, rfl⟩
      exact Finset.mem_map.mpr ⟨vp.piInv c0, vp.hpiInv_mem c0 hc0, by simp⟩
    hpiInv_mem := fun b hb => by
      rcases Finset.mem_map.mp hb with ⟨b0, hb0, rfl⟩
      exact Finset.mem_map.mpr ⟨vp.pi b0, vp.hpi_mem b0 hb0, by simp⟩
    hpi_left := fun c hc => by
      rcases Finset.mem_map.mp hc with ⟨c0, hc0, rfl⟩
      simp [vp.hpi_right c0 hc0]
    hpi_right := fun b hb => by
      rcases Finset.mem_map.mp hb with ⟨b0, hb0, rfl⟩
      simp [vp.hpi_left b0 hb0]
    hheavy := by
      rcases vp.hheavy with h | h
      · right
        ext x
        constructor
        · intro hx
          rcases Finset.mem_map.mp hx with ⟨c, hc, rfl⟩
          have hcN := Finset.mem_filter.mp ((mem_negBitSet w S c).mp (h ▸ hc))
          refine (mem_posBitSet (negateWord w) S (f c)).mpr (Finset.mem_filter.mpr ⟨hcN.1, ?_⟩)
          change 0 < -(w c.1); omega
        · intro hx
          have hxP := Finset.mem_filter.mp ((mem_posBitSet (negateWord w) S x).mp hx)
          refine Finset.mem_map.mpr ⟨f.symm x, ?_, by simp⟩
          rw [h]
          refine (mem_negBitSet w S (f.symm x)).mpr (Finset.mem_filter.mpr ⟨hxP.1, ?_⟩)
          have : 0 < -(w x.1) := hxP.2
          change w x.1 < 0; omega
      · left
        ext x
        constructor
        · intro hx
          rcases Finset.mem_map.mp hx with ⟨b, hb, rfl⟩
          have hbP := Finset.mem_filter.mp ((mem_posBitSet w S b).mp (h ▸ hb))
          refine (mem_negBitSet (negateWord w) S (f b)).mpr (Finset.mem_filter.mpr ⟨hbP.1, ?_⟩)
          change -(w b.1) < 0; omega
        · intro hx
          have hxN := Finset.mem_filter.mp ((mem_negBitSet (negateWord w) S x).mp hx)
          refine Finset.mem_map.mpr ⟨f.symm x, ?_, by simp⟩
          rw [h]
          refine (mem_posBitSet w S (f.symm x)).mpr (Finset.mem_filter.mpr ⟨hxN.1, ?_⟩)
          have : -(w x.1) < 0 := hxN.2
          change 0 < w x.1; omega }

/-- Equivariance of `bitsFinEquiv` under `Fin` length equality. -/
private theorem bitsFinEquiv_cast :
    ∀ {n m : Nat} (h : n = m) (β : Fin n → Bool),
      Fin.cast (congrArg (2 ^ ·) h) (bitsFinEquiv n β) =
        bitsFinEquiv m (fun k => β (Fin.cast h.symm k)) := by
  intro n m h β
  subst h
  rfl

/-- Equivariance of `wordBitsEquiv` under matching block bit-counts. -/
theorem wordBitsEquiv_cast {d : Nat} {w₁ w₂ : WordSig d} (i : Fin d)
    (h : (w₁ i).natAbs = (w₂ i).natAbs) (β : Fin (2 * (w₁ i).natAbs) → Bool) :
    Fin.cast (congrArg (4 ^ ·) h) (wordBitsEquiv w₁ i β) =
      wordBitsEquiv w₂ i (fun k => β (Fin.cast (congrArg (2 * ·) h.symm) k)) := by
  have h2 : 2 * (w₁ i).natAbs = 2 * (w₂ i).natAbs := congrArg (2 * ·) h
  unfold wordBitsEquiv
  apply Fin.ext
  dsimp only [Equiv.trans_apply, finCastEquiv, Equiv.coe_fn_mk, Fin.val_cast]
  have hbc := congrArg Fin.val (bitsFinEquiv_cast h2 β)
  simpa using hbc

/-- `flipWordPairing` maps `rankMaxWordPoly` cleanly under `polyNegEquiv`. -/
theorem rankMaxWordPoly_flip (F : Type) [CommSemiring F] {d : Nat} {w : WordSig d}
    {S : Finset (Fin d)} (vp : WordPairing w S) (τ : WordBit (negateWord w) → Bool) :
    polyNegEquiv F w (rankMaxWordPoly F w S vp (fun b => τ (wordBitNegEquiv w b))) =
      rankMaxWordPoly F (negateWord w) S (flipWordPairing vp) τ := by
  classical
  let f := wordBitNegEquiv w
  let g : (↥vp.Jplus → Bool) ≃ (↥(flipWordPairing vp).Jplus → Bool) :=
    { toFun := fun φ c => φ ⟨vp.piInv (f.symm c.1), by
        rcases Finset.mem_map.mp c.2 with ⟨c0, hc0, hceq⟩
        have hsym : f.symm c.1 = c0 := by
          dsimp only [Equiv.coe_toEmbedding] at hceq
          rw [← hceq, f.symm_apply_apply]
        rw [hsym]; exact vp.hpiInv_mem c0 hc0⟩
      invFun := fun ψ b =>
        ψ ⟨f (vp.pi b.1), Finset.mem_map.mpr ⟨vp.pi b.1, vp.hpi_mem b.1 b.2, rfl⟩⟩
      left_inv := fun φ => by
        funext ⟨b, hb⟩; dsimp only
        have : vp.piInv (f.symm (f (vp.pi b))) = b := by
          rw [Equiv.symm_apply_apply]; exact vp.hpi_left b hb
        simp_rw [this]
      right_inv := fun ψ => by
        funext ⟨c, hc⟩; dsimp only
        have hc0 : f.symm c ∈ vp.Jminus := by
          rcases Finset.mem_map.mp hc with ⟨c0, hc0, hceq⟩
          dsimp only [Equiv.coe_toEmbedding] at hceq
          rw [← hceq, f.symm_apply_apply]; exact hc0
        have : f (vp.pi (vp.piInv (f.symm c))) = c := by
          rw [vp.hpi_right _ hc0, Equiv.apply_symm_apply]
        simp_rw [this] }
  have hren : ∀ p, polyNegEquiv F w p = MvPolynomial.rename (wordVarNegEquiv w) p := fun _ => rfl
  unfold rankMaxWordPoly
  rw [hren, map_sum, Fintype.sum_equiv g]
  intro φ
  unfold bitAssignMono
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [MvPolynomial.rename_X]
  congr 1
  dsimp only [wordVarNegEquiv, Equiv.coe_fn_mk]
  congr 1
  · rw [wordBitsEquiv_cast i (Int.natAbs_neg (w i)).symm]
    congr 1
    funext k
    let c : WordBit w := ⟨i, Fin.cast (congrArg (2 * ·) (Int.natAbs_neg (w i))) k⟩
    have hfc : f c = ⟨i, k⟩ := by
      dsimp only [f, wordBitNegEquiv, Equiv.coe_fn_mk, c]
      exact congrArg (Sigma.mk i) (Fin.ext rfl)
    have hf_inj : Function.Injective f := f.injective
    have hmem_Jp : ∀ {x : WordBit w}, f x ∈ (flipWordPairing vp).Jplus ↔ x ∈ vp.Jminus := by
      intro x
      simp only [flipWordPairing, Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨y, hy, heq⟩ => hf_inj heq ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
    have hmem_Jm : ∀ {x : WordBit w}, f x ∈ (flipWordPairing vp).Jminus ↔ x ∈ vp.Jplus := by
      intro x
      simp only [flipWordPairing, Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨y, hy, heq⟩ => hf_inj heq ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
    rw [show (⟨i, k⟩ : WordBit (negateWord w)) = f c from hfc.symm]
    change pairingBitVal vp (fun b => τ (wordBitNegEquiv w b)) φ c = _
    by_cases h1 : f c ∈ (flipWordPairing vp).Jplus
    · have hc_m : c ∈ vp.Jminus := hmem_Jp.mp h1
      have hc_np : c ∉ vp.Jplus := fun hp =>
        Finset.disjoint_left.mp (disjoint_posBitSet_negBitSet w S) (vp.hJplus_sub hp) (vp.hJminus_sub hc_m)
      rw [pairingBitVal_pos h1, pairingBitVal_neg hc_np hc_m]
      dsimp only [g]
      refine subtype_fun_congr φ _ _ ?_
      exact congrArg vp.piInv (f.symm_apply_apply c)
    · have hc_nm : c ∉ vp.Jminus := fun hm => h1 (hmem_Jp.mpr hm)
      by_cases h2 : f c ∈ (flipWordPairing vp).Jminus
      · have hc_p : c ∈ vp.Jplus := hmem_Jm.mp h2
        rw [pairingBitVal_neg h1 h2, pairingBitVal_pos hc_p]
        dsimp only [g]
        refine subtype_fun_congr φ _ _ ?_
        change c = vp.piInv (f.symm (f (vp.pi (f.symm (f c)))))
        rw [f.symm_apply_apply, f.symm_apply_apply, vp.hpi_left c hc_p]
      · have hc_np : c ∉ vp.Jplus := fun hp => h2 (hmem_Jm.mpr hp)
        rw [pairingBitVal_none h1 h2, pairingBitVal_none hc_np hc_nm]

end PNP.BDS22DirichletFractionalCostCore
