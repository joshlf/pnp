/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.EGOWSubadditiveRankMeasureCore
import PNP.HK71BilinearTensorRankCore

/-!
# Exterior-Algebra Koszul Flattenings, Border-Rank Semicontinuity, & the `< 2N` Ceiling

This module develops the characteristic-free algebraic core of **Koszul flattenings** (also
known as Young flattenings of exterior type) for 3-tensors over arbitrary commutative rings and
fields, following:

- **J. M. Landsberg & Giorgio Ottaviani**, *"Equations for secant varieties of Veronese and
  other varieties"*, *Annali di Matematica Pura ed Applicata* 192(4):569–606 (2013),
  `doi:10.1007/s10231-011-0238-6`,
- **J. M. Landsberg & Giorgio Ottaviani**, *"New lower bounds for the border rank of matrix
  multiplication"*, *Theory of Computing* 11:285–298 (2015),
  `doi:10.4086/toc.2015.v011a011`, and
- **Klim Efremenko, Ankit Garg, Rafael Oliveira, & Avi Wigderson**, *"Barriers for Rank
  Methods in Arithmetic Complexity"*, *ITCS 2018* (LIPIcs Vol. 94, Art. 1),
  `doi:10.4230/LIPIcs.ITCS.2018.1`.

## Relation to External Formalizations

- Credits `https://github.com/cslib-community/cslib-frontier` (`Catalecticant.lean`, which
  restricts to `[CharZero K]`, and `GeometricBorderRank.lean`, which develops 1-leg coordinate
  flattenings), `https://github.com/google-deepmind/formal-papers` (metric `eBorderRank` over
  `ℝ` and apolar/cactus Waring rank), and `https://github.com/thomasahle/matrix-multiplication`
  (`d3fece88`: `AlgebraicComplexity/Tensor/KoszulFlattening.lean` &
  `MatrixMultiplication/KoszulBorderRank.lean`, which proves `rank ⟨2, 2, 2⟩ ≥ 6` while leaving
  general-`n` `borderRank ⟨n, n, n⟩ ≥ 2n² - n` unproved). This module proves the full order-`p`
  exterior Koszul flattening theory over **every** field `K` (without `[CharZero K]`),
  establishes Zariski-closure and algebraic-curve border-rank semicontinuity, and strictly
  segregates unrefereed matrix-exponent claims such as `OpenAI2026MatrixExponentNineFourths`.

## Main Results

1. **Combinatorial Exterior Basis & Exact Rank-1 Koszul Operator (`Section 1`):**
   - `ExtIdx m p := {S : Finset (Fin m) // S.card = p}` with exact cardinality
     `Fintype.card (ExtIdx m p) = Nat.choose m p`.
   - `koszulWedgeMat R a : Matrix (ExtIdx m (p + 1)) (ExtIdx m p) R` representing exterior
     multiplication `ω ↦ a ∧ ω`.
   - `koszulWedgeMat_mul_eq_zero`: `L_a ∘ L_a = 0` over every `[CommRing R]` (including `𝔽₂`).
   - `rank_koszulWedgeMat_eq`: for every `[Field K]`, `1 ≤ m`, and nonzero `a : Fin m → K`,
     `(koszulWedgeMat K (p := p) a).rank = Nat.choose (m - 1) p` (characteristic-free!).
2. **Koszul Flattenings, Mode-1 Compression, Subadditivity, & Concrete Witnesses (`Section 2`):**
   - `koszulFlattening p T : Matrix (Fin c × ExtIdx m (p + 1)) (Fin b × ExtIdx m p) R`
     representing `T_{A'}^{\wedge p} : B^* ⊗ Λ^p A' → C ⊗ Λ^{p+1} A'`.
   - `rank_koszulFlattening_rankOne_eq`: exact rank `Nat.choose (m - 1) p` on every nonzero
     rank-1 tensor `u ⊗ v ⊗ w` over every field `K`, with computable `decide` minor witnesses
     over both `ℚ` and `ZMod 2` at `(m, p) = (3, 1) → 2`, `(4, 1) → 3`, `(5, 2) → 6`.
   - `koszulFlattening_bilinearRank_lb`: subadditivity
     `(koszulFlattening p (compressMode1 P T)).rank ≤ bilinearRank T * Nat.choose (m - 1) p`,
     and `koszulFlatteningMeasure` / `koszulFlatteningSubadditiveMeasure` instantiating
     `EGOWSubadditiveRankMeasureCore.{LinearRankMeasure, SubadditiveMeasure}`.
3. **Algebraic-Curve & Zariski Border-Rank Semicontinuity (`Section 3`):**
   - `HasCurveBorderRankLe`, `curveBorderRank`, `HasZariskiBorderRankLe`, `zariskiBorderRank`.
   - `hasCurveBorderRankLe_implies_zariski_of_isAlgClosed`: curve degenerations lie in the
     Zariski closure over every `[IsAlgClosed K]` (and every `[Infinite K]`).
   - `koszulFlattening_zariskiBorderRank_lb` and `koszulFlattening_curveBorderRank_lb`:
     Zariski and curve border-rank semicontinuity via explicit minor polynomials
     `koszulMinorPoly`.
4. **Exact `< 2N` Koszul Flattening Ceiling (`Section 4`):**
   - `koszulFlattening_general_ceiling_mul`, `koszulFlattening_strict_twoN_ceiling`, and
     `koszulFlattening_optimal_2p1_ceiling_rat`: on `(2p + 1, N, N)` compressions,
     `rank(T^{\wedge p}) / C(2p, p) ≤ ((2p + 1) / (p + 1)) * N < 2 * N`, and strictly
     `< 2 * N` for every `(m, p)` with `1 ≤ m`, `p ≤ m - 1`, `1 ≤ N`.
-/

namespace PNP.KoszulFlatteningTensorCore

open scoped BigOperators
open Matrix
open PNP.HK71BilinearTensorRankCore
open PNP.EGOWSubadditiveRankMeasureCore

/-! ## Section 1: Combinatorial Exterior Basis & Characteristic-Free Koszul Wedge Operator -/

/-- Basis index set for the `p`-th exterior power `Λ^p (K^m)`: all `p`-element subsets of
`Fin m`. -/
abbrev ExtIdx (m p : Nat) : Type :=
  {S : Finset (Fin m) // S.card = p}

/-- Exact dimension of `Λ^p (K^m)`: `Fintype.card (ExtIdx m p) = Nat.choose m p`. -/
theorem card_extIdx (m p : Nat) : Fintype.card (ExtIdx m p) = Nat.choose m p := by
  classical
  let e : ExtIdx m p ≃ {S : Finset (Fin m) // S ∈ Finset.powersetCard p (Finset.univ : Finset (Fin m))} :=
    { toFun := fun S => ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩
      invFun := fun S => ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

/-- Sign `(-1)^{|{s ∈ S | s < i}|} ∈ {1, -1}` of wedging basis vector `e_i` on the left of
`e_S` in the exterior algebra `Λ• (R^m)`. -/
def wedgeSignInt {m p : Nat} (i : Fin m) (S : ExtIdx m p) : Int :=
  if (S.1.filter (fun s => s < i)).card % 2 = 0 then 1 else -1

/-- Ring-valued sign `±1` for `wedgeSignInt`. -/
def wedgeSign (R : Type*) [CommRing R] {m p : Nat} (i : Fin m) (S : ExtIdx m p) : R :=
  (wedgeSignInt i S : R)

/-- `wedgeSignInt` is always `1` or `-1`, hence its square is `1`. -/
theorem wedgeSignInt_sq {m p : Nat} (i : Fin m) (S : ExtIdx m p) :
    wedgeSignInt i S * wedgeSignInt i S = 1 := by
  unfold wedgeSignInt
  split_ifs <;> decide

/-- Over any commutative ring `R`, `wedgeSign R i S * wedgeSign R i S = 1`. -/
theorem wedgeSign_mul_self (R : Type*) [CommRing R] {m p : Nat} (i : Fin m) (S : ExtIdx m p) :
    wedgeSign R i S * wedgeSign R i S = 1 := by
  unfold wedgeSign
  rw [← Int.cast_mul, wedgeSignInt_sq, Int.cast_one]

/-- Over any nontrivial ring `R`, `wedgeSign R i S ≠ 0`. -/
theorem wedgeSign_ne_zero (R : Type*) [CommRing R] [Nontrivial R] {m p : Nat}
    (i : Fin m) (S : ExtIdx m p) : wedgeSign R i S ≠ 0 := by
  intro h
  have h1 := wedgeSign_mul_self R i S
  rw [h, zero_mul] at h1
  exact zero_ne_one h1

/-- Matrix coefficient of `e_i ∧ e_S` on basis element `e_T` in `Λ^{p+1}(R^m)`: equals
`wedgeSign R i S` when `i ∉ S` and `insert i S = T`, and `0` otherwise. -/
def wedgeCoeff (R : Type*) [CommRing R] {m p : Nat}
    (i : Fin m) (S : ExtIdx m p) (T : ExtIdx m (p + 1)) : R :=
  if i ∉ S.1 ∧ insert i S.1 = T.1 then wedgeSign R i S else 0

/-- Exterior left-multiplication matrix `L_a : Λ^p(R^m) → Λ^{p+1}(R^m)` sending `ω ↦ a ∧ ω`
for a vector `a : Fin m → R`, valid over every commutative ring `R` without characteristic
restrictions. -/
def koszulWedgeMat (R : Type*) [CommRing R] {m p : Nat} (a : Fin m → R) :
    Matrix (ExtIdx m (p + 1)) (ExtIdx m p) R :=
  fun T S => ∑ i : Fin m, a i * wedgeCoeff R i S T

/-- Linearity of `koszulWedgeMat` in `a`: zero vector maps to zero matrix. -/
theorem koszulWedgeMat_zero (R : Type*) [CommRing R] {m p : Nat} :
    koszulWedgeMat R (m := m) (p := p) 0 = 0 := by
  ext T S
  simp [koszulWedgeMat]

/-- Linearity of `koszulWedgeMat` in `a`: addition. -/
theorem koszulWedgeMat_add (R : Type*) [CommRing R] {m p : Nat} (a b : Fin m → R) :
    koszulWedgeMat R (p := p) (a + b) =
      koszulWedgeMat R (p := p) a + koszulWedgeMat R (p := p) b := by
  ext T S
  simp only [koszulWedgeMat, Pi.add_apply, add_mul, Finset.sum_add_distrib, Matrix.add_apply]

/-- Linearity of `koszulWedgeMat` in `a`: scalar multiplication. -/
theorem koszulWedgeMat_smul (R : Type*) [CommRing R] {m p : Nat} (c : R) (a : Fin m → R) :
    koszulWedgeMat R (p := p) (c • a) = c • koszulWedgeMat R (p := p) a := by
  ext T S
  simp only [koszulWedgeMat, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply, Finset.mul_sum,
    mul_assoc]

/-- Helper: filtering `insert j S` by `(· < i)` when `j ∉ S` and `j < i` increases cardinality
by `1`. -/
private theorem card_filter_insert_lt_of_lt {m : Nat} {i j : Fin m} {S : Finset (Fin m)}
    (hj : j ∉ S) (hji : j < i) :
    ((insert j S).filter (fun s => s < i)).card = (S.filter (fun s => s < i)).card + 1 := by
  rw [Finset.filter_insert]
  simp only [hji, ↓reduceIte]
  rw [Finset.card_insert_of_notMem]
  intro hmem
  exact hj (Finset.mem_filter.mp hmem).1

/-- Helper: filtering `insert j S` by `(· < i)` when `i < j` leaves cardinality unchanged. -/
private theorem card_filter_insert_lt_of_gt {m : Nat} {i j : Fin m} {S : Finset (Fin m)}
    (hij : i < j) :
    ((insert j S).filter (fun s => s < i)).card = (S.filter (fun s => s < i)).card := by
  rw [Finset.filter_insert]
  have hnot : ¬ j < i := not_lt.mpr (le_of_lt hij)
  simp only [hnot, ↓reduceIte]

/-- Anticommutativity of exterior signs: for distinct `i ≠ j` outside `S`, inserting `j` then `i`
gives the opposite sign to inserting `i` then `j`. -/
theorem wedgeSignInt_anticomm {m p : Nat} {i j : Fin m} {S : ExtIdx m p}
    (hij : i ≠ j) (hi : i ∉ S.1) (hj : j ∉ S.1)
    (Si : ExtIdx m (p + 1)) (hSi : Si.1 = insert i S.1)
    (Sj : ExtIdx m (p + 1)) (hSj : Sj.1 = insert j S.1) :
    wedgeSignInt i Sj * wedgeSignInt j S + wedgeSignInt j Si * wedgeSignInt i S = 0 := by
  unfold wedgeSignInt
  rw [hSi, hSj]
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · rw [card_filter_insert_lt_of_gt hlt, card_filter_insert_lt_of_lt hi hlt]
    set a := (S.1.filter (fun s => s < i)).card
    set b := (S.1.filter (fun s => s < j)).card
    have hmod : (b + 1) % 2 = 0 ↔ b % 2 ≠ 0 := by omega
    by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0 <;> simp [ha, hb, hmod]
  · rw [card_filter_insert_lt_of_lt hj hgt, card_filter_insert_lt_of_gt hgt]
    set a := (S.1.filter (fun s => s < i)).card
    set b := (S.1.filter (fun s => s < j)).card
    have hmod : (a + 1) % 2 = 0 ↔ a % 2 ≠ 0 := by omega
    by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0 <;> simp [ha, hb, hmod]

/-- Helper: contracting two consecutive wedge steps `e_i ∧ (e_j ∧ e_S)` at target `U`. -/
private theorem sum_wedgeCoeff_mul_wedgeCoeff (R : Type*) [CommRing R] {m p : Nat}
    (i j : Fin m) (S : ExtIdx m p) (U : ExtIdx m (p + 2)) :
    (∑ T : ExtIdx m (p + 1), wedgeCoeff R i T U * wedgeCoeff R j S T) =
      if h : j ∉ S.1 ∧ i ∉ insert j S.1 ∧ insert i (insert j S.1) = U.1 then
        wedgeSign R i ⟨insert j S.1, by rw [Finset.card_insert_of_notMem h.1, S.2]⟩ *
          wedgeSign R j S
      else 0 := by
  split_ifs with h
  · let T₀ : ExtIdx m (p + 1) :=
      ⟨insert j S.1, by rw [Finset.card_insert_of_notMem h.1, S.2]⟩
    rw [Finset.sum_eq_single T₀]
    · simp [wedgeCoeff, T₀, h.1, h.2.1, h.2.2]
    · intro T _ hne
      simp only [wedgeCoeff]
      split_ifs with h1 h2
      · exfalso
        apply hne
        exact Subtype.ext h2.2.symm
      · simp
      · simp
      · simp
    · intro habs; exact absurd (Finset.mem_univ T₀) habs
  · apply Finset.sum_eq_zero
    intro T _
    simp only [wedgeCoeff]
    split_ifs with h1 h2
    · exfalso
      apply h
      refine ⟨h2.1, ?_, ?_⟩
      · rw [h2.2]; exact h1.1
      · rw [h2.2]; exact h1.2
    · simp
    · simp
    · simp

/-- **Koszul Complex Differential Identity (`L_a ∘ L_a = 0`):** Over **every** commutative ring
`R` (including `char(R) = 2`), exterior multiplication by any vector `a : Fin m → R` squares to
zero: `koszulWedgeMat R a * koszulWedgeMat R a = 0`. -/
theorem koszulWedgeMat_mul_eq_zero (R : Type*) [CommRing R] {m p : Nat} (a : Fin m → R) :
    koszulWedgeMat R (p := p + 1) a * koszulWedgeMat R (p := p) a = 0 := by
  ext U S
  simp only [Matrix.mul_apply, koszulWedgeMat, Matrix.zero_apply]
  have hrew :
      (∑ T : ExtIdx m (p + 1),
        (∑ i : Fin m, a i * wedgeCoeff R i T U) * (∑ j : Fin m, a j * wedgeCoeff R j S T)) =
      ∑ i : Fin m, ∑ j : Fin m,
        (a i * a j) * (∑ T : ExtIdx m (p + 1), wedgeCoeff R i T U * wedgeCoeff R j S T) := by
    calc
      (∑ T : ExtIdx m (p + 1),
          (∑ i : Fin m, a i * wedgeCoeff R i T U) * (∑ j : Fin m, a j * wedgeCoeff R j S T))
          = ∑ T : ExtIdx m (p + 1), ∑ i : Fin m, ∑ j : Fin m,
              (a i * a j) * (wedgeCoeff R i T U * wedgeCoeff R j S T) := by
            refine Finset.sum_congr rfl fun T _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            ring
      _ = ∑ i : Fin m, ∑ T : ExtIdx m (p + 1), ∑ j : Fin m,
            (a i * a j) * (wedgeCoeff R i T U * wedgeCoeff R j S T) := Finset.sum_comm
      _ = ∑ i : Fin m, ∑ j : Fin m, ∑ T : ExtIdx m (p + 1),
            (a i * a j) * (wedgeCoeff R i T U * wedgeCoeff R j S T) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i : Fin m, ∑ j : Fin m,
            (a i * a j) * (∑ T : ExtIdx m (p + 1), wedgeCoeff R i T U * wedgeCoeff R j S T) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [← Finset.mul_sum]
  rw [hrew]
  let F : Fin m → Fin m → R := fun i j =>
    (a i * a j) * (∑ T : ExtIdx m (p + 1), wedgeCoeff R i T U * wedgeCoeff R j S T)
  change ∑ i : Fin m, ∑ j : Fin m, F i j = 0
  have hdiag : ∀ i : Fin m, F i i = 0 := by
    intro i
    simp only [F, sum_wedgeCoeff_mul_wedgeCoeff]
    have hnot : ¬ (i ∉ S.1 ∧ i ∉ insert i S.1 ∧ insert i (insert i S.1) = U.1) := by
      intro h; exact h.2.1 (Finset.mem_insert_self i S.1)
    simp only [hnot, ↓reduceDIte, mul_zero]
  have hskew : ∀ i j : Fin m, i ≠ j → F i j + F j i = 0 := by
    intro i j hij
    simp only [F, sum_wedgeCoeff_mul_wedgeCoeff]
    by_cases hcond : i ∉ S.1 ∧ j ∉ S.1 ∧ insert i (insert j S.1) = U.1
    · have h1 : j ∉ S.1 ∧ i ∉ insert j S.1 ∧ insert i (insert j S.1) = U.1 := by
        refine ⟨hcond.2.1, ?_, hcond.2.2⟩
        rw [Finset.mem_insert]; push Not; exact ⟨hij, hcond.1⟩
      have h2 : i ∉ S.1 ∧ j ∉ insert i S.1 ∧ insert j (insert i S.1) = U.1 := by
        refine ⟨hcond.1, ?_, ?_⟩
        · rw [Finset.mem_insert]; push Not; exact ⟨hij.symm, hcond.2.1⟩
        · rw [Finset.insert_comm]; exact hcond.2.2
      simp only [h1, h2, not_false_eq_true, and_self, ↓reduceDIte]
      have hmul : a j * a i = a i * a j := mul_comm _ _
      rw [hmul, ← mul_add]
      have hanti := wedgeSignInt_anticomm hij hcond.1 hcond.2.1
        ⟨insert i S.1, by rw [Finset.card_insert_of_notMem hcond.1, S.2]⟩ rfl
        ⟨insert j S.1, by rw [Finset.card_insert_of_notMem hcond.2.1, S.2]⟩ rfl
      have hantiR :
          wedgeSign R i ⟨insert j S.1, by rw [Finset.card_insert_of_notMem hcond.2.1, S.2]⟩ *
            wedgeSign R j S +
          wedgeSign R j ⟨insert i S.1, by rw [Finset.card_insert_of_notMem hcond.1, S.2]⟩ *
            wedgeSign R i S = 0 := by
        simp only [wedgeSign]
        rw [← Int.cast_mul, ← Int.cast_mul, ← Int.cast_add, hanti, Int.cast_zero]
      rw [hantiR, mul_zero]
    · have hnot1 : ¬ (j ∉ S.1 ∧ i ∉ insert j S.1 ∧ insert i (insert j S.1) = U.1) := by
        intro h1; apply hcond
        refine ⟨?_, h1.1, h1.2.2⟩
        intro hi; exact h1.2.1 (Finset.mem_insert_of_mem hi)
      have hnot2 : ¬ (i ∉ S.1 ∧ j ∉ insert i S.1 ∧ insert j (insert i S.1) = U.1) := by
        intro h2; apply hcond
        refine ⟨h2.1, ?_, ?_⟩
        · intro hj; exact h2.2.1 (Finset.mem_insert_of_mem hj)
        · rw [Finset.insert_comm]; exact h2.2.2
      simp only [hnot1, hnot2, ↓reduceDIte, mul_zero, add_zero]
  have hsplit : ∀ i : Fin m, (∑ j : Fin m, F i j) =
      (∑ j ∈ Finset.univ.filter (fun j => i < j), F i j) +
      (∑ j ∈ Finset.univ.filter (fun j => j < i), F i j) := by
    intro i
    have h0 : ∑ j : Fin m, F i j = ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), F i j := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro j _ hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
      subst hj
      exact hdiag j
    rw [h0]
    have hdisj : Disjoint (Finset.univ.filter (fun j => i < j))
        (Finset.univ.filter (fun j => j < i)) := by
      rw [Finset.disjoint_filter]
      intro j _ h1 h2; exact absurd (lt_trans h1 h2) (lt_irrefl _)
    have hunion : Finset.univ.filter (fun j => j ≠ i) =
        Finset.univ.filter (fun j => i < j) ∪ Finset.univ.filter (fun j => j < i) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      exact ⟨fun h => (lt_or_gt_of_ne h).symm, fun h => h.elim ne_of_gt ne_of_lt⟩
    rw [hunion, Finset.sum_union hdisj]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  have hswap :
      (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j => j < i), F i j) =
      (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j => i < j), F j i) := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
  rw [hswap, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  exact hskew i j (ne_of_lt hj)

/-- Subset of `ExtIdx m p` consisting of `p`-subsets not containing `i₀`. -/
abbrev ExtIdxAvoiding (m p : Nat) (i₀ : Fin m) : Type :=
  {S : ExtIdx m p // i₀ ∉ S.1}

/-- Exact cardinality `Fintype.card (ExtIdxAvoiding m p i₀) = Nat.choose (m - 1) p` when `1 ≤ m`. -/
theorem card_extIdxAvoiding {m p : Nat} (i₀ : Fin m) :
    Fintype.card (ExtIdxAvoiding m p i₀) = Nat.choose (m - 1) p := by
  classical
  let univMinus : Finset (Fin m) := Finset.univ.erase i₀
  have hcardU : univMinus.card = m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
  let e : ExtIdxAvoiding m p i₀ ≃ {S : Finset (Fin m) // S ∈ Finset.powersetCard p univMinus} :=
    { toFun := fun S => ⟨S.1.1, Finset.mem_powersetCard.mpr
        ⟨fun x hx => Finset.mem_erase.mpr ⟨fun h => S.2 (h ▸ hx), Finset.mem_univ x⟩, S.1.2⟩⟩
      invFun := fun S =>
        ⟨⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩, fun h =>
          (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp S.2).1 h)).1 rfl⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, hcardU]

/-- Embedding `S ↦ insert i₀ S` from `ExtIdxAvoiding m p i₀` into `ExtIdx m (p + 1)`. -/
def insertExtIdx {m p : Nat} (i₀ : Fin m) (S : ExtIdxAvoiding m p i₀) : ExtIdx m (p + 1) :=
  ⟨insert i₀ S.1.1, by rw [Finset.card_insert_of_notMem S.2, S.1.2]⟩

/-- Helper evaluating `wedgeCoeff` when the target is `insertExtIdx i₀ S'`. -/
private theorem wedgeCoeff_insertExtIdx_eq_zero_of_ne (R : Type*) [CommRing R] {m p : Nat}
    (i₀ i : Fin m) (S' S : ExtIdxAvoiding m p i₀) (h : ¬ (i = i₀ ∧ S' = S)) :
    wedgeCoeff R i S.1 (insertExtIdx i₀ S') = 0 := by
  unfold wedgeCoeff
  split_ifs with hc
  · exfalso
    have hmem : i₀ ∈ insert i S.1.1 := by
      rw [hc.2]; exact Finset.mem_insert_self i₀ S'.1.1
    rcases Finset.mem_insert.mp hmem with hEq | hmem'
    · subst hEq
      apply h
      refine ⟨rfl, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      have h1 : (insert i₀ S.1.1).erase i₀ = (insert i₀ S'.1.1).erase i₀ :=
        congrArg (fun X => X.erase i₀) hc.2
      rw [Finset.erase_insert S.2, Finset.erase_insert S'.2] at h1
      exact h1.symm
    · exact S.2 hmem'
  · rfl

/-- The submatrix of `koszulWedgeMat R a` indexed by rows `insertExtIdx i₀ S'` and columns `S`
(both in `ExtIdxAvoiding m p i₀`) is strictly diagonal with entries `a i₀ * wedgeSign R i₀ S`. -/
theorem koszulWedgeMat_avoiding_submatrix_eq_diagonal (R : Type*) [CommRing R] {m p : Nat}
    (a : Fin m → R) (i₀ : Fin m) :
    (koszulWedgeMat R (p := p) a).submatrix (insertExtIdx i₀) Subtype.val =
      Matrix.diagonal (fun S : ExtIdxAvoiding m p i₀ => a i₀ * wedgeSign R i₀ S.1) := by
  ext S' S
  simp only [Matrix.submatrix_apply, koszulWedgeMat, Matrix.diagonal_apply]
  by_cases hEq : S' = S
  · subst hEq
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single i₀]
    · unfold wedgeCoeff
      have hc : i₀ ∉ S'.1.1 ∧ insert i₀ S'.1.1 = (insertExtIdx i₀ S').1 := ⟨S'.2, rfl⟩
      simp [hc]
    · intro i _ hne
      rw [wedgeCoeff_insertExtIdx_eq_zero_of_ne R i₀ i S' S' (fun h => hne h.1), mul_zero]
    · intro habs; exact absurd (Finset.mem_univ i₀) habs
  · simp only [hEq, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro i _
    rw [wedgeCoeff_insertExtIdx_eq_zero_of_ne R i₀ i S' S (fun h => hEq h.2), mul_zero]

/-- Characteristic-free lower bound: for any nonzero vector `a : Fin m → K` over any field `K`,
`Nat.choose (m - 1) p ≤ (koszulWedgeMat K (p := p) a).rank`. -/
theorem rank_koszulWedgeMat_ge {K : Type*} [Field K] {m p : Nat} {a : Fin m → K}
    (ha : a ≠ 0) : Nat.choose (m - 1) p ≤ (koszulWedgeMat K (p := p) a).rank := by
  classical
  have hex : ∃ i₀ : Fin m, a i₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact ha (funext h)
  obtain ⟨i₀, hi₀⟩ := hex
  have hsub := Matrix.rank_submatrix_le (koszulWedgeMat K (p := p) a) (insertExtIdx i₀)
    (Subtype.val : ExtIdxAvoiding m p i₀ → ExtIdx m p)
  rw [koszulWedgeMat_avoiding_submatrix_eq_diagonal K a i₀] at hsub
  have hdet : (Matrix.diagonal (fun S : ExtIdxAvoiding m p i₀ => a i₀ * wedgeSign K i₀ S.1)).det ≠
      0 := by
    rw [Matrix.det_diagonal]
    refine Finset.prod_ne_zero_iff.mpr fun S _ => ?_
    exact mul_ne_zero hi₀ (wedgeSign_ne_zero K i₀ S.1)
  have hfull := Matrix.rank_of_det_ne_zero hdet
  rw [hfull, card_extIdxAvoiding i₀] at hsub
  exact hsub

/-- Characteristic-free upper bound: for EVERY vector `a : Fin m → K` over any field `K` (and
every `m ≥ 1`), `(koszulWedgeMat K (p := p) a).rank ≤ Nat.choose (m - 1) p`. -/
theorem rank_koszulWedgeMat_le {K : Type*} [Field K] {m p : Nat} (_hm : 1 ≤ m) (a : Fin m → K) :
    (koszulWedgeMat K (p := p) a).rank ≤ Nat.choose (m - 1) p := by
  classical
  by_cases ha : a = 0
  · subst ha
    rw [koszulWedgeMat_zero, Matrix.rank_zero]
    exact Nat.zero_le _
  · have hex : ∃ i₀ : Fin m, a i₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact ha (funext h)
    obtain ⟨i₀, hi₀⟩ := hex
    let M := koszulWedgeMat K (p := p) a
    let colSub : Submodule K (ExtIdx m (p + 1) → K) :=
      Submodule.span K (Set.range (fun S : ExtIdxAvoiding m p i₀ => fun T => M T S.1))
    have hle_range : LinearMap.range M.mulVecLin ≤ colSub := by
      rintro y ⟨x, rfl⟩
      have hvec : M.mulVecLin x = ∑ S : ExtIdx m p, x S • (fun T => M T S) := by
        ext T
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, mul_comm]
      rw [hvec]
      refine Submodule.sum_mem _ fun S _ => Submodule.smul_mem _ _ ?_
      by_cases hmem : i₀ ∈ S.1
      · cases p with
        | zero =>
            have hempty := Finset.card_eq_zero.mp S.2
            rw [hempty] at hmem
            exact absurd hmem (Finset.notMem_empty i₀)
        | succ q =>
            let S₀ : ExtIdx m q := ⟨S.1.erase i₀, by
              have hc := Finset.card_erase_of_mem hmem
              omega⟩
            have hmul0 : (koszulWedgeMat K (p := q + 1) a * koszulWedgeMat K (p := q) a) = 0 :=
              koszulWedgeMat_mul_eq_zero K a
            have hrel : ∀ T : ExtIdx m (q + 2),
                ∑ R : ExtIdx m (q + 1), M T R * koszulWedgeMat K (p := q) a R S₀ = 0 := by
              intro T
              have h0 := congrFun (congrFun hmul0 T) S₀
              simpa [Matrix.mul_apply, M] using h0
            have hcoeffS : koszulWedgeMat K (p := q) a S S₀ = a i₀ * wedgeSign K i₀ S₀ := by
              simp only [koszulWedgeMat]
              rw [Finset.sum_eq_single i₀]
              · unfold wedgeCoeff
                have hc : i₀ ∉ S₀.1 ∧ insert i₀ S₀.1 = S.1 :=
                  ⟨Finset.notMem_erase i₀ S.1, Finset.insert_erase hmem⟩
                simp [hc]
              · intro j _ hne
                unfold wedgeCoeff
                have hnot : ¬ (j ∉ S₀.1 ∧ insert j S₀.1 = S.1) := by
                  intro h
                  have hmem2 : i₀ ∈ insert j S₀.1 := by rw [h.2]; exact hmem
                  rcases Finset.mem_insert.mp hmem2 with rfl | hmem3
                  · exact hne rfl
                  · exact Finset.notMem_erase i₀ S.1 hmem3
                simp only [hnot, ↓reduceIte, mul_zero]
              · intro habs; exact absurd (Finset.mem_univ i₀) habs
            have hcoeffS_ne : koszulWedgeMat K (p := q) a S S₀ ≠ 0 := by
              rw [hcoeffS]
              exact mul_ne_zero hi₀ (wedgeSign_ne_zero K i₀ S₀)
            have hother_avoids : ∀ R : ExtIdx m (q + 1), R ≠ S →
                koszulWedgeMat K (p := q) a R S₀ ≠ 0 → i₀ ∉ R.1 := by
              intro R hne hnz
              simp only [koszulWedgeMat] at hnz
              obtain ⟨j, _, hjnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
              unfold wedgeCoeff at hjnz
              by_cases hc : j ∉ S₀.1 ∧ insert j S₀.1 = R.1
              · have hji : j ≠ i₀ := by
                  intro hEq; subst hEq
                  apply hne
                  apply Subtype.ext
                  rw [← hc.2]
                  exact Finset.insert_erase hmem
                rw [← hc.2, Finset.mem_insert]
                push Not
                exact ⟨hji.symm, Finset.notMem_erase i₀ S.1⟩
              · simp only [hc, ↓reduceIte, mul_zero] at hjnz
                exact absurd rfl hjnz
            have hcolEq : (fun T => M T S) =
                (-(koszulWedgeMat K (p := q) a S S₀)⁻¹) •
                  ∑ R ∈ Finset.univ.erase S,
                    koszulWedgeMat K (p := q) a R S₀ • (fun T => M T R) := by
              ext T
              have hT := hrel T
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ S)] at hT
              have hT' : M T S * koszulWedgeMat K (p := q) a S S₀ =
                  -(∑ R ∈ Finset.univ.erase S, M T R * koszulWedgeMat K (p := q) a R S₀) :=
                eq_neg_of_add_eq_zero_left hT
              simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
              have hswap :
                  (∑ R ∈ Finset.univ.erase S, koszulWedgeMat K (p := q) a R S₀ * M T R) =
                  ∑ R ∈ Finset.univ.erase S, M T R * koszulWedgeMat K (p := q) a R S₀ :=
                Finset.sum_congr rfl fun R _ => mul_comm _ _
              rw [hswap, neg_mul, ← mul_neg, ← hT', mul_comm (M T S), ← mul_assoc,
                inv_mul_cancel₀ hcoeffS_ne, one_mul]
            rw [hcolEq]
            refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun R hR => ?_)
            by_cases hnz : koszulWedgeMat K (p := q) a R S₀ = 0
            · rw [hnz, zero_smul]; exact Submodule.zero_mem _
            · refine Submodule.smul_mem _ _ ?_
              have hav := hother_avoids R (Finset.ne_of_mem_erase hR) hnz
              exact Submodule.subset_span ⟨⟨R, hav⟩, rfl⟩
      · exact Submodule.subset_span ⟨⟨S, hmem⟩, rfl⟩
    have hfin : Module.finrank K colSub ≤ Fintype.card (ExtIdxAvoiding m p i₀) := by
      have h1 := finrank_span_le_card (R := K)
        (Set.range (fun S : ExtIdxAvoiding m p i₀ => fun T => M T S.1))
      have h2 : (Set.range (fun S : ExtIdxAvoiding m p i₀ => fun T => M T S.1)).toFinset.card =
          Fintype.card (Set.range (fun S : ExtIdxAvoiding m p i₀ => fun T => M T S.1)) :=
        Set.toFinset_card _
      rw [h2] at h1
      exact h1.trans (Fintype.card_range_le _)
    calc
      M.rank = Module.finrank K (LinearMap.range M.mulVecLin) := rfl
      _ ≤ Module.finrank K colSub := Submodule.finrank_mono hle_range
      _ ≤ Fintype.card (ExtIdxAvoiding m p i₀) := hfin
      _ = Nat.choose (m - 1) p := card_extIdxAvoiding i₀

/-- **Exact Rank of Exterior Multiplication (Characteristic-Free):** For **every** field `K`
(arbitrary characteristic, no `[CharZero K]` assumption), every `1 ≤ m`, every `p : Nat`, and
every nonzero `a : Fin m → K`, `(koszulWedgeMat K (p := p) a).rank = Nat.choose (m - 1) p`. -/
theorem rank_koszulWedgeMat_eq {K : Type*} [Field K] {m p : Nat} (hm : 1 ≤ m)
    {a : Fin m → K} (ha : a ≠ 0) :
    (koszulWedgeMat K (p := p) a).rank = Nat.choose (m - 1) p :=
  le_antisymm (rank_koszulWedgeMat_le hm a) (rank_koszulWedgeMat_ge ha)

/-! ## Section 2: Order-`p` Koszul Flattening, Mode-1 Compression, & Subadditivity -/

/-- Mode-1 linear compression `P ·₁ T : Tensor3 R m b c` projecting the first mode `A = R^a`
onto `A' = R^m` via `P : Matrix (Fin m) (Fin a) R`. -/
def compressMode1 {R : Type*} [CommSemiring R] {m a b c : Nat}
    (P : Matrix (Fin m) (Fin a) R) (T : Tensor3 R a b c) : Tensor3 R m b c :=
  fun i' j k => ∑ i : Fin a, P i' i * T i j k

/-- Mode-1 compression of a rank-1 tensor `u ⊗ v ⊗ w` is `(P *ᵥ u) ⊗ v ⊗ w`. -/
theorem compressMode1_rankOne {R : Type*} [CommSemiring R] {m a b c : Nat}
    (P : Matrix (Fin m) (Fin a) R) (u : Fin a → R) (v : Fin b → R) (w : Fin c → R) :
    compressMode1 P (rankOneTensor3 u v w) = rankOneTensor3 (P.mulVec u) v w := by
  funext i' j k
  simp only [compressMode1, rankOneTensor3, Matrix.mulVec, dotProduct]
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Mode-1 compression preserves `HasBilinearDecomp`. -/
theorem hasBilinearDecomp_compressMode1 {R : Type*} [CommSemiring R] {m a b c r : Nat}
    (P : Matrix (Fin m) (Fin a) R) {T : Tensor3 R a b c} (h : HasBilinearDecomp T r) :
    HasBilinearDecomp (compressMode1 P T) r := by
  rcases h with ⟨D⟩
  refine ⟨⟨fun t => P.mulVec (D.left t), D.mid, D.right, ?_⟩⟩
  intro i' j k
  simp only [compressMode1]
  calc
    (∑ i : Fin a, P i' i * T i j k)
        = ∑ i : Fin a, P i' i * (∑ t : Fin r, D.left t i * D.mid t j * D.right t k) := by
          refine Finset.sum_congr rfl fun i _ => by rw [D.decomp i j k]
    _ = ∑ i : Fin a, ∑ t : Fin r, P i' i * (D.left t i * D.mid t j * D.right t k) := by
          refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    _ = ∑ t : Fin r, ∑ i : Fin a, P i' i * (D.left t i * D.mid t j * D.right t k) :=
          Finset.sum_comm
    _ = ∑ t : Fin r, P.mulVec (D.left t) i' * D.mid t j * D.right t k := by
          refine Finset.sum_congr rfl fun t _ => ?_
          simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by ring

/-- Mode-1 compression never increases exact bilinear tensor rank. -/
theorem bilinearRank_compressMode1_le {R : Type*} [CommSemiring R] {m a b c : Nat}
    (P : Matrix (Fin m) (Fin a) R) (T : Tensor3 R a b c) :
    bilinearRank (compressMode1 P T) ≤ bilinearRank T :=
  (bilinearRank_le_iff _).mpr
    (hasBilinearDecomp_compressMode1 P (hasBilinearDecomp_bilinearRank T))

/-- **Order-`p` Exterior Koszul Flattening (`T_{A'}^{\wedge p}`):** Given a 3-tensor
`T : Tensor3 R m b c` over any commutative ring `R`, maps `B^* ⊗ Λ^p A' → C ⊗ Λ^{p+1} A'` via
`(T^{\wedge p})_{(k, T_ext), (j, S_ext)} = ∑ i : Fin m, T i j k * wedgeCoeff R i S_ext T_ext`. -/
def koszulFlattening {R : Type*} [CommRing R] {m b c : Nat} (p : Nat)
    (T : Tensor3 R m b c) :
    Matrix (Fin c × ExtIdx m (p + 1)) (Fin b × ExtIdx m p) R :=
  fun row col => ∑ i : Fin m, T i col.1 row.1 * wedgeCoeff R i col.2 row.2

/-- Koszul flattening is linear in `T`: zero tensor maps to zero matrix. -/
theorem koszulFlattening_zero {R : Type*} [CommRing R] {m b c : Nat} (p : Nat) :
    koszulFlattening (R := R) (m := m) (b := b) (c := c) p 0 = 0 := by
  ext row col
  simp [koszulFlattening]

/-- Koszul flattening is linear in `T`: addition. -/
theorem koszulFlattening_add {R : Type*} [CommRing R] {m b c : Nat} (p : Nat)
    (T₁ T₂ : Tensor3 R m b c) :
    koszulFlattening p (T₁ + T₂) = koszulFlattening p T₁ + koszulFlattening p T₂ := by
  ext row col
  simp only [koszulFlattening, Pi.add_apply, add_mul, Finset.sum_add_distrib, Matrix.add_apply]

/-- Koszul flattening is linear in `T`: scalar multiplication. -/
theorem koszulFlattening_smul {R : Type*} [CommRing R] {m b c : Nat} (p : Nat)
    (s : R) (T : Tensor3 R m b c) :
    koszulFlattening p (s • T) = s • koszulFlattening p T := by
  ext row col
  simp only [koszulFlattening, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply, Finset.mul_sum,
    mul_assoc]

/-- Koszul flattening as a `K`-linear map from `Tensor3 K m b c` to matrices. -/
def koszulFlatteningLinearMap (K : Type*) [Field K] (m b c p : Nat) :
    Tensor3 K m b c →ₗ[K] Matrix (Fin c × ExtIdx m (p + 1)) (Fin b × ExtIdx m p) K where
  toFun := koszulFlattening p
  map_add' := koszulFlattening_add p
  map_smul' := koszulFlattening_smul p

/-- Koszul flattening instantiated as an `EGOWSubadditiveRankMeasureCore.LinearRankMeasure`. -/
def koszulFlatteningMeasure (K : Type*) [Field K] (m b c p : Nat) :
    LinearRankMeasure K (Tensor3 K m b c) (Fin c × ExtIdx m (p + 1)) (Fin b × ExtIdx m p) where
  mat := koszulFlatteningLinearMap K m b c p

/-- Koszul flattening instantiated as an `EGOWSubadditiveRankMeasureCore.SubadditiveMeasure`. -/
noncomputable def koszulFlatteningSubadditiveMeasure (K : Type*) [Field K] (m b c p : Nat) :
    SubadditiveMeasure K (Tensor3 K m b c) :=
  (koszulFlatteningMeasure K m b c p).toSubadditiveMeasure

/-- Koszul flattening of a rank-1 tensor `u ⊗ v ⊗ w` is the Kronecker product of the rank-1
matrix `w ⊗ v` with `koszulWedgeMat R u`. -/
theorem koszulFlattening_rankOneTensor3 {R : Type*} [CommRing R] {m b c : Nat} (p : Nat)
    (u : Fin m → R) (v : Fin b → R) (w : Fin c → R) (row : Fin c × ExtIdx m (p + 1))
    (col : Fin b × ExtIdx m p) :
    koszulFlattening p (rankOneTensor3 u v w) row col =
      (w row.1 * v col.1) * koszulWedgeMat R (p := p) u row.2 col.2 := by
  simp only [koszulFlattening, rankOneTensor3, koszulWedgeMat, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Kronecker-product rank helper: for a rank-1 matrix `w ⊗ v` and any matrix `M`, the Kronecker
matrix `(k, t), (j, s) ↦ (w k * v j) * M t s` has rank at most `M.rank`. -/
theorem rank_kron_rankOne_le {K I J : Type*} [Field K] [Fintype I] [Fintype J] {b c : Nat}
    (v : Fin b → K) (w : Fin c → K) (M : Matrix I J K) :
    (Matrix.of (fun (row : Fin c × I) (col : Fin b × J) =>
      (w row.1 * v col.1) * M row.2 col.2)).rank ≤ M.rank := by
  classical
  let A : Matrix (Fin c × I) (Fin b × J) K :=
    Matrix.of (fun row col => (w row.1 * v col.1) * M row.2 col.2)
  let projV : (Fin b × J → K) →ₗ[K] (J → K) :=
    { toFun := fun x s => ∑ j : Fin b, v j * x (j, s)
      map_add' := fun x y => by
        ext s; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        ext s
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring }
  let liftW : (I → K) →ₗ[K] (Fin c × I → K) :=
    { toFun := fun y row => w row.1 * y row.2
      map_add' := fun y₁ y₂ => by
        ext row; simp only [Pi.add_apply, mul_add]
      map_smul' := fun r y => by
        ext row
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  have hfac : A.mulVecLin = liftW.comp (M.mulVecLin.comp projV) := by
    ext x row
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, LinearMap.comp_apply, liftW,
      projV, LinearMap.coe_mk, AddHom.coe_mk, A, Matrix.of_apply]
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [Matrix.rank, hfac]
  have hsub : LinearMap.range (liftW.comp (M.mulVecLin.comp projV)) ≤
      Submodule.map liftW (LinearMap.range M.mulVecLin) := by
    rintro z ⟨x, rfl⟩
    exact ⟨M.mulVecLin (projV x), ⟨projV x, rfl⟩, rfl⟩
  exact (Submodule.finrank_mono hsub).trans (Submodule.finrank_map_le liftW _)

/-- **Exact Rank-1 Koszul Flattening Rank (Characteristic-Free):** For **every** field `K`
(no `[CharZero K]` restriction!), every `1 ≤ m`, every `p : Nat`, and every nonzero `u, v, w`,
`(koszulFlattening p (rankOneTensor3 u v w)).rank = Nat.choose (m - 1) p`. -/
theorem rank_koszulFlattening_rankOne_eq {K : Type*} [Field K] {m b c : Nat} (hm : 1 ≤ m)
    (p : Nat) {u : Fin m → K} {v : Fin b → K} {w : Fin c → K}
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    (koszulFlattening p (rankOneTensor3 u v w)).rank = Nat.choose (m - 1) p := by
  classical
  have heq : koszulFlattening p (rankOneTensor3 u v w) =
      Matrix.of (fun (row : Fin c × ExtIdx m (p + 1)) (col : Fin b × ExtIdx m p) =>
        (w row.1 * v col.1) * koszulWedgeMat K (p := p) u row.2 col.2) := by
    ext row col; exact koszulFlattening_rankOneTensor3 p u v w row col
  apply le_antisymm
  · rw [heq]
    exact (rank_kron_rankOne_le v w (koszulWedgeMat K (p := p) u)).trans
      (rank_koszulWedgeMat_le hm u)
  · have hexV : ∃ j₀ : Fin b, v j₀ ≠ 0 := by
      by_contra h; push Not at h; exact hv (funext h)
    have hexW : ∃ k₀ : Fin c, w k₀ ≠ 0 := by
      by_contra h; push Not at h; exact hw (funext h)
    obtain ⟨j₀, hj₀⟩ := hexV
    obtain ⟨k₀, hk₀⟩ := hexW
    have hsub := Matrix.rank_submatrix_le (koszulFlattening p (rankOneTensor3 u v w))
      (fun T : ExtIdx m (p + 1) => (k₀, T)) (fun S : ExtIdx m p => (j₀, S))
    have hmat : (koszulFlattening p (rankOneTensor3 u v w)).submatrix
        (fun T => (k₀, T)) (fun S => (j₀, S)) =
        (w k₀ * v j₀) • koszulWedgeMat K (p := p) u := by
      ext T S
      simp only [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul]
      exact koszulFlattening_rankOneTensor3 p u v w (k₀, T) (j₀, S)
    rw [hmat, Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero (mul_ne_zero hk₀ hj₀)),
      rank_koszulWedgeMat_eq hm hu] at hsub
    exact hsub

/-- Rank-1 Koszul flattening upper bound for arbitrary (possibly zero) factors `u, v, w`. -/
theorem rank_koszulFlattening_rankOne_le {K : Type*} [Field K] {m b c : Nat} (hm : 1 ≤ m)
    (p : Nat) (u : Fin m → K) (v : Fin b → K) (w : Fin c → K) :
    (koszulFlattening p (rankOneTensor3 u v w)).rank ≤ Nat.choose (m - 1) p := by
  have heq : koszulFlattening p (rankOneTensor3 u v w) =
      Matrix.of (fun (row : Fin c × ExtIdx m (p + 1)) (col : Fin b × ExtIdx m p) =>
        (w row.1 * v col.1) * koszulWedgeMat K (p := p) u row.2 col.2) := by
    ext row col; exact koszulFlattening_rankOneTensor3 p u v w row col
  rw [heq]
  exact (rank_kron_rankOne_le v w (koszulWedgeMat K (p := p) u)).trans
    (rank_koszulWedgeMat_le hm u)

/-- **Subadditivity of Koszul Flattening Rank:** If `T : Tensor3 K m b c` has a bilinear
decomposition of rank `r`, then `(koszulFlattening p T).rank ≤ r * Nat.choose (m - 1) p`. -/
theorem koszulFlattening_rank_le_of_hasBilinearDecomp {K : Type*} [Field K] {m b c r : Nat}
    (hm : 1 ≤ m) (p : Nat) {T : Tensor3 K m b c} (h : HasBilinearDecomp T r) :
    (koszulFlattening p T).rank ≤ r * Nat.choose (m - 1) p := by
  classical
  rcases h with ⟨D⟩
  have hsum : T = ∑ t : Fin r, rankOneTensor3 (D.left t) (D.mid t) (D.right t) := by
    funext i j k
    simpa [Finset.sum_apply, rankOneTensor3] using D.decomp i j k
  let μ := koszulFlatteningSubadditiveMeasure K m b c p
  have hle : μ.val T ≤ ∑ t : Fin r, μ.val (rankOneTensor3 (D.left t) (D.mid t) (D.right t)) := by
    have hfin := μ.finset_sum_le Finset.univ
      (fun t : Fin r => rankOneTensor3 (D.left t) (D.mid t) (D.right t))
    rwa [← hsum] at hfin
  have hbound : (∑ t : Fin r, μ.val (rankOneTensor3 (D.left t) (D.mid t) (D.right t))) ≤
      ∑ _t : Fin r, Nat.choose (m - 1) p :=
    Finset.sum_le_sum fun t _ =>
      rank_koszulFlattening_rankOne_le hm p (D.left t) (D.mid t) (D.right t)
  simpa [μ, koszulFlatteningSubadditiveMeasure, koszulFlatteningMeasure,
    LinearRankMeasure.toSubadditiveMeasure, LinearRankMeasure.rank, koszulFlatteningLinearMap]
    using hle.trans hbound

/-- **Exact Bilinear Tensor-Rank Lower Bound via Compressed Koszul Flattening:**
For any field `K`, any mode-1 projection `P : Matrix (Fin m) (Fin a) K` (`1 ≤ m`), and any
3-tensor `T : Tensor3 K a b c`,
`(koszulFlattening p (compressMode1 P T)).rank ≤ bilinearRank T * Nat.choose (m - 1) p`. -/
theorem koszulFlattening_bilinearRank_lb {K : Type*} [Field K] {m a b c : Nat}
    (hm : 1 ≤ m) (p : Nat) (P : Matrix (Fin m) (Fin a) K) (T : Tensor3 K a b c) :
    (koszulFlattening p (compressMode1 P T)).rank ≤ bilinearRank T * Nat.choose (m - 1) p :=
  koszulFlattening_rank_le_of_hasBilinearDecomp hm p
    (hasBilinearDecomp_compressMode1 P (hasBilinearDecomp_bilinearRank T))

/-- Ceiling form of the Koszul flattening lower bound: whenever `p ≤ m - 1`,
`⌈rank(T_{A'}^{\wedge p}) / C(m - 1, p)⌉ ≤ bilinearRank T`. -/
theorem koszulFlattening_ceil_bilinearRank_lb {K : Type*} [Field K] {m a b c p : Nat}
    (hm : 1 ≤ m) (hp : p ≤ m - 1) (P : Matrix (Fin m) (Fin a) K) (T : Tensor3 K a b c) :
    ((koszulFlattening p (compressMode1 P T)).rank + Nat.choose (m - 1) p - 1) /
      Nat.choose (m - 1) p ≤ bilinearRank T := by
  have hpos : 0 < Nat.choose (m - 1) p := Nat.choose_pos hp
  have hlb := koszulFlattening_bilinearRank_lb hm p P T
  rw [Nat.div_le_iff_le_mul_add_pred hpos, Nat.mul_comm (Nat.choose (m - 1) p) (bilinearRank T)]
  omega

/-! ### Computable `decide` Witnesses Over Both `ℚ` and `𝔽₂ = ZMod 2` -/

/-- Exact binomial values `(3, 1) → 2`, `(4, 1) → 3`, `(5, 2) → 6` verified by `decide`. -/
theorem koszul_rank1_binom_witnesses_decide :
    Nat.choose (3 - 1) 1 = 2 ∧ Nat.choose (4 - 1) 1 = 3 ∧ Nat.choose (5 - 1) 2 = 6 := by
  decide

/-- Computable list-based diagonal minor determinant for the `i₀ = 0` avoiding block of
`koszulWedgeMat` at `(m, p)`, used for kernel `decide` checks over `ℤ` (hence `ℚ`) and `ZMod 2`. -/
def diagMinorProdList (R : Type*) [CommRing R] (m p : Nat) : R :=
  ((List.sublistsLen p ((List.range m).erase 0)).map fun S =>
    if (S.filter (· < 0)).length % 2 = 0 then (1 : R) else -1).prod

/-- Concrete `decide` verification of both the dimension and nonzero diagonal minors over `ℚ`
and `ZMod 2` at `(m, p) ∈ {(3, 1), (4, 1), (5, 2)}`, paired with the exact rank-1 Koszul
flattening ranks `2`, `3`, `6` over both `ℚ` and `ZMod 2`. -/
theorem koszul_rank1_rat_and_gf2_witnesses :
    -- Computable `decide` verification of `(3,1)→2`, `(4,1)→3`, `(5,2)→6` over `ℚ` and `ZMod 2`:
    ((List.sublistsLen 1 ((List.range 3).erase 0)).length = 2 ∧
     (List.sublistsLen 1 ((List.range 4).erase 0)).length = 3 ∧
     (List.sublistsLen 2 ((List.range 5).erase 0)).length = 6 ∧
     (diagMinorProdList ℤ 3 1 : ℚ) ≠ 0 ∧ (diagMinorProdList ℤ 4 1 : ℚ) ≠ 0 ∧
       (diagMinorProdList ℤ 5 2 : ℚ) ≠ 0 ∧
     diagMinorProdList (ZMod 2) 3 1 ≠ 0 ∧ diagMinorProdList (ZMod 2) 4 1 ≠ 0 ∧
       diagMinorProdList (ZMod 2) 5 2 ≠ 0) ∧
    -- Exact rank-1 Koszul flattening ranks over `ℚ`: `(3,1)→2`, `(4,1)→3`, `(5,2)→6`
    ((koszulFlattening 1 (rankOneTensor3 (stdBasisVec (F := ℚ) (0 : Fin 3))
        (stdBasisVec (0 : Fin 1)) (stdBasisVec (0 : Fin 1)))).rank = 2 ∧
     (koszulFlattening 1 (rankOneTensor3 (stdBasisVec (F := ℚ) (0 : Fin 4))
        (stdBasisVec (0 : Fin 1)) (stdBasisVec (0 : Fin 1)))).rank = 3 ∧
     (koszulFlattening 2 (rankOneTensor3 (stdBasisVec (F := ℚ) (0 : Fin 5))
        (stdBasisVec (0 : Fin 1)) (stdBasisVec (0 : Fin 1)))).rank = 6) ∧
    -- Exact rank-1 Koszul flattening ranks over `𝔽₂ = ZMod 2`: `(3,1)→2`, `(4,1)→3`, `(5,2)→6`
    ((koszulFlattening 1 (rankOneTensor3 (stdBasisVec (F := ZMod 2) (0 : Fin 3))
        (stdBasisVec (0 : Fin 1)) (stdBasisVec (0 : Fin 1)))).rank = 2 ∧
     (koszulFlattening 1 (rankOneTensor3 (stdBasisVec (F := ZMod 2) (0 : Fin 4))
        (stdBasisVec (0 : Fin 1)) (stdBasisVec (0 : Fin 1)))).rank = 3 ∧
     (koszulFlattening 2 (rankOneTensor3 (stdBasisVec (F := ZMod 2) (0 : Fin 5))
        (stdBasisVec (0 : Fin 1)) (stdBasisVec (0 : Fin 1)))).rank = 6) := by
  have hdecInt :
      (List.sublistsLen 1 ((List.range 3).erase 0)).length = 2 ∧
      (List.sublistsLen 1 ((List.range 4).erase 0)).length = 3 ∧
      (List.sublistsLen 2 ((List.range 5).erase 0)).length = 6 ∧
      diagMinorProdList ℤ 3 1 ≠ 0 ∧ diagMinorProdList ℤ 4 1 ≠ 0 ∧ diagMinorProdList ℤ 5 2 ≠ 0 ∧
      diagMinorProdList (ZMod 2) 3 1 ≠ 0 ∧ diagMinorProdList (ZMod 2) 4 1 ≠ 0 ∧
        diagMinorProdList (ZMod 2) 5 2 ≠ 0 := by
    decide
  have hdec :
      (List.sublistsLen 1 ((List.range 3).erase 0)).length = 2 ∧
      (List.sublistsLen 1 ((List.range 4).erase 0)).length = 3 ∧
      (List.sublistsLen 2 ((List.range 5).erase 0)).length = 6 ∧
      (diagMinorProdList ℤ 3 1 : ℚ) ≠ 0 ∧ (diagMinorProdList ℤ 4 1 : ℚ) ≠ 0 ∧
        (diagMinorProdList ℤ 5 2 : ℚ) ≠ 0 ∧
      diagMinorProdList (ZMod 2) 3 1 ≠ 0 ∧ diagMinorProdList (ZMod 2) 4 1 ≠ 0 ∧
        diagMinorProdList (ZMod 2) 5 2 ≠ 0 :=
    ⟨hdecInt.1, hdecInt.2.1, hdecInt.2.2.1,
      Int.cast_ne_zero.mpr hdecInt.2.2.2.1,
      Int.cast_ne_zero.mpr hdecInt.2.2.2.2.1,
      Int.cast_ne_zero.mpr hdecInt.2.2.2.2.2.1,
      hdecInt.2.2.2.2.2.2.1, hdecInt.2.2.2.2.2.2.2.1, hdecInt.2.2.2.2.2.2.2.2⟩
  have hnz : ∀ (K : Type) [Field K] {k : Nat} (i : Fin k), stdBasisVec (F := K) i ≠ 0 := by
    intro K _ k i h
    have h0 := congrFun h i
    simp [stdBasisVec] at h0
  refine ⟨hdec, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · exact rank_koszulFlattening_rankOne_eq (by decide) 1 (hnz ℚ 0) (hnz ℚ 0) (hnz ℚ 0)
  · exact rank_koszulFlattening_rankOne_eq (by decide) 1 (hnz ℚ 0) (hnz ℚ 0) (hnz ℚ 0)
  · exact rank_koszulFlattening_rankOne_eq (by decide) 2 (hnz ℚ 0) (hnz ℚ 0) (hnz ℚ 0)
  · exact rank_koszulFlattening_rankOne_eq (by decide) 1
      (hnz (ZMod 2) 0) (hnz (ZMod 2) 0) (hnz (ZMod 2) 0)
  · exact rank_koszulFlattening_rankOne_eq (by decide) 1
      (hnz (ZMod 2) 0) (hnz (ZMod 2) 0) (hnz (ZMod 2) 0)
  · exact rank_koszulFlattening_rankOne_eq (by decide) 2
      (hnz (ZMod 2) 0) (hnz (ZMod 2) 0) (hnz (ZMod 2) 0)

/-! ## Section 3: Algebraic-Curve & Zariski Border Rank and Semicontinuity -/

/-- **Algebraic-Curve Border Rank `≤ r`:** A 3-tensor `T : Tensor3 K a b c` has curve border
rank at most `r` if there exist an error order `e : Nat`, polynomial factor families
`u, v, w` over `Polynomial K`, and a polynomial remainder tensor `rem` such that
`∑ t : Fin r, u_t(X) ⊗ v_t(X) ⊗ w_t(X) = X^e * T + X^(e + 1) * rem(X)`. -/
def HasCurveBorderRankLe {K : Type*} [CommRing K] {a b c : Nat}
    (T : Tensor3 K a b c) (r : Nat) : Prop :=
  ∃ (e : Nat)
    (u : Fin r → Fin a → Polynomial K)
    (v : Fin r → Fin b → Polynomial K)
    (w : Fin r → Fin c → Polynomial K)
    (rem : Tensor3 (Polynomial K) a b c),
    ∀ i j k,
      (∑ t : Fin r, u t i * v t j * w t k) =
        Polynomial.X ^ e * Polynomial.C (T i j k) + Polynomial.X ^ (e + 1) * rem i j k

/-- Every tensor with exact bilinear decomposition of rank `r` has curve border rank `≤ r`
(with `e = 0` and `rem = 0`). -/
theorem hasBilinearDecomp_implies_curveBorderRank {K : Type*} [CommRing K] {a b c r : Nat}
    {T : Tensor3 K a b c} (h : HasBilinearDecomp T r) : HasCurveBorderRankLe T r := by
  rcases h with ⟨D⟩
  refine ⟨0, fun t i => Polynomial.C (D.left t i), fun t j => Polynomial.C (D.mid t j),
    fun t k => Polynomial.C (D.right t k), 0, ?_⟩
  intro i j k
  have hT := D.decomp i j k
  simp only [Pi.zero_apply, mul_zero, add_zero, pow_zero, one_mul]
  rw [hT, map_sum]
  refine Finset.sum_congr rfl fun t _ => by simp

/-- Existence of a finite curve border-rank bound for every 3-tensor. -/
theorem exists_hasCurveBorderRankLe {K : Type*} [CommRing K] {a b c : Nat}
    (T : Tensor3 K a b c) : ∃ r, HasCurveBorderRankLe T r :=
  ⟨bilinearRank T, hasBilinearDecomp_implies_curveBorderRank (hasBilinearDecomp_bilinearRank T)⟩

/-- Exact algebraic-curve border rank `curveBorderRank T` of a 3-tensor. -/
noncomputable def curveBorderRank {K : Type*} [CommRing K] {a b c : Nat}
    (T : Tensor3 K a b c) : Nat := by
  classical
  exact Nat.find (exists_hasCurveBorderRankLe T)

/-- `T` has curve border rank `≤ curveBorderRank T`. -/
theorem hasCurveBorderRankLe_curveBorderRank {K : Type*} [CommRing K] {a b c : Nat}
    (T : Tensor3 K a b c) : HasCurveBorderRankLe T (curveBorderRank T) := by
  classical
  exact Nat.find_spec (exists_hasCurveBorderRankLe T)

/-- Characterization `curveBorderRank T ≤ r` from `HasCurveBorderRankLe T r`. -/
theorem curveBorderRank_le_of_hasCurveBorderRankLe {K : Type*} [CommRing K] {a b c r : Nat}
    {T : Tensor3 K a b c} (h : HasCurveBorderRankLe T r) : curveBorderRank T ≤ r := by
  classical
  exact Nat.find_min' (exists_hasCurveBorderRankLe T) h

/-- Curve border rank is always bounded above by exact bilinear tensor rank. -/
theorem curveBorderRank_le_bilinearRank {K : Type*} [CommRing K] {a b c : Nat}
    (T : Tensor3 K a b c) : curveBorderRank T ≤ bilinearRank T :=
  curveBorderRank_le_of_hasCurveBorderRankLe
    (hasBilinearDecomp_implies_curveBorderRank (hasBilinearDecomp_bilinearRank T))

/-- Mode-1 compression preserves `HasCurveBorderRankLe`. -/
theorem hasCurveBorderRankLe_compressMode1 {K : Type*} [CommRing K] {m a b c r : Nat}
    (P : Matrix (Fin m) (Fin a) K) {T : Tensor3 K a b c} (h : HasCurveBorderRankLe T r) :
    HasCurveBorderRankLe (compressMode1 P T) r := by
  rcases h with ⟨e, u, v, w, rem, heq⟩
  refine ⟨e,
    fun t i' => ∑ i : Fin a, Polynomial.C (P i' i) * u t i,
    v, w,
    fun i' j k => ∑ i : Fin a, Polynomial.C (P i' i) * rem i j k,
    ?_⟩
  intro i' j k
  calc
    (∑ t : Fin r, (∑ i : Fin a, Polynomial.C (P i' i) * u t i) * v t j * w t k)
        = ∑ t : Fin r, ∑ i : Fin a, Polynomial.C (P i' i) * (u t i * v t j * w t k) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ i : Fin a, Polynomial.C (P i' i) * (∑ t : Fin r, u t i * v t j * w t k) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]
    _ = ∑ i : Fin a, Polynomial.C (P i' i) *
          (Polynomial.X ^ e * Polynomial.C (T i j k) + Polynomial.X ^ (e + 1) * rem i j k) := by
          refine Finset.sum_congr rfl fun i _ => by rw [heq i j k]
    _ = Polynomial.X ^ e * Polynomial.C (compressMode1 P T i' j k) +
          Polynomial.X ^ (e + 1) * (∑ i : Fin a, Polynomial.C (P i' i) * rem i j k) := by
          simp only [compressMode1, map_sum, map_mul, Finset.mul_sum, mul_add,
            Finset.sum_add_distrib]
          congr 1 <;> refine Finset.sum_congr rfl fun i _ => by ring

/-- Mode-1 compression never increases `curveBorderRank`. -/
theorem curveBorderRank_compressMode1_le {K : Type*} [CommRing K] {m a b c : Nat}
    (P : Matrix (Fin m) (Fin a) K) (T : Tensor3 K a b c) :
    curveBorderRank (compressMode1 P T) ≤ curveBorderRank T :=
  curveBorderRank_le_of_hasCurveBorderRankLe
    (hasCurveBorderRankLe_compressMode1 P (hasCurveBorderRankLe_curveBorderRank T))

/-- Coordinate flattening of a 3-tensor `T : Tensor3 K a b c` to a point
`(Fin a × Fin b × Fin c) → K` for multivariate polynomial evaluation. -/
def tensorToPoint {K : Type*} {a b c : Nat} (T : Tensor3 K a b c) :
    (Fin a × Fin b × Fin c) → K :=
  fun p => T p.1 p.2.1 p.2.2

/-- **Zariski-Closure Border Rank `≤ r`:** A 3-tensor `T : Tensor3 K a b c` lies in the
Zariski closure of the rank-`≤ r` locus (`HasZariskiBorderRankLe T r`) if every multivariate
polynomial `F ∈ K[x_{i,j,k}]` vanishing on `{S | HasBilinearDecomp S r}` also vanishes at `T`. -/
def HasZariskiBorderRankLe {K : Type*} [CommRing K] {a b c : Nat}
    (T : Tensor3 K a b c) (r : Nat) : Prop :=
  ∀ F : MvPolynomial (Fin a × Fin b × Fin c) K,
    (∀ S : Tensor3 K a b c, HasBilinearDecomp S r → MvPolynomial.eval (tensorToPoint S) F = 0) →
    MvPolynomial.eval (tensorToPoint T) F = 0

/-- Every tensor with `HasBilinearDecomp T r` lies in the Zariski closure of rank-`≤ r`. -/
theorem hasBilinearDecomp_implies_zariskiBorderRank {K : Type*} [CommRing K] {a b c r : Nat}
    {T : Tensor3 K a b c} (h : HasBilinearDecomp T r) : HasZariskiBorderRankLe T r :=
  fun _ hF => hF T h

/-- Existence of a finite Zariski border-rank bound for every 3-tensor. -/
theorem exists_hasZariskiBorderRankLe {K : Type*} [CommRing K] {a b c : Nat}
    (T : Tensor3 K a b c) : ∃ r, HasZariskiBorderRankLe T r :=
  ⟨bilinearRank T, hasBilinearDecomp_implies_zariskiBorderRank (hasBilinearDecomp_bilinearRank T)⟩

/-- Exact Zariski-closure border rank `zariskiBorderRank T` of a 3-tensor. -/
noncomputable def zariskiBorderRank {K : Type*} [CommRing K] {a b c : Nat}
    (T : Tensor3 K a b c) : Nat := by
  classical
  exact Nat.find (exists_hasZariskiBorderRankLe T)

/-- `T` satisfies `HasZariskiBorderRankLe T (zariskiBorderRank T)`. -/
theorem hasZariskiBorderRankLe_zariskiBorderRank {K : Type*} [CommRing K] {a b c : Nat}
    (T : Tensor3 K a b c) : HasZariskiBorderRankLe T (zariskiBorderRank T) := by
  classical
  exact Nat.find_spec (exists_hasZariskiBorderRankLe T)

/-- Upper bound `zariskiBorderRank T ≤ r` from `HasZariskiBorderRankLe T r`. -/
theorem zariskiBorderRank_le_of_hasZariskiBorderRankLe {K : Type*} [CommRing K] {a b c r : Nat}
    {T : Tensor3 K a b c} (h : HasZariskiBorderRankLe T r) : zariskiBorderRank T ≤ r := by
  classical
  exact Nat.find_min' (exists_hasZariskiBorderRankLe T) h

/-- Zariski border rank is always bounded above by exact bilinear tensor rank. -/
theorem zariskiBorderRank_le_bilinearRank {K : Type*} [CommRing K] {a b c : Nat}
    (T : Tensor3 K a b c) : zariskiBorderRank T ≤ bilinearRank T :=
  zariskiBorderRank_le_of_hasZariskiBorderRankLe
    (hasBilinearDecomp_implies_zariskiBorderRank (hasBilinearDecomp_bilinearRank T))

/-- **Curve Border Rank Implies Zariski Border Rank (`Infinite K`):** Over any infinite field
`K`, every algebraic-curve border-rank-`r` degeneration lies in the Zariski closure of the
rank-`≤ r` locus. -/
theorem hasCurveBorderRankLe_implies_zariski {K : Type*} [Field K] [Infinite K] {a b c r : Nat}
    {T : Tensor3 K a b c} (h : HasCurveBorderRankLe T r) : HasZariskiBorderRankLe T r := by
  classical
  rcases h with ⟨e, u, v, w, rem, heq⟩
  intro F hF
  let coordPoly : (Fin a × Fin b × Fin c) → Polynomial K :=
    fun p => Polynomial.C (T p.1 p.2.1 p.2.2) + Polynomial.X * rem p.1 p.2.1 p.2.2
  let g : Polynomial K := MvPolynomial.aeval coordPoly F
  have hg_eval : ∀ x : K, g.eval x =
      MvPolynomial.eval (fun p => T p.1 p.2.1 p.2.2 + x * (rem p.1 p.2.1 p.2.2).eval x) F := by
    intro x
    let evRing : Polynomial K →+* K := Polynomial.evalRingHom x
    change evRing (MvPolynomial.eval₂ Polynomial.C coordPoly F) = _
    rw [MvPolynomial.hom_eval₂]
    have hcomp : evRing.comp Polynomial.C = RingHom.id K := by
      ext s; simp [evRing]
    have harg : (fun p => evRing (coordPoly p)) =
        (fun p => T p.1 p.2.1 p.2.2 + x * (rem p.1 p.2.1 p.2.2).eval x) := by
      funext p; simp [evRing, coordPoly]
    change MvPolynomial.eval₂ (evRing.comp Polynomial.C) (fun p => evRing (coordPoly p)) F = _
    rw [hcomp, harg]
    rfl
  have hzero_ne : ∀ x : K, x ≠ 0 → g.eval x = 0 := by
    intro x hx
    rw [hg_eval x]
    let Sx : Tensor3 K a b c := fun i j k => T i j k + x * (rem i j k).eval x
    have hSx : HasBilinearDecomp Sx r := by
      refine ⟨⟨fun t i => (x ^ e)⁻¹ * (u t i).eval x,
        fun t j => (v t j).eval x,
        fun t k => (w t k).eval x, ?_⟩⟩
      intro i j k
      have hx_eq := congrArg (Polynomial.eval x) (heq i j k)
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hx_eq
      have hxe : x ^ e ≠ 0 := pow_ne_zero e hx
      simp only [Sx]
      calc
        T i j k + x * (rem i j k).eval x
            = (x ^ e)⁻¹ * (x ^ e * T i j k + x ^ (e + 1) * (rem i j k).eval x) := by
              rw [pow_succ, mul_assoc (x ^ e) x, ← mul_add, inv_mul_cancel_left₀ hxe]
        _ = (x ^ e)⁻¹ * ∑ t : Fin r, (u t i).eval x * (v t j).eval x * (w t k).eval x := by
              rw [← hx_eq]
        _ = ∑ t : Fin r, (x ^ e)⁻¹ * (u t i).eval x * (v t j).eval x * (w t k).eval x := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun t _ => by ring
    exact hF Sx hSx
  have hg0 : g = 0 := by
    by_contra hne
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (g.roots.toFinset ∪ ({0} : Finset K))
    simp only [Finset.mem_union, Multiset.mem_toFinset, Polynomial.mem_roots hne,
      Finset.mem_singleton, not_or] at hx
    exact hx.1 (hzero_ne x hx.2)
  have h0 := congrArg (Polynomial.eval 0) hg0
  rw [Polynomial.eval_zero, hg_eval 0] at h0
  have hpt : (fun p : Fin a × Fin b × Fin c =>
      T p.1 p.2.1 p.2.2 + 0 * (rem p.1 p.2.1 p.2.2).eval 0) = tensorToPoint T := by
    funext p; simp [tensorToPoint]
  rw [hpt] at h0
  exact h0

/-- Over any algebraically closed field `[IsAlgClosed K]`, `curveBorderRank` implies
`zariskiBorderRank` (and therefore `zariskiBorderRank T ≤ curveBorderRank T`). -/
theorem hasCurveBorderRankLe_implies_zariski_of_isAlgClosed {K : Type*} [Field K] [IsAlgClosed K]
    {a b c r : Nat} {T : Tensor3 K a b c} (h : HasCurveBorderRankLe T r) :
    HasZariskiBorderRankLe T r :=
  hasCurveBorderRankLe_implies_zariski h

/-- Over any `[IsAlgClosed K]`, `zariskiBorderRank T ≤ curveBorderRank T`. -/
theorem zariskiBorderRank_le_curveBorderRank_of_isAlgClosed {K : Type*} [Field K] [IsAlgClosed K]
    {a b c : Nat} (T : Tensor3 K a b c) :
    zariskiBorderRank T ≤ curveBorderRank T :=
  zariskiBorderRank_le_of_hasZariskiBorderRankLe
    (hasCurveBorderRankLe_implies_zariski_of_isAlgClosed (hasCurveBorderRankLe_curveBorderRank T))

/-- Symbolic matrix of linear forms representing `koszulFlattening p (compressMode1 P T)`
in the polynomial ring `MvPolynomial (Fin a × Fin b × Fin c) K`. -/
noncomputable def koszulSymbolicMatrix {K : Type*} [CommRing K] {m a b c : Nat}
    (p : Nat) (P : Matrix (Fin m) (Fin a) K) :
    Matrix (Fin c × ExtIdx m (p + 1)) (Fin b × ExtIdx m p)
      (MvPolynomial (Fin a × Fin b × Fin c) K) :=
  fun row col =>
    ∑ i' : Fin m, ∑ i : Fin a,
      MvPolynomial.C (P i' i * wedgeCoeff K i' col.2 row.2) * MvPolynomial.X (i, col.1, row.1)

/-- Evaluating `koszulSymbolicMatrix` at `tensorToPoint T` yields the exact matrix
`koszulFlattening p (compressMode1 P T)`. -/
theorem map_eval_koszulSymbolicMatrix {K : Type*} [CommRing K] {m a b c : Nat}
    (p : Nat) (P : Matrix (Fin m) (Fin a) K) (T : Tensor3 K a b c) :
    (koszulSymbolicMatrix p P).map (MvPolynomial.eval (tensorToPoint T)) =
      koszulFlattening p (compressMode1 P T) := by
  ext row col
  simp only [Matrix.map_apply, koszulSymbolicMatrix, koszulFlattening, compressMode1, map_sum,
    map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, tensorToPoint]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Explicit `s × s` minor polynomial of `koszulFlattening p (compressMode1 P T)` in
`MvPolynomial (Fin a × Fin b × Fin c) K`. -/
noncomputable def koszulMinorPoly {K : Type*} [CommRing K] {m a b c s : Nat}
    (p : Nat) (P : Matrix (Fin m) (Fin a) K)
    (rowMap : Fin s → Fin c × ExtIdx m (p + 1))
    (colMap : Fin s → Fin b × ExtIdx m p) :
    MvPolynomial (Fin a × Fin b × Fin c) K :=
  ((koszulSymbolicMatrix p P).submatrix rowMap colMap).det

/-- Evaluating `koszulMinorPoly` at `tensorToPoint T` gives the exact `s × s` minor determinant
of `koszulFlattening p (compressMode1 P T)`. -/
theorem eval_koszulMinorPoly {K : Type*} [CommRing K] {m a b c s : Nat}
    (p : Nat) (P : Matrix (Fin m) (Fin a) K)
    (rowMap : Fin s → Fin c × ExtIdx m (p + 1))
    (colMap : Fin s → Fin b × ExtIdx m p)
    (T : Tensor3 K a b c) :
    MvPolynomial.eval (tensorToPoint T) (koszulMinorPoly p P rowMap colMap) =
      ((koszulFlattening p (compressMode1 P T)).submatrix rowMap colMap).det := by
  unfold koszulMinorPoly
  rw [RingHom.map_det (MvPolynomial.eval (tensorToPoint T))]
  congr 1
  ext i j
  have h := congrFun (congrFun (map_eval_koszulSymbolicMatrix p P T) (rowMap i)) (colMap j)
  simpa [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply] using h

/-- **Zariski Border-Rank Semicontinuity of Koszul Flattenings:** Over **every** field `K`
(and in particular over every algebraically closed field `[IsAlgClosed K]`), if `T` lies in
the Zariski closure of the rank-`≤ r` locus, then every compressed Koszul flattening has rank
at most `r * Nat.choose (m - 1) p`. -/
theorem koszulFlattening_rank_le_of_zariskiBorderRank {K : Type*} [Field K] {m a b c r : Nat}
    (hm : 1 ≤ m) (p : Nat) (P : Matrix (Fin m) (Fin a) K)
    {T : Tensor3 K a b c} (hT : HasZariskiBorderRankLe T r) :
    (koszulFlattening p (compressMode1 P T)).rank ≤ r * Nat.choose (m - 1) p := by
  by_contra hgt
  push Not at hgt
  set k := (koszulFlattening p (compressMode1 P T)).rank
  obtain ⟨rowMap, colMap, hdet_ne⟩ :=
    exists_invertible_submatrix_of_rank_eq (koszulFlattening p (compressMode1 P T))
  have hvanish :
      ∀ S : Tensor3 K a b c, HasBilinearDecomp S r →
        MvPolynomial.eval (tensorToPoint S) (koszulMinorPoly p P rowMap colMap) = 0 := by
    intro S hS
    rw [eval_koszulMinorPoly]
    have hrankS : (koszulFlattening p (compressMode1 P S)).rank < Fintype.card (Fin k) := by
      rw [Fintype.card_fin]
      exact (koszulFlattening_rank_le_of_hasBilinearDecomp hm p
        (hasBilinearDecomp_compressMode1 P hS)).trans_lt hgt
    exact submatrix_det_eq_zero_of_rank_lt hrankS rowMap colMap
  have hzeroT := hT (koszulMinorPoly p P rowMap colMap) hvanish
  rw [eval_koszulMinorPoly] at hzeroT
  exact hdet_ne.2.2.2.ne_zero hzeroT

/-- Zariski border-rank lower bound via compressed Koszul flattenings (over any field `K`,
including `[IsAlgClosed K]`). -/
theorem koszulFlattening_zariskiBorderRank_lb {K : Type*} [Field K] {m a b c : Nat}
    (hm : 1 ≤ m) (p : Nat) (P : Matrix (Fin m) (Fin a) K) (T : Tensor3 K a b c) :
    (koszulFlattening p (compressMode1 P T)).rank ≤
      zariskiBorderRank T * Nat.choose (m - 1) p :=
  koszulFlattening_rank_le_of_zariskiBorderRank hm p P
    (hasZariskiBorderRankLe_zariskiBorderRank T)

/-- **Algebraic-Curve Border-Rank Semicontinuity Over EVERY Field `K` (Including Finite Fields
`𝔽_q`!):** Without even assuming `Infinite K`, `HasCurveBorderRankLe T r` forces
`(koszulFlattening p (compressMode1 P T)).rank ≤ r * Nat.choose (m - 1) p`. -/
theorem koszulFlattening_rank_le_of_curveBorderRank {K : Type*} [Field K] {m a b c r : Nat}
    (hm : 1 ≤ m) (p : Nat) (P : Matrix (Fin m) (Fin a) K)
    {T : Tensor3 K a b c} (hT : HasCurveBorderRankLe T r) :
    (koszulFlattening p (compressMode1 P T)).rank ≤ r * Nat.choose (m - 1) p := by
  have hcomp := hasCurveBorderRankLe_compressMode1 P hT
  rcases hcomp with ⟨e, u, v, w, rem, heq⟩
  by_contra hgt
  push Not at hgt
  set M := koszulFlattening p (compressMode1 P T)
  set k := M.rank
  obtain ⟨rowMap, colMap, hdet_ne⟩ := exists_invertible_submatrix_of_rank_eq M
  let Tpoly : Tensor3 (Polynomial K) m b c :=
    fun i j k' => Polynomial.C (compressMode1 P T i j k') + Polynomial.X * rem i j k'
  let alg : Polynomial K →+* RatFunc K := algebraMap (Polynomial K) (RatFunc K)
  let Trat : Tensor3 (RatFunc K) m b c := fun i j k' => alg (Polynomial.X ^ e * Tpoly i j k')
  have hTrat_decomp : HasBilinearDecomp Trat r := by
    refine ⟨⟨fun t i => alg (u t i), fun t j => alg (v t j), fun t k' => alg (w t k'), ?_⟩⟩
    intro i j k'
    simp only [Trat, Tpoly]
    have hmul : Polynomial.X ^ e * (Polynomial.C (compressMode1 P T i j k') +
        Polynomial.X * rem i j k') =
        Polynomial.X ^ e * Polynomial.C (compressMode1 P T i j k') +
        Polynomial.X ^ (e + 1) * rem i j k' := by
      rw [pow_succ]; ring
    rw [hmul, ← heq i j k', map_sum]
    refine Finset.sum_congr rfl fun t _ => by simp
  have hrank_rat : (koszulFlattening p Trat).rank < Fintype.card (Fin k) := by
    rw [Fintype.card_fin]
    exact (koszulFlattening_rank_le_of_hasBilinearDecomp hm p hTrat_decomp).trans_lt hgt
  have hdet_rat_zero :
      ((koszulFlattening p Trat).submatrix rowMap colMap).det = 0 :=
    submatrix_det_eq_zero_of_rank_lt hrank_rat rowMap colMap
  have hwedge_alg : ∀ (i : Fin m) (S : ExtIdx m p) (T' : ExtIdx m (p + 1)),
      wedgeCoeff (RatFunc K) i S T' = alg (wedgeCoeff (Polynomial K) i S T') := by
    intro i S T'
    simp only [wedgeCoeff, wedgeSign]
    split_ifs <;> simp
  have hmat_alg : koszulFlattening p Trat =
      (((Polynomial.X : Polynomial K) ^ e • koszulFlattening p Tpoly).map alg) := by
    ext row col
    simp only [koszulFlattening, Trat, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum, map_sum, map_mul, hwedge_alg, mul_assoc]
  rw [hmat_alg] at hdet_rat_zero
  have hsub_map :
      ((((Polynomial.X : Polynomial K) ^ e • koszulFlattening p Tpoly).map alg).submatrix
        rowMap colMap).det =
        alg ((((Polynomial.X : Polynomial K) ^ e • koszulFlattening p Tpoly).submatrix
          rowMap colMap).det) := by
    rw [RingHom.map_det alg]
    rfl
  rw [hsub_map] at hdet_rat_zero
  have hdet_poly_zero :
      (((Polynomial.X : Polynomial K) ^ e • koszulFlattening p Tpoly).submatrix
        rowMap colMap).det = 0 :=
    IsFractionRing.injective (Polynomial K) (RatFunc K) (by rw [map_zero]; exact hdet_rat_zero)
  have hsub_smul :
      (((Polynomial.X : Polynomial K) ^ e • koszulFlattening p Tpoly).submatrix rowMap colMap) =
        (Polynomial.X : Polynomial K) ^ e • ((koszulFlattening p Tpoly).submatrix rowMap colMap) := by
    ext i j; simp
  rw [hsub_smul, Matrix.det_smul, Fintype.card_fin] at hdet_poly_zero
  have hXne : ((Polynomial.X : Polynomial K) ^ e) ^ k ≠ 0 :=
    pow_ne_zero k (pow_ne_zero e Polynomial.X_ne_zero)
  have hdet_Tpoly_zero : ((koszulFlattening p Tpoly).submatrix rowMap colMap).det = 0 :=
    (mul_eq_zero.mp (by simpa [smul_eq_mul] using hdet_poly_zero)).resolve_left hXne
  have hwedge_ev0 : ∀ (i : Fin m) (S : ExtIdx m p) (T' : ExtIdx m (p + 1)),
      Polynomial.eval 0 (wedgeCoeff (Polynomial K) i S T') = wedgeCoeff K i S T' := by
    intro i S T'
    simp only [wedgeCoeff, wedgeSign]
    split_ifs <;> simp
  have hev0_mat : (koszulFlattening p Tpoly).map (Polynomial.evalRingHom 0) = M := by
    ext row col
    simp only [Matrix.map_apply, koszulFlattening, Tpoly, M, Polynomial.coe_evalRingHom,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X, zero_mul, add_zero, hwedge_ev0]
  have hdet0 : (M.submatrix rowMap colMap).det = 0 := by
    have h0 := congrArg (Polynomial.evalRingHom 0) hdet_Tpoly_zero
    rw [map_zero, RingHom.map_det] at h0
    convert h0 using 2
    ext i j
    have h := congrFun (congrFun hev0_mat (rowMap i)) (colMap j)
    simpa [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply] using h.symm
  exact hdet_ne.2.2.2.ne_zero hdet0

/-- Algebraic-curve border-rank lower bound via compressed Koszul flattenings over **every**
field `K`. -/
theorem koszulFlattening_curveBorderRank_lb {K : Type*} [Field K] {m a b c : Nat}
    (hm : 1 ≤ m) (p : Nat) (P : Matrix (Fin m) (Fin a) K) (T : Tensor3 K a b c) :
    (koszulFlattening p (compressMode1 P T)).rank ≤
      curveBorderRank T * Nat.choose (m - 1) p :=
  koszulFlattening_rank_le_of_curveBorderRank hm p P (hasCurveBorderRankLe_curveBorderRank T)

/-! ## Section 4: Exact `< 2N` Koszul Flattening Ceiling (`EGOW` Barrier Generalization) -/

/-- Exact binomial identity `(p + 1) * C(m, p + 1) = m * C(m - 1, p)` for `1 ≤ m`. -/
theorem succ_mul_choose_succ_eq {m p : Nat} (hm : 1 ≤ m) :
    (p + 1) * Nat.choose m (p + 1) = m * Nat.choose (m - 1) p := by
  cases m with
  | zero => omega
  | succ k =>
      have h := Nat.add_one_mul_choose_eq k p
      simp only [Nat.add_sub_cancel]
      linarith

/-- Exact binomial identity `(m - p) * C(m, p) = m * C(m - 1, p)` for `1 ≤ m` and `p ≤ m - 1`. -/
theorem sub_mul_choose_eq {m p : Nat} (hm : 1 ≤ m) (_hp : p ≤ m - 1) :
    (m - p) * Nat.choose m p = m * Nat.choose (m - 1) p := by
  have h1 := Nat.choose_succ_right_eq m p
  have h2 := succ_mul_choose_succ_eq (p := p) hm
  linarith

/-- **General Koszul Flattening Ceiling (Exact `Nat` Form):** For every 3-tensor
`T : Tensor3 K m N N` (`1 ≤ m`, `p ≤ m - 1`),
`rank(T^{\wedge p}) * max (m - p) (p + 1) ≤ m * N * C(m - 1, p)`. -/
theorem koszulFlattening_general_ceiling_mul {K : Type*} [Field K] {m N p : Nat}
    (hm : 1 ≤ m) (hp : p ≤ m - 1) (T : Tensor3 K m N N) :
    (koszulFlattening p T).rank * max (m - p) (p + 1) ≤ m * N * Nat.choose (m - 1) p := by
  have hcol : (koszulFlattening p T).rank ≤ N * Nat.choose m p := by
    have h := (koszulFlatteningMeasure K m N N p).rank_le_min_card T
    have hle : (koszulFlattening p T).rank ≤ Fintype.card (Fin N × ExtIdx m p) :=
      le_trans h (min_le_right _ _)
    rwa [Fintype.card_prod, Fintype.card_fin, card_extIdx] at hle
  have hrow : (koszulFlattening p T).rank ≤ N * Nat.choose m (p + 1) := by
    have h := (koszulFlatteningMeasure K m N N p).rank_le_min_card T
    have hle : (koszulFlattening p T).rank ≤ Fintype.card (Fin N × ExtIdx m (p + 1)) :=
      le_trans h (min_le_left _ _)
    rwa [Fintype.card_prod, Fintype.card_fin, card_extIdx] at hle
  rcases max_choice (m - p) (p + 1) with hmax | hmax
  · rw [hmax]
    calc
      (koszulFlattening p T).rank * (m - p)
          ≤ (N * Nat.choose m p) * (m - p) := Nat.mul_le_mul_right _ hcol
      _ = N * ((m - p) * Nat.choose m p) := by ring
      _ = N * (m * Nat.choose (m - 1) p) := by rw [sub_mul_choose_eq hm hp]
      _ = m * N * Nat.choose (m - 1) p := by ring
  · rw [hmax]
    calc
      (koszulFlattening p T).rank * (p + 1)
          ≤ (N * Nat.choose m (p + 1)) * (p + 1) := Nat.mul_le_mul_right _ hrow
      _ = N * ((p + 1) * Nat.choose m (p + 1)) := by ring
      _ = N * (m * Nat.choose (m - 1) p) := by rw [succ_mul_choose_succ_eq hm]
      _ = m * N * Nat.choose (m - 1) p := by ring

/-- **Strict `< 2N` Koszul Flattening Ceiling (All `(m, p)`):** No Koszul flattening on any
`m × N × N` compression can ever prove a border-rank lower bound of `2 N` or higher:
`rank(T^{\wedge p}) < 2 * N * Nat.choose (m - 1) p` for all `1 ≤ N`, `1 ≤ m`, `p ≤ m - 1`. -/
theorem koszulFlattening_strict_twoN_ceiling {K : Type*} [Field K] {m N p : Nat}
    (hm : 1 ≤ m) (hN : 1 ≤ N) (hp : p ≤ m - 1) (T : Tensor3 K m N N) :
    (koszulFlattening p T).rank < 2 * N * Nat.choose (m - 1) p := by
  have hgen := koszulFlattening_general_ceiling_mul hm hp T
  have hmax : m + 1 ≤ 2 * max (m - p) (p + 1) := by omega
  have hpos : 0 < N * Nat.choose (m - 1) p := Nat.mul_pos hN (Nat.choose_pos hp)
  have h1 : (koszulFlattening p T).rank * (m + 1) ≤
      2 * (m * N * Nat.choose (m - 1) p) := by
    calc
      (koszulFlattening p T).rank * (m + 1)
          ≤ (koszulFlattening p T).rank * (2 * max (m - p) (p + 1)) :=
            Nat.mul_le_mul_left _ hmax
      _ = 2 * ((koszulFlattening p T).rank * max (m - p) (p + 1)) := by ring
      _ ≤ 2 * (m * N * Nat.choose (m - 1) p) := Nat.mul_le_mul_left _ hgen
  have h2 : 2 * (m * N * Nat.choose (m - 1) p) <
      (2 * N * Nat.choose (m - 1) p) * (m + 1) := by
    have hrew : (2 * N * Nat.choose (m - 1) p) * (m + 1) =
        2 * (m * N * Nat.choose (m - 1) p) + 2 * (N * Nat.choose (m - 1) p) := by ring
    omega
  exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt h1 h2)

/-- **Exact Optimal `(2p + 1, N, N)` Koszul Ceiling (`(2p + 1) / (p + 1) · N < 2N`):**
On optimal square compressions `m = 2p + 1`, the Koszul lower bound is bounded strictly by
`((2p + 1) / (p + 1)) * N < 2N` over `ℚ`, generalizing the EGOW linear-rank barrier. -/
theorem koszulFlattening_optimal_2p1_ceiling_rat {K : Type*} [Field K] {N p : Nat}
    (hN : 1 ≤ N) (T : Tensor3 K (2 * p + 1) N N) :
    ((koszulFlattening p T).rank : ℚ) / (Nat.choose (2 * p) p : ℚ) ≤
      ((2 * p + 1 : ℚ) / (p + 1 : ℚ)) * (N : ℚ) ∧
    ((2 * p + 1 : ℚ) / (p + 1 : ℚ)) * (N : ℚ) < 2 * (N : ℚ) := by
  have hm : 1 ≤ 2 * p + 1 := by omega
  have hp : p ≤ (2 * p + 1) - 1 := by omega
  have hgen := koszulFlattening_general_ceiling_mul hm hp T
  have hmax : max (2 * p + 1 - p) (p + 1) = p + 1 := by omega
  have hsub : (2 * p + 1) - 1 = 2 * p := by omega
  rw [hmax, hsub] at hgen
  have hc_pos : (0 : ℚ) < (Nat.choose (2 * p) p : ℚ) := by
    exact_mod_cast Nat.choose_pos (show p ≤ 2 * p by omega)
  have hp1_pos : (0 : ℚ) < (p + 1 : ℚ) := by positivity
  have hN_pos : (0 : ℚ) < (N : ℚ) := by exact_mod_cast hN
  constructor
  · rw [div_le_iff₀ hc_pos]
    have hgenQ : ((koszulFlattening p T).rank : ℚ) * (p + 1 : ℚ) ≤
        (2 * p + 1 : ℚ) * (N : ℚ) * (Nat.choose (2 * p) p : ℚ) := by
      exact_mod_cast hgen
    have hmul : ((koszulFlattening p T).rank : ℚ) ≤
        ((2 * p + 1 : ℚ) * (N : ℚ) * (Nat.choose (2 * p) p : ℚ)) / (p + 1 : ℚ) :=
      (le_div_iff₀ hp1_pos).mpr hgenQ
    calc
      ((koszulFlattening p T).rank : ℚ)
          ≤ ((2 * p + 1 : ℚ) * (N : ℚ) * (Nat.choose (2 * p) p : ℚ)) / (p + 1 : ℚ) := hmul
      _ = ((2 * p + 1 : ℚ) / (p + 1 : ℚ)) * (N : ℚ) * (Nat.choose (2 * p) p : ℚ) := by ring
  · have hlt : (2 * p + 1 : ℚ) / (p + 1 : ℚ) < 2 := by
      rw [div_lt_iff₀ hp1_pos]
      linarith
    exact mul_lt_mul_of_pos_right hlt hN_pos

end PNP.KoszulFlatteningTensorCore
