/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SumOfSquaresCoreAndDuality
import PNP.SheraliAdamsCore
import PNP.TreeRefFormulaAndSatUB
import PNP.BinaryRatPolyWordCore
import PNP.SAAndSoSWordVerifiers
import PNP.SoSWordVerifier
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Tactic.Ring

/-!
# O'Donnell (`ITCS 2017`) Bit-Complexity Barrier & `TR20-064` `TreeRef` Obstruction for `SA`/`SoS`

This module formalizes the two key structural results separating low-degree Sum-of-Squares /
Sherali–Adams existence from small proof bit-complexity and clarifying the open status of general
`SA`/`SoS` automatability:

1. **O'Donnell (`ITCS 2017`, `doi:10.4230/LIPIcs.ITCS.2017.59`, *SOS Is Not Obviously Automatizable,
   Even Approximately*) (`Sections 1–3`):**
   - For every `n`, the explicit `(n + 1)`-variable system (`odonnellEqs n`, `odonnellTargetIneq n`,
     `odonnellBallIneq n`) of `O(n)` degree-`≤ 2` polynomial constraints with bounded integer
     coefficients in `[-1, 2]` (`2 x_0 - 1 = 0`, `x_{i+1} - x_i^2 = 0`, `-x_n ≥ 0`, and unit-ball
     Archimedean constraint `1 - ∑ x_i^2 ≥ 0`) is infeasible over every ordered field (`ℚ`, `ℝ`) and
     admits an exact degree-`2` `RealSoSRefutation` (`odonnell_has_deg2_sos_proof`).
   - Nevertheless, every `RealSoSRefutation` (of arbitrary degree, Putinar or Schmüdgen form, exact
     or `ε`-approximate with `ε ≤ 1/2`) requires doubly-exponentially large rational coefficients
     `2^{2^{Ω(n)}}` (`odonnell_sos_doubly_exp_coeff_lb`) and exponential `2^{Ω(n)}` binary bit-length
     under `BinaryRatPolyWordCore` canonical binary rationals (`odonnell_sos_exponential_bit_complexity`).

2. **`ECCC TR20-064` Rev #1 `TreeRef` Low-Degree `SA`/`SoS` Obstruction (`Sections 4–6`):**
   - `de Rezende, Göös, Nordström, Pitassi, Robere, and Sokolov` (*STOC 2021*, `ECCC TR20-064`
     Rev #1) observed that Sherali–Adams (`SA`) refutes the relativized tree-refutation formula
     `TreeRef(F, s)` in `O(log s)` degree (`poly(s, n)` size), obstructing direct `TreeRef`
     `NP`-hardness reductions for automating `SA` or `SoS` (general `SA` and `SoS` non-automatability
     remain open).
   - For `TreeRefFormulaAndSatUB.baseTreeRefCNF F s` and block-lifted `treeRefCNF F s` (`max s 1 < 2^n`),
     the explicit active-slot layer-conservation identity collapses all the way to constant `SA`
     degree `≤ 2` on `baseTreeRefCNF` (`treeRefBaseSAObstruction`) and `≤ 6 ≤ Nat.log2 (max s 1) + 6`
     on `treeRefCNF` (`treeRefSAObstruction`), compiling via `saVerifier_complete_cnf_negCount` and
     `sosVerifier_complete_of_saProof_negCount` into `poly(n, s, |treeRefCNF F s|)` binary verifier
     certificates for **all** `F : CNF n` (both satisfiable and unsatisfiable)
     (`treeRef_low_degree_sa_obstruction`).

We build on `PNP.SumOfSquaresCoreAndDuality`, `PNP.SheraliAdamsCore`, `PNP.TreeRefFormulaAndSatUB`,
`PNP.BinaryRatPolyWordCore`, `PNP.SAAndSoSWordVerifiers`, and `PNP.SoSWordVerifier`, and acknowledge
`cslib-frontier`'s Lean 4 Sum-of-Squares formalization (`SumOfSquares/Basic.lean`,
`SumOfSquares/Positivstellensatz.lean`, and `SumOfSquares/Pigeonhole.lean`, PR `#9425`).
-/

namespace PNP.ODonnellSoSBitComplexity

open Classical
open scoped BigOperators
open PNP.SheraliAdamsCore
open PNP.SumOfSquaresCoreAndDuality
open PNP.TreeRefAndBlockDegreeLB
open PNP.AlgebraicBlockLifting
open PNP.BinaryRatPolyWordCore
open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.DAGResolutionWidthSize
open PNP.DAGResolutionWordCore
open PNP.SAAndSoSWordVerifiers
open PNP.SoSWordVerifier
open PNP.CuttingPlanesWordArith
open PNP.ProofAutomatabilityCore
open PNP.HeytingRefutationLattice
open PNP.PigeonholeTreeResolution hiding Word
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons intSum_append intSum_map
  intSum_congr intSum_add intSum_sub intSum_neg intSum_mul_left intSum_mul_right intSum_const
  intSum_comm)

/-! ## Section 1: O'Donnell's Degree-`≤ 2` Polynomial System & Boundedness -/

/-- Root equality constraint `2 * x_0 - 1 = 0` of O'Donnell's system. -/
noncomputable def odonnellEq0 (n : Nat) : MvPolynomial (Fin (n + 1)) ℚ :=
  MvPolynomial.C 2 * MvPolynomial.X ⟨0, Nat.zero_lt_succ n⟩ - 1

/-- Squaring equality constraint `x_{i+1} - x_i^2 = 0` (`i < n`) of O'Donnell's system. -/
noncomputable def odonnellEqStep (n : Nat) (i : Fin n) : MvPolynomial (Fin (n + 1)) ℚ :=
  MvPolynomial.X ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ -
    (MvPolynomial.X ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ^ 2

/-- Full list of `n + 1` equality constraints of O'Donnell's polynomial system. -/
noncomputable def odonnellEqs (n : Nat) : List (MvPolynomial (Fin (n + 1)) ℚ) :=
  odonnellEq0 n :: (List.finRange n).map (odonnellEqStep n)

/-- Target inequality `-x_n ≥ 0` contradicting positivity `x_n = 2^{-2^n} > 0`. -/
noncomputable def odonnellTargetIneq (n : Nat) : MvPolynomial (Fin (n + 1)) ℚ :=
  -MvPolynomial.X ⟨n, Nat.lt_succ_self n⟩

/-- Archimedean unit-ball inequality `1 - ∑_{i=0}^n x_i^2 ≥ 0`. -/
noncomputable def odonnellBallIneq (n : Nat) : MvPolynomial (Fin (n + 1)) ℚ :=
  1 - ∑ i : Fin (n + 1), (MvPolynomial.X i) ^ 2

private theorem totalDegree_X_le_one {n : Nat} (i : Fin (n + 1)) :
    (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) ℚ).totalDegree ≤ 1 := by
  rw [MvPolynomial.totalDegree_X]

private theorem totalDegree_X_sq_le_two {n : Nat} (i : Fin (n + 1)) :
    ((MvPolynomial.X i : MvPolynomial (Fin (n + 1)) ℚ) ^ 2).totalDegree ≤ 2 := by
  rw [MvPolynomial.totalDegree_X_pow]

/-- `odonnellEq0 n` has total degree at most `1` (hence `≤ 2`). -/
theorem odonnellEq0_totalDegree_le_two (n : Nat) :
    (odonnellEq0 n).totalDegree ≤ 2 := by
  unfold odonnellEq0
  refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ ?_)
  · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
    omega
  · rw [MvPolynomial.totalDegree_one]
    omega

/-- Every squaring constraint `odonnellEqStep n i` has total degree at most `2`. -/
theorem odonnellEqStep_totalDegree_le_two (n : Nat) (i : Fin n) :
    (odonnellEqStep n i).totalDegree ≤ 2 := by
  unfold odonnellEqStep
  exact le_trans (MvPolynomial.totalDegree_sub _ _)
    (max_le (le_trans (totalDegree_X_le_one _) (by omega))
      (totalDegree_X_sq_le_two ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))

/-- `odonnellTargetIneq n` has total degree at most `1` (hence `≤ 2`). -/
theorem odonnellTargetIneq_totalDegree_le_two (n : Nat) :
    (odonnellTargetIneq n).totalDegree ≤ 2 := by
  unfold odonnellTargetIneq
  rw [MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_X]
  omega

/-- `odonnellBallIneq n` has total degree at most `2`. -/
theorem odonnellBallIneq_totalDegree_le_two (n : Nat) :
    (odonnellBallIneq n).totalDegree ≤ 2 := by
  unfold odonnellBallIneq
  refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ ?_)
  · rw [MvPolynomial.totalDegree_one]
    omega
  · exact le_trans (MvPolynomial.totalDegree_finsetSum _ _)
      (Finset.sup_le fun i _ => totalDegree_X_sq_le_two i)

private theorem coeff_X_sq {n : Nat} (i : Fin (n + 1)) (d : Fin (n + 1) →₀ Nat) :
    ((MvPolynomial.X i : MvPolynomial (Fin (n + 1)) ℚ) ^ 2).coeff d =
      if Finsupp.single i 2 = d then 1 else 0 := by
  simpa using (MvPolynomial.coeff_X_pow (R := ℚ) i d 2)

/-- Every constraint in O'Donnell's `(n + 1)`-variable system has total degree `≤ 2` and every
coefficient bounded in absolute value by `2`, with `(odonnellEqs n).length = n + 1`. -/
theorem odonnellSystem_bounded_deg_and_coeffs (n : Nat) :
    (odonnellEqs n).length = n + 1 ∧
    (∀ p ∈ odonnellEqs n, p.totalDegree ≤ 2 ∧ ∀ d, |p.coeff d| ≤ 2) ∧
    ((odonnellTargetIneq n).totalDegree ≤ 2 ∧ ∀ d, |(odonnellTargetIneq n).coeff d| ≤ 2) ∧
    ((odonnellBallIneq n).totalDegree ≤ 2 ∧ ∀ d, |(odonnellBallIneq n).coeff d| ≤ 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [odonnellEqs]
  · intro p hp
    simp only [odonnellEqs, List.mem_cons, List.mem_map, List.mem_finRange] at hp
    rcases hp with rfl | ⟨i, _, rfl⟩
    · refine ⟨odonnellEq0_totalDegree_le_two n, fun d => ?_⟩
      unfold odonnellEq0
      rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
        MvPolynomial.coeff_one]
      split_ifs <;> norm_num
    · refine ⟨odonnellEqStep_totalDegree_le_two n i, fun d => ?_⟩
      unfold odonnellEqStep
      rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_X, coeff_X_sq]
      split_ifs <;> norm_num
  · refine ⟨odonnellTargetIneq_totalDegree_le_two n, fun d => ?_⟩
    unfold odonnellTargetIneq
    rw [MvPolynomial.coeff_neg, abs_neg, MvPolynomial.coeff_X]
    split_ifs <;> norm_num
  · refine ⟨odonnellBallIneq_totalDegree_le_two n, fun d => ?_⟩
    unfold odonnellBallIneq
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sum, MvPolynomial.coeff_one]
    have hsum_cases : (∑ i : Fin (n + 1),
        ((MvPolynomial.X i : MvPolynomial (Fin (n + 1)) ℚ) ^ 2).coeff d) = 0 ∨
        (∑ i : Fin (n + 1),
          ((MvPolynomial.X i : MvPolynomial (Fin (n + 1)) ℚ) ^ 2).coeff d) = 1 := by
      by_cases hex : ∃ i : Fin (n + 1), Finsupp.single i 2 = d
      · obtain ⟨i₀, hi₀⟩ := hex
        right
        have huniq : ∀ j : Fin (n + 1),
            ((MvPolynomial.X j : MvPolynomial (Fin (n + 1)) ℚ) ^ 2).coeff d =
              if j = i₀ then 1 else 0 := by
          intro j
          rw [coeff_X_sq]
          by_cases hj : j = i₀
          · subst hj; simp [hi₀]
          · have hne : Finsupp.single j 2 ≠ d := by
              intro heq
              have hpt := congrArg (fun f => f j) (heq.trans hi₀.symm)
              simp [hj] at hpt
            simp [hj, hne]
        rw [Finset.sum_congr rfl fun j _ => huniq j, Finset.sum_ite_eq']
        simp
      · left
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [coeff_X_sq]
        have hne : Finsupp.single j 2 ≠ d := fun h => hex ⟨j, h⟩
        simp [hne]
    by_cases hd0 : (0 : Fin (n + 1) →₀ Nat) = d
    · have hzero_sum : (∑ i : Fin (n + 1),
          ((MvPolynomial.X i : MvPolynomial (Fin (n + 1)) ℚ) ^ 2).coeff d) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [coeff_X_sq]
        have hne : Finsupp.single j 2 ≠ d := by
          intro heq
          have hval := congrArg (fun f => f j) heq
          rw [← hd0] at hval
          simp at hval
        simp [hne]
      simp only [hd0, ite_true, hzero_sum]
      norm_num
    · simp only [hd0, ite_false]
      cases hsum_cases with
      | inl hs => rw [hs]; norm_num
      | inr hs => rw [hs]; norm_num

/-- Scalar value `a_k = 1 / 2^{2^k}` at index `k`. -/
def odonnellVal (k : Nat) : ℚ :=
  1 / ((2 ^ (2 ^ k) : Nat) : ℚ)

/-- Canonical unique solution `(1/2, 1/4, 1/16, ..., 1/2^{2^n})` to `odonnellEqs n`. -/
def odonnellPoint (n : Nat) : Fin (n + 1) → ℚ :=
  fun i => odonnellVal i.val

/-- Base value `odonnellVal 0 = 1 / 2`. -/
theorem odonnellVal_zero : odonnellVal 0 = 1 / 2 := by
  simp [odonnellVal]

/-- Recurrence `odonnellVal (k + 1) = (odonnellVal k) ^ 2`. -/
theorem odonnellVal_succ (k : Nat) : odonnellVal (k + 1) = (odonnellVal k) ^ 2 := by
  unfold odonnellVal
  have hpow : (2 : Nat) ^ (2 ^ (k + 1)) = ((2 : Nat) ^ (2 ^ k)) ^ 2 := by
    rw [Nat.pow_succ, Nat.pow_mul]
  rw [hpow]
  push_cast
  ring

/-- Positivity `0 < odonnellVal k`. -/
theorem odonnellVal_pos (k : Nat) : 0 < odonnellVal k := by
  unfold odonnellVal
  positivity

/-- Upper bound `odonnellVal k ≤ 1 / 2`. -/
theorem odonnellVal_le_half (k : Nat) : odonnellVal k ≤ 1 / 2 := by
  unfold odonnellVal
  have hpow : (2 : ℚ) ≤ ((2 ^ (2 ^ k) : Nat) : ℚ) := by
    have hk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h2 : 2 ≤ 2 ^ (2 ^ k) := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hk)
    exact_mod_cast h2
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- Coordinate bounds `0 < odonnellPoint n i ≤ 1 / 2` for every `i`. -/
theorem odonnellPoint_coords_bounds (n : Nat) (i : Fin (n + 1)) :
    0 < odonnellPoint n i ∧ odonnellPoint n i ≤ 1 / 2 :=
  ⟨odonnellVal_pos i.val, odonnellVal_le_half i.val⟩

/-- `odonnellPoint n` satisfies every equality constraint in `odonnellEqs n`. -/
theorem odonnellPoint_eqs_zero (n : Nat) :
    ∀ g ∈ odonnellEqs n, MvPolynomial.eval (odonnellPoint n) g = 0 := by
  intro g hg
  simp only [odonnellEqs, List.mem_cons, List.mem_map, List.mem_finRange] at hg
  rcases hg with rfl | ⟨i, _, rfl⟩
  · simp [odonnellEq0, odonnellPoint, odonnellVal_zero]
  · simp [odonnellEqStep, odonnellPoint, odonnellVal_succ]

private theorem pow_two_add_two_le_two_pow (k : Nat) (hk : 1 ≤ k) :
    k + 2 ≤ 2 ^ (k + 1) := by
  induction k with
  | zero => omega
  | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; decide
      · have ih' := ih (Nat.pos_of_ne_zero hk0)
        rw [Nat.pow_succ]
        omega

/-- Sum of `a_i^2` over `0 ≤ i ≤ m` stays strictly below `1/2`: bounded by `1/2 - 1 / 2^{m+2}`. -/
theorem sum_odonnellVal_sq_le (m : Nat) :
    (∑ i ∈ Finset.range (m + 1), (odonnellVal i) ^ 2) ≤
      1 / 2 - 1 / ((2 ^ (m + 2) : Nat) : ℚ) := by
  induction m with
  | zero =>
      simp [odonnellVal]
      norm_num
  | succ m ih =>
      rw [Finset.sum_range_succ]
      have hterm : (odonnellVal (m + 1)) ^ 2 = 1 / ((2 ^ (2 ^ (m + 2)) : Nat) : ℚ) := by
        rw [← odonnellVal_succ]
        unfold odonnellVal
        rfl
      have hexp : m + 3 ≤ 2 ^ (m + 2) := by
        have := pow_two_add_two_le_two_pow (m + 1) (by omega)
        simpa [Nat.add_assoc] using this
      have hle_den : ((2 ^ (m + 3) : Nat) : ℚ) ≤ ((2 ^ (2 ^ (m + 2)) : Nat) : ℚ) := by
        exact_mod_cast Nat.pow_le_pow_right (by decide) hexp
      have hinv : (odonnellVal (m + 1)) ^ 2 ≤ 1 / ((2 ^ (m + 3) : Nat) : ℚ) := by
        rw [hterm]
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hle_den
      have hhalf : (1 / ((2 ^ (m + 3) : Nat) : ℚ)) + (1 / ((2 ^ (m + 3) : Nat) : ℚ)) =
          1 / ((2 ^ (m + 2) : Nat) : ℚ) := by
        rw [Nat.pow_succ]
        push_cast
        field_simp
        ring
      linarith

/-- At `odonnellPoint n`, the Archimedean ball polynomial `odonnellBallIneq n` lies in `(1/2, 1]`. -/
theorem odonnellPoint_ball_bounds (n : Nat) :
    1 / 2 < MvPolynomial.eval (odonnellPoint n) (odonnellBallIneq n) ∧
      MvPolynomial.eval (odonnellPoint n) (odonnellBallIneq n) ≤ 1 := by
  unfold odonnellBallIneq
  simp only [map_sub, map_one, map_sum, map_pow, MvPolynomial.eval_X]
  have hsum_eq : (∑ i : Fin (n + 1), (odonnellPoint n i) ^ 2) =
      ∑ i ∈ Finset.range (n + 1), (odonnellVal i) ^ 2 := by
    simpa [odonnellPoint] using (Fin.sum_univ_eq_sum_range (fun i => (odonnellVal i) ^ 2) (n + 1))
  have hle := sum_odonnellVal_sq_le n
  have hpos_eps : (0 : ℚ) < 1 / ((2 ^ (n + 2) : Nat) : ℚ) := by positivity
  have hnonneg : (0 : ℚ) ≤ ∑ i : Fin (n + 1), (odonnellPoint n i) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [hsum_eq] at hnonneg ⊢
  constructor <;> linarith

/-- O'Donnell's polynomial system `(odonnellEqs n, odonnellTargetIneq n)` is infeasible over
every linearly ordered field `R` (in particular `ℚ` and `ℝ`). -/
theorem odonnellSystem_infeasible_over_ordered_field {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (n : Nat) (x : Fin (n + 1) → R)
    (heqs : ∀ g ∈ odonnellEqs n, MvPolynomial.eval₂Hom (Rat.castHom R) x g = 0)
    (htgt : 0 ≤ MvPolynomial.eval₂Hom (Rat.castHom R) x (odonnellTargetIneq n)) :
    False := by
  have hval : ∀ (k : Nat) (hk : k < n + 1), x ⟨k, hk⟩ = ((odonnellVal k : ℚ) : R) := by
    intro k
    induction k with
    | zero =>
        intro hk
        have h0 := heqs (odonnellEq0 n) (by simp [odonnellEqs])
        simp only [odonnellEq0, map_sub, map_mul, map_ofNat, map_one, MvPolynomial.eval₂Hom_X'] at h0
        have heq0 : (2 : R) * x ⟨0, Nat.zero_lt_succ n⟩ = 1 := sub_eq_zero.mp h0
        have h2ne : (2 : R) ≠ 0 := by norm_num
        have hx0 : x ⟨0, hk⟩ = (1 / 2 : R) := by
          have : (⟨0, hk⟩ : Fin (n + 1)) = ⟨0, Nat.zero_lt_succ n⟩ := rfl
          rw [this]
          exact eq_div_of_mul_eq h2ne (by simpa [mul_comm] using heq0)
        simpa [odonnellVal_zero] using hx0
    | succ k ih =>
        intro hk
        have hstep := heqs (odonnellEqStep n ⟨k, Nat.lt_of_succ_lt_succ hk⟩)
          (by simp [odonnellEqs])
        simp only [odonnellEqStep, map_sub, map_pow, MvPolynomial.eval₂Hom_X'] at hstep
        have hrel : x ⟨k + 1, hk⟩ = (x ⟨k, Nat.lt_succ_of_lt (Nat.lt_of_succ_lt_succ hk)⟩) ^ 2 :=
          sub_eq_zero.mp hstep
        rw [hrel, ih _]
        simpa [odonnellVal_succ] using (map_pow (Rat.castHom R) (odonnellVal k) 2).symm
  have hxn := hval n (Nat.lt_succ_self n)
  simp only [odonnellTargetIneq, map_neg, MvPolynomial.eval₂Hom_X'] at htgt
  rw [hxn] at htgt
  have hpos : (0 : R) < ((odonnellVal n : ℚ) : R) := by
    have hp : (0 : ℚ) < odonnellVal n := odonnellVal_pos n
    exact_mod_cast hp
  linarith

/-! ## Section 2: `RealSoSRefutation` & Explicit Degree-`2` Certificate (`odonnell_has_deg2_sos_proof`) -/

/-- Sum of squares `∑ s ∈ ps, s^2` in `MvPolynomial (Fin (n + 1)) ℚ`. -/
noncomputable def sumSq {n : Nat} (ps : List (MvPolynomial (Fin (n + 1)) ℚ)) :
    MvPolynomial (Fin (n + 1)) ℚ :=
  (ps.map (fun p => p ^ 2)).sum

/-- Inner product `∑ (m, g) ∈ zip ms gs, m * g` for ideal multipliers. -/
noncomputable def idealDot {n : Nat} :
    List (MvPolynomial (Fin (n + 1)) ℚ) →
    List (MvPolynomial (Fin (n + 1)) ℚ) → MvPolynomial (Fin (n + 1)) ℚ
  | [], _ => 0
  | _, [] => 0
  | m :: ms, g :: gs => m * g + idealDot ms gs

/-- Maximum element of a list of natural numbers (`0` when empty). -/
def listMaxNat : List Nat → Nat :=
  List.foldr max 0

/-- Membership implies `x ≤ listMaxNat xs`. -/
theorem le_listMaxNat_of_mem {x : Nat} {xs : List Nat} (hx : x ∈ xs) :
    x ≤ listMaxNat xs := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
      simp only [listMaxNat, List.foldr_cons] at ih ⊢
      rcases List.mem_cons.mp hx with rfl | hy
      · exact le_max_left _ _
      · exact le_trans (ih hy) (le_max_right _ _)

/-- Universal characterization `listMaxNat xs ≤ B ↔ ∀ x ∈ xs, x ≤ B`. -/
theorem listMaxNat_le_iff {B : Nat} {xs : List Nat} :
    listMaxNat xs ≤ B ↔ ∀ x ∈ xs, x ≤ B := by
  constructor
  · intro h x hx
    exact le_trans (le_listMaxNat_of_mem hx) h
  · intro h
    induction xs with
    | nil => simp [listMaxNat]
    | cons y ys ih =>
        simp only [listMaxNat, List.foldr_cons]
        exact max_le (h y (List.mem_cons_self ..)) (ih fun z hz => h z (List.mem_cons_of_mem _ hz))

/-- General Putinar / Schmüdgen Sum-of-Squares certificate proving `certConst ≥ 0` on
O'Donnell's feasible set (`g = 0`, `odonnellTargetIneq ≥ 0`, `odonnellBallIneq ≥ 0`), where
`certConst < 0` (`-1` exact, `-(1 - ε)` for `ε`-approximation) yields refutation. -/
structure RealSoSRefutation (n : Nat) where
  certConst : ℚ
  sqFree : List (MvPolynomial (Fin (n + 1)) ℚ)
  sqTarget : List (MvPolynomial (Fin (n + 1)) ℚ)
  sqBall : List (MvPolynomial (Fin (n + 1)) ℚ)
  sqBoth : List (MvPolynomial (Fin (n + 1)) ℚ)
  eqMults : List (MvPolynomial (Fin (n + 1)) ℚ)
  eqLen : eqMults.length = (odonnellEqs n).length
  identity :
    MvPolynomial.C certConst =
      sumSq sqFree +
      sumSq sqTarget * odonnellTargetIneq n +
      sumSq sqBall * odonnellBallIneq n +
      sumSq sqBoth * odonnellTargetIneq n * odonnellBallIneq n +
      idealDot eqMults (odonnellEqs n)

/-- Maximum total degree of any summand in `P : RealSoSRefutation n`. -/
noncomputable def RealSoSRefutation.degree {n : Nat} (P : RealSoSRefutation n) : Nat :=
  max (listMaxNat (P.sqFree.map (fun s => (s ^ 2).totalDegree)))
    (max (listMaxNat (P.sqTarget.map (fun s => (s ^ 2 * odonnellTargetIneq n).totalDegree)))
      (max (listMaxNat (P.sqBall.map (fun s => (s ^ 2 * odonnellBallIneq n).totalDegree)))
        (max (listMaxNat
            (P.sqBoth.map (fun s => (s ^ 2 * odonnellTargetIneq n * odonnellBallIneq n).totalDegree)))
          (listMaxNat
            (List.zipWith (fun m g => (m * g).totalDegree) P.eqMults (odonnellEqs n))))))

private theorem eval_sumSq_nonneg {n : Nat} (ps : List (MvPolynomial (Fin (n + 1)) ℚ))
    (x : Fin (n + 1) → ℚ) : 0 ≤ MvPolynomial.eval x (sumSq ps) := by
  induction ps with
  | nil => simp [sumSq]
  | cons p ps ih =>
      simp only [sumSq, List.map_cons, List.sum_cons, map_add, map_pow] at ih ⊢
      exact add_nonneg (sq_nonneg _) ih

private theorem eval_idealDot_eq_zero {n : Nat} :
    ∀ (ms gs : List (MvPolynomial (Fin (n + 1)) ℚ)) (x : Fin (n + 1) → ℚ),
      (∀ g ∈ gs, MvPolynomial.eval x g = 0) →
      MvPolynomial.eval x (idealDot ms gs) = 0
  | [], _, _, _ => by change MvPolynomial.eval _ 0 = 0; exact map_zero _
  | _ :: _, [], _, _ => by change MvPolynomial.eval _ 0 = 0; exact map_zero _
  | m :: ms, g :: gs, x, hg => by
      simp only [idealDot, map_add, map_mul]
      have hg0 : MvPolynomial.eval x g = 0 := hg g (List.mem_cons_self ..)
      have hgs : MvPolynomial.eval x (idealDot ms gs) = 0 :=
        eval_idealDot_eq_zero ms gs x fun g' hg' => hg g' (List.mem_cons_of_mem _ hg')
      rw [hg0, hgs]
      ring

/-- Every `RealSoSRefutation` with `certConst < 0` is sound over `ℚ`. -/
theorem RealSoSRefutation.sound {n : Nat} (P : RealSoSRefutation n) (hneg : P.certConst < 0)
    (x : Fin (n + 1) → ℚ)
    (heqs : ∀ g ∈ odonnellEqs n, MvPolynomial.eval x g = 0)
    (htgt : 0 ≤ MvPolynomial.eval x (odonnellTargetIneq n))
    (hball : 0 ≤ MvPolynomial.eval x (odonnellBallIneq n)) :
    False := by
  have hid := congrArg (MvPolynomial.eval x) P.identity
  simp only [MvPolynomial.eval_C, map_add, map_mul] at hid
  have h0 := eval_sumSq_nonneg P.sqFree x
  have h1 := mul_nonneg (eval_sumSq_nonneg P.sqTarget x) htgt
  have h2 := mul_nonneg (eval_sumSq_nonneg P.sqBall x) hball
  have h3 := mul_nonneg (mul_nonneg (eval_sumSq_nonneg P.sqBoth x) htgt) hball
  have h4 := eval_idealDot_eq_zero P.eqMults (odonnellEqs n) x heqs
  linarith

/-- Sum-of-squares representation of `2^e * p^2` over `ℚ` using at most `2` rational squares. -/
noncomputable def twoPowSqWitness {n : Nat} (e : Nat)
    (p : MvPolynomial (Fin (n + 1)) ℚ) : List (MvPolynomial (Fin (n + 1)) ℚ) :=
  if e % 2 = 0 then
    [MvPolynomial.C ((2 ^ (e / 2) : Nat) : ℚ) * p]
  else
    [MvPolynomial.C ((2 ^ (e / 2) : Nat) : ℚ) * p,
     MvPolynomial.C ((2 ^ (e / 2) : Nat) : ℚ) * p]

/-- Correctness of `twoPowSqWitness`: `sumSq (twoPowSqWitness e p) = C (2 ^ e) * p ^ 2`. -/
theorem sumSq_twoPowSqWitness {n : Nat} (e : Nat) (p : MvPolynomial (Fin (n + 1)) ℚ) :
    sumSq (twoPowSqWitness e p) = MvPolynomial.C ((2 ^ e : Nat) : ℚ) * p ^ 2 := by
  unfold twoPowSqWitness
  have hdiv : 2 * (e / 2) + e % 2 = e := Nat.div_add_mod e 2
  split_ifs with he
  · simp only [sumSq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [he, Nat.add_zero] at hdiv
    have hpow : ((2 ^ (e / 2) : Nat) : ℚ) ^ 2 = ((2 ^ e : Nat) : ℚ) := by
      have hnat : ((2 : Nat) ^ (e / 2)) ^ 2 = 2 ^ e := by
        rw [← Nat.pow_mul, Nat.mul_comm, hdiv]
      exact_mod_cast hnat
    calc
      (MvPolynomial.C ((2 ^ (e / 2) : Nat) : ℚ) * p) ^ 2
          = MvPolynomial.C (((2 ^ (e / 2) : Nat) : ℚ) ^ 2) * p ^ 2 := by
        rw [mul_pow, ← map_pow]
      _ = MvPolynomial.C ((2 ^ e : Nat) : ℚ) * p ^ 2 := by rw [hpow]
  · simp only [sumSq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hmod1 : e % 2 = 1 := by omega
    rw [hmod1] at hdiv
    have hpow : 2 * ((2 ^ (e / 2) : Nat) : ℚ) ^ 2 = ((2 ^ e : Nat) : ℚ) := by
      have hnat : (2 : Nat) ^ e = 2 * ((2 : Nat) ^ (e / 2)) ^ 2 := by
        conv_lhs =>
          rw [← hdiv, Nat.add_comm, Nat.pow_add, Nat.pow_one, Nat.mul_comm 2 (e / 2), Nat.pow_mul]
      exact_mod_cast hnat.symm
    calc
      (MvPolynomial.C ((2 ^ (e / 2) : Nat) : ℚ) * p) ^ 2 +
          (MvPolynomial.C ((2 ^ (e / 2) : Nat) : ℚ) * p) ^ 2
          = MvPolynomial.C (2 * ((2 ^ (e / 2) : Nat) : ℚ) ^ 2) * p ^ 2 := by
        simp only [map_mul, map_ofNat, map_pow]
        ring
      _ = MvPolynomial.C ((2 ^ e : Nat) : ℚ) * p ^ 2 := by rw [hpow]

/-- Every square component in `twoPowSqWitness e p` has squared degree `≤ 2 * p.totalDegree`. -/
theorem twoPowSqWitness_deg_le {n : Nat} (e : Nat) (p : MvPolynomial (Fin (n + 1)) ℚ) :
    ∀ s ∈ twoPowSqWitness e p, (s ^ 2).totalDegree ≤ 2 * p.totalDegree := by
  intro s hs
  unfold twoPowSqWitness at hs
  split_ifs at hs <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  · subst hs
    calc
      ((MvPolynomial.C ((2 ^ (e / 2) : Nat) : ℚ) * p) ^ 2).totalDegree
          ≤ (MvPolynomial.C ((2 ^ (e / 2) : Nat) : ℚ) * p).totalDegree +
              (MvPolynomial.C ((2 ^ (e / 2) : Nat) : ℚ) * p).totalDegree := by
        rw [sq]; exact MvPolynomial.totalDegree_mul _ _
      _ ≤ p.totalDegree + p.totalDegree := by
        have h1 : (MvPolynomial.C ((2 ^ (e / 2) : Nat) : ℚ) * p).totalDegree ≤ p.totalDegree := by
          refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
          rw [MvPolynomial.totalDegree_C, Nat.zero_add]
        exact Nat.add_le_add h1 h1
      _ = 2 * p.totalDegree := by omega
  · rcases hs with rfl | rfl <;>
    · calc
        ((MvPolynomial.C ((2 ^ (e / 2) : Nat) : ℚ) * p) ^ 2).totalDegree
            ≤ (MvPolynomial.C ((2 ^ (e / 2) : Nat) : ℚ) * p).totalDegree +
                (MvPolynomial.C ((2 ^ (e / 2) : Nat) : ℚ) * p).totalDegree := by
          rw [sq]; exact MvPolynomial.totalDegree_mul _ _
        _ ≤ p.totalDegree + p.totalDegree := by
          have h1 : (MvPolynomial.C ((2 ^ (e / 2) : Nat) : ℚ) * p).totalDegree ≤ p.totalDegree := by
            refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
            rw [MvPolynomial.totalDegree_C, Nat.zero_add]
          exact Nat.add_le_add h1 h1
        _ = 2 * p.totalDegree := by omega

private noncomputable def odonnellWeight (n k : Nat) : Nat :=
  2 ^ (n - k + 2 ^ k)

private noncomputable def odonnellGapPoly (n k : Nat) (hk : k < n + 1) :
    MvPolynomial (Fin (n + 1)) ℚ :=
  MvPolynomial.X ⟨k, hk⟩ - MvPolynomial.C (odonnellVal k)

private theorem odonnell_telescope_prefix (n m : Nat) (hm : m ≤ n) :
    MvPolynomial.C ((2 ^ n : Nat) : ℚ) * odonnellEq0 n +
      ((List.range m).map (fun k =>
        if hk : k < n then
          MvPolynomial.C ((odonnellWeight n (k + 1) : Nat) : ℚ) *
            (odonnellGapPoly n k (Nat.lt_succ_of_lt hk) ^ 2 +
              odonnellEqStep n ⟨k, hk⟩)
        else 0)).sum =
      MvPolynomial.C ((odonnellWeight n m : Nat) : ℚ) *
        odonnellGapPoly n m (Nat.lt_succ_of_le hm) := by
  induction m with
  | zero =>
      simp only [List.range_zero, List.map_nil, List.sum_nil, add_zero, odonnellWeight,
        Nat.sub_zero, Nat.pow_zero, odonnellEq0, odonnellGapPoly, odonnellVal_zero]
      have hidx : (⟨0, Nat.lt_succ_of_le hm⟩ : Fin (n + 1)) = ⟨0, Nat.zero_lt_succ n⟩ := rfl
      rw [hidx]
      have h2 : (MvPolynomial.C ((2 ^ (n + 1) : Nat) : ℚ) : MvPolynomial (Fin (n + 1)) ℚ) =
          MvPolynomial.C ((2 ^ n : Nat) : ℚ) * MvPolynomial.C 2 := by
        rw [Nat.pow_succ]
        push_cast
        rw [map_mul, map_ofNat]
      have h2half : (MvPolynomial.C 2 : MvPolynomial (Fin (n + 1)) ℚ) *
          MvPolynomial.C (1 / 2 : ℚ) = 1 := by
        rw [← map_mul]
        norm_num
      rw [h2]
      simp only [mul_sub, mul_assoc, h2half, mul_one]
  | succ m ih =>
      have hm' : m ≤ n := Nat.le_of_succ_le hm
      have hm_lt : m < n := hm
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton, ← add_assoc, ih hm']
      simp only [hm_lt, ↓reduceDIte]
      have hw_rel : ((odonnellWeight n m : Nat) : ℚ) =
          2 * odonnellVal m * ((odonnellWeight n (m + 1) : Nat) : ℚ) := by
        unfold odonnellWeight odonnellVal
        have hexp : n - m + 2 ^ m + 2 ^ m = n - (m + 1) + 2 ^ (m + 1) + 1 := by
          have : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
          omega
        have hnat : (2 : Nat) ^ (n - m + 2 ^ m) * 2 ^ (2 ^ m) =
            2 ^ (n - (m + 1) + 2 ^ (m + 1)) * 2 := by
          rw [← Nat.pow_add, hexp, Nat.pow_succ]
        have hpos : ((2 ^ (2 ^ m) : Nat) : ℚ) ≠ 0 := by positivity
        rw [mul_one_div, mul_comm, ← mul_div_assoc, eq_div_iff hpos]
        exact_mod_cast hnat
      rw [hw_rel]
      dsimp only [odonnellGapPoly, odonnellEqStep]
      rw [odonnellVal_succ m]
      have hidx0 : (⟨m, Nat.lt_succ_of_lt hm_lt⟩ : Fin (n + 1)) = ⟨m, Nat.lt_succ_of_le hm'⟩ := rfl
      have hidx1 : (⟨m + 1, Nat.succ_lt_succ hm_lt⟩ : Fin (n + 1)) = ⟨m + 1, Nat.lt_succ_of_le hm⟩ := rfl
      rw [hidx0, hidx1]
      simp only [map_mul, map_ofNat, map_pow]
      ring

private theorem idealDot_map_eq {n : Nat} {α : Type*} (xs : List α)
    (f g : α → MvPolynomial (Fin (n + 1)) ℚ) :
    idealDot (xs.map f) (xs.map g) = (xs.map (fun x => f x * g x)).sum := by
  induction xs with
  | nil => simp [idealDot]
  | cons x xs ih => simp [idealDot, ih]

private theorem sumSq_flatMap {n : Nat} {α : Type*} (xs : List α)
    (f : α → List (MvPolynomial (Fin (n + 1)) ℚ)) :
    sumSq (xs.flatMap f) = (xs.map (fun x => sumSq (f x))).sum := by
  induction xs with
  | nil => simp [sumSq]
  | cons x xs ih =>
      simp only [List.flatMap_cons, List.map_cons, List.sum_cons, ← ih]
      simp [sumSq, List.map_append, List.sum_append]

private theorem map_range_eq_finRange {α : Type*} (n : Nat) (f : Fin n → α)
    (g : Nat → α) (hfg : ∀ k (hk : k < n), g k = f ⟨k, hk⟩) :
    ((List.range n).map g) = ((List.finRange n).map f) := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_range, List.getElem_finRange]
    exact hfg i (by simpa using hi1)

private theorem map_sum_add_distrib {n : Nat} {α : Type*} (xs : List α)
    (f g : α → MvPolynomial (Fin (n + 1)) ℚ) :
    (xs.map f).sum + (xs.map g).sum = (xs.map (fun x => f x + g x)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [← ih]
      ring

/-- **O'Donnell (`ITCS 2017`) Upper Bound:** For every `n`, the degree-`≤ 2` polynomial system
`(odonnellEqs n, odonnellTargetIneq n, odonnellBallIneq n)` admits an explicit degree-`2`
`RealSoSRefutation` certifying `-1 = s_0 + s_target * (-x_n) + ∑ m_j g_j`. -/
theorem odonnell_has_deg2_sos_proof (n : Nat) :
    ∃ P : RealSoSRefutation n,
      P.certConst = -1 ∧ P.degree ≤ 2 ∧ P.sqBall = [] ∧ P.sqBoth = [] := by
  let sqFree : List (MvPolynomial (Fin (n + 1)) ℚ) :=
    (List.finRange n).flatMap fun k =>
      twoPowSqWitness (n - (k.val + 1) + 2 ^ (k.val + 1))
        (odonnellGapPoly n k.val (Nat.lt_succ_of_lt k.isLt))
  let sqTarget : List (MvPolynomial (Fin (n + 1)) ℚ) :=
    twoPowSqWitness (2 ^ n) 1
  let eqMults : List (MvPolynomial (Fin (n + 1)) ℚ) :=
    MvPolynomial.C ((2 ^ n : Nat) : ℚ) ::
      (List.finRange n).map fun k =>
        MvPolynomial.C ((odonnellWeight n (k.val + 1) : Nat) : ℚ)
  have heqLen : eqMults.length = (odonnellEqs n).length := by
    simp [eqMults, odonnellEqs]
  have hid :
      MvPolynomial.C (-1 : ℚ) =
        sumSq sqFree +
        sumSq sqTarget * odonnellTargetIneq n +
        sumSq ([] : List (MvPolynomial (Fin (n + 1)) ℚ)) * odonnellBallIneq n +
        sumSq ([] : List (MvPolynomial (Fin (n + 1)) ℚ)) *
          odonnellTargetIneq n * odonnellBallIneq n +
        idealDot eqMults (odonnellEqs n) := by
    have hsqFree_val : sumSq sqFree =
        ((List.finRange n).map fun k =>
          MvPolynomial.C ((odonnellWeight n (k.val + 1) : Nat) : ℚ) *
            odonnellGapPoly n k.val (Nat.lt_succ_of_lt k.isLt) ^ 2).sum := by
      dsimp only [sqFree]
      rw [sumSq_flatMap]
      congr 1
      exact List.map_congr_left fun k _ => by
        rw [sumSq_twoPowSqWitness]
        rfl
    have hsqTgt_val : sumSq sqTarget * odonnellTargetIneq n =
        MvPolynomial.C ((2 ^ (2 ^ n) : Nat) : ℚ) * odonnellTargetIneq n := by
      dsimp only [sqTarget]
      rw [sumSq_twoPowSqWitness, one_pow, mul_one]
    have hdot_val : idealDot eqMults (odonnellEqs n) =
        MvPolynomial.C ((2 ^ n : Nat) : ℚ) * odonnellEq0 n +
          ((List.finRange n).map fun k =>
            MvPolynomial.C ((odonnellWeight n (k.val + 1) : Nat) : ℚ) *
              odonnellEqStep n k).sum := by
      dsimp only [eqMults, odonnellEqs]
      rw [idealDot, idealDot_map_eq]
    have hsum_combine :
        sumSq sqFree + idealDot eqMults (odonnellEqs n) =
          MvPolynomial.C ((odonnellWeight n n : Nat) : ℚ) *
            odonnellGapPoly n n (Nat.lt_succ_self n) := by
      rw [hsqFree_val, hdot_val]
      have htel := odonnell_telescope_prefix n n (le_refl n)
      have hcomb :
          ((List.finRange n).map fun k =>
            MvPolynomial.C ((odonnellWeight n (k.val + 1) : Nat) : ℚ) *
              odonnellGapPoly n k.val (Nat.lt_succ_of_lt k.isLt) ^ 2).sum +
          ((List.finRange n).map fun k =>
            MvPolynomial.C ((odonnellWeight n (k.val + 1) : Nat) : ℚ) *
              odonnellEqStep n k).sum =
          ((List.range n).map fun k =>
            if hk : k < n then
              MvPolynomial.C ((odonnellWeight n (k + 1) : Nat) : ℚ) *
                (odonnellGapPoly n k (Nat.lt_succ_of_lt hk) ^ 2 +
                  odonnellEqStep n ⟨k, hk⟩)
            else 0).sum := by
        rw [map_range_eq_finRange n
          (fun k : Fin n => MvPolynomial.C ((odonnellWeight n (k.val + 1) : Nat) : ℚ) *
            (odonnellGapPoly n k.val (Nat.lt_succ_of_lt k.isLt) ^ 2 + odonnellEqStep n k))
          _ (fun k hk => by simp only [hk, ↓reduceDIte]), map_sum_add_distrib]
        congr 1
        exact List.map_congr_left fun k _ => by ring
      calc
        ((List.finRange n).map fun k =>
            MvPolynomial.C ((odonnellWeight n (k.val + 1) : Nat) : ℚ) *
              odonnellGapPoly n k.val (Nat.lt_succ_of_lt k.isLt) ^ 2).sum +
          (MvPolynomial.C ((2 ^ n : Nat) : ℚ) * odonnellEq0 n +
            ((List.finRange n).map fun k =>
              MvPolynomial.C ((odonnellWeight n (k.val + 1) : Nat) : ℚ) *
                odonnellEqStep n k).sum)
            = MvPolynomial.C ((2 ^ n : Nat) : ℚ) * odonnellEq0 n +
              (((List.finRange n).map fun k =>
                MvPolynomial.C ((odonnellWeight n (k.val + 1) : Nat) : ℚ) *
                  odonnellGapPoly n k.val (Nat.lt_succ_of_lt k.isLt) ^ 2).sum +
                ((List.finRange n).map fun k =>
                  MvPolynomial.C ((odonnellWeight n (k.val + 1) : Nat) : ℚ) *
                    odonnellEqStep n k).sum) := by ring
        _ = MvPolynomial.C ((odonnellWeight n n : Nat) : ℚ) *
              odonnellGapPoly n n (Nat.lt_succ_self n) := by rw [hcomb, htel]
    have hball0 : sumSq ([] : List (MvPolynomial (Fin (n + 1)) ℚ)) = 0 := by simp [sumSq]
    simp only [hball0, zero_mul, add_zero]
    calc
      MvPolynomial.C (-1 : ℚ)
          = MvPolynomial.C ((2 ^ (2 ^ n) : Nat) : ℚ) *
              (MvPolynomial.X ⟨n, Nat.lt_succ_self n⟩ - MvPolynomial.C (odonnellVal n)) +
            MvPolynomial.C ((2 ^ (2 ^ n) : Nat) : ℚ) * odonnellTargetIneq n := by
        unfold odonnellTargetIneq odonnellVal
        have hne : ((2 ^ (2 ^ n) : Nat) : ℚ) ≠ 0 := by positivity
        rw [mul_sub, ← map_mul, mul_one_div_cancel hne, map_neg, map_one]
        ring
      _ = MvPolynomial.C ((odonnellWeight n n : Nat) : ℚ) *
            odonnellGapPoly n n (Nat.lt_succ_self n) +
            sumSq sqTarget * odonnellTargetIneq n := by
        rw [hsqTgt_val]
        simp [odonnellWeight, odonnellGapPoly]
      _ = (sumSq sqFree + idealDot eqMults (odonnellEqs n)) +
            sumSq sqTarget * odonnellTargetIneq n := by rw [hsum_combine]
      _ = sumSq sqFree + sumSq sqTarget * odonnellTargetIneq n +
            idealDot eqMults (odonnellEqs n) := by ring
  let P : RealSoSRefutation n :=
    { certConst := -1
      sqFree := sqFree
      sqTarget := sqTarget
      sqBall := []
      sqBoth := []
      eqMults := eqMults
      eqLen := heqLen
      identity := hid }
  refine ⟨P, rfl, ?_, rfl, rfl⟩
  dsimp only [RealSoSRefutation.degree, P]
  refine max_le ?_ (max_le ?_ (max_le ?_ (max_le ?_ ?_)))
  · rw [listMaxNat_le_iff]
    intro d hd
    rw [List.mem_map] at hd
    obtain ⟨s, hs, rfl⟩ := hd
    dsimp only [sqFree] at hs
    rw [List.mem_flatMap] at hs
    obtain ⟨k, _, hk⟩ := hs
    have hdeg := twoPowSqWitness_deg_le (n - (k.val + 1) + 2 ^ (k.val + 1))
      (odonnellGapPoly n k.val (Nat.lt_succ_of_lt k.isLt)) s hk
    have hgap : (odonnellGapPoly n k.val (Nat.lt_succ_of_lt k.isLt)).totalDegree ≤ 1 := by
      unfold odonnellGapPoly
      refine le_trans (MvPolynomial.totalDegree_sub _ _)
        (max_le (totalDegree_X_le_one _) ?_)
      rw [MvPolynomial.totalDegree_C]; omega
    omega
  · rw [listMaxNat_le_iff]
    intro d hd
    rw [List.mem_map] at hd
    obtain ⟨s, hs, rfl⟩ := hd
    have hdeg := twoPowSqWitness_deg_le (2 ^ n) (1 : MvPolynomial (Fin (n + 1)) ℚ) s hs
    have h1 : (1 : MvPolynomial (Fin (n + 1)) ℚ).totalDegree = 0 := MvPolynomial.totalDegree_one
    rw [h1] at hdeg
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    have htgt := odonnellTargetIneq_totalDegree_le_two n
    omega
  · simp [listMaxNat]
  · simp [listMaxNat]
  · rw [listMaxNat_le_iff]
    intro d hd
    have hzip : ∀ {α β γ : Type} (f : α → β → γ) (xs : List α) (ys : List β) (z : γ),
        z ∈ List.zipWith f xs ys → ∃ x ∈ xs, ∃ y ∈ ys, f x y = z := by
      intro α β γ f xs
      induction xs with
      | nil => intro ys z hz; cases ys <;> simp at hz
      | cons x xs ih =>
          intro ys z hz
          cases ys with
          | nil => simp at hz
          | cons y ys =>
              simp only [List.zipWith_cons_cons, List.mem_cons] at hz
              rcases hz with rfl | hz'
              · exact ⟨x, List.mem_cons_self .., y, List.mem_cons_self .., rfl⟩
              · obtain ⟨x', hx', y', hy', rfl⟩ := ih ys z hz'
                exact ⟨x', List.mem_cons_of_mem _ hx', y', List.mem_cons_of_mem _ hy', rfl⟩
    obtain ⟨m, hm, g, hg, rfl⟩ := hzip (fun m g => (m * g).totalDegree) eqMults (odonnellEqs n) d hd
    have hm_deg : m.totalDegree = 0 := by
      dsimp only [eqMults] at hm
      rw [List.mem_cons] at hm
      rcases hm with rfl | hm'
      · exact MvPolynomial.totalDegree_C _
      · rw [List.mem_map] at hm'
        obtain ⟨k, _, rfl⟩ := hm'
        exact MvPolynomial.totalDegree_C _
    have hg_deg : g.totalDegree ≤ 2 := by
      simp only [odonnellEqs, List.mem_cons, List.mem_map, List.mem_finRange] at hg
      rcases hg with rfl | ⟨k, _, rfl⟩
      · exact odonnellEq0_totalDegree_le_two n
      · exact odonnellEqStep_totalDegree_le_two n k
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    omega

/-! ## Section 3: Doubly-Exponential Coefficient & Exponential Bit-Length Lower Bounds -/

/-- Rational `ℓ₁`-norm `∑_d |p.coeff d|` of `p : MvPolynomial (Fin (n + 1)) ℚ`. -/
noncomputable def polyL1Norm {n : Nat} (p : MvPolynomial (Fin (n + 1)) ℚ) : ℚ :=
  p.support.sum (fun d => |p.coeff d|)

/-- Nonnegativity `0 ≤ polyL1Norm p`. -/
theorem polyL1Norm_nonneg {n : Nat} (p : MvPolynomial (Fin (n + 1)) ℚ) :
    0 ≤ polyL1Norm p :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem finset_prod_bounds_one {α : Type} (S : Finset α) (f : α → ℚ)
    (hf : ∀ i ∈ S, 0 ≤ f i ∧ f i ≤ 1) :
    0 ≤ ∏ i ∈ S, f i ∧ ∏ i ∈ S, f i ≤ 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
      rw [Finset.prod_insert ha]
      have ha_b := hf a (Finset.mem_insert_self a S)
      have hS_b := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      exact ⟨mul_nonneg ha_b.1 hS_b.1,
        le_trans (mul_le_mul ha_b.2 hS_b.2 hS_b.1 (by norm_num)) (by norm_num)⟩

/-- Since every coordinate of `odonnellPoint n` lies in `[0, 1]`, `|eval (odonnellPoint n) p| ≤ polyL1Norm p`. -/
theorem abs_eval_odonnellPoint_le_polyL1Norm {n : Nat}
    (p : MvPolynomial (Fin (n + 1)) ℚ) :
    |MvPolynomial.eval (odonnellPoint n) p| ≤ polyL1Norm p := by
  rw [MvPolynomial.eval_eq]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine Finset.sum_le_sum fun d _ => ?_
  rw [abs_mul]
  have hprod_bounds := finset_prod_bounds_one d.support (fun i => odonnellPoint n i ^ d i)
    (fun i _ => ⟨pow_nonneg (odonnellPoint_coords_bounds n i).1.le _,
      pow_le_one₀ (odonnellPoint_coords_bounds n i).1.le
        (le_trans (odonnellPoint_coords_bounds n i).2 (by norm_num))⟩)
  rw [abs_of_nonneg hprod_bounds.1]
  exact mul_le_of_le_one_right (abs_nonneg _) hprod_bounds.2

private theorem odonnell_scalar_step {c δ s0 sT sB sBoth b a : ℚ}
    (ha : 0 < a) (hcert : c ≤ -δ)
    (hid : c = s0 + sT * (-a) + sB * b + sBoth * (-a) * b + 0)
    (hs0 : 0 ≤ s0) (hsB_b : 0 ≤ sB * b) (hsBoth : 0 ≤ sBoth) (hb1 : b ≤ 1) :
    δ / a ≤ sT + sBoth := by
  have h1 : δ ≤ (sT + sBoth * b) * a := by linarith
  have h2 : sBoth * b ≤ sBoth := mul_le_of_le_one_right hsBoth hb1
  exact (div_le_iff₀ ha).mpr
    (le_trans h1 (mul_le_mul_of_nonneg_right (add_le_add le_rfl h2) ha.le))

/-- Core evaluation lower bound at `odonnellPoint n`: any `RealSoSRefutation n` with
`P.certConst ≤ -δ` (`0 < δ`, e.g., `δ = 1 - ε`) forces `sumSq P.sqTarget + sumSq P.sqBoth`
to evaluate to at least `δ * 2^{2^n}` at `odonnellPoint n`. -/
theorem odonnell_eval_sos_multiplier_lb {n : Nat} (P : RealSoSRefutation n)
    {δ : ℚ} (_hδ : 0 ≤ δ) (hcert : P.certConst ≤ -δ) :
    δ * ((2 ^ (2 ^ n) : Nat) : ℚ) ≤
      MvPolynomial.eval (odonnellPoint n) (sumSq P.sqTarget + sumSq P.sqBoth) := by
  have hid := congrArg (MvPolynomial.eval (odonnellPoint n)) P.identity
  simp only [MvPolynomial.eval_C, map_add, map_mul] at hid
  have h0 := eval_sumSq_nonneg P.sqFree (odonnellPoint n)
  have hball := odonnellPoint_ball_bounds n
  have hb0 : 0 ≤ MvPolynomial.eval (odonnellPoint n) (odonnellBallIneq n) := by
    have := hball.1
    linarith
  have h2 := mul_nonneg (eval_sumSq_nonneg P.sqBall (odonnellPoint n)) hb0
  have heqs := eval_idealDot_eq_zero P.eqMults (odonnellEqs n) (odonnellPoint n)
    (odonnellPoint_eqs_zero n)
  have htgt_eq : MvPolynomial.eval (odonnellPoint n) (odonnellTargetIneq n) =
      -(1 / ((2 ^ (2 ^ n) : Nat) : ℚ)) := by
    simp [odonnellTargetIneq, odonnellPoint, odonnellVal]
  have hsqB_nn := eval_sumSq_nonneg P.sqBoth (odonnellPoint n)
  rw [htgt_eq, heqs] at hid
  have ha_pos : (0 : ℚ) < 1 / ((2 ^ (2 ^ n) : Nat) : ℚ) := by positivity
  have hstep := odonnell_scalar_step ha_pos hcert hid h0 h2 hsqB_nn hball.2
  have hmul : δ * ((2 ^ (2 ^ n) : Nat) : ℚ) =
      δ / (1 / ((2 ^ (2 ^ n) : Nat) : ℚ)) := by
    rw [div_div_eq_mul_div, div_one]
  rw [hmul, map_add]
  exact hstep

private theorem sum_sq_le_sq_sum {xs : List ℚ} (hxs : ∀ x ∈ xs, 0 ≤ x) :
    (xs.map (fun x => x ^ 2)).sum ≤ xs.sum ^ 2 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      have hx0 := hxs x (List.mem_cons_self ..)
      have hxs0 : ∀ y ∈ xs, 0 ≤ y := fun y hy => hxs y (List.mem_cons_of_mem _ hy)
      have hsum0 : 0 ≤ xs.sum := List.sum_nonneg (fun y hy => hxs0 y hy)
      have ih' := ih hxs0
      nlinarith [mul_nonneg hx0 hsum0]

/-- **O'Donnell (`ITCS 2017`) Doubly-Exponential Coefficient Lower Bound:**
For every `n` and every `ε`-approximate `RealSoSRefutation n` (`ε ≤ 1/2`, i.e., `certConst ≤ -(1 - ε)`),
1. the expanded polynomial `sumSq P.sqTarget + sumSq P.sqBoth` has `ℓ₁`-norm at least `2^{2^n - 1}`,
2. the unexpanded square factor polynomials `P.sqTarget ++ P.sqBoth` have sum of squared `ℓ₁`-norms
   at least `2^{2^n - 1}`, and for `1 ≤ n` have total `ℓ₁`-norm at least `2^{2^{n-1} - 1}`. -/
theorem odonnell_sos_doubly_exp_coeff_lb (n : Nat) (P : RealSoSRefutation n)
    {ε : ℚ} (hε : ε ≤ 1 / 2) (hcert : P.certConst ≤ -(1 - ε)) :
    ((2 ^ (2 ^ n - 1) : Nat) : ℚ) ≤ polyL1Norm (sumSq P.sqTarget + sumSq P.sqBoth) ∧
    ((2 ^ (2 ^ n - 1) : Nat) : ℚ) ≤
      ((P.sqTarget ++ P.sqBoth).map (fun s => polyL1Norm s ^ 2)).sum ∧
    (1 ≤ n → ((2 ^ (2 ^ (n - 1) - 1) : Nat) : ℚ) ≤
      ((P.sqTarget ++ P.sqBoth).map polyL1Norm).sum) := by
  have heval_lb := odonnell_eval_sos_multiplier_lb P (δ := 1 - ε) (by linarith) hcert
  have hpow_half : ((2 ^ (2 ^ n - 1) : Nat) : ℚ) ≤ (1 / 2 : ℚ) * ((2 ^ (2 ^ n) : Nat) : ℚ) := by
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hnat' : 2 * 2 ^ (2 ^ n - 1) = 2 ^ (2 ^ n) := by
      have : 2 ^ n - 1 + 1 = 2 ^ n := by omega
      conv_rhs => rw [← this, Nat.pow_succ, Nat.mul_comm]
    have hq : ((2 ^ (2 ^ n) : Nat) : ℚ) = 2 * ((2 ^ (2 ^ n - 1) : Nat) : ℚ) := by
      exact_mod_cast hnat'.symm
    rw [hq]
    linarith
  have hdelta_half : ((2 ^ (2 ^ n - 1) : Nat) : ℚ) ≤ (1 - ε) * ((2 ^ (2 ^ n) : Nat) : ℚ) := by
    have hpos : (0 : ℚ) ≤ ((2 ^ (2 ^ n) : Nat) : ℚ) := by positivity
    have h1 : (1 / 2 : ℚ) ≤ 1 - ε := by linarith
    exact le_trans hpow_half (mul_le_mul_of_nonneg_right h1 hpos)
  have hlb : ((2 ^ (2 ^ n - 1) : Nat) : ℚ) ≤
      MvPolynomial.eval (odonnellPoint n) (sumSq P.sqTarget + sumSq P.sqBoth) :=
    le_trans hdelta_half heval_lb
  have hpoly : ((2 ^ (2 ^ n - 1) : Nat) : ℚ) ≤ polyL1Norm (sumSq P.sqTarget + sumSq P.sqBoth) := by
    have habs := abs_eval_odonnellPoint_le_polyL1Norm (sumSq P.sqTarget + sumSq P.sqBoth)
    exact le_trans hlb (le_trans (le_abs_self _) habs)
  have hsq_eval : ∀ (ps : List (MvPolynomial (Fin (n + 1)) ℚ)),
      MvPolynomial.eval (odonnellPoint n) (sumSq ps) ≤
        (ps.map (fun s => polyL1Norm s ^ 2)).sum := by
    intro ps
    induction ps with
    | nil => simp [sumSq]
    | cons s ps ih =>
        simp only [sumSq, List.map_cons, List.sum_cons, map_add, map_pow] at ih ⊢
        have hs1 := abs_eval_odonnellPoint_le_polyL1Norm s
        have hs2 : (MvPolynomial.eval (odonnellPoint n) s) ^ 2 ≤ polyL1Norm s ^ 2 :=
          sq_le_sq' (neg_le_of_abs_le hs1) (le_of_abs_le hs1)
        exact add_le_add hs2 ih
  have hsq_comb : ((2 ^ (2 ^ n - 1) : Nat) : ℚ) ≤
      ((P.sqTarget ++ P.sqBoth).map (fun s => polyL1Norm s ^ 2)).sum := by
    have hadd :
        ((P.sqTarget ++ P.sqBoth).map (fun s => polyL1Norm s ^ 2)).sum =
          (P.sqTarget.map (fun s => polyL1Norm s ^ 2)).sum +
            (P.sqBoth.map (fun s => polyL1Norm s ^ 2)).sum := by
      simp [List.map_append, List.sum_append]
    rw [hadd]
    rw [map_add] at hlb
    exact le_trans hlb (add_le_add (hsq_eval P.sqTarget) (hsq_eval P.sqBoth))
  refine ⟨hpoly, hsq_comb, ?_⟩
  intro hn
  have hss := sum_sq_le_sq_sum (xs := (P.sqTarget ++ P.sqBoth).map polyL1Norm) (fun x hx => by
    rw [List.mem_map] at hx
    obtain ⟨s, _, rfl⟩ := hx
    exact polyL1Norm_nonneg s)
  have hmap : ((P.sqTarget ++ P.sqBoth).map polyL1Norm).map (fun x => x ^ 2) =
      (P.sqTarget ++ P.sqBoth).map (fun s => polyL1Norm s ^ 2) := by
    simp [List.map_map, Function.comp_def]
  rw [hmap] at hss
  have hsq_half :
      (((2 ^ (2 ^ (n - 1) - 1) : Nat) : ℚ) ^ 2) ≤ ((2 ^ (2 ^ n - 1) : Nat) : ℚ) := by
    have hexp : 2 * (2 ^ (n - 1) - 1) ≤ 2 ^ n - 1 := by
      have hpow_sub : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
      have hpow_n : 2 ^ n = 2 * 2 ^ (n - 1) := by
        have : n = n - 1 + 1 := by omega
        conv_lhs => rw [this, Nat.pow_succ, Nat.mul_comm]
      omega
    have hnat : ((2 : Nat) ^ (2 ^ (n - 1) - 1)) ^ 2 ≤ 2 ^ (2 ^ n - 1) := by
      rw [← Nat.pow_mul, Nat.mul_comm]
      exact Nat.pow_le_pow_right (by decide) hexp
    exact_mod_cast hnat
  have hsum_nn : 0 ≤ ((P.sqTarget ++ P.sqBoth).map polyL1Norm).sum :=
    List.sum_nonneg fun x hx => by
      rw [List.mem_map] at hx
      obtain ⟨s, _, rfl⟩ := hx
      exact polyL1Norm_nonneg s
  have hsq_total : (((2 ^ (2 ^ (n - 1) - 1) : Nat) : ℚ) ^ 2) ≤
      (((P.sqTarget ++ P.sqBoth).map polyL1Norm).sum) ^ 2 :=
    le_trans hsq_half (le_trans hsq_comb hss)
  exact le_of_sq_le_sq hsq_total hsum_nn

/-- A canonical binary-encoded multivariate rational term `(monom, ratW)` using `BinaryRatPolyWordCore`. -/
structure BinaryRatTerm (n : Nat) where
  monom : Fin (n + 1) →₀ Nat
  ratW : BWord
  canon : isCanonRatB ratW = true

/-- Decoded `MvPolynomial (Fin (n + 1)) ℚ` of a list of `BinaryRatTerm n` entries. -/
noncomputable def decodeBinaryRatTerms {n : Nat} (ts : List (BinaryRatTerm n)) :
    MvPolynomial (Fin (n + 1)) ℚ :=
  (ts.map (fun t => MvPolynomial.monomial t.monom (decodeRatB t.ratW))).sum

/-- Binary rational bit-length of a list of `BinaryRatTerm n` entries (`≥ 1` bit + word length per term). -/
def binaryRatTermsBitLen {n : Nat} (ts : List (BinaryRatTerm n)) : Nat :=
  (ts.map (fun t => t.ratW.length + 1)).sum

/-- Total binary rational bit-length across a list of encoded witness polynomials. -/
def binaryPolyListBitLen {n : Nat} (enc : List (List (BinaryRatTerm n))) : Nat :=
  (enc.map binaryRatTermsBitLen).sum

private theorem decodeNatB_lt_two_pow (w : BWord) : decodeNatB w < 2 ^ w.length := by
  induction w with
  | nil => simp [decodeNatB]
  | cons b w ih =>
      simp only [decodeNatB, List.foldr_cons, List.length_cons, Nat.pow_succ] at ih ⊢
      cases b <;> simp <;> omega

private theorem natAbs_decodeIntB_lt_two_pow (w : BWord) :
    (decodeIntB w).natAbs < 2 ^ w.length := by
  have hs := sndWord_length_le w
  unfold decodeIntB
  split_ifs with hneg
  · rw [Int.natAbs_neg, Int.natAbs_natCast]
    exact lt_of_lt_of_le (decodeNatB_lt_two_pow (sndWord w))
      (Nat.pow_le_pow_right (by decide) hs)
  · rw [Int.natAbs_natCast]
    exact lt_of_lt_of_le (decodeNatB_lt_two_pow (sndWord w))
      (Nat.pow_le_pow_right (by decide) hs)

/-- Every canonical binary rational `rW` (`isCanonRatB rW = true`) satisfies
`|decodeRatB rW| < 2 ^ rW.length`. -/
theorem abs_decodeRatB_lt_two_pow {rW : BWord} (hr : isCanonRatB rW = true) :
    |decodeRatB rW| < ((2 ^ rW.length : Nat) : ℚ) := by
  have hden := decodeRatB_den_pos hr
  have hf := fstWord_length_le rW
  unfold decodeRatB
  rw [abs_div, abs_of_pos (show (0 : ℚ) < ((decodeNatB (sndWord rW) : Nat) : ℚ) by
    exact_mod_cast hden)]
  have hnum_lt : |(decodeIntB (fstWord rW) : ℚ)| < ((2 ^ rW.length : Nat) : ℚ) := by
    have hnat : (decodeIntB (fstWord rW)).natAbs < 2 ^ rW.length :=
      lt_of_lt_of_le (natAbs_decodeIntB_lt_two_pow (fstWord rW))
        (Nat.pow_le_pow_right (by decide) hf)
    have hcast : |(decodeIntB (fstWord rW) : ℚ)| = ((decodeIntB (fstWord rW)).natAbs : ℚ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [hcast]
    exact_mod_cast hnat
  have hden_ge : (1 : ℚ) ≤ ((decodeNatB (sndWord rW) : Nat) : ℚ) := by exact_mod_cast hden
  exact lt_of_le_of_lt (div_le_self (abs_nonneg _) hden_ge) hnum_lt

private theorem polyL1Norm_add_le {n : Nat} (p q : MvPolynomial (Fin (n + 1)) ℚ) :
    polyL1Norm (p + q) ≤ polyL1Norm p + polyL1Norm q := by
  unfold polyL1Norm
  have hp_sub : p.support ⊆ p.support ∪ q.support := Finset.subset_union_left
  have hq_sub : q.support ⊆ p.support ∪ q.support := Finset.subset_union_right
  have hpq_sub : (p + q).support ⊆ p.support ∪ q.support := MvPolynomial.support_add
  calc
    (p + q).support.sum (fun d => |(p + q).coeff d|)
        ≤ (p.support ∪ q.support).sum (fun d => |(p + q).coeff d|) :=
      Finset.sum_le_sum_of_subset_of_nonneg hpq_sub (fun _ _ _ => abs_nonneg _)
    _ ≤ (p.support ∪ q.support).sum (fun d => |p.coeff d| + |q.coeff d|) := by
      refine Finset.sum_le_sum fun d _ => ?_
      have hadd : (p + q).coeff d = p.coeff d + q.coeff d := by simp
      rw [hadd]
      exact abs_add_le _ _
    _ = (p.support ∪ q.support).sum (fun d => |p.coeff d|) +
          (p.support ∪ q.support).sum (fun d => |q.coeff d|) :=
      Finset.sum_add_distrib
    _ = p.support.sum (fun d => |p.coeff d|) + q.support.sum (fun d => |q.coeff d|) := by
      congr 1
      · refine (Finset.sum_subset hp_sub fun d _ hd => ?_).symm
        simp [MvPolynomial.notMem_support_iff.mp hd]
      · refine (Finset.sum_subset hq_sub fun d _ hd => ?_).symm
        simp [MvPolynomial.notMem_support_iff.mp hd]

private theorem polyL1Norm_zero {n : Nat} :
    polyL1Norm (0 : MvPolynomial (Fin (n + 1)) ℚ) = 0 := by
  simp [polyL1Norm]

private theorem polyL1Norm_monomial_le {n : Nat} (m : Fin (n + 1) →₀ Nat) (c : ℚ) :
    polyL1Norm (MvPolynomial.monomial m c) ≤ |c| := by
  unfold polyL1Norm
  by_cases hc : c = 0
  · subst hc
    rw [MvPolynomial.monomial_zero, abs_zero]
    simp
  · simp only [MvPolynomial.support_monomial, hc, ↓reduceIte, Finset.sum_singleton,
      MvPolynomial.coeff_monomial]
    exact le_rfl

private theorem polyL1Norm_decodeBinaryRatTerms_le {n : Nat} (ts : List (BinaryRatTerm n)) :
    polyL1Norm (decodeBinaryRatTerms ts) ≤ (ts.map (fun t => |decodeRatB t.ratW|)).sum := by
  induction ts with
  | nil =>
      change polyL1Norm 0 ≤ 0
      rw [polyL1Norm_zero]
  | cons t ts ih =>
      change polyL1Norm (MvPolynomial.monomial t.monom (decodeRatB t.ratW) +
        decodeBinaryRatTerms ts) ≤ |decodeRatB t.ratW| + (ts.map (fun t => |decodeRatB t.ratW|)).sum
      exact le_trans (polyL1Norm_add_le _ _)
        (add_le_add (polyL1Norm_monomial_le t.monom (decodeRatB t.ratW)) ih)

private theorem list_sum_le_of_map {α : Type*} (xs : List α) (f g : α → ℚ)
    (h : ∀ x ∈ xs, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (h x (List.mem_cons_self ..))
        (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem sum_map_mul_const_q {α : Type*} (xs : List α) (f : α → Nat) (C : Nat) :
    (xs.map (fun x => ((f x * C : Nat) : ℚ))).sum = (((xs.map f).sum * C : Nat) : ℚ) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      push_cast
      ring

/-- **O'Donnell (`ITCS 2017`) Exponential Binary Bit-Complexity Lower Bound:**
For every `1 ≤ n`, every `ε`-approximate `RealSoSRefutation n` (`ε ≤ 1/2`), and every canonical
`BinaryRatPolyWordCore` encoding `enc` of the `SoS` multiplier polynomials `P.sqTarget ++ P.sqBoth`,
its total binary rational bit-length `L := binaryPolyListBitLen enc` satisfies
`2 ^ (n - 1) ≤ 2 * L + 1` (i.e., `L ≥ Ω(2^n)` bits). -/
theorem odonnell_sos_exponential_bit_complexity {n : Nat} (hn : 1 ≤ n)
    (P : RealSoSRefutation n) {ε : ℚ} (hε : ε ≤ 1 / 2) (hcert : P.certConst ≤ -(1 - ε))
    (enc : List (List (BinaryRatTerm n)))
    (henc : enc.map decodeBinaryRatTerms = P.sqTarget ++ P.sqBoth) :
    2 ^ (n - 1) ≤ 2 * binaryPolyListBitLen enc + 1 := by
  have hcoeff := (odonnell_sos_doubly_exp_coeff_lb n P hε hcert).2.2 hn
  generalize hL_eq : binaryPolyListBitLen enc = L
  have hsum_terms_le :
      ((P.sqTarget ++ P.sqBoth).map polyL1Norm).sum ≤
        (enc.map (fun ts => (ts.map (fun t => |decodeRatB t.ratW|)).sum)).sum := by
    rw [← henc]
    clear henc hcoeff hL_eq
    induction enc with
    | nil => simp
    | cons ts enc' ih =>
        simp only [List.map_cons, List.sum_cons]
        exact add_le_add (polyL1Norm_decodeBinaryRatTerms_le ts) ih
  have hterm_len_le : ∀ ts ∈ enc, ∀ t ∈ ts, t.ratW.length + 1 ≤ L := by
    intro ts hts t ht
    have h1 : t.ratW.length + 1 ≤ binaryRatTermsBitLen ts := by
      unfold binaryRatTermsBitLen
      have hmem : t.ratW.length + 1 ∈ ts.map (fun x => x.ratW.length + 1) :=
        List.mem_map.mpr ⟨t, ht, rfl⟩
      exact List.le_sum_of_mem hmem
    have h2 : binaryRatTermsBitLen ts ≤ L := by
      rw [← hL_eq]
      have hmem : binaryRatTermsBitLen ts ∈ enc.map binaryRatTermsBitLen :=
        List.mem_map.mpr ⟨ts, hts, rfl⟩
      exact List.le_sum_of_mem hmem
    omega
  have hbound_enc :
      (enc.map (fun ts => (ts.map (fun t => |decodeRatB t.ratW|)).sum)).sum ≤
        ((L * 2 ^ L : Nat) : ℚ) := by
    have hper : ∀ ts ∈ enc,
        (ts.map (fun t => |decodeRatB t.ratW|)).sum ≤
          ((binaryRatTermsBitLen ts * 2 ^ L : Nat) : ℚ) := by
      intro ts hts
      have hts_el : ∀ t ∈ ts, |decodeRatB t.ratW| ≤ ((2 ^ L : Nat) : ℚ) := by
        intro t ht
        have hlt := abs_decodeRatB_lt_two_pow t.canon
        have hlen : t.ratW.length ≤ L := by
          have := hterm_len_le ts hts t ht
          omega
        exact le_trans hlt.le (by exact_mod_cast Nat.pow_le_pow_right (by decide) hlen)
      have hts_len_le : ∀ xs : List (BinaryRatTerm n), xs.length ≤ binaryRatTermsBitLen xs := by
        intro xs
        induction xs with
        | nil => simp [binaryRatTermsBitLen]
        | cons t' xs' ih' =>
            simp only [binaryRatTermsBitLen, List.length_cons, List.map_cons, List.sum_cons] at ih' ⊢
            rw [Nat.add_comm (t'.ratW.length + 1)]
            exact Nat.add_le_add ih' (Nat.le_add_left _ _)
      calc
        (ts.map (fun t => |decodeRatB t.ratW|)).sum
            ≤ (ts.map (fun _ => ((2 ^ L : Nat) : ℚ))).sum :=
          list_sum_le_of_map ts (fun t => |decodeRatB t.ratW|) (fun _ => ((2 ^ L : Nat) : ℚ))
            (fun t ht => hts_el t ht)
        _ = (ts.length : ℚ) * ((2 ^ L : Nat) : ℚ) := by simp
        _ ≤ ((binaryRatTermsBitLen ts : Nat) : ℚ) * ((2 ^ L : Nat) : ℚ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hts_len_le ts) (by positivity)
        _ = ((binaryRatTermsBitLen ts * 2 ^ L : Nat) : ℚ) := by push_cast; ring
    have hsum_per :
        (enc.map (fun ts => (ts.map (fun t => |decodeRatB t.ratW|)).sum)).sum ≤
          (enc.map (fun ts => ((binaryRatTermsBitLen ts * 2 ^ L : Nat) : ℚ))).sum :=
      list_sum_le_of_map enc (fun ts => (ts.map (fun t => |decodeRatB t.ratW|)).sum)
        (fun ts => ((binaryRatTermsBitLen ts * 2 ^ L : Nat) : ℚ))
        (fun ts hts => hper ts hts)
    refine le_trans hsum_per ?_
    have henc_sum : (enc.map binaryRatTermsBitLen).sum = L := by simpa [binaryPolyListBitLen] using hL_eq
    simpa [henc_sum] using (sum_map_mul_const_q enc binaryRatTermsBitLen (2 ^ L)).le
  have hL_pow : L ≤ 2 ^ L := Nat.lt_two_pow_self.le
  have h2pow_q : ((2 ^ (2 ^ (n - 1) - 1) : Nat) : ℚ) ≤ ((2 ^ (2 * L) : Nat) : ℚ) := by
    refine le_trans hcoeff (le_trans hsum_terms_le (le_trans hbound_enc ?_))
    have hnat : L * 2 ^ L ≤ 2 ^ (2 * L) := by
      calc
        L * 2 ^ L ≤ 2 ^ L * 2 ^ L := Nat.mul_le_mul_right _ hL_pow
        _ = 2 ^ (L + L) := (Nat.pow_add 2 L L).symm
        _ = 2 ^ (2 * L) := by congr 1; omega
    exact_mod_cast hnat
  have h2pow_nat : 2 ^ (2 ^ (n - 1) - 1) ≤ 2 ^ (2 * L) := by exact_mod_cast h2pow_q
  have hexp : 2 ^ (n - 1) - 1 ≤ 2 * L := (Nat.pow_le_pow_iff_right (by decide)).mp h2pow_nat
  omega

/-! ## Section 4: `MLPoly` Möbius Inversion & General `SA` `disjointSum` Identities -/

private theorem intSum_zero_of_all {α : Type} (xs : List α) (f : α → Int)
    (hf : ∀ x ∈ xs, f x = 0) : intSum xs f = 0 := by
  induction xs with
  | nil => exact intSum_nil f
  | cons x xs ih =>
      rw [intSum_cons, hf x (List.mem_cons_self ..),
        ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))]
      omega

private theorem intSum_single_nodup_local {α : Type} [DecidableEq α] (xs : List α)
    (hnd : xs.Nodup) {x₀ : α} (hx₀ : x₀ ∈ xs) (g : α → Int) :
    intSum xs (fun x => if x = x₀ then g x else 0) = g x₀ := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
      rw [intSum_cons]
      rcases List.nodup_cons.mp hnd with ⟨hnx, hnd'⟩
      rcases List.mem_cons.mp hx₀ with rfl | hmem
      · have hz : intSum xs (fun x => if x = x₀ then g x else 0) = 0 :=
          intSum_zero_of_all xs _ fun y hy => by
            have hne_y : y ≠ x₀ := fun h => hnx (h ▸ hy)
            simp [hne_y]
        rw [hz]
        simp
      · have hne : x ≠ x₀ := fun h => hnx (h ▸ hmem)
        simp only [hne, ite_false, ih hnd' hmem]
        omega

private theorem intSum_split_at {α : Type} [DecidableEq α] (xs : List α)
    (hnd : xs.Nodup) {x₀ : α} (hx₀ : x₀ ∈ xs) (g : α → Int) :
    intSum xs g = g x₀ + intSum xs (fun x => if x = x₀ then 0 else g x) := by
  have h1 : intSum xs g =
      intSum xs (fun x => (if x = x₀ then g x else 0) + (if x = x₀ then 0 else g x)) := by
    refine intSum_congr fun x _ => ?_
    split_ifs <;> omega
  rw [h1, intSum_add, intSum_single_nodup_local xs hnd hx₀ g]

private theorem intSum_const_zero_of_not_mem {n : Nat} (p : MLPoly n) (m : Monomial n)
    (hm : m ∉ p.terms.map Prod.fst) : p.coeff m = 0 := by
  dsimp only [MLPoly.coeff]
  refine intSum_zero_of_all p.terms _ fun mc hmc => ?_
  have hne : mc.1 ≠ m := fun h => hm (List.mem_map.mpr ⟨mc, hmc, h⟩)
  simp [hne]

private theorem isMonoSorted_lt_of_mem {n : Nat} :
    ∀ {u : Fin n} {vs : List (Fin n)},
      IsMonoSorted (u :: vs) = true → ∀ v ∈ vs, u.val < v.val
  | _, [], _, _, hv => nomatch hv
  | u, v :: rest, hs, w, hw => by
      have hdec : decide (u.val < v.val) = true ∧ IsMonoSorted (v :: rest) = true := by
        simpa [IsMonoSorted, Bool.and_eq_true] using hs
      have huv : u.val < v.val := of_decide_eq_true hdec.1
      rcases List.mem_cons.mp hw with rfl | hrest
      · exact huv
      · exact Nat.lt_trans huv (isMonoSorted_lt_of_mem hdec.2 w hrest)

private theorem isMonoSorted_nodup {n : Nat} :
    ∀ {xs : List (Fin n)}, IsMonoSorted xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_singleton _
  | u :: v :: rest, hs => by
      have hdec : decide (u.val < v.val) = true ∧ IsMonoSorted (v :: rest) = true := by
        simpa [IsMonoSorted, Bool.and_eq_true] using hs
      refine List.nodup_cons.mpr ⟨fun hmem => ?_, isMonoSorted_nodup hdec.2⟩
      exact Nat.lt_irrefl u.val (isMonoSorted_lt_of_mem hs u hmem)

/-- **Multilinear Polynomial Möbius Uniqueness:** if two multilinear polynomials `p, q : MLPoly n`
evaluate identically on all Boolean assignments `{0, 1}^n`, they are coefficient-wise equivalent. -/
theorem mlPoly_equiv_of_forall_eval {n : Nat} {p q : MLPoly n}
    (h : ∀ a : Assignment n, p.eval a = q.eval a) : p.Equiv q := by
  let S := dedupLits ((p.terms ++ q.terms).map Prod.fst)
  have hnd : S.Nodup := nodup_dedupLits _
  have hpS : ∀ mc ∈ p.terms, mc.1 ∈ S := fun mc hm =>
    mem_dedupLits.mpr (List.mem_map.mpr ⟨mc, List.mem_append_left _ hm, rfl⟩)
  have hqS : ∀ mc ∈ q.terms, mc.1 ∈ S := fun mc hm =>
    mem_dedupLits.mpr (List.mem_map.mpr ⟨mc, List.mem_append_right _ hm, rfl⟩)
  have hstrong : ∀ k : Nat, ∀ m : Monomial n, m.vars.length ≤ k → p.coeff m = q.coeff m := by
    intro k
    induction k with
    | zero =>
        intro m hm0
        have hm_nil : m.vars = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hm0)
        by_cases hmS : m ∈ S
        · let a₀ : Assignment n := fun _ => false
          have hev := h a₀
          simp only [MLPoly.eval] at hev
          have hfp := MLPoly.intSum_terms_eq_on_support p S hnd hpS
            (fun m' => if m'.eval a₀ then 1 else 0)
          have hfq := MLPoly.intSum_terms_eq_on_support q S hnd hqS
            (fun m' => if m'.eval a₀ then 1 else 0)
          have hp_eq : intSum p.terms (fun mc => if mc.1.eval a₀ then mc.2 else 0) =
              intSum p.terms (fun mc => mc.2 * (if mc.1.eval a₀ then 1 else 0)) :=
            intSum_congr fun mc _ => by cases mc.1.eval a₀ <;> simp
          have hq_eq : intSum q.terms (fun mc => if mc.1.eval a₀ then mc.2 else 0) =
              intSum q.terms (fun mc => mc.2 * (if mc.1.eval a₀ then 1 else 0)) :=
            intSum_congr fun mc _ => by cases mc.1.eval a₀ <;> simp
          rw [hp_eq, hfp, hq_eq, hfq] at hev
          have hev_m : m.eval a₀ = true := by simp [Monomial.eval, hm_nil]
          have hother : ∀ m' ∈ S, m' ≠ m →
              (if m'.eval a₀ then 1 else 0 : Int) = 0 := by
            intro m' _ hne
            have hne_nil : m'.vars ≠ [] := fun hnil =>
              hne (Monomial.ext_mem fun v => by simp [hnil, hm_nil])
            obtain ⟨v, rest, hcons⟩ := List.exists_cons_of_ne_nil hne_nil
            simp [Monomial.eval, hcons, a₀]
          have hsp := intSum_split_at S hnd hmS
            (fun m' => p.coeff m' * (if m'.eval a₀ then 1 else 0))
          have hsq := intSum_split_at S hnd hmS
            (fun m' => q.coeff m' * (if m'.eval a₀ then 1 else 0))
          rw [hsp, hsq] at hev
          have hp_rest : intSum S (fun m' => if m' = m then 0 else
              p.coeff m' * (if m'.eval a₀ then 1 else 0)) = 0 :=
            intSum_zero_of_all S _ fun m' hm' => by
              by_cases heq : m' = m
              · simp [heq]
              · simp [heq, hother m' hm' heq]
          have hq_rest : intSum S (fun m' => if m' = m then 0 else
              q.coeff m' * (if m'.eval a₀ then 1 else 0)) = 0 :=
            intSum_zero_of_all S _ fun m' hm' => by
              by_cases heq : m' = m
              · simp [heq]
              · simp [heq, hother m' hm' heq]
          rw [hp_rest, hq_rest, hev_m] at hev
          simp only [ite_true, mul_one, Int.add_zero] at hev
          exact hev
        · have hnotp : m ∉ p.terms.map Prod.fst := fun hmem =>
            hmS (mem_dedupLits.mpr (by rw [List.map_append]; exact List.mem_append_left _ hmem))
          have hnotq : m ∉ q.terms.map Prod.fst := fun hmem =>
            hmS (mem_dedupLits.mpr (by rw [List.map_append]; exact List.mem_append_right _ hmem))
          rw [intSum_const_zero_of_not_mem p m hnotp, intSum_const_zero_of_not_mem q m hnotq]
    | succ k ih =>
        intro m hmk
        by_cases hmS : m ∈ S
        · let a_m : Assignment n := fun v => decide (v ∈ m.vars)
          have hev := h a_m
          simp only [MLPoly.eval] at hev
          have hfp := MLPoly.intSum_terms_eq_on_support p S hnd hpS
            (fun m' => if m'.eval a_m then 1 else 0)
          have hfq := MLPoly.intSum_terms_eq_on_support q S hnd hqS
            (fun m' => if m'.eval a_m then 1 else 0)
          have hp_eq : intSum p.terms (fun mc => if mc.1.eval a_m then mc.2 else 0) =
              intSum p.terms (fun mc => mc.2 * (if mc.1.eval a_m then 1 else 0)) :=
            intSum_congr fun mc _ => by cases mc.1.eval a_m <;> simp
          have hq_eq : intSum q.terms (fun mc => if mc.1.eval a_m then mc.2 else 0) =
              intSum q.terms (fun mc => mc.2 * (if mc.1.eval a_m then 1 else 0)) :=
            intSum_congr fun mc _ => by cases mc.1.eval a_m <;> simp
          rw [hp_eq, hfp, hq_eq, hfq] at hev
          have hev_m : m.eval a_m = true := by
            simp only [Monomial.eval, List.all_eq_true, a_m, decide_eq_true_eq]
            exact fun _ hv => hv
          have hrest_eq :
              intSum S (fun m' => if m' = m then 0 else
                p.coeff m' * (if m'.eval a_m then 1 else 0)) =
              intSum S (fun m' => if m' = m then 0 else
                q.coeff m' * (if m'.eval a_m then 1 else 0)) := by
            refine intSum_congr fun m' _ => ?_
            by_cases heq : m' = m
            · simp [heq]
            · simp only [heq, ite_false]
              by_cases hev' : m'.eval a_m = true
              · have hsub : ∀ v ∈ m'.vars, v ∈ m.vars := by
                  simp only [Monomial.eval, List.all_eq_true, a_m, decide_eq_true_eq] at hev'
                  exact hev'
                have hlt : m'.vars.length < m.vars.length := by
                  by_contra hge
                  have hle : m.vars.length ≤ m'.vars.length := Nat.le_of_not_lt hge
                  have hfsub : m'.vars.toFinset ⊆ m.vars.toFinset := fun v hv =>
                    List.mem_toFinset.mpr (hsub v (List.mem_toFinset.mp hv))
                  have hcard : m.vars.toFinset.card ≤ m'.vars.toFinset.card := by
                    rw [List.toFinset_card_of_nodup (isMonoSorted_nodup m.sorted),
                      List.toFinset_card_of_nodup (isMonoSorted_nodup m'.sorted)]
                    exact hle
                  have hfeq : m'.vars.toFinset = m.vars.toFinset :=
                    Finset.eq_of_subset_of_card_le hfsub hcard
                  exact heq (Monomial.ext_mem fun v => by
                    rw [← List.mem_toFinset, ← List.mem_toFinset, hfeq])
                rw [ih m' (by omega)]
              · have hf : m'.eval a_m = false := Bool.eq_false_iff.mpr hev'
                simp [hf]
          have hsp := intSum_split_at S hnd hmS
            (fun m' => p.coeff m' * (if m'.eval a_m then 1 else 0))
          have hsq := intSum_split_at S hnd hmS
            (fun m' => q.coeff m' * (if m'.eval a_m then 1 else 0))
          rw [hsp, hsq, hrest_eq, hev_m] at hev
          simp only [ite_true, mul_one] at hev
          exact add_right_cancel hev
        · have hnotp : m ∉ p.terms.map Prod.fst := fun hmem =>
            hmS (mem_dedupLits.mpr (by rw [List.map_append]; exact List.mem_append_left _ hmem))
          have hnotq : m ∉ q.terms.map Prod.fst := fun hmem =>
            hmS (mem_dedupLits.mpr (by rw [List.map_append]; exact List.mem_append_right _ hmem))
          rw [intSum_const_zero_of_not_mem p m hnotp, intSum_const_zero_of_not_mem q m hnotq]
  exact fun m => hstrong m.vars.length m (le_refl _)

/-- Integer indicator `boolInt b := if b then 1 else 0`. -/
def boolInt (b : Bool) : Int :=
  if b then 1 else 0

/-- Simplification `boolInt true = 1`. -/
@[simp] theorem boolInt_true : boolInt true = 1 := rfl
/-- Simplification `boolInt false = 0`. -/
@[simp] theorem boolInt_false : boolInt false = 0 := rfl

private theorem foldr_ax_eval {n : Nat} (ax : List (SAAxiomTerm n)) (a : Assignment n) :
    (ax.foldr
      (fun t acc => ((t.junta.toMLPoly.mul (clausePoly t.clause)).scale t.coeff).add acc)
      (MLPoly.zero n)).eval a =
      intSum ax (fun t => (t.coeff : Int) * (if t.junta.evalBool a then 1 else 0) *
        (intSum t.clause (fun l => boolInt (l.eval a)) - 1)) := by
  induction ax with
  | nil => simp [MLPoly.eval_zero, intSum_nil]
  | cons t ax ih =>
      rw [List.foldr_cons, MLPoly.eval_add, MLPoly.eval_scale, MLPoly.eval_mul,
        JuntaTerm.toMLPoly_eval, clausePoly_eval_eq, ih, intSum_cons]
      have hcb : intSum t.clause (fun l => if l.eval a then 1 else 0) =
          intSum t.clause (fun l => boolInt (l.eval a)) :=
        intSum_congr fun _ _ => rfl
      rw [hcb]
      ring

private theorem foldr_ju_eval {n : Nat} (ju : List (SAJuntaTerm n)) (a : Assignment n) :
    (ju.foldr
      (fun h acc => (h.junta.toMLPoly.scale h.coeff).add acc)
      (MLPoly.zero n)).eval a =
      intSum ju (fun h => (h.coeff : Int) * (if h.junta.evalBool a then 1 else 0)) := by
  induction ju with
  | nil => simp [MLPoly.eval_zero, intSum_nil]
  | cons h ju ih =>
      rw [List.foldr_cons, MLPoly.eval_add, MLPoly.eval_scale, JuntaTerm.toMLPoly_eval,
        ih, intSum_cons]

/-- Pointwise evaluation formula for `saCombPoly ax ju` on an assignment `a`. -/
theorem saCombPoly_eval_eq {n : Nat} (ax : List (SAAxiomTerm n)) (ju : List (SAJuntaTerm n))
    (a : Assignment n) :
    (saCombPoly ax ju).eval a =
      intSum ax (fun t => (t.coeff : Int) * (if t.junta.evalBool a then 1 else 0) *
        (intSum t.clause (fun l => boolInt (l.eval a)) - 1)) +
      intSum ju (fun h => (h.coeff : Int) * (if h.junta.evalBool a then 1 else 0)) := by
  dsimp only [saCombPoly]
  rw [MLPoly.eval_add, foldr_ax_eval, foldr_ju_eval]

private theorem intSum_flatMap_local {α β : Type} (xs : List α) (g : α → List β) (f : β → Int) :
    intSum (xs.flatMap g) f = intSum xs (fun x => intSum (g x) f) := by
  induction xs with
  | nil => simp [intSum_nil]
  | cons x xs ih =>
      rw [List.flatMap_cons, intSum_append, ih, intSum_cons]

private theorem finRange_add_eq (P Q : Nat) :
    List.finRange (P + Q) =
      (List.finRange P).map (Fin.castAdd Q) ++ (List.finRange Q).map (Fin.natAdd P) := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.length_finRange] at hi1
    by_cases hip : i < P
    · rw [List.getElem_append_left (by simp [hip]), List.getElem_map, List.getElem_finRange,
        List.getElem_finRange]
      rfl
    · rw [List.getElem_append_right (by simp; omega), List.getElem_map, List.getElem_finRange,
        List.getElem_finRange]
      ext
      simp
      omega

private theorem intSum_finRange_two_mul (P : Nat) (f g : Fin P → Int) :
    intSum (List.finRange (2 * P)) (fun t =>
      if ht : t.val < P then f ⟨t.val, ht⟩ else g ⟨t.val - P, by omega⟩) =
      intSum (List.finRange P) f + intSum (List.finRange P) g := by
  have htwo : 2 * P = P + P := by omega
  have hcast : ∀ (m₁ m₂ : Nat) (hm : m₁ = m₂) (h : Fin m₁ → Int),
      intSum (List.finRange m₁) h =
        intSum (List.finRange m₂) (fun x => h ⟨x.val, by omega⟩) := by
    intro m₁ m₂ hm h
    subst hm
    rfl
  rw [hcast (2 * P) (P + P) htwo _, finRange_add_eq P P, intSum_append, intSum_map, intSum_map]
  congr 1
  · refine intSum_congr fun j _ => ?_
    simp [j.isLt]
  · refine intSum_congr fun j _ => ?_
    have hnot : ¬ P + j.val < P := by omega
    simp only [Fin.val_natAdd, hnot, ↓reduceDIte]
    have hidx : (⟨P + j.val - P, by omega⟩ : Fin P) = j := Fin.ext (by simp)
    rw [hidx]

private theorem intSum_finRange_comm (P : Nat) (f : Fin P → Fin P → Int) :
    intSum (List.finRange P) (fun i => intSum (List.finRange P) (fun j => f i j)) =
      intSum (List.finRange P) (fun j => intSum (List.finRange P) (fun i => f i j)) := by
  let rec go (xs ys : List (Fin P)) :
      intSum xs (fun i => intSum ys (fun j => f i j)) =
        intSum ys (fun j => intSum xs (fun i => f i j)) := by
    induction xs with
    | nil =>
        rw [intSum_nil]
        symm
        exact intSum_zero_of_all ys _ fun _ _ => intSum_nil _
    | cons x xs ih =>
        rw [intSum_cons, ih]
        symm
        calc
          intSum ys (fun j => intSum (x :: xs) (fun i => f i j))
              = intSum ys (fun j => f x j + intSum xs (fun i => f i j)) :=
            intSum_congr fun j _ => intSum_cons _ _ _
          _ = intSum ys (fun j => f x j) + intSum ys (fun j => intSum xs (fun i => f i j)) :=
            intSum_add _ _ _
  exact go (List.finRange P) (List.finRange P)

/-! ## Section 5: `TreeRef` Low-Degree `SA` Obstruction (`baseTreeRefCNF` & `treeRefCNF`) -/

/-- Explicit `SA` axiom terms deriving `∑ item - tot` from `disjointSumClauses K z item tot`
at degree `1` (`coeff = w`, `junta = JuntaTerm.one N`). -/
def disjointSumSA_sumMinusTot {N : Nat} (w K : Nat) (z : Fin (K + 1) → Fin N)
    (item : Fin K → Fin N) (tot : Fin N) : List (SAAxiomTerm N) :=
  [⟨w, JuntaTerm.one N, [⟨z 0, false⟩]⟩] ++
  ((List.finRange K).map fun j =>
    let zc := z ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
    let zn := z ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
    ⟨w, JuntaTerm.one N, [⟨zn, false⟩, ⟨zc, true⟩, ⟨item j, true⟩]⟩) ++
  [⟨w, JuntaTerm.one N, [⟨tot, false⟩, ⟨z ⟨K, Nat.lt_succ_self K⟩, true⟩]⟩]

/-- Explicit `SA` axiom terms deriving `tot - ∑ item` from `disjointSumClauses K z item tot`
at degree `≤ 2` (`coeff = w`, all junta literals positive so `Cneg = 0`). -/
def disjointSumSA_totMinusSumAx {N : Nat} (w K : Nat) (z : Fin (K + 1) → Fin N)
    (item : Fin K → Fin N) (tot : Fin N) : List (SAAxiomTerm N) :=
  [⟨w, JuntaTerm.one N, [⟨z ⟨K, Nat.lt_succ_self K⟩, false⟩, ⟨tot, true⟩]⟩] ++
  ((List.finRange K).flatMap fun j =>
    let zc := z ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
    let zn := z ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
    let ej := item j
    [ ⟨w, ⟨[⟨zn, true⟩]⟩, [⟨zc, false⟩, ⟨ej, false⟩]⟩,
      ⟨w, ⟨[⟨zc, true⟩]⟩, [⟨zc, false⟩, ⟨zn, true⟩]⟩,
      ⟨w, ⟨[⟨ej, true⟩]⟩, [⟨ej, false⟩, ⟨zn, true⟩]⟩ ])

/-- Matching positive pure-junta term `w * z_0` completing `disjointSumSA_totMinusSumAx`. -/
def disjointSumSA_totMinusSumJu {N : Nat} (w K : Nat) (z : Fin (K + 1) → Fin N) :
    List (SAJuntaTerm N) :=
  [⟨w, ⟨[⟨z 0, true⟩]⟩⟩]

private theorem disjointSum_telescope (K : Nat) (f : Fin (K + 1) → Int) :
    intSum (List.finRange K)
      (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ - f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) =
      f 0 - f ⟨K, Nat.lt_succ_self K⟩ := by
  induction K with
  | zero =>
      have h0 : (0 : Fin 1) = ⟨0, Nat.zero_lt_one⟩ := rfl
      rw [List.finRange_zero, intSum_nil, h0, sub_self]
  | succ K ih =>
      rw [List.finRange_succ_last, intSum_append, intSum_cons, intSum_nil]
      have hmap : ∀ (xs : List (Fin K)) (g : Fin (K + 1) → Int),
          intSum (xs.map Fin.castSucc) g = intSum xs (fun j => g j.castSucc) := by
        intro xs g
        induction xs with
        | nil => simp [intSum_nil]
        | cons x xs ihx => simp [intSum_cons, ihx]
      have hprev := ih (fun i => f i.castSucc)
      rw [hmap]
      simp only [Fin.val_castSucc, Fin.castSucc_mk] at hprev ⊢
      have h0 : (0 : Fin (K + 1)).castSucc = (0 : Fin (K + 2)) := rfl
      rw [hprev, h0]
      simp only [Fin.val_last]
      omega

/-- All clauses invoked by `disjointSumSA_sumMinusTot` belong to `disjointSumClauses`. -/
theorem disjointSumSA_sumMinusTot_valid {N : Nat} (w K : Nat) (z : Fin (K + 1) → Fin N)
    (item : Fin K → Fin N) (tot : Fin N) :
    ∀ t ∈ disjointSumSA_sumMinusTot w K z item tot,
      t.clause ∈ disjointSumClauses K z item tot := by
  intro t ht
  simp only [disjointSumSA_sumMinusTot, disjointSumClauses, List.mem_append, List.mem_singleton,
    List.mem_map, List.mem_finRange, List.mem_flatMap] at ht ⊢
  rcases ht with (rfl | ⟨j, _, rfl⟩) | rfl
  · left; left; rfl
  · left; right; exact ⟨j, trivial, by simp⟩
  · right; simp

/-- All clauses invoked by `disjointSumSA_totMinusSumAx` belong to `disjointSumClauses`. -/
theorem disjointSumSA_totMinusSum_valid {N : Nat} (w K : Nat) (z : Fin (K + 1) → Fin N)
    (item : Fin K → Fin N) (tot : Fin N) :
    ∀ t ∈ disjointSumSA_totMinusSumAx w K z item tot,
      t.clause ∈ disjointSumClauses K z item tot := by
  intro t ht
  simp only [disjointSumSA_totMinusSumAx, disjointSumClauses, List.mem_append,
    List.mem_flatMap, List.mem_finRange, List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
  rcases ht with rfl | ⟨j, _, ht⟩
  · right; left; rfl
  · rcases ht with rfl | rfl | rfl
    · left; right; exact ⟨j, trivial, by simp⟩
    · left; right; exact ⟨j, trivial, by simp⟩
    · left; right; exact ⟨j, trivial, by simp⟩

/-- Pointwise evaluation identity for `disjointSumSA_sumMinusTot`: computes `w * (∑ item - tot)`. -/
theorem disjointSumSA_sumMinusTot_eval {N : Nat} (w K : Nat) (z : Fin (K + 1) → Fin N)
    (item : Fin K → Fin N) (tot : Fin N) (a : Assignment N) :
    (saCombPoly (disjointSumSA_sumMinusTot w K z item tot) []).eval a =
      (w : Int) * (intSum (List.finRange K) (fun j => boolInt (a (item j))) - boolInt (a tot)) := by
  rw [saCombPoly_eval_eq]
  simp only [disjointSumSA_sumMinusTot, intSum_append, intSum_cons, intSum_nil]
  have hmap : intSum ((List.finRange K).map fun j =>
      ({ coeff := w
         junta := JuntaTerm.one N
         clause := [⟨z ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, false⟩,
           ⟨z ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, true⟩, ⟨item j, true⟩] } : SAAxiomTerm N))
      (fun t => (t.coeff : Int) * (if t.junta.evalBool a then 1 else 0) *
        (intSum t.clause (fun l => boolInt (l.eval a)) - 1)) =
      intSum (List.finRange K) (fun j => (w : Int) *
        (boolInt (a (z ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) -
          boolInt (a (z ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)) +
          boolInt (a (item j)))) := by
    induction List.finRange K with
    | nil => simp [intSum_nil]
    | cons j js ih =>
        rw [List.map_cons, intSum_cons, intSum_cons, ih]
        simp only [JuntaTerm.evalBool, JuntaTerm.one, List.all_nil, intSum_cons, intSum_nil,
          Lit.eval]
        cases a (z ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) <;>
          cases a (z ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) <;>
          cases a (item j) <;> simp
  rw [hmap]
  have hj1 : (JuntaTerm.one N).evalBool a = true := by
    simp [JuntaTerm.evalBool, JuntaTerm.one]
  rw [hj1]
  simp only [ite_true, Lit.eval]
  have hlin : intSum (List.finRange K) (fun j => (w : Int) *
      (boolInt (a (z ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) -
        boolInt (a (z ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)) +
        boolInt (a (item j)))) =
      (w : Int) * (intSum (List.finRange K) (fun j =>
        boolInt (a (z ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) -
          boolInt (a (z ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩))) +
        intSum (List.finRange K) (fun j => boolInt (a (item j)))) := by
    rw [← intSum_add]
    clear hmap
    induction List.finRange K with
    | nil => simp [intSum_nil]
    | cons j js ih =>
        simp only [intSum_cons, ih]
        ring
  rw [hlin, disjointSum_telescope K (fun i => boolInt (a (z i)))]
  cases a (z 0) <;> cases a (z ⟨K, Nat.lt_succ_self K⟩) <;> cases a tot <;>
    simp only [boolInt, beq_iff_eq, eq_self, Bool.false_eq_true, Bool.true_eq_false,
      ite_true, ite_false] <;> ring

/-- Pointwise evaluation identity for `(disjointSumSA_totMinusSumAx, disjointSumSA_totMinusSumJu)`:
computes `w * (tot - ∑ item)`. -/
theorem disjointSumSA_totMinusSum_eval {N : Nat} (w K : Nat) (z : Fin (K + 1) → Fin N)
    (item : Fin K → Fin N) (tot : Fin N) (a : Assignment N) :
    (saCombPoly (disjointSumSA_totMinusSumAx w K z item tot)
      (disjointSumSA_totMinusSumJu w K z)).eval a =
      (w : Int) * (boolInt (a tot) - intSum (List.finRange K) (fun j => boolInt (a (item j)))) := by
  rw [saCombPoly_eval_eq]
  simp only [disjointSumSA_totMinusSumAx, disjointSumSA_totMinusSumJu, intSum_append,
    intSum_cons, intSum_nil]
  rw [intSum_flatMap_local]
  have hstep : ∀ j : Fin K,
      intSum
        ([ ⟨w, ⟨[⟨z ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, true⟩]⟩,
             [⟨z ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, false⟩, ⟨item j, false⟩]⟩,
           ⟨w, ⟨[⟨z ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, true⟩]⟩,
             [⟨z ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, false⟩,
              ⟨z ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, true⟩]⟩,
           ⟨w, ⟨[⟨item j, true⟩]⟩,
             [⟨item j, false⟩, ⟨z ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, true⟩]⟩ ] :
          List (SAAxiomTerm N))
        (fun t => (t.coeff : Int) * (if t.junta.evalBool a then 1 else 0) *
          (intSum t.clause (fun l => boolInt (l.eval a)) - 1)) =
      (w : Int) *
        (-(boolInt (a (z ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) -
            boolInt (a (z ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩))) -
          boolInt (a (item j))) := by
    intro j
    simp only [intSum_cons, intSum_nil, JuntaTerm.evalBool, List.all_cons, List.all_nil,
      Bool.and_true, Lit.eval]
    cases a (z ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) <;>
      cases a (z ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) <;>
      cases a (item j) <;> (simp; try ring)
  have hsum : intSum (List.finRange K) (fun j => intSum
      ([ ⟨w, ⟨[⟨z ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, true⟩]⟩,
           [⟨z ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, false⟩, ⟨item j, false⟩]⟩,
         ⟨w, ⟨[⟨z ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, true⟩]⟩,
           [⟨z ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, false⟩,
            ⟨z ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, true⟩]⟩,
         ⟨w, ⟨[⟨item j, true⟩]⟩,
           [⟨item j, false⟩, ⟨z ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, true⟩]⟩ ] :
        List (SAAxiomTerm N))
      (fun t => (t.coeff : Int) * (if t.junta.evalBool a then 1 else 0) *
        (intSum t.clause (fun l => boolInt (l.eval a)) - 1))) =
      (w : Int) * (-(boolInt (a (z 0)) - boolInt (a (z ⟨K, Nat.lt_succ_self K⟩))) -
        intSum (List.finRange K) (fun j => boolInt (a (item j)))) := by
    rw [intSum_congr (fun j _ => hstep j), ← disjointSum_telescope K (fun i => boolInt (a (z i)))]
    clear hstep
    induction List.finRange K with
    | nil => simp [intSum_nil]
    | cons j js ih =>
        simp only [intSum_cons, ih]
        ring
  rw [hsum]
  have hj1 : (JuntaTerm.one N).evalBool a = true := by
    simp [JuntaTerm.evalBool, JuntaTerm.one]
  have hj0 : (⟨[⟨z 0, true⟩]⟩ : JuntaTerm N).evalBool a = a (z 0) := by
    simp [JuntaTerm.evalBool, Lit.eval]
  rw [hj1, hj0]
  simp only [ite_true, Lit.eval]
  cases a (z 0) <;> cases a (z ⟨K, Nat.lt_succ_self K⟩) <;> cases a tot <;>
    simp only [boolInt, beq_iff_eq, eq_self, Bool.false_eq_true, Bool.true_eq_false,
      ite_true, ite_false] <;> ring

private theorem layer_telescope (n : Nat) (f : Fin (n + 1) → Int) :
    intSum (List.finRange n) (fun ℓ =>
      (2 ^ (n - 1 - ℓ.val) : Int) *
        (f ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ - 2 * f ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩)) =
      f ⟨n, Nat.lt_succ_self n⟩ - (2 ^ n : Int) * f ⟨0, Nat.zero_lt_succ n⟩ := by
  have hgen : ∀ (m : Nat) (hm : m ≤ n),
      intSum (List.finRange m) (fun ℓ =>
        (2 ^ (m - 1 - ℓ.val) : Int) *
          (f ⟨ℓ.val + 1, by omega⟩ - 2 * f ⟨ℓ.val, by omega⟩)) =
        f ⟨m, Nat.lt_succ_of_le hm⟩ - (2 ^ m : Int) * f ⟨0, Nat.zero_lt_succ n⟩ := by
    intro m
    induction m with
    | zero =>
        intro hm
        rw [List.finRange_zero, intSum_nil]
        have h0 : (⟨0, Nat.lt_succ_of_le hm⟩ : Fin (n + 1)) = ⟨0, Nat.zero_lt_succ n⟩ := rfl
        rw [h0]
        ring
    | succ m ih =>
        intro hm
        rw [List.finRange_succ_last, intSum_append, intSum_cons, intSum_nil]
        have hmap : ∀ (xs : List (Fin m)) (g : Fin (m + 1) → Int),
            intSum (xs.map Fin.castSucc) g = intSum xs (fun j => g j.castSucc) := by
          intro xs g
          induction xs with
          | nil => simp [intSum_nil]
          | cons x xs ihx => simp [intSum_cons, ihx]
        rw [hmap]
        have hsplit : intSum (List.finRange m) (fun j : Fin m =>
            (2 ^ (m - j.val) : Int) *
              (f ⟨j.val + 1, by omega⟩ - 2 * f ⟨j.val, by omega⟩)) =
            2 * intSum (List.finRange m) (fun j : Fin m =>
              (2 ^ (m - 1 - j.val) : Int) *
                (f ⟨j.val + 1, by omega⟩ - 2 * f ⟨j.val, by omega⟩)) := by
          clear ih
          have hind : ∀ (xs : List (Fin m)),
              (∀ j ∈ xs, (2 ^ (m - j.val) : Int) = 2 * (2 ^ (m - 1 - j.val) : Int)) →
              intSum xs (fun j : Fin m =>
                (2 ^ (m - j.val) : Int) *
                  (f ⟨j.val + 1, by omega⟩ - 2 * f ⟨j.val, by omega⟩)) =
                2 * intSum xs (fun j : Fin m =>
                  (2 ^ (m - 1 - j.val) : Int) *
                    (f ⟨j.val + 1, by omega⟩ - 2 * f ⟨j.val, by omega⟩)) := by
            intro xs hpow
            induction xs with
            | nil => simp [intSum_nil]
            | cons x xs ihx =>
                rw [intSum_cons, intSum_cons,
                  ihx fun z hz => hpow z (List.mem_cons_of_mem _ hz),
                  hpow x List.mem_cons_self]
                ring
          refine hind _ fun j _ => ?_
          have hjm : m - j.val = (m - 1 - j.val) + 1 := by omega
          rw [hjm, pow_succ, mul_comm]
        simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel]
        rw [hsplit, ih (Nat.le_of_succ_le hm)]
        have hsub : m - m = 0 := Nat.sub_self m
        rw [hsub, pow_zero, one_mul, pow_succ]
        ring
  exact hgen n (le_refl n)

/-- Explicit degree-`≤ 2` Sherali–Adams refutation of `baseTreeRefCNF F s` whenever
`max s 1 < 2 ^ n`, unconditionally for **every** formula `F : CNF n` (SAT or UNSAT). -/
def treeRefBaseSAObstruction {n : Nat} (F : CNF n) (s : Nat)
    (hs : max s 1 < 2 ^ n) : SAProof (baseTreeRefCNF F s) :=
  let P := max s 1
  have hP : 0 < P := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right s 1)
  let N := treeRefBaseVars n F.length P
  let rootAx : List (SAAxiomTerm N) :=
    [⟨2 ^ n, JuntaTerm.one N, [⟨trVarPAct (m := F.length) (0 : Fin (n + 1)) ⟨0, hP⟩, true⟩]⟩]
  let rootJu : List (SAJuntaTerm N) :=
    (List.finRange P).flatMap fun h =>
      if h.val = 0 then []
      else [⟨2 ^ n, ⟨[⟨trVarPAct (m := F.length) (0 : Fin (n + 1)) h, true⟩]⟩⟩]
  let layerAx : Fin n → List (SAAxiomTerm N) := fun ℓ =>
    let w := 2 ^ (n - 1 - ℓ.val)
    let ℓc : Fin (n + 1) := ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩
    let ℓn : Fin (n + 1) := ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩
    ((List.finRange P).flatMap fun h =>
      disjointSumSA_sumMinusTot w P (trVarLChain (m := F.length) ℓc h)
        (trVarLEdge (m := F.length) ℓc h) (trVarPAct (m := F.length) ℓc h) ++
      disjointSumSA_sumMinusTot w P (trVarRChain (m := F.length) ℓc h)
        (trVarREdge (m := F.length) ℓc h) (trVarPAct (m := F.length) ℓc h)) ++
    ((List.finRange P).flatMap fun h' =>
      disjointSumSA_totMinusSumAx w (2 * P) (trVarInChain (m := F.length) ℓn h')
        (trInEdgeVar (m := F.length) ℓ h') (trVarPAct (m := F.length) ℓn h'))
  let layerJu : Fin n → List (SAJuntaTerm N) := fun ℓ =>
    let w := 2 ^ (n - 1 - ℓ.val)
    let ℓn : Fin (n + 1) := ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩
    (List.finRange P).flatMap fun h' =>
      disjointSumSA_totMinusSumJu w (2 * P) (trVarInChain (m := F.length) ℓn h')
  let axTerms := rootAx ++ (List.finRange n).flatMap layerAx
  let juTerms := rootJu ++ (List.finRange n).flatMap layerJu ++
    (List.finRange P).map fun h' =>
      ⟨1, ⟨[⟨trVarPAct (m := F.length) ⟨n, Nat.lt_succ_self n⟩ h', false⟩]⟩⟩
  { denom := 2 ^ n - P
    denom_pos := Nat.sub_pos_of_lt hs
    axiomTerms := axTerms
    juntaTerms := juTerms
    clauses_valid := by
      refine List.all_eq_true.mpr fun t ht => decide_eq_true ?_
      simp only [axTerms, List.mem_append, List.mem_flatMap, List.mem_finRange] at ht
      rcases ht with ht_root | ⟨ℓ, _, ht_layer⟩
      · simp only [rootAx, List.mem_singleton] at ht_root
        subst ht_root
        simp only [baseTreeRefCNF, List.mem_append, trRootClauses, List.mem_singleton]
        left; left; left; left; left; left; trivial
      · simp only [layerAx, List.mem_append, List.mem_flatMap, List.mem_finRange] at ht_layer
        rcases ht_layer with ⟨h, _, ht_out⟩ | ⟨h', _, ht_in⟩
        · simp only [baseTreeRefCNF, List.mem_append, trOutChainClauses, List.mem_flatMap,
            List.mem_finRange]
          left; left; left; right
          refine ⟨ℓ, trivial, h, trivial, ?_⟩
          rcases ht_out with htL | htR
          · exact Or.inl (disjointSumSA_sumMinusTot_valid _ _ _ _ _ t htL)
          · exact Or.inr (disjointSumSA_sumMinusTot_valid _ _ _ _ _ t htR)
        · simp only [baseTreeRefCNF, List.mem_append, trInChainClauses, List.mem_flatMap,
            List.mem_finRange]
          left; left; right
          exact ⟨ℓ, trivial, h', trivial, disjointSumSA_totMinusSum_valid _ _ _ _ _ t ht_in⟩
    refutes := by
      refine (MLPoly.equivBool_eq_true_iff _ _).mpr ?_
      refine mlPoly_equiv_of_forall_eval fun a => ?_
      rw [MLPoly.eval_const, saCombPoly_eval_eq]
      let fAct : Fin (n + 1) → Int := fun ℓ =>
        intSum (List.finRange P) (fun h => boolInt (a (trVarPAct (m := F.length) ℓ h)))
      have hroot_eval :
          intSum rootAx (fun t => (t.coeff : Int) * (if t.junta.evalBool a then 1 else 0) *
            (intSum t.clause (fun l => boolInt (l.eval a)) - 1)) +
          intSum rootJu (fun h => (h.coeff : Int) * (if h.junta.evalBool a then 1 else 0)) =
            (2 ^ n : Int) * (fAct ⟨0, Nat.zero_lt_succ n⟩ - 1) := by
        simp only [rootAx, rootJu, intSum_cons, intSum_nil, intSum_flatMap_local]
        have hj1 : (JuntaTerm.one N).evalBool a = true := by
          simp [JuntaTerm.evalBool, JuntaTerm.one]
        rw [hj1]
        simp only [ite_true, Lit.eval]
        have hroot_j : intSum (List.finRange P) (fun h =>
            intSum (if h.val = 0 then ([] : List (SAJuntaTerm N)) else
              [⟨2 ^ n, ⟨[⟨trVarPAct (m := F.length) (0 : Fin (n + 1)) h, true⟩]⟩⟩])
              (fun hh => (hh.coeff : Int) * (if hh.junta.evalBool a then 1 else 0))) =
            (2 ^ n : Int) * intSum (List.finRange P) (fun h =>
              if h.val = 0 then 0 else boolInt (a (trVarPAct (m := F.length) (0 : Fin (n + 1)) h))) := by
          have h1 : ∀ h : Fin P,
              intSum (if h.val = 0 then ([] : List (SAJuntaTerm N)) else
                [⟨2 ^ n, ⟨[⟨trVarPAct (m := F.length) (0 : Fin (n + 1)) h, true⟩]⟩⟩])
                (fun hh => (hh.coeff : Int) * (if hh.junta.evalBool a then 1 else 0)) =
              (2 ^ n : Int) * (if h.val = 0 then 0 else
                boolInt (a (trVarPAct (m := F.length) (0 : Fin (n + 1)) h))) := by
            intro h
            by_cases hz : h.val = 0
            · simp [hz, intSum_nil]
            · simp only [hz, ↓reduceIte, intSum_cons, intSum_nil, JuntaTerm.evalBool,
                List.all_cons, List.all_nil, Bool.and_true, Lit.eval]
              cases a (trVarPAct (m := F.length) (0 : Fin (n + 1)) h) <;> simp
          rw [intSum_congr fun h _ => h1 h]
          clear h1
          induction List.finRange P with
          | nil => simp [intSum_nil]
          | cons x xs ih => simp only [intSum_cons, ih]; ring
        have h0eq : (0 : Fin (n + 1)) = ⟨0, Nat.zero_lt_succ n⟩ := rfl
        rw [h0eq] at hroot_j ⊢
        rw [hroot_j]
        have hzero : (⟨0, hP⟩ : Fin P) ∈ List.finRange P := List.mem_finRange _
        have hsplit := intSum_split_at (List.finRange P) (List.nodup_finRange P) hzero
          (fun h => boolInt (a (trVarPAct (m := F.length) ⟨0, Nat.zero_lt_succ n⟩ h)))
        have hrest : intSum (List.finRange P) (fun h =>
            if h = ⟨0, hP⟩ then 0 else
              boolInt (a (trVarPAct (m := F.length) ⟨0, Nat.zero_lt_succ n⟩ h))) =
            intSum (List.finRange P) (fun h =>
              if h.val = 0 then 0 else
                boolInt (a (trVarPAct (m := F.length) ⟨0, Nat.zero_lt_succ n⟩ h))) := by
          refine intSum_congr fun h _ => ?_
          have heqv : h = ⟨0, hP⟩ ↔ h.val = 0 := ⟨fun he => by subst he; rfl, fun hv => by ext; exact hv⟩
          simp [heqv]
        dsimp only [fAct]
        rw [hsplit, ← hrest]
        cases a (trVarPAct (m := F.length) ⟨0, Nat.zero_lt_succ n⟩ ⟨0, hP⟩) <;> (simp; try ring)
      have hlayer_eval : ∀ ℓ : Fin n,
          intSum (layerAx ℓ) (fun t => (t.coeff : Int) * (if t.junta.evalBool a then 1 else 0) *
            (intSum t.clause (fun l => boolInt (l.eval a)) - 1)) +
          intSum (layerJu ℓ) (fun h => (h.coeff : Int) * (if h.junta.evalBool a then 1 else 0)) =
            (2 ^ (n - 1 - ℓ.val) : Int) *
              (fAct ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ -
                2 * fAct ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩) := by
        intro ℓ
        let w := 2 ^ (n - 1 - ℓ.val)
        let ℓc : Fin (n + 1) := ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩
        let ℓn : Fin (n + 1) := ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩
        dsimp only [layerAx, layerJu]
        rw [intSum_append, intSum_flatMap_local, intSum_flatMap_local, intSum_flatMap_local]
        have hout_h : ∀ h : Fin P,
            intSum (disjointSumSA_sumMinusTot w P (trVarLChain (m := F.length) ℓc h)
                (trVarLEdge (m := F.length) ℓc h) (trVarPAct (m := F.length) ℓc h) ++
              disjointSumSA_sumMinusTot w P (trVarRChain (m := F.length) ℓc h)
                (trVarREdge (m := F.length) ℓc h) (trVarPAct (m := F.length) ℓc h))
              (fun t => (t.coeff : Int) * (if t.junta.evalBool a then 1 else 0) *
                (intSum t.clause (fun l => boolInt (l.eval a)) - 1)) =
              (w : Int) * (intSum (List.finRange P) (fun h' =>
                  boolInt (a (trVarLEdge (m := F.length) ℓc h h'))) +
                intSum (List.finRange P) (fun h' =>
                  boolInt (a (trVarREdge (m := F.length) ℓc h h'))) -
                2 * boolInt (a (trVarPAct (m := F.length) ℓc h))) := by
          intro h
          rw [intSum_append]
          have hL := disjointSumSA_sumMinusTot_eval w P (trVarLChain (m := F.length) ℓc h)
            (trVarLEdge (m := F.length) ℓc h) (trVarPAct (m := F.length) ℓc h) a
          have hR := disjointSumSA_sumMinusTot_eval w P (trVarRChain (m := F.length) ℓc h)
            (trVarREdge (m := F.length) ℓc h) (trVarPAct (m := F.length) ℓc h) a
          rw [saCombPoly_eval_eq, intSum_nil, add_zero] at hL hR
          rw [hL, hR]
          ring
        have hin_h' : ∀ h' : Fin P,
            intSum (disjointSumSA_totMinusSumAx w (2 * P) (trVarInChain (m := F.length) ℓn h')
                (trInEdgeVar (m := F.length) ℓ h') (trVarPAct (m := F.length) ℓn h'))
              (fun t => (t.coeff : Int) * (if t.junta.evalBool a then 1 else 0) *
                (intSum t.clause (fun l => boolInt (l.eval a)) - 1)) +
            intSum (disjointSumSA_totMinusSumJu w (2 * P) (trVarInChain (m := F.length) ℓn h'))
              (fun h => (h.coeff : Int) * (if h.junta.evalBool a then 1 else 0)) =
              (w : Int) * (boolInt (a (trVarPAct (m := F.length) ℓn h')) -
                (intSum (List.finRange P) (fun h =>
                    boolInt (a (trVarLEdge (m := F.length) ℓc h h'))) +
                  intSum (List.finRange P) (fun h =>
                    boolInt (a (trVarREdge (m := F.length) ℓc h h'))))) := by
          intro h'
          have hIn := disjointSumSA_totMinusSum_eval w (2 * P) (trVarInChain (m := F.length) ℓn h')
            (trInEdgeVar (m := F.length) ℓ h') (trVarPAct (m := F.length) ℓn h') a
          rw [saCombPoly_eval_eq] at hIn
          rw [hIn]
          have hsplit_edge :
              intSum (List.finRange (2 * P)) (fun t => boolInt (a (trInEdgeVar (m := F.length) ℓ h' t))) =
                intSum (List.finRange P) (fun h =>
                  boolInt (a (trVarLEdge (m := F.length) ℓc h h'))) +
                intSum (List.finRange P) (fun h =>
                  boolInt (a (trVarREdge (m := F.length) ℓc h h'))) := by
            rw [← intSum_finRange_two_mul P
              (fun h => boolInt (a (trVarLEdge (m := F.length) ℓc h h')))
              (fun h => boolInt (a (trVarREdge (m := F.length) ℓc h h')))]
            refine intSum_congr fun t _ => ?_
            unfold trInEdgeVar
            split_ifs <;> rfl
          rw [hsplit_edge]
        dsimp only [w, ℓc, ℓn] at hout_h hin_h'
        have hout_sum :
            intSum (List.finRange P) (fun h =>
              intSum (disjointSumSA_sumMinusTot (2 ^ (n - 1 - ℓ.val)) P
                  (trVarLChain (m := F.length) ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ h)
                  (trVarLEdge (m := F.length) ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ h)
                  (trVarPAct (m := F.length) ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ h) ++
                disjointSumSA_sumMinusTot (2 ^ (n - 1 - ℓ.val)) P
                  (trVarRChain (m := F.length) ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ h)
                  (trVarREdge (m := F.length) ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ h)
                  (trVarPAct (m := F.length) ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ h))
                (fun t => (t.coeff : Int) * (if t.junta.evalBool a then 1 else 0) *
                  (intSum t.clause (fun l => boolInt (l.eval a)) - 1))) =
              intSum (List.finRange P) (fun h =>
                (((2 ^ (n - 1 - ℓ.val) : Nat) : Int)) *
                  (intSum (List.finRange P) (fun h' =>
                      boolInt (a (trVarLEdge (m := F.length) ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ h h'))) +
                    intSum (List.finRange P) (fun h' =>
                      boolInt (a (trVarREdge (m := F.length) ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ h h'))) -
                    2 * boolInt (a (trVarPAct (m := F.length) ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ h)))) :=
          intSum_congr (fun h _ => hout_h h)
        have hin_sum :
            intSum (List.finRange P) (fun h' =>
              intSum (disjointSumSA_totMinusSumAx (2 ^ (n - 1 - ℓ.val)) (2 * P)
                  (trVarInChain (m := F.length) ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ h')
                  (trInEdgeVar (m := F.length) ℓ h')
                  (trVarPAct (m := F.length) ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ h'))
                (fun t => (t.coeff : Int) * (if t.junta.evalBool a then 1 else 0) *
                  (intSum t.clause (fun l => boolInt (l.eval a)) - 1)) +
              intSum (disjointSumSA_totMinusSumJu (2 ^ (n - 1 - ℓ.val)) (2 * P)
                  (trVarInChain (m := F.length) ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ h'))
                (fun h => (h.coeff : Int) * (if h.junta.evalBool a then 1 else 0))) =
              intSum (List.finRange P) (fun h' =>
                (((2 ^ (n - 1 - ℓ.val) : Nat) : Int)) *
                  (boolInt (a (trVarPAct (m := F.length) ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ h')) -
                    (intSum (List.finRange P) (fun h =>
                        boolInt (a (trVarLEdge (m := F.length) ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ h h'))) +
                      intSum (List.finRange P) (fun h =>
                        boolInt (a (trVarREdge (m := F.length) ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ h h')))))) :=
          intSum_congr (fun h' _ => hin_h' h')
        rw [add_assoc, ← intSum_add, hout_sum, hin_sum]
        have hlin_out : intSum (List.finRange P) (fun h => (((2 ^ (n - 1 - ℓ.val) : Nat) : Int)) *
            (intSum (List.finRange P) (fun h' => boolInt (a (trVarLEdge (m := F.length) ℓc h h'))) +
              intSum (List.finRange P) (fun h' => boolInt (a (trVarREdge (m := F.length) ℓc h h'))) -
              2 * boolInt (a (trVarPAct (m := F.length) ℓc h)))) =
            (((2 ^ (n - 1 - ℓ.val) : Nat) : Int)) * (intSum (List.finRange P) (fun h =>
                intSum (List.finRange P) (fun h' => boolInt (a (trVarLEdge (m := F.length) ℓc h h')))) +
              intSum (List.finRange P) (fun h =>
                intSum (List.finRange P) (fun h' => boolInt (a (trVarREdge (m := F.length) ℓc h h')))) -
              2 * fAct ℓc) := by
          clear hout_h hin_h' hout_sum hin_sum hroot_eval
          dsimp only [fAct]
          have hgen : ∀ xs : List (Fin P),
              intSum xs (fun h => (((2 ^ (n - 1 - ℓ.val) : Nat) : Int)) *
                (intSum (List.finRange P) (fun h' => boolInt (a (trVarLEdge (m := F.length) ℓc h h'))) +
                  intSum (List.finRange P) (fun h' => boolInt (a (trVarREdge (m := F.length) ℓc h h'))) -
                  2 * boolInt (a (trVarPAct (m := F.length) ℓc h)))) =
                (((2 ^ (n - 1 - ℓ.val) : Nat) : Int)) * (intSum xs (fun h =>
                    intSum (List.finRange P) (fun h' => boolInt (a (trVarLEdge (m := F.length) ℓc h h')))) +
                  intSum xs (fun h =>
                    intSum (List.finRange P) (fun h' => boolInt (a (trVarREdge (m := F.length) ℓc h h')))) -
                  2 * intSum xs (fun h => boolInt (a (trVarPAct (m := F.length) ℓc h)))) := by
            intro xs
            induction xs with
            | nil => simp [intSum_nil]
            | cons h hs ih => simp only [intSum_cons, ih]; ring
          exact hgen (List.finRange P)
        have hlin_in : intSum (List.finRange P) (fun h' => (((2 ^ (n - 1 - ℓ.val) : Nat) : Int)) *
            (boolInt (a (trVarPAct (m := F.length) ℓn h')) -
              (intSum (List.finRange P) (fun h => boolInt (a (trVarLEdge (m := F.length) ℓc h h'))) +
                intSum (List.finRange P) (fun h => boolInt (a (trVarREdge (m := F.length) ℓc h h')))))) =
            (((2 ^ (n - 1 - ℓ.val) : Nat) : Int)) * (fAct ℓn -
              (intSum (List.finRange P) (fun h' =>
                  intSum (List.finRange P) (fun h => boolInt (a (trVarLEdge (m := F.length) ℓc h h')))) +
                intSum (List.finRange P) (fun h' =>
                  intSum (List.finRange P) (fun h => boolInt (a (trVarREdge (m := F.length) ℓc h h')))))) := by
          clear hout_h hin_h' hout_sum hin_sum hlin_out hroot_eval
          dsimp only [fAct]
          have hgen : ∀ xs : List (Fin P),
              intSum xs (fun h' => (((2 ^ (n - 1 - ℓ.val) : Nat) : Int)) *
                (boolInt (a (trVarPAct (m := F.length) ℓn h')) -
                  (intSum (List.finRange P) (fun h => boolInt (a (trVarLEdge (m := F.length) ℓc h h'))) +
                    intSum (List.finRange P) (fun h => boolInt (a (trVarREdge (m := F.length) ℓc h h')))))) =
                (((2 ^ (n - 1 - ℓ.val) : Nat) : Int)) *
                  (intSum xs (fun h' => boolInt (a (trVarPAct (m := F.length) ℓn h'))) -
                    (intSum xs (fun h' =>
                        intSum (List.finRange P) (fun h => boolInt (a (trVarLEdge (m := F.length) ℓc h h')))) +
                      intSum xs (fun h' =>
                        intSum (List.finRange P) (fun h => boolInt (a (trVarREdge (m := F.length) ℓc h h')))))) := by
            intro xs
            induction xs with
            | nil => simp [intSum_nil]
            | cons h' hs ih => simp only [intSum_cons, ih]; ring
          exact hgen (List.finRange P)
        dsimp only [ℓc, ℓn] at hlin_out hlin_in
        rw [hlin_out, hlin_in,
          intSum_finRange_comm P (fun h h' =>
            boolInt (a (trVarLEdge (m := F.length) ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ h h'))),
          intSum_finRange_comm P (fun h h' =>
            boolInt (a (trVarREdge (m := F.length) ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ h h')))]
        have hcast : ((2 ^ (n - 1 - ℓ.val) : Nat) : Int) = (2 ^ (n - 1 - ℓ.val) : Int) := by
          push_cast; rfl
        rw [hcast]
        ring
      have hleaf_eval :
          intSum ((List.finRange P).map (fun h' =>
              ({ coeff := 1
                 junta := ⟨[⟨trVarPAct (m := F.length) ⟨n, Nat.lt_succ_self n⟩ h', false⟩]⟩ } :
                SAJuntaTerm N)))
            (fun h => (h.coeff : Int) * (if h.junta.evalBool a then 1 else 0)) =
            (P : Int) - fAct ⟨n, Nat.lt_succ_self n⟩ := by
        rw [intSum_map]
        dsimp only [fAct]
        clear hlayer_eval hroot_eval
        have hgen : ∀ xs : List (Fin P),
            intSum xs (fun h' =>
              ((({ coeff := 1
                   junta := ⟨[⟨trVarPAct (m := F.length) ⟨n, Nat.lt_succ_self n⟩ h', false⟩]⟩ } :
                  SAJuntaTerm N).coeff : Int) *
                if ({ coeff := 1
                      junta := ⟨[⟨trVarPAct (m := F.length) ⟨n, Nat.lt_succ_self n⟩ h', false⟩]⟩ } :
                    SAJuntaTerm N).junta.evalBool a then 1 else 0)) =
              (xs.length : Int) -
                intSum xs (fun h => boolInt (a (trVarPAct (m := F.length) ⟨n, Nat.lt_succ_self n⟩ h))) := by
          intro xs
          induction xs with
          | nil => simp [intSum_nil]
          | cons h' hs ih =>
              rw [intSum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
              simp only [JuntaTerm.evalBool, List.all_cons, List.all_nil, Bool.and_true, Lit.eval]
              cases ha : a (trVarPAct (m := F.length) ⟨n, Nat.lt_succ_self n⟩ h') <;>
                simp [ha, boolInt] <;> ring
        have hres := hgen (List.finRange P)
        simpa [List.length_finRange] using hres
      dsimp only [axTerms, juTerms]
      rw [intSum_append, intSum_append, intSum_append, hleaf_eval]
      have hsum_layers :
          intSum ((List.finRange n).flatMap layerAx)
            (fun t => (t.coeff : Int) * (if t.junta.evalBool a then 1 else 0) *
              (intSum t.clause (fun l => boolInt (l.eval a)) - 1)) +
          intSum ((List.finRange n).flatMap layerJu)
            (fun h => (h.coeff : Int) * (if h.junta.evalBool a then 1 else 0)) =
            fAct ⟨n, Nat.lt_succ_self n⟩ - (2 ^ n : Int) * fAct ⟨0, Nat.zero_lt_succ n⟩ := by
        rw [intSum_flatMap_local, intSum_flatMap_local, ← intSum_add,
          intSum_congr (fun ℓ _ => hlayer_eval ℓ)]
        exact layer_telescope n fAct
      have hP_lt : P ≤ 2 ^ n := Nat.le_of_lt hs
      have hdenom_sub : -((2 ^ n - P : Nat) : Int) = (P : Int) - (2 ^ n : Int) := by
        zify [hP_lt]
        ring
      rw [hdenom_sub]
      linarith [hroot_eval, hsum_layers] }

private theorem nat_log2_le_of_le_pow {x e : Nat} (hx : x ≤ 2 ^ e) : Nat.log2 x ≤ e := by
  by_cases hx0 : x = 0
  · subst hx0; simp
  · have hlt : x < 2 ^ (e + 1) := by
      have : 2 ^ (e + 1) = 2 * 2 ^ e := by rw [Nat.pow_succ, Nat.mul_comm]
      have hpos : 0 < 2 ^ e := Nat.two_pow_pos e
      omega
    have hlog := (Nat.log2_lt hx0).mpr hlt
    omega

private theorem list_sum_map_le_mul {α : Type} (xs : List α) (f : α → Nat) (B : Nat)
    (hf : ∀ x ∈ xs, f x ≤ B) :
    (xs.map f).sum ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have hx := hf x (List.mem_cons_self ..)
      have hxs := ih fun y hy => hf y (List.mem_cons_of_mem _ hy)
      omega

private theorem foldl_add_le_mul_init {α : Type} (xs : List α) (g : α → Nat) (B : Nat)
    (hg : ∀ x ∈ xs, g x ≤ B) :
    ∀ init : Nat, xs.foldl (fun s x => s + g x) init ≤ init + xs.length * B := by
  induction xs with
  | nil => intro init; simp
  | cons x xs ih =>
      intro init
      simp only [List.foldl_cons, List.length_cons, Nat.succ_mul]
      have hx := hg x (List.mem_cons_self ..)
      have hxs := ih (fun y hy => hg y (List.mem_cons_of_mem _ hy)) (init + g x)
      omega

private theorem saCombDegree_bound {N : Nat} (ax : List (SAAxiomTerm N))
    (ju : List (SAJuntaTerm N)) (D : Nat)
    (hax : ∀ t ∈ ax, t.junta.deg + clauseAxDeg t.clause ≤ D)
    (hju : ∀ h ∈ ju, h.junta.deg ≤ D) :
    saCombDegree ax ju ≤ D := by
  dsimp only [saCombDegree]
  have hfold : ∀ {α : Type} (xs : List α) (f : α → Nat) (init : Nat),
      init ≤ D → (∀ x ∈ xs, f x ≤ D) → xs.foldl (fun d x => max d (f x)) init ≤ D := by
    intro α xs f init hinit hxs
    induction xs generalizing init with
    | nil => exact hinit
    | cons x xs ih =>
        simp only [List.foldl_cons]
        exact ih (max init (f x)) (max_le hinit (hxs x (List.mem_cons_self ..)))
          fun y hy => hxs y (List.mem_cons_of_mem _ hy)
  exact max_le (hfold ax (fun t => t.junta.deg + clauseAxDeg t.clause) 0 (Nat.zero_le D) hax)
    (hfold ju (fun h => h.junta.deg) 0 (Nat.zero_le D) hju)

private theorem juntaTerm_deg_le_length {N : Nat} (J : JuntaTerm N) :
    J.deg ≤ J.lits.length := by
  dsimp only [JuntaTerm.deg]
  induction J.lits with
  | nil => simp [dedupLits]
  | cons l ls ih =>
      dsimp only [dedupLits]
      split_ifs <;> simp <;> omega

private theorem list_filter_neg_length_le {N : Nat} (ls : List (Lit N)) :
    (ls.filter (fun l => !l.sign)).length ≤ ls.length :=
  List.length_filter_le _ _

/-- Structural, degree (`≤ 2`), negative-junta (`≤ 1`), and `poly(n, max s 1)` size bounds on
`treeRefBaseSAObstruction F s hs`. -/
theorem treeRefBaseSAObstruction_bounds {n : Nat} (F : CNF n) (s : Nat)
    (hs : max s 1 < 2 ^ n) :
    let π := treeRefBaseSAObstruction F s hs
    let P := max s 1
    π.degree ≤ 2 ∧
    (∀ t ∈ π.axiomTerms, t.junta.lits.length ≤ 1 ∧ t.clause.length ≤ 3 ∧
      (t.junta.lits.filter (fun l => !l.sign)).length = 0 ∧ t.coeff ≤ 2 ^ n) ∧
    (∀ h ∈ π.juntaTerms, h.junta.lits.length = 1 ∧
      (h.junta.lits.filter (fun l => !l.sign)).length ≤ 1 ∧ h.coeff ≤ 2 ^ n) ∧
    π.size ≤ 100 * (n + 1) ^ 2 * (P + 1) ^ 2 := by
  intro π P
  have hP : 0 < P := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right s 1)
  have hax_prop : ∀ t ∈ π.axiomTerms,
      t.junta.lits.length ≤ 1 ∧ t.clause.length ≤ 3 ∧
      (t.junta.lits.filter (fun l => !l.sign)).length = 0 ∧ t.coeff ≤ 2 ^ n := by
    intro t ht
    dsimp only [π, treeRefBaseSAObstruction] at ht
    simp only [List.mem_append, List.mem_singleton, List.mem_flatMap, List.mem_finRange] at ht
    rcases ht with rfl | ⟨ℓ, _, ht_l⟩
    · exact ⟨by simp [JuntaTerm.one], by simp, by simp [JuntaTerm.one], le_rfl⟩
    · have hw : 2 ^ (n - 1 - ℓ.val) ≤ 2 ^ n :=
        Nat.pow_le_pow_right (by decide) (by omega)
      rcases ht_l with ⟨h, _, ht_out⟩ | ⟨h', _, ht_in⟩
      · rcases ht_out with htL | htR
        · simp only [disjointSumSA_sumMinusTot, List.mem_append, List.mem_singleton,
            List.mem_map, List.mem_finRange] at htL
          rcases htL with (rfl | ⟨j, _, rfl⟩) | rfl <;>
            exact ⟨by simp [JuntaTerm.one], by simp, by simp [JuntaTerm.one], hw⟩
        · simp only [disjointSumSA_sumMinusTot, List.mem_append, List.mem_singleton,
            List.mem_map, List.mem_finRange] at htR
          rcases htR with (rfl | ⟨j, _, rfl⟩) | rfl <;>
            exact ⟨by simp [JuntaTerm.one], by simp, by simp [JuntaTerm.one], hw⟩
      · simp only [disjointSumSA_totMinusSumAx, List.mem_append, List.mem_flatMap,
          List.mem_finRange, List.mem_cons, List.not_mem_nil, or_false] at ht_in
        rcases ht_in with rfl | ⟨j, _, rfl | rfl | rfl⟩
        · exact ⟨by simp [JuntaTerm.one], by simp, by simp [JuntaTerm.one], hw⟩
        · exact ⟨by simp, by simp, by simp, hw⟩
        · exact ⟨by simp, by simp, by simp, hw⟩
        · exact ⟨by simp, by simp, by simp, hw⟩
  have hju_prop : ∀ h ∈ π.juntaTerms, h.junta.lits.length = 1 ∧
      (h.junta.lits.filter (fun l => !l.sign)).length ≤ 1 ∧ h.coeff ≤ 2 ^ n := by
    intro h hh
    dsimp only [π, treeRefBaseSAObstruction] at hh
    simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, List.mem_map] at hh
    rcases hh with (⟨h0, _, h0_mem⟩ | ⟨ℓ, _, h', _, hh_in⟩) | ⟨h', _, rfl⟩
    · split_ifs at h0_mem
      · contradiction
      · rw [List.mem_singleton] at h0_mem
        subst h0_mem
        exact ⟨rfl, by simp, le_rfl⟩
    · simp only [disjointSumSA_totMinusSumJu, List.mem_singleton] at hh_in
      subst hh_in
      exact ⟨rfl, by simp, Nat.pow_le_pow_right (by decide) (by omega)⟩
    · exact ⟨rfl, by simp, Nat.one_le_two_pow⟩
  have hdeg : π.degree ≤ 2 := by
    dsimp only [SAProof.degree]
    refine saCombDegree_bound π.axiomTerms π.juntaTerms 2 ?_ ?_
    · intro t ht
      have h1 := (hax_prop t ht).1
      have hjd : t.junta.deg ≤ 1 := le_trans (juntaTerm_deg_le_length _) h1
      have hcd : clauseAxDeg t.clause ≤ 1 := by
        dsimp only [clauseAxDeg]
        split_ifs <;> omega
      omega
    · intro h hh
      have h1 := (hju_prop h hh).1
      exact le_trans (juntaTerm_deg_le_length _) (by rw [h1]; omega)
  have hax_len : π.axiomTerms.length ≤ 14 * (n + 1) * (P + 1) ^ 2 := by
    dsimp only [π, treeRefBaseSAObstruction]
    have hsum_len : ∀ w K z item tot,
        (disjointSumSA_sumMinusTot (N := treeRefBaseVars n F.length P) w K z item tot).length =
          K + 2 := by
      intro w K z item tot
      simp [disjointSumSA_sumMinusTot]
    have htot_len : ∀ w K z item tot,
        (disjointSumSA_totMinusSumAx (N := treeRefBaseVars n F.length P) w K z item tot).length =
          3 * K + 1 := by
      intro w K z item tot
      simp [disjointSumSA_totMinusSumAx, List.length_flatMap]
      omega
    have hlayer_le : ∀ ℓ : Fin n,
        (((List.finRange P).flatMap fun h =>
            disjointSumSA_sumMinusTot (2 ^ (n - 1 - ℓ.val)) P
              (trVarLChain (m := F.length) ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ h)
              (trVarLEdge (m := F.length) ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ h)
              (trVarPAct (m := F.length) ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ h) ++
            disjointSumSA_sumMinusTot (2 ^ (n - 1 - ℓ.val)) P
              (trVarRChain (m := F.length) ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ h)
              (trVarREdge (m := F.length) ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ h)
              (trVarPAct (m := F.length) ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ h)) ++
          ((List.finRange P).flatMap fun h' =>
            disjointSumSA_totMinusSumAx (2 ^ (n - 1 - ℓ.val)) (2 * P)
              (trVarInChain (m := F.length) ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ h')
              (trInEdgeVar (m := F.length) ℓ h')
              (trVarPAct (m := F.length) ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ h'))).length ≤
          13 * (P + 1) ^ 2 := by
      intro ℓ
      rw [List.length_append, List.length_flatMap, List.length_flatMap]
      have hs1 : (List.map (fun h =>
          (disjointSumSA_sumMinusTot (2 ^ (n - 1 - ℓ.val)) P
              (trVarLChain (m := F.length) ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ h)
              (trVarLEdge (m := F.length) ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ h)
              (trVarPAct (m := F.length) ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ h) ++
            disjointSumSA_sumMinusTot (2 ^ (n - 1 - ℓ.val)) P
              (trVarRChain (m := F.length) ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ h)
              (trVarREdge (m := F.length) ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ h)
              (trVarPAct (m := F.length) ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ h)).length)
            (List.finRange P)).sum = P * (2 * (P + 2)) := by
        have hconst : List.map (fun h =>
            (disjointSumSA_sumMinusTot (2 ^ (n - 1 - ℓ.val)) P
              (trVarLChain (m := F.length) ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ h)
              (trVarLEdge (m := F.length) ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ h)
              (trVarPAct (m := F.length) ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ h) ++
            disjointSumSA_sumMinusTot (2 ^ (n - 1 - ℓ.val)) P
              (trVarRChain (m := F.length) ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ h)
              (trVarREdge (m := F.length) ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ h)
              (trVarPAct (m := F.length) ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ h)).length)
            (List.finRange P) = List.replicate P (2 * (P + 2)) := by
          apply List.ext_getElem
          · simp
          · intro i hi1 hi2
            simp only [List.getElem_map, List.getElem_replicate, List.length_append, hsum_len]
            omega
        rw [hconst, List.sum_replicate, smul_eq_mul]
      have hs2 : (List.map (fun h' =>
          (disjointSumSA_totMinusSumAx (2 ^ (n - 1 - ℓ.val)) (2 * P)
            (trVarInChain (m := F.length) ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ h')
            (trInEdgeVar (m := F.length) ℓ h')
            (trVarPAct (m := F.length) ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ h')).length)
          (List.finRange P)).sum = P * (3 * (2 * P) + 1) := by
        have hconst : List.map (fun h' =>
            (disjointSumSA_totMinusSumAx (2 ^ (n - 1 - ℓ.val)) (2 * P)
              (trVarInChain (m := F.length) ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ h')
              (trInEdgeVar (m := F.length) ℓ h')
              (trVarPAct (m := F.length) ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ h')).length)
            (List.finRange P) = List.replicate P (3 * (2 * P) + 1) := by
          apply List.ext_getElem
          · simp
          · intro i hi1 hi2
            simp only [List.getElem_map, List.getElem_replicate, htot_len]
        rw [hconst, List.sum_replicate, smul_eq_mul]
      rw [hs1, hs2]
      nlinarith
    rw [List.length_append, List.length_singleton, List.length_flatMap]
    have hflat_le : (List.map (fun ℓ : Fin n =>
        (((List.finRange P).flatMap fun h =>
            disjointSumSA_sumMinusTot (2 ^ (n - 1 - ℓ.val)) P
              (trVarLChain (m := F.length) ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ h)
              (trVarLEdge (m := F.length) ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ h)
              (trVarPAct (m := F.length) ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ h) ++
            disjointSumSA_sumMinusTot (2 ^ (n - 1 - ℓ.val)) P
              (trVarRChain (m := F.length) ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ h)
              (trVarREdge (m := F.length) ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ h)
              (trVarPAct (m := F.length) ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ h)) ++
          ((List.finRange P).flatMap fun h' =>
            disjointSumSA_totMinusSumAx (2 ^ (n - 1 - ℓ.val)) (2 * P)
              (trVarInChain (m := F.length) ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ h')
              (trInEdgeVar (m := F.length) ℓ h')
              (trVarPAct (m := F.length) ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ h'))).length)
        (List.finRange n)).sum ≤ n * (13 * (P + 1) ^ 2) := by
      have hsub := list_sum_map_le_mul (List.finRange n) (fun ℓ : Fin n =>
        (((List.finRange P).flatMap fun h =>
            disjointSumSA_sumMinusTot (2 ^ (n - 1 - ℓ.val)) P
              (trVarLChain (m := F.length) ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ h)
              (trVarLEdge (m := F.length) ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ h)
              (trVarPAct (m := F.length) ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ h) ++
            disjointSumSA_sumMinusTot (2 ^ (n - 1 - ℓ.val)) P
              (trVarRChain (m := F.length) ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ h)
              (trVarREdge (m := F.length) ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ h)
              (trVarPAct (m := F.length) ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ h)) ++
          ((List.finRange P).flatMap fun h' =>
            disjointSumSA_totMinusSumAx (2 ^ (n - 1 - ℓ.val)) (2 * P)
              (trVarInChain (m := F.length) ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ h')
              (trInEdgeVar (m := F.length) ℓ h')
              (trVarPAct (m := F.length) ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ h'))).length)
        (13 * (P + 1) ^ 2) (fun ℓ _ => hlayer_le ℓ)
      simpa using hsub
    nlinarith
  have hju_len : π.juntaTerms.length ≤ 3 * (n + 1) * (P + 1) := by
    dsimp only [π, treeRefBaseSAObstruction]
    rw [List.length_append, List.length_append, List.length_map, List.length_finRange]
    have hr_le : ((List.finRange P).flatMap fun h =>
        if h.val = 0 then ([] : List (SAJuntaTerm (treeRefBaseVars n F.length P)))
        else [⟨2 ^ n, ⟨[⟨trVarPAct (m := F.length) (0 : Fin (n + 1)) h, true⟩]⟩⟩]).length ≤ P := by
      rw [List.length_flatMap]
      have := list_sum_map_le_mul (List.finRange P) (fun h : Fin P =>
        (if h.val = 0 then ([] : List (SAJuntaTerm (treeRefBaseVars n F.length P)))
        else [⟨2 ^ n, ⟨[⟨trVarPAct (m := F.length) (0 : Fin (n + 1)) h, true⟩]⟩⟩]).length) 1
        (fun h _ => by split_ifs <;> simp)
      simpa using this
    have hl_le : ((List.finRange n).flatMap fun ℓ =>
        (List.finRange P).flatMap fun h' =>
          disjointSumSA_totMinusSumJu (2 ^ (n - 1 - ℓ.val)) (2 * P)
            (trVarInChain (m := F.length) ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ h')).length ≤
        n * P := by
      rw [List.length_flatMap]
      have hper : ∀ ℓ : Fin n,
          ((List.finRange P).flatMap fun h' =>
            disjointSumSA_totMinusSumJu (2 ^ (n - 1 - ℓ.val)) (2 * P)
              (trVarInChain (m := F.length) ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ h')).length ≤
            P := by
        intro ℓ
        rw [List.length_flatMap]
        have := list_sum_map_le_mul (List.finRange P) (fun h' : Fin P =>
          (disjointSumSA_totMinusSumJu (N := treeRefBaseVars n F.length P)
            (2 ^ (n - 1 - ℓ.val)) (2 * P)
            (trVarInChain (m := F.length) ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ h')).length)
          1 (fun h' _ => by simp [disjointSumSA_totMinusSumJu])
        simpa using this
      have := list_sum_map_le_mul (List.finRange n) _ P (fun ℓ _ => hper ℓ)
      simpa using this
    dsimp only [P] at hr_le hl_le ⊢
    nlinarith
  have hsz : π.size ≤ 100 * (n + 1) ^ 2 * (P + 1) ^ 2 := by
    dsimp only [SAProof.size]
    have hden_log : Nat.log2 π.denom + 1 ≤ n + 1 := by
      have : π.denom ≤ 2 ^ n := by dsimp only [π, treeRefBaseSAObstruction]; omega
      exact Nat.add_le_add_right (nat_log2_le_of_le_pow this) 1
    have hax_each : ∀ t ∈ π.axiomTerms,
        (Nat.log2 t.coeff + 1) + t.junta.lits.length + t.clause.length + 1 ≤ 6 * (n + 1) := by
      intro t ht
      have hp := hax_prop t ht
      have hl : Nat.log2 t.coeff ≤ n := nat_log2_le_of_le_pow hp.2.2.2
      omega
    have hju_each : ∀ h ∈ π.juntaTerms,
        (Nat.log2 h.coeff + 1) + h.junta.lits.length + 1 ≤ 3 * (n + 1) := by
      intro h hh
      have hp := hju_prop h hh
      have hl : Nat.log2 h.coeff ≤ n := nat_log2_le_of_le_pow hp.2.2
      omega
    have hax_fold : π.axiomTerms.foldl
        (fun s t => s + (Nat.log2 t.coeff + 1) + t.junta.lits.length + t.clause.length + 1) 0 ≤
        π.axiomTerms.length * (6 * (n + 1)) := by
      have hfold_eq : π.axiomTerms.foldl
          (fun s t => s + (Nat.log2 t.coeff + 1) + t.junta.lits.length + t.clause.length + 1) 0 =
          π.axiomTerms.foldl
            (fun s t => s + ((Nat.log2 t.coeff + 1) + t.junta.lits.length + t.clause.length + 1))
            0 := by
        clear hax_len hju_len hden_log hax_each hju_each hdeg
        generalize (0 : Nat) = init
        induction π.axiomTerms generalizing init with
        | nil => rfl
        | cons t ts ih =>
            simp only [List.foldl_cons]
            rw [show init + (Nat.log2 t.coeff + 1) + t.junta.lits.length + t.clause.length + 1 =
              init + ((Nat.log2 t.coeff + 1) + t.junta.lits.length + t.clause.length + 1) by omega]
            exact ih _
      rw [hfold_eq]
      simpa using foldl_add_le_mul_init _ _ _ hax_each 0
    have hju_fold : π.juntaTerms.foldl
        (fun s h => s + (Nat.log2 h.coeff + 1) + h.junta.lits.length + 1) 0 ≤
        π.juntaTerms.length * (3 * (n + 1)) := by
      have hfold_eq : π.juntaTerms.foldl
          (fun s h => s + (Nat.log2 h.coeff + 1) + h.junta.lits.length + 1) 0 =
          π.juntaTerms.foldl
            (fun s h => s + ((Nat.log2 h.coeff + 1) + h.junta.lits.length + 1)) 0 := by
        clear hax_len hju_len hden_log hax_each hju_each hdeg hax_fold
        generalize (0 : Nat) = init
        induction π.juntaTerms generalizing init with
        | nil => rfl
        | cons h hs ih =>
            simp only [List.foldl_cons]
            rw [show init + (Nat.log2 h.coeff + 1) + h.junta.lits.length + 1 =
              init + ((Nat.log2 h.coeff + 1) + h.junta.lits.length + 1) by omega]
            exact ih _
      rw [hfold_eq]
      simpa using foldl_add_le_mul_init _ _ _ hju_each 0
    have hax_bound : π.axiomTerms.length * (6 * (n + 1)) ≤ 84 * (n + 1) ^ 2 * (P + 1) ^ 2 := by
      calc
        π.axiomTerms.length * (6 * (n + 1))
            ≤ (14 * (n + 1) * (P + 1) ^ 2) * (6 * (n + 1)) :=
          Nat.mul_le_mul_right _ hax_len
        _ = 84 * (n + 1) ^ 2 * (P + 1) ^ 2 := by ring
    have hju_bound : π.juntaTerms.length * (3 * (n + 1)) ≤ 9 * (n + 1) ^ 2 * (P + 1) := by
      calc
        π.juntaTerms.length * (3 * (n + 1))
            ≤ (3 * (n + 1) * (P + 1)) * (3 * (n + 1)) :=
          Nat.mul_le_mul_right _ hju_len
        _ = 9 * (n + 1) ^ 2 * (P + 1) := by ring
    nlinarith
  exact ⟨hdeg, hax_prop, hju_prop, hsz⟩

/-- Lift a base clause `c` across block selector branches `bs` with an extra lifted junta `extraJ`
into `SA` axiom terms over the block-lifted variables `2 * N + B`. -/
def liftClauseToSA {N B : Nat} (blockOf : Fin N → Fin B) (coeff : Nat)
    (extraJ : List (Lit (2 * N + B))) :
    List (Fin B) → Clause N → List (Lit (2 * N + B)) → (Fin B → Bool) →
      List (SAAxiomTerm (2 * N + B))
  | [], c, selAcc, σ =>
      [⟨coeff, ⟨extraJ ++ selAcc.reverse.map (fun l => ⟨l.var, !l.sign⟩)⟩,
        selAcc.reverse ++ c.map fun l =>
          ⟨if σ (blockOf l.var) then liftX1 l.var else liftX0 l.var, l.sign⟩⟩]
  | b :: rest, c, selAcc, σ =>
      liftClauseToSA blockOf coeff extraJ rest c (⟨liftSel b, true⟩ :: selAcc)
        (fun b' => if b' = b then false else σ b') ++
      liftClauseToSA blockOf coeff extraJ rest c (⟨liftSel b, false⟩ :: selAcc)
        (fun b' => if b' = b then true else σ b')

/-- Lift an `SAAxiomTerm N` whose junta has length `≤ 1` to `blockLiftCNF blockOf` axiom terms. -/
def liftSAAxTerm {N B : Nat} (blockOf : Fin N → Fin B) (t : SAAxiomTerm N) :
    List (SAAxiomTerm (2 * N + B)) :=
  match t.junta.lits with
  | [] => liftClauseToSA blockOf t.coeff [] (clauseBlocks blockOf t.clause) t.clause []
      (fun _ => false)
  | l :: _ =>
      let b := blockOf l.var
      liftClauseToSA blockOf t.coeff [⟨liftSel b, false⟩, ⟨liftX0 l.var, l.sign⟩]
        (clauseBlocks blockOf t.clause) t.clause [] (fun _ => false) ++
      liftClauseToSA blockOf t.coeff [⟨liftSel b, true⟩, ⟨liftX1 l.var, l.sign⟩]
        (clauseBlocks blockOf t.clause) t.clause [] (fun _ => false)

/-- Lift an `SAJuntaTerm N` whose junta has length `≤ 1` to block-lifted pure-junta terms. -/
def liftSAJTerm {N B : Nat} (blockOf : Fin N → Fin B) (h : SAJuntaTerm N) :
    List (SAJuntaTerm (2 * N + B)) :=
  match h.junta.lits with
  | [] => [⟨h.coeff, JuntaTerm.one (2 * N + B)⟩]
  | l :: _ =>
      let b := blockOf l.var
      [⟨h.coeff, ⟨[⟨liftSel b, false⟩, ⟨liftX0 l.var, l.sign⟩]⟩⟩,
       ⟨h.coeff, ⟨[⟨liftSel b, true⟩, ⟨liftX1 l.var, l.sign⟩]⟩⟩]

private theorem liftClauseToSA_props {N B : Nat} (blockOf : Fin N → Fin B) (coeff : Nat)
    (extraJ : List (Lit (2 * N + B))) :
    ∀ (bs : List (Fin B)) (c : Clause N) (selAcc : List (Lit (2 * N + B))) (σ : Fin B → Bool),
      (liftClauseToSA blockOf coeff extraJ bs c selAcc σ).length = 2 ^ bs.length ∧
      (∀ t ∈ liftClauseToSA blockOf coeff extraJ bs c selAcc σ,
        t.clause ∈ blockLiftClauseGo blockOf bs c selAcc σ ∧
        t.coeff = coeff ∧
        t.junta.lits.length = extraJ.length + selAcc.length + bs.length ∧
        t.clause.length = selAcc.length + bs.length + c.length ∧
        (t.junta.lits.filter (fun l => !l.sign)).length ≤
          (extraJ.filter (fun l => !l.sign)).length + selAcc.length + bs.length) := by
  intro bs
  induction bs with
  | nil =>
      intro c selAcc σ
      refine ⟨by simp [liftClauseToSA], fun t ht => ?_⟩
      simp only [liftClauseToSA, List.mem_singleton] at ht
      subst ht
      refine ⟨by simp [blockLiftClauseGo], rfl, ?_, ?_, ?_⟩
      · simp
      · simp
      · have hfilt : ((extraJ ++ selAcc.reverse.map (fun l => (⟨l.var, !l.sign⟩ : Lit (2 * N + B)))).filter
            (fun l => !l.sign)).length ≤ extraJ.length + selAcc.length := by
          rw [List.filter_append, List.length_append]
          exact Nat.add_le_add (List.length_filter_le _ _)
            (le_trans (List.length_filter_le _ _) (by simp))
        have hf2 : (extraJ.filter (fun l => !l.sign)).length +
            (selAcc.reverse.map (fun l => (⟨l.var, !l.sign⟩ : Lit (2 * N + B))) |>.filter
              (fun l => !l.sign)).length ≤
            (extraJ.filter (fun l => !l.sign)).length + selAcc.length :=
          Nat.add_le_add_left (le_trans (List.length_filter_le _ _) (by simp)) _
        simpa [List.filter_append, List.length_append] using hf2
  | cons b rest ih =>
      intro c selAcc σ
      have ih1 := ih c (⟨liftSel b, true⟩ :: selAcc) (fun b' => if b' = b then false else σ b')
      have ih2 := ih c (⟨liftSel b, false⟩ :: selAcc) (fun b' => if b' = b then true else σ b')
      refine ⟨?_, fun t ht => ?_⟩
      · simp only [liftClauseToSA, List.length_append, ih1.1, ih2.1, List.length_cons,
          Nat.pow_succ]
        omega
      · simp only [liftClauseToSA, List.mem_append] at ht
        rcases ht with h1 | h2
        · obtain ⟨hc, hco, hjl, hcl, hneg⟩ := ih1.2 t h1
          refine ⟨by simp only [blockLiftClauseGo, List.mem_append]; left; exact hc, hco, ?_, ?_, ?_⟩
          · simp only [List.length_cons] at hjl ⊢; omega
          · simp only [List.length_cons] at hcl ⊢; omega
          · simp only [List.length_cons] at hneg ⊢; omega
        · obtain ⟨hc, hco, hjl, hcl, hneg⟩ := ih2.2 t h2
          refine ⟨by simp only [blockLiftClauseGo, List.mem_append]; right; exact hc, hco, ?_, ?_, ?_⟩
          · simp only [List.length_cons] at hjl ⊢; omega
          · simp only [List.length_cons] at hcl ⊢; omega
          · simp only [List.length_cons] at hneg ⊢; omega

private theorem flip_lit_eval {M : Nat} (l : Lit M) (β : Assignment M) :
    (⟨l.var, !l.sign⟩ : Lit M).eval β = !l.eval β := by
  rcases l with ⟨lv, ls⟩
  cases ls <;> simp [Lit.eval]

private theorem all_flip_lit_eq {M : Nat} (xs : List (Lit M)) (β : Assignment M) :
    (xs.all ((fun l => l.eval β) ∘
      fun l : Lit M => (⟨l.var, !l.sign⟩ : Lit M))) =
      xs.all (fun l => !l.eval β) := by
  induction xs with
  | nil => rfl
  | cons l ls ih =>
      rw [List.all_cons, List.all_cons, Function.comp_apply, flip_lit_eval, ih]

private theorem liftClauseToSA_zero_of_selAcc_false {N B : Nat} (blockOf : Fin N → Fin B)
    (coeff : Nat) (extraJ : List (Lit (2 * N + B))) :
    ∀ (bs : List (Fin B)) (c : Clause N) (selAcc : List (Lit (2 * N + B))) (σ : Fin B → Bool)
      (β : Assignment (2 * N + B)),
      selAcc.all (fun l => !l.eval β) = false →
      intSum (liftClauseToSA blockOf coeff extraJ bs c selAcc σ)
        (fun t => (t.coeff : Int) * (if t.junta.evalBool β then 1 else 0) *
          (intSum t.clause (fun l => boolInt (l.eval β)) - 1)) = 0 := by
  intro bs
  induction bs with
  | nil =>
      intro c selAcc σ β hsf
      simp only [liftClauseToSA, intSum_cons, intSum_nil, add_zero, JuntaTerm.evalBool,
        List.all_append, List.all_reverse, List.all_map]
      rw [all_flip_lit_eq, hsf, Bool.and_false]
      simp
  | cons b rest ih =>
      intro c selAcc σ β hsf
      simp only [liftClauseToSA, intSum_append]
      have hs1 : (⟨liftSel b, true⟩ :: selAcc).all (fun l => !l.eval β) = false := by
        simp [List.all_cons, hsf]
      have hs2 : (⟨liftSel b, false⟩ :: selAcc).all (fun l => !l.eval β) = false := by
        simp [List.all_cons, hsf]
      rw [ih c _ _ β hs1, ih c _ _ β hs2]
      rfl

private theorem liftClauseToSA_eval {N B : Nat} (blockOf : Fin N → Fin B) (coeff : Nat)
    (extraJ : List (Lit (2 * N + B))) :
    ∀ (bs : List (Fin B)) (c : Clause N) (selAcc : List (Lit (2 * N + B))) (σ : Fin B → Bool)
      (β : Assignment (2 * N + B)),
      (∀ l ∈ c, blockOf l.var ∈ bs ∨ σ (blockOf l.var) = β (liftSel (blockOf l.var))) →
      intSum (liftClauseToSA blockOf coeff extraJ bs c selAcc σ)
        (fun t => (t.coeff : Int) * (if t.junta.evalBool β then 1 else 0) *
          (intSum t.clause (fun l => boolInt (l.eval β)) - 1)) =
        if selAcc.all (fun l => !l.eval β) then
          (coeff : Int) * (if extraJ.all (fun l => l.eval β) then 1 else 0) *
            (intSum c (fun l => boolInt (l.eval (projectLiftAssign blockOf β))) - 1)
        else 0 := by
  intro bs
  induction bs with
  | nil =>
      intro c selAcc σ β hcov
      by_cases hsel : selAcc.all (fun l => !l.eval β) = true
      · simp only [liftClauseToSA, intSum_cons, intSum_nil, add_zero, JuntaTerm.evalBool,
          List.all_append, List.all_reverse, List.all_map]
        rw [all_flip_lit_eq, hsel, Bool.and_true]
        have hsel_zero : intSum selAcc.reverse (fun l => boolInt (l.eval β)) = 0 := by
          refine intSum_zero_of_all _ _ fun l hl => ?_
          have hmem : l ∈ selAcc := List.mem_reverse.mp hl
          have hnot := (List.all_eq_true.mp hsel) l hmem
          have hfl : l.eval β = false := by cases hle : l.eval β <;> simp_all
          simp [hfl]
        have hc_eq : intSum (c.map fun l =>
            (⟨if σ (blockOf l.var) then liftX1 l.var else liftX0 l.var, l.sign⟩ : Lit (2 * N + B)))
            (fun l => boolInt (l.eval β)) =
            intSum c (fun l => boolInt (l.eval (projectLiftAssign blockOf β))) := by
          rw [intSum_map]
          refine intSum_congr fun l hl => ?_
          have hσ : σ (blockOf l.var) = β (liftSel (blockOf l.var)) := by
            rcases hcov l hl with hm | heq
            · nomatch hm
            · exact heq
          dsimp only [Lit.eval, projectLiftAssign]
          rw [hσ]
          cases β (liftSel (blockOf l.var)) <;> rfl
        rw [intSum_append, hsel_zero, Int.zero_add, hc_eq]
        simp only [↓reduceIte]
      · have hsf : selAcc.all (fun l => !l.eval β) = false := Bool.eq_false_iff.mpr hsel
        rw [liftClauseToSA_zero_of_selAcc_false blockOf coeff extraJ [] c selAcc σ β hsf]
        simp [hsf]
  | cons b rest ih =>
      intro c selAcc σ β hcov
      by_cases hsel : selAcc.all (fun l => !l.eval β) = true
      · simp only [liftClauseToSA, intSum_append, hsel, ↓reduceIte]
        have hcov_rest : ∀ target : Bool, β (liftSel b) = target →
            ∀ l ∈ c, blockOf l.var ∈ rest ∨
              (if blockOf l.var = b then target else σ (blockOf l.var)) =
                β (liftSel (blockOf l.var)) := by
          intro target ht l hl
          by_cases hlb : blockOf l.var = b
          · right; simp [hlb, ht]
          · rcases hcov l hl with hm | heq
            · rcases List.mem_cons.mp hm with heq | hrest
              · exact absurd heq hlb
              · left; exact hrest
            · right; simp [hlb, heq]
        by_cases hb : β (liftSel b) = true
        · have hs1 : (⟨liftSel b, true⟩ :: selAcc).all (fun l => !l.eval β) = false := by
            simp [List.all_cons, Lit.eval, hb]
          have hs2 : (⟨liftSel b, false⟩ :: selAcc).all (fun l => !l.eval β) = true := by
            have hhead : (!(⟨liftSel b, false⟩ : Lit (2 * N + B)).eval β) = true := by
              simp [Lit.eval, hb]
            rw [List.all_cons, hhead, Bool.true_and]
            exact hsel
          rw [liftClauseToSA_zero_of_selAcc_false _ _ _ rest c _ _ β hs1, Int.zero_add,
            ih c (⟨liftSel b, false⟩ :: selAcc) (fun b' => if b' = b then true else σ b') β
              (hcov_rest true hb), hs2]
          simp
        · have hbf : β (liftSel b) = false := Bool.eq_false_iff.mpr hb
          have hs1 : (⟨liftSel b, true⟩ :: selAcc).all (fun l => !l.eval β) = true := by
            have hhead : (!(⟨liftSel b, true⟩ : Lit (2 * N + B)).eval β) = true := by
              simp [Lit.eval, hbf]
            rw [List.all_cons, hhead, Bool.true_and]
            exact hsel
          have hs2 : (⟨liftSel b, false⟩ :: selAcc).all (fun l => !l.eval β) = false := by
            simp [List.all_cons, Lit.eval, hbf]
          rw [liftClauseToSA_zero_of_selAcc_false _ _ _ rest c _ _ β hs2, Int.add_zero,
            ih c (⟨liftSel b, true⟩ :: selAcc) (fun b' => if b' = b then false else σ b') β
              (hcov_rest false hbf), hs1]
          simp
      · have hsf : selAcc.all (fun l => !l.eval β) = false := Bool.eq_false_iff.mpr hsel
        rw [liftClauseToSA_zero_of_selAcc_false blockOf coeff extraJ (b :: rest) c selAcc σ β hsf]
        simp [hsf]

private theorem liftSAAxTerm_spec {N B : Nat} (blockOf : Fin N → Fin B) (t : SAAxiomTerm N)
    (hlen : t.junta.lits.length ≤ 1) :
    (∀ t' ∈ liftSAAxTerm blockOf t,
      t'.clause ∈ blockLiftClause blockOf t.clause ∧
      t'.coeff = t.coeff ∧
      t'.junta.lits.length ≤ 2 + t.clause.length ∧
      t'.clause.length ≤ 2 * t.clause.length ∧
      (t'.junta.lits.filter (fun l => !l.sign)).length ≤
        (t.junta.lits.filter (fun l => !l.sign)).length + 1 + t.clause.length) ∧
    (liftSAAxTerm blockOf t).length ≤ 2 * 2 ^ t.clause.length ∧
    (∀ β : Assignment (2 * N + B),
      intSum (liftSAAxTerm blockOf t)
        (fun t' => (t'.coeff : Int) * (if t'.junta.evalBool β then 1 else 0) *
          (intSum t'.clause (fun l => boolInt (l.eval β)) - 1)) =
        (t.coeff : Int) * (if t.junta.evalBool (projectLiftAssign blockOf β) then 1 else 0) *
          (intSum t.clause (fun l => boolInt (l.eval (projectLiftAssign blockOf β))) - 1)) := by
  have hbw : blockWidth blockOf t.clause ≤ t.clause.length :=
    blockWidth_le_clause_length blockOf t.clause
  cases hj : t.junta.lits with
  | nil =>
      have hp := liftClauseToSA_props blockOf t.coeff [] (clauseBlocks blockOf t.clause)
        t.clause [] (fun _ => false)
      refine ⟨fun t' ht' => ?_, ?_, fun β => ?_⟩
      · simp only [liftSAAxTerm, hj] at ht'
        obtain ⟨hc, hco, hjl, hcl, hneg⟩ := hp.2 t' ht'
        refine ⟨hc, hco, ?_, ?_, ?_⟩
        · simp only [List.length_nil] at hjl; exact le_trans hjl.le (by dsimp [blockWidth] at hbw; omega)
        · simp only [List.length_nil] at hcl; exact le_trans hcl.le (by dsimp [blockWidth] at hbw; omega)
        · simp only [List.filter_nil, List.length_nil] at hneg
          exact le_trans hneg (by dsimp [blockWidth] at hbw; omega)
      · simp only [liftSAAxTerm, hj, hp.1]
        have hpow : 2 ^ (clauseBlocks blockOf t.clause).length ≤ 2 ^ t.clause.length :=
          Nat.pow_le_pow_right (by decide) hbw
        omega
      · simp only [liftSAAxTerm, hj]
        have hcov_in : ∀ x ∈ t.clause, blockOf x.var ∈ clauseBlocks blockOf t.clause ∨
            false = β (liftSel (blockOf x.var)) := fun x hx =>
          Or.inl (by unfold clauseBlocks; exact List.mem_dedup.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩))
        have hev := liftClauseToSA_eval blockOf t.coeff [] (clauseBlocks blockOf t.clause)
          t.clause [] (fun _ => false) β hcov_in
        simpa [JuntaTerm.evalBool, hj] using hev
  | cons l rest =>
      have hrest : rest = [] := by
        simp only [hj, List.length_cons] at hlen
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst hrest
      let b := blockOf l.var
      let ex0 : List (Lit (2 * N + B)) := [⟨liftSel b, false⟩, ⟨liftX0 l.var, l.sign⟩]
      let ex1 : List (Lit (2 * N + B)) := [⟨liftSel b, true⟩, ⟨liftX1 l.var, l.sign⟩]
      have hp0 := liftClauseToSA_props blockOf t.coeff ex0 (clauseBlocks blockOf t.clause)
        t.clause [] (fun _ => false)
      have hp1 := liftClauseToSA_props blockOf t.coeff ex1 (clauseBlocks blockOf t.clause)
        t.clause [] (fun _ => false)
      refine ⟨fun t' ht' => ?_, ?_, fun β => ?_⟩
      · simp only [liftSAAxTerm, hj, List.mem_append] at ht'
        rcases ht' with h0 | h1
        · obtain ⟨hc, hco, hjl, hcl, hneg⟩ := hp0.2 t' h0
          have hnil_len : ([] : List (Lit (2 * N + B))).length = 0 := rfl
          have hex0_len : ex0.length = 2 := rfl
          dsimp only [blockWidth] at hbw hjl hcl hneg
          refine ⟨hc, hco, ?_, ?_, ?_⟩
          · rw [hex0_len, hnil_len] at hjl; omega
          · rw [hnil_len] at hcl; omega
          · have hneg0 : (ex0.filter (fun l => !l.sign)).length ≤
                ([l].filter (fun l => !l.sign)).length + 1 := by
              dsimp only [ex0]
              simp only [List.filter_cons, Bool.not_false, ↓reduceIte, List.filter_nil,
                List.length_cons]
              by_cases hsgn : (!l.sign) = true <;> simp [hsgn]
            simp only [List.length_nil, Nat.add_zero] at hneg
            try rw [hj]
            omega
        · obtain ⟨hc, hco, hjl, hcl, hneg⟩ := hp1.2 t' h1
          have hnil_len : ([] : List (Lit (2 * N + B))).length = 0 := rfl
          have hex1_len : ex1.length = 2 := rfl
          dsimp only [blockWidth] at hbw hjl hcl hneg
          refine ⟨hc, hco, ?_, ?_, ?_⟩
          · rw [hex1_len, hnil_len] at hjl; omega
          · rw [hnil_len] at hcl; omega
          · have hneg1 : (ex1.filter (fun l => !l.sign)).length ≤
                ([l].filter (fun l => !l.sign)).length + 1 := by
              dsimp only [ex1]
              simp only [List.filter_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                List.filter_nil]
              by_cases hsgn : (!l.sign) = true <;> simp [hsgn]
            simp only [List.length_nil, Nat.add_zero] at hneg
            try rw [hj]
            omega
      · dsimp only [ex0, ex1, b] at hp0 hp1
        simp only [liftSAAxTerm, hj, List.length_append, hp0.1, hp1.1]
        have hpow : 2 ^ (clauseBlocks blockOf t.clause).length ≤ 2 ^ t.clause.length :=
          Nat.pow_le_pow_right (by decide) hbw
        omega
      · simp only [liftSAAxTerm, hj, intSum_append]
        have hcov_in : ∀ x ∈ t.clause, blockOf x.var ∈ clauseBlocks blockOf t.clause ∨
            false = β (liftSel (blockOf x.var)) := fun x hx =>
          Or.inl (by unfold clauseBlocks; exact List.mem_dedup.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩))
        have hev0 := liftClauseToSA_eval blockOf t.coeff ex0 (clauseBlocks blockOf t.clause)
          t.clause [] (fun _ => false) β hcov_in
        have hev1 := liftClauseToSA_eval blockOf t.coeff ex1 (clauseBlocks blockOf t.clause)
          t.clause [] (fun _ => false) β hcov_in
        rw [hev0, hev1]
        have hj_eval : t.junta.evalBool (projectLiftAssign blockOf β) =
            l.eval (projectLiftAssign blockOf β) := by
          simp [JuntaTerm.evalBool, hj]
        rw [hj_eval]
        by_cases hsel : β (liftSel b) = true
        · have hex0 : ex0.all (fun x => x.eval β) = false := by
            simp [ex0, List.all_cons, Lit.eval, hsel]
          have hex1 : ex1.all (fun x => x.eval β) = l.eval (projectLiftAssign blockOf β) := by
            simp [ex1, b, List.all_cons, List.all_nil, Lit.eval, projectLiftAssign, hsel]
          rw [hex0, hex1]
          simp
        · have hself : β (liftSel b) = false := Bool.eq_false_iff.mpr hsel
          have hex0 : ex0.all (fun x => x.eval β) = l.eval (projectLiftAssign blockOf β) := by
            simp [ex0, b, List.all_cons, List.all_nil, Lit.eval, projectLiftAssign, hself]
          have hex1 : ex1.all (fun x => x.eval β) = false := by
            simp [ex1, List.all_cons, Lit.eval, hself]
          rw [hex0, hex1]
          simp

private theorem liftSAJTerm_spec {N B : Nat} (blockOf : Fin N → Fin B) (h : SAJuntaTerm N)
    (hlen : h.junta.lits.length ≤ 1) :
    (∀ h' ∈ liftSAJTerm blockOf h,
      h'.coeff = h.coeff ∧
      h'.junta.lits.length ≤ 2 ∧
      (h'.junta.lits.filter (fun l => !l.sign)).length ≤
        (h.junta.lits.filter (fun l => !l.sign)).length + 1) ∧
    (liftSAJTerm blockOf h).length ≤ 2 ∧
    (∀ β : Assignment (2 * N + B),
      intSum (liftSAJTerm blockOf h) (fun h' => (h'.coeff : Int) * (if h'.junta.evalBool β then 1 else 0)) =
        (h.coeff : Int) * (if h.junta.evalBool (projectLiftAssign blockOf β) then 1 else 0)) := by
  cases hj : h.junta.lits with
  | nil =>
      refine ⟨fun h' hh' => ?_, by simp [liftSAJTerm, hj], fun β => ?_⟩
      · simp only [liftSAJTerm, hj, List.mem_singleton] at hh'
        subst hh'
        exact ⟨rfl, by simp [JuntaTerm.one], by simp [JuntaTerm.one]⟩
      · simp [liftSAJTerm, hj, intSum_cons, intSum_nil, JuntaTerm.evalBool, JuntaTerm.one,
          List.all_nil]
  | cons l rest =>
      have hrest : rest = [] := by
        simp only [hj, List.length_cons] at hlen
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst hrest
      refine ⟨fun h' hh' => ?_, by simp [liftSAJTerm, hj], fun β => ?_⟩
      · simp only [liftSAJTerm, hj, List.mem_cons, List.not_mem_nil, or_false] at hh'
        rcases l with ⟨lv, ls⟩
        rcases hh' with rfl | rfl
        · refine ⟨rfl, by simp, ?_⟩
          cases ls <;> simp
        · refine ⟨rfl, by simp, ?_⟩
          cases ls <;> simp
      · simp only [liftSAJTerm, hj, intSum_cons, intSum_nil, JuntaTerm.evalBool, List.all_cons,
          List.all_nil, Bool.and_true, Lit.eval, projectLiftAssign]
        cases β (liftSel (blockOf l.var)) <;>
          cases β (liftX0 l.var) <;>
          cases β (liftX1 l.var) <;>
          cases l.sign <;> simp

private def treeRefSAObstructionAux {n : Nat} (F : CNF n) (s : Nat)
    (hs : max s 1 < 2 ^ n) :
    SAProof (blockLiftCNF (treeRefBlockOf n F.length (max s 1)) (baseTreeRefCNF F s)) :=
  let P := max s 1
  let blockOf := treeRefBlockOf n F.length P
  let base := treeRefBaseSAObstruction F s hs
  have hbounds := treeRefBaseSAObstruction_bounds F s hs
  { denom := base.denom
    denom_pos := base.denom_pos
    axiomTerms := base.axiomTerms.flatMap (liftSAAxTerm blockOf)
    juntaTerms := base.juntaTerms.flatMap (liftSAJTerm blockOf)
    clauses_valid := by
      refine List.all_eq_true.mpr fun t' ht' => decide_eq_true ?_
      rw [List.mem_flatMap] at ht'
      obtain ⟨t, ht, ht'_mem⟩ := ht'
      have hc := (liftSAAxTerm_spec blockOf t (hbounds.2.1 t ht).1).1 t' ht'_mem
      have hbase_mem : t.clause ∈ baseTreeRefCNF F s :=
        of_decide_eq_true ((List.all_eq_true.mp base.clauses_valid) t ht)
      exact List.mem_flatMap.mpr ⟨t.clause, hbase_mem, hc.1⟩
    refutes := by
      refine (MLPoly.equivBool_eq_true_iff _ _).mpr ?_
      refine mlPoly_equiv_of_forall_eval fun β => ?_
      rw [MLPoly.eval_const, saCombPoly_eval_eq, intSum_flatMap_local, intSum_flatMap_local]
      have hax_eq : intSum base.axiomTerms (fun t =>
          intSum (liftSAAxTerm blockOf t) (fun t' => (t'.coeff : Int) *
            (if t'.junta.evalBool β then 1 else 0) *
            (intSum t'.clause (fun l => boolInt (l.eval β)) - 1))) =
          intSum base.axiomTerms (fun t => (t.coeff : Int) *
            (if t.junta.evalBool (projectLiftAssign blockOf β) then 1 else 0) *
            (intSum t.clause (fun l => boolInt (l.eval (projectLiftAssign blockOf β))) - 1)) :=
        intSum_congr fun t ht => (liftSAAxTerm_spec blockOf t (hbounds.2.1 t ht).1).2.2 β
      have hju_eq : intSum base.juntaTerms (fun h =>
          intSum (liftSAJTerm blockOf h) (fun h' => (h'.coeff : Int) *
            (if h'.junta.evalBool β then 1 else 0))) =
          intSum base.juntaTerms (fun h => (h.coeff : Int) *
            (if h.junta.evalBool (projectLiftAssign blockOf β) then 1 else 0)) :=
        intSum_congr fun h hh => (liftSAJTerm_spec blockOf h (by rw [(hbounds.2.2.1 h hh).1])).2.2 β
      rw [hax_eq, hju_eq, ← saCombPoly_eval_eq]
      have href := (MLPoly.equivBool_eq_true_iff _ _).mp base.refutes
      have hev := MLPoly.eval_eq_of_equiv href (projectLiftAssign blockOf β)
      rwa [MLPoly.eval_const] at hev }

/-- Explicit low-degree (`≤ 6 ≤ Nat.log2 (max s 1) + 6`) polynomial-size Sherali–Adams
refutation of the block-lifted formula `treeRefCNF F s` whenever `max s 1 < 2 ^ n`,
for **every** `F : CNF n` (both satisfiable and unsatisfiable). -/
def treeRefSAObstruction {n : Nat} (F : CNF n) (s : Nat)
    (hs : max s 1 < 2 ^ n) : SAProof (treeRefCNF F s) :=
  treeRefSAObstructionAux F s hs

private theorem treeRefSAObstructionAux_bounds {n : Nat} (F : CNF n) (s : Nat)
    (hs : max s 1 < 2 ^ n) :
    let π := treeRefSAObstructionAux F s hs
    π.degree ≤ 6 ∧
    (∀ t' ∈ π.axiomTerms, (t'.junta.lits.filter (fun l => !l.sign)).length ≤ 4) ∧
    (∀ h' ∈ π.juntaTerms, (h'.junta.lits.filter (fun l => !l.sign)).length ≤ 4) ∧
    π.size ≤ 20000 * (n + 1) ^ 2 * (max s 1 + 1) ^ 2 := by
  intro π
  let P := max s 1
  let blockOf := treeRefBlockOf n F.length P
  let base := treeRefBaseSAObstruction F s hs
  have hbase := treeRefBaseSAObstruction_bounds F s hs
  have hax_prop : ∀ t' ∈ π.axiomTerms,
      t'.junta.lits.length ≤ 5 ∧ (t'.junta.lits.filter (fun l => !l.sign)).length ≤ 4 := by
    intro t' ht'
    dsimp only [π, treeRefSAObstructionAux] at ht'
    rw [List.mem_flatMap] at ht'
    obtain ⟨t, ht, ht'_mem⟩ := ht'
    obtain ⟨hbt_jlen, hbt_clen, hbt_neg, _⟩ := hbase.2.1 t ht
    have hsp := (liftSAAxTerm_spec blockOf t hbt_jlen).1 t' ht'_mem
    have hneg' := hsp.2.2.2.2
    dsimp only [P] at hneg' hbt_neg ⊢
    exact ⟨by omega, by omega⟩
  have hju_prop : ∀ h' ∈ π.juntaTerms,
      h'.junta.lits.length ≤ 2 ∧ (h'.junta.lits.filter (fun l => !l.sign)).length ≤ 4 := by
    intro h' hh'
    dsimp only [π, treeRefSAObstructionAux] at hh'
    rw [List.mem_flatMap] at hh'
    obtain ⟨h, hh, hh'_mem⟩ := hh'
    have hbh := hbase.2.2.1 h hh
    have hsp := (liftSAJTerm_spec blockOf h (by rw [hbh.1])).1 h' hh'_mem
    exact ⟨hsp.2.1, le_trans (List.length_filter_le _ _) (le_trans hsp.2.1 (by omega))⟩
  have hdeg : π.degree ≤ 6 := by
    dsimp only [SAProof.degree]
    refine saCombDegree_bound π.axiomTerms π.juntaTerms 6 ?_ ?_
    · intro t' ht'
      have h1 := le_trans (juntaTerm_deg_le_length _) (hax_prop t' ht').1
      have h2 : clauseAxDeg t'.clause ≤ 1 := by dsimp only [clauseAxDeg]; split_ifs <;> omega
      omega
    · intro h' hh'
      exact le_trans (juntaTerm_deg_le_length _) (le_trans (hju_prop h' hh').1 (by omega))
  have hsz : π.size ≤ 20000 * (n + 1) ^ 2 * (P + 1) ^ 2 := by
    have hax_term_le : ∀ t ∈ base.axiomTerms,
        (liftSAAxTerm blockOf t).foldl
          (fun acc t' => acc + ((Nat.log2 t'.coeff + 1) + t'.junta.lits.length + t'.clause.length + 1))
          0 ≤ 200 * ((Nat.log2 t.coeff + 1) + t.junta.lits.length + t.clause.length + 1) := by
      intro t ht
      have hbt := hbase.2.1 t ht
      have hsp := liftSAAxTerm_spec blockOf t hbt.1
      have hlen_le : (liftSAAxTerm blockOf t).length ≤ 16 := by
        have hpow : 2 ^ t.clause.length ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) hbt.2.1
        omega
      have heach : ∀ t' ∈ liftSAAxTerm blockOf t,
          (Nat.log2 t'.coeff + 1) + t'.junta.lits.length + t'.clause.length + 1 ≤
            12 * ((Nat.log2 t.coeff + 1) + t.junta.lits.length + t.clause.length + 1) := by
        intro t' ht'
        have hp := hsp.1 t' ht'
        rw [hp.2.1]
        omega
      calc
        (liftSAAxTerm blockOf t).foldl
            (fun acc t' => acc + ((Nat.log2 t'.coeff + 1) + t'.junta.lits.length + t'.clause.length + 1))
            0 ≤ (liftSAAxTerm blockOf t).length *
              (12 * ((Nat.log2 t.coeff + 1) + t.junta.lits.length + t.clause.length + 1)) := by
          simpa using foldl_add_le_mul_init (liftSAAxTerm blockOf t) _ _ heach 0
        _ ≤ 16 * (12 * ((Nat.log2 t.coeff + 1) + t.junta.lits.length + t.clause.length + 1)) :=
          Nat.mul_le_mul_right _ hlen_le
        _ ≤ 200 * ((Nat.log2 t.coeff + 1) + t.junta.lits.length + t.clause.length + 1) := by omega
    have hju_term_le : ∀ h ∈ base.juntaTerms,
        (liftSAJTerm blockOf h).foldl
          (fun acc h' => acc + ((Nat.log2 h'.coeff + 1) + h'.junta.lits.length + 1)) 0 ≤
          200 * ((Nat.log2 h.coeff + 1) + h.junta.lits.length + 1) := by
      intro h hh
      have hbh := hbase.2.2.1 h hh
      have hsp := liftSAJTerm_spec blockOf h (by rw [hbh.1])
      have heach : ∀ h' ∈ liftSAJTerm blockOf h,
          (Nat.log2 h'.coeff + 1) + h'.junta.lits.length + 1 ≤
            3 * ((Nat.log2 h.coeff + 1) + h.junta.lits.length + 1) := by
        intro h' hh'
        have hp := hsp.1 h' hh'
        rw [hp.1]
        omega
      calc
        (liftSAJTerm blockOf h).foldl
            (fun acc h' => acc + ((Nat.log2 h'.coeff + 1) + h'.junta.lits.length + 1)) 0 ≤
            (liftSAJTerm blockOf h).length * (3 * ((Nat.log2 h.coeff + 1) + h.junta.lits.length + 1)) := by
          simpa using foldl_add_le_mul_init (liftSAJTerm blockOf h) _ _ heach 0
        _ ≤ 2 * (3 * ((Nat.log2 h.coeff + 1) + h.junta.lits.length + 1)) :=
          Nat.mul_le_mul_right _ hsp.2.1
        _ ≤ 200 * ((Nat.log2 h.coeff + 1) + h.junta.lits.length + 1) := by omega
    have hfold_flat : ∀ {α β : Type} (xs : List α) (g : α → List β) (w : β → Nat) (f : α → Nat),
        (∀ x ∈ xs, (g x).foldl (fun acc y => acc + w y) 0 ≤ 200 * f x) →
        (xs.flatMap g).foldl (fun acc y => acc + w y) 0 ≤
          200 * xs.foldl (fun acc x => acc + f x) 0 := by
      intro α β xs g w f hper
      have hfold_map : ∀ {γ : Type} (ls : List γ) (u : γ → Nat) (init : Nat),
          ls.foldl (fun acc y => acc + u y) init = init + (ls.map u).sum := by
        intro γ ls u
        induction ls with
        | nil => intro init; simp
        | cons z zs ihz =>
            intro init
            simp only [List.foldl_cons, List.map_cons, List.sum_cons, ihz (init + u z)]
            omega
      rw [hfold_map, hfold_map, Nat.zero_add, Nat.zero_add]
      induction xs with
      | nil => simp
      | cons x xs ih =>
          simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
            List.sum_cons, Nat.mul_add]
          have hgx := hper x (List.mem_cons_self ..)
          rw [hfold_map, Nat.zero_add] at hgx
          exact Nat.add_le_add hgx (ih fun z hz => hper z (List.mem_cons_of_mem _ hz))
    have hfold_norm_ax : ∀ {M : Nat} (ax : List (SAAxiomTerm M)) (init : Nat),
        ax.foldl (fun s t => s + (Nat.log2 t.coeff + 1) + t.junta.lits.length + t.clause.length + 1)
          init =
        ax.foldl (fun s t => s + ((Nat.log2 t.coeff + 1) + t.junta.lits.length + t.clause.length + 1))
          init := by
      intro M ax init
      induction ax generalizing init with
      | nil => rfl
      | cons t ts ih =>
          simp only [List.foldl_cons]
          rw [show init + (Nat.log2 t.coeff + 1) + t.junta.lits.length + t.clause.length + 1 =
            init + ((Nat.log2 t.coeff + 1) + t.junta.lits.length + t.clause.length + 1) by omega]
          exact ih _
    have hfold_norm_ju : ∀ {M : Nat} (ju : List (SAJuntaTerm M)) (init : Nat),
        ju.foldl (fun s h => s + (Nat.log2 h.coeff + 1) + h.junta.lits.length + 1) init =
        ju.foldl (fun s h => s + ((Nat.log2 h.coeff + 1) + h.junta.lits.length + 1)) init := by
      intro M ju init
      induction ju generalizing init with
      | nil => rfl
      | cons h hs ih =>
          simp only [List.foldl_cons]
          rw [show init + (Nat.log2 h.coeff + 1) + h.junta.lits.length + 1 =
            init + ((Nat.log2 h.coeff + 1) + h.junta.lits.length + 1) by omega]
          exact ih _
    dsimp only [SAProof.size, π, treeRefSAObstructionAux]
    have hax_flat := hfold_flat base.axiomTerms (liftSAAxTerm blockOf)
      (fun t => (Nat.log2 t.coeff + 1) + t.junta.lits.length + t.clause.length + 1)
      (fun t => (Nat.log2 t.coeff + 1) + t.junta.lits.length + t.clause.length + 1)
      hax_term_le
    have hju_flat := hfold_flat base.juntaTerms (liftSAJTerm blockOf)
      (fun h => (Nat.log2 h.coeff + 1) + h.junta.lits.length + 1)
      (fun h => (Nat.log2 h.coeff + 1) + h.junta.lits.length + 1)
      hju_term_le
    rw [← hfold_norm_ax (base.axiomTerms.flatMap (liftSAAxTerm blockOf)) 0,
      ← hfold_norm_ax base.axiomTerms 0] at hax_flat
    rw [← hfold_norm_ju (base.juntaTerms.flatMap (liftSAJTerm blockOf)) 0,
      ← hfold_norm_ju base.juntaTerms 0] at hju_flat
    have hbase_sz : base.size ≤ 100 * (n + 1) ^ 2 * (P + 1) ^ 2 := hbase.2.2.2
    dsimp only [SAProof.size] at hbase_sz
    have hden_le : Nat.log2 base.denom + 1 ≤ 200 * (Nat.log2 base.denom + 1) := by omega
    calc
      (Nat.log2 base.denom + 1) + _ + _
          ≤ 200 * (Nat.log2 base.denom + 1) +
              200 * (base.axiomTerms.foldl
                (fun s t => s + (Nat.log2 t.coeff + 1) + t.junta.lits.length + t.clause.length + 1) 0) +
              200 * (base.juntaTerms.foldl
                (fun s h => s + (Nat.log2 h.coeff + 1) + h.junta.lits.length + 1) 0) :=
        Nat.add_le_add (Nat.add_le_add hden_le hax_flat) hju_flat
      _ = 200 * ((Nat.log2 base.denom + 1) +
            base.axiomTerms.foldl
              (fun s t => s + (Nat.log2 t.coeff + 1) + t.junta.lits.length + t.clause.length + 1) 0 +
            base.juntaTerms.foldl
              (fun s h => s + (Nat.log2 h.coeff + 1) + h.junta.lits.length + 1) 0) := by
        simp only [Nat.mul_add]
      _ ≤ 200 * (100 * (n + 1) ^ 2 * (P + 1) ^ 2) := Nat.mul_le_mul_left 200 hbase_sz
      _ = 20000 * (n + 1) ^ 2 * (P + 1) ^ 2 := by ring
  exact ⟨hdeg, fun t' ht' => (hax_prop t' ht').2, fun h' hh' => (hju_prop h' hh').2, hsz⟩

/-- Degree (`≤ 6`), negative-literal (`≤ 4`), and `poly(n, max s 1)` size bounds on
`treeRefSAObstruction F s hs`. -/
theorem treeRefSAObstruction_bounds {n : Nat} (F : CNF n) (s : Nat)
    (hs : max s 1 < 2 ^ n) :
    let π := treeRefSAObstruction F s hs
    π.degree ≤ 6 ∧
    (∀ t' ∈ π.axiomTerms, (t'.junta.lits.filter (fun l => !l.sign)).length ≤ 4) ∧
    (∀ h' ∈ π.juntaTerms, (h'.junta.lits.filter (fun l => !l.sign)).length ≤ 4) ∧
    π.size ≤ 20000 * (n + 1) ^ 2 * (max s 1 + 1) ^ 2 :=
  treeRefSAObstructionAux_bounds F s hs

/-! ## Section 6: Compiled `saVerifier`/`sosVerifier` Acceptance & `TR20-064` Obstruction Synthesis -/

/-- **`ECCC TR20-064` Rev #1 `TreeRef` Low-Degree `SA`/`SoS` Collapse:**
For *every* `n : Nat`, *every* CNF formula `F : CNF n` (whether satisfiable or unsatisfiable!), and
*every* `s : Nat` with `max s 1 < 2 ^ n`:
1. `treeRefCNF F s` admits an explicit `SAProof` `π` of constant degree `π.degree ≤ 6` (hence
   `π.degree ≤ Nat.log2 (max s 1) + 6`) and size `≤ 20000 * (n + 1)^2 * (max s 1 + 1)^2`.
2. Both `saVerifier` and `sosVerifier` accept `(encodeFormula (treeRefCNF F s).toFormula)` with
   explicit binary certificate lengths cubic in `(n + 1)^2 * (max s 1 + 1)^2 + |treeRefCNF F s|`.

This mechanization captures the `TR20-064` Rev #1 obstruction explaining why direct `TreeRef`
reductions collapse to low-degree `SA`/`SoS` and why general `SA`/`SoS` automatability remains open. -/
theorem treeRef_low_degree_sa_obstruction :
    ∃ C_sz C_ver : Nat,
      ∀ {n : Nat} (F : CNF n) (s : Nat), max s 1 < 2 ^ n →
        ∃ π : SAProof (treeRefCNF F s),
          π.degree ≤ Nat.log2 (max s 1) + 6 ∧
          π.degree ≤ 6 ∧
          π.size ≤ C_sz * (n + 1) ^ 2 * (max s 1 + 1) ^ 2 ∧
          (∃ pfSA : BWord,
            pfSA.length ≤ C_ver *
              ((n + 1) ^ 2 * (max s 1 + 1) ^ 2 +
                (encodeCNFW (treeRefCNF F s)).length +
                treeRefLiftedVars n F.length (max s 1) + 2) ^ 3 ∧
            saVerifier.accepts (encodeFormula (treeRefCNF F s).toFormula) pfSA = true) ∧
          (∃ pfSoS : BWord,
            pfSoS.length ≤ C_ver *
              ((n + 1) ^ 2 * (max s 1 + 1) ^ 2 +
                (encodeCNFW (treeRefCNF F s)).length +
                treeRefLiftedVars n F.length (max s 1) + 2) ^ 3 ∧
            sosVerifier.accepts (encodeFormula (treeRefCNF F s).toFormula) pfSoS = true) := by
  let C_sz := 20000
  let C_ver := 32768 * 7 ^ 2 * 2 ^ 4 * (C_sz + 1) ^ 3
  refine ⟨C_sz, C_ver, fun {n} F s hs => ?_⟩
  let π := treeRefSAObstruction F s hs
  have hb := treeRefSAObstruction_bounds F s hs
  obtain ⟨pfSA, hpfSA_len, hpfSA_acc⟩ :=
    saVerifier_complete_cnf_negCount (treeRefCNF F s) π hb.1 hb.2.2.1 hb.2.1
  obtain ⟨pfSoS, hpfSoS_len, hpfSoS_acc⟩ :=
    sosVerifier_complete_of_saProof_negCount (treeRefCNF F s) π hb.2.2.1 hb.2.1
  let Base := (n + 1) ^ 2 * (max s 1 + 1) ^ 2 +
    (encodeCNFW (treeRefCNF F s)).length + treeRefLiftedVars n F.length (max s 1) + 2
  have hpi_le : π.size + (encodeCNFW (treeRefCNF F s)).length +
      treeRefLiftedVars n F.length (max s 1) + 2 ≤ (C_sz + 1) * Base := by
    have hsz : π.size ≤ C_sz * (n + 1) ^ 2 * (max s 1 + 1) ^ 2 := hb.2.2.2
    dsimp only [Base]
    nlinarith
  have hcube : (π.size + (encodeCNFW (treeRefCNF F s)).length +
      treeRefLiftedVars n F.length (max s 1) + 2) ^ 3 ≤ ((C_sz + 1) * Base) ^ 3 :=
    Nat.pow_le_pow_left hpi_le 3
  have hpow_mul : ((C_sz + 1) * Base) ^ 3 = (C_sz + 1) ^ 3 * Base ^ 3 := Nat.mul_pow _ _ 3
  have hsa_len : pfSA.length ≤ C_ver * Base ^ 3 := by
    refine le_trans hpfSA_len ?_
    calc
      32768 * (6 + 1) ^ 2 * 2 ^ 4 *
          (π.size + (encodeCNFW (treeRefCNF F s)).length +
            treeRefLiftedVars n F.length (max s 1) + 2) ^ 3
          ≤ 32768 * 7 ^ 2 * 2 ^ 4 * ((C_sz + 1) * Base) ^ 3 :=
        Nat.mul_le_mul_left _ hcube
      _ = C_ver * Base ^ 3 := by rw [hpow_mul]; dsimp only [C_ver]; ring
  have hsos_len : pfSoS.length ≤ C_ver * Base ^ 3 := by
    refine le_trans hpfSoS_len ?_
    have hc : 65536 * (4 + 1) * 2 ^ 4 ≤ 32768 * 7 ^ 2 * 2 ^ 4 := by decide
    calc
      65536 * (4 + 1) * 2 ^ 4 *
          (π.size + (encodeCNFW (treeRefCNF F s)).length +
            treeRefLiftedVars n F.length (max s 1) + 2) ^ 3
          ≤ (32768 * 7 ^ 2 * 2 ^ 4) * ((C_sz + 1) * Base) ^ 3 :=
        Nat.mul_le_mul hc hcube
      _ = C_ver * Base ^ 3 := by rw [hpow_mul]; dsimp only [C_ver]; ring
  exact ⟨π, Nat.le_trans hb.1 (Nat.le_add_left _ _), hb.1, hb.2.2.2,
    ⟨pfSA, hsa_len, hpfSA_acc⟩, ⟨pfSoS, hsos_len, hpfSoS_acc⟩⟩

end PNP.ODonnellSoSBitComplexity


