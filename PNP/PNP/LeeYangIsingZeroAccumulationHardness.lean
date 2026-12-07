/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.BarvinokTaylorLogZeroFreeCore
import PNP.SpectralIndependenceCore
import PNP.ChenEldanLocalizationMLSICore
import PNP.SlySunPhaseCoexistenceHardnessCore
import PNP.RossmanThresholdGraphPatternCore
import PNP.BISIndependentSetCNFCore
import PNP.JVV86SelfReducibleTreeCore

/-!
# Lee–Yang Circle Theorem, `LSS '17` Ising `FPTAS`, `Goldberg–Guo '17`, & `3-SAT` Zero-Pinch

This module establishes the third canonical partition-function phase transition around Barvinok's
zero-free Taylor-log engine (`PNP.BarvinokTaylorLogZeroFreeCore`) together with the critical
satisfiable-`3-SAT` negative-filter sharpness theorem:

1. **Ferromagnetic Ising Model, Asano Contraction, & Lee–Yang Circle Theorem (`Section 1`):**
   - Formalizes the cut-edge Ising partition polynomial `isingPoly G x z = ∑_S z^{|S|} x^{cut(S)}`
     and its rational polynomial `isingPolyQ G x`, proving exact palindromic inversion symmetry
     `z^n · Z_G(x, z⁻¹) = Z_G(x, z)` (`isingPoly_palindromic`).
   - Proves the elementary unit-disk edge-factor lemma `1 + x u + x v + u v ≠ 0` (`|x| ≤ 1`,
     `‖u‖, ‖v‖ < 1`), proves multivariate **Asano contraction** via Vieta's root-product theorem
     (`asano_contraction_unit_disk`), and proves the full unconditional **Lee–Yang Circle Theorem**
     (`lee_yang_circle_theorem`, Lee & Yang *Phys. Rev.* '52, `doi:10.1103/PhysRev.87.410`):
     every complex zero of `isingPoly G (x : ℂ) z` with `|x| ≤ 1` lies strictly on the unit circle
     `‖z‖ = 1`.
   - Connects Lee–Yang disk zero-freeness directly to `BarvinokTaylorLogZeroFreeCore` to obtain the
     degree-independent **Liu–Sinclair–Srivastava (`FOCS '17`, `doi:10.1109/FOCS.2017.95`)**
     external-field ferromagnetic Ising `FPTAS` (`lss_ferro_external_field_fptas_bound`), alongside
     zero-field positivity (`2 ≤ isingPoly G x 1` for `n ≥ 1`, `0 ≤ x`) and `LSSZeroFieldStripCert`.
   - Provides choice-free `decide` witnesses for `K_2` and `K_3` at `x = 1 / 2` together with
     analytic proofs that all their roots satisfy `‖z‖ = 1` (`ising_k2_k3_lee_yang_decide`).

2. **Antiferromagnetic Unit-Circle Violation, `Goldberg–Guo '17`, & `3-SAT` Zero-Pinch (`Section 2`):**
   - Proves **Lee–Yang `|x| ≤ 1` sharpness**: on `K_2` at antiferromagnetic coupling `x = 2 > 1`,
     `isingPoly k2Graph 2 z = 1 + 4 z + z^2` has roots `-2 ± √3` off the unit circle
     (`‖z‖ = 2 ∓ √3 ≠ 1`, `ising_k2_antiferro_unit_circle_violation`), paired with
     `GoldbergGuoComplexIsingCompiler` (`Comput. Complex.` '17, `doi:10.1007/s00037-017-0162-2`,
     `arXiv:1409.5627`) capturing `#P`-hardness past complex zero-free boundaries.
   - Proves the **`3-SAT` Zero-Pinch Sharpness Guardrail**: constructs an explicit family of
     satisfiable `3-CNF` formulas `sat3PinchFamily m` (`m + 1` variables, `3 m` distinct clauses,
     unique satisfying assignment `#SAT = 1`) with exact clause-violation polynomial
     `satViolationPolyC (sat3PinchFamily m) z = (1 + z)^m + (2 z)^m`, verified at `m = 2`
     (`1 + 2 z + 5 z^2` on `Fin 3`, roots `‖(-1 ± 2i)/5‖ = 1/√5 < 1/2`) via choice-free `decide`,
     and proves unconditionally that for every `m ≥ 1` it possesses a complex zero `z_m` with
     `‖z_m - 1‖ ≤ π / m → 0` (`sat3PinchFamily_zero_pinch`) — demonstrating that Lee–Yang
     zero-freeness does **not** extend to `#SAT` / `CAPP` even on satisfiable `3-SAT` instances.

## References & Prior Art

- T. D. Lee and C. N. Yang (1952), *"Statistical Theory of Equations of State and Phase
  Transitions. II. Lattice Gas and Ising Model"*, *Phys. Rev.* 87(3):410–419
  (`doi:10.1103/PhysRev.87.410`).
- J. Liu, A. Sinclair, and P. Srivastava (2017), *"The Ising Partition Function: Zeros and
  Deterministic Approximation"*, *FOCS 2017* (`doi:10.1109/FOCS.2017.95`, `arXiv:1704.06493`).
- L. A. Goldberg and H. Guo (2017), *"The Complexity of Approximating Complex-Valued Ising and
  Tutte Partition Functions"*, *Comput. Complex.* 26(4):765–833
  (`doi:10.1007/s00037-017-0162-2`, `arXiv:1409.5627`).
- Prior Lean 4 bounded-degree partition-function formalizations credited to
  `https://github.com/cslib-community/cslib-frontier` (`ContractionPartitionFunction.lean`).
-/

set_option autoImplicit false

namespace PNP.LeeYangIsingZeroAccumulationHardness

open scoped BigOperators
open Polynomial
open PNP.GraphOrderingPrincipleCore (SimpleGraphSpec HasMaxDeg)
open PNP.RossmanThresholdGraphPatternCore (UndirEdge mkUndirEdge)
open PNP.BarvinokTaylorLogZeroFreeCore
open PNP.SpectralIndependenceCore (k2Graph)
open PNP.ChenEldanLocalizationMLSICore (KCNFLiteral KCNFClause KCNFFormula evalKCNFClause evalKCNF
  ksatConfigs ksatCount)

private theorem eval_map_rat_complex (P : Polynomial ℚ) (q : ℚ) :
    (P.map (algebraMap ℚ ℂ)).eval (q : ℂ) = ((P.eval q : ℚ) : ℂ) := by
  change (P.map (algebraMap ℚ ℂ)).eval (algebraMap ℚ ℂ q) = algebraMap ℚ ℂ (P.eval q)
  rw [Polynomial.eval_map]
  have h := (Polynomial.hom_eval₂ P (RingHom.id ℚ) (algebraMap ℚ ℂ) q).symm
  simp only [RingHom.comp_id] at h
  exact h

/-! ## Section 1: Ferromagnetic Ising Model, Asano Contraction, & Lee–Yang Circle Theorem -/

section LeeYangAndLSS

/-- Number of edges of `G : SimpleGraphSpec n` cut by spin subset `S : Finset (Fin n)`
(having exactly one endpoint in `S`). -/
def cutEdgeCount {n : Nat} (G : SimpleGraphSpec n) (S : Finset (Fin n)) : Nat :=
  (Finset.univ.filter (fun e : UndirEdge n =>
    G.adj e.1.1 e.1.2 = true ∧ (e.1.1 ∈ S) ≠ (e.1.2 ∈ S))).card

/-- Complement invariance `cutEdgeCount G (Finset.univ \ S) = cutEdgeCount G S`. -/
theorem cutEdgeCount_compl {n : Nat} (G : SimpleGraphSpec n) (S : Finset (Fin n)) :
    cutEdgeCount G (Finset.univ \ S) = cutEdgeCount G S := by
  unfold cutEdgeCount
  refine congrArg Finset.card (Finset.ext fun e => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
  by_cases h1 : e.1.1 ∈ S <;> by_cases h2 : e.1.2 ∈ S <;> simp [h1, h2]

/-- On `∅` and `Finset.univ`, `cutEdgeCount` vanishes identically. -/
@[simp] theorem cutEdgeCount_empty {n : Nat} (G : SimpleGraphSpec n) :
    cutEdgeCount G ∅ = 0 := by
  unfold cutEdgeCount
  simp

/-- On `Finset.univ`, `cutEdgeCount` vanishes identically. -/
@[simp] theorem cutEdgeCount_univ {n : Nat} (G : SimpleGraphSpec n) :
    cutEdgeCount G Finset.univ = 0 := by
  unfold cutEdgeCount
  simp

/-- Lee–Yang Ising partition polynomial `Z_G(x, z) = ∑_{S ⊆ V} z^{|S|} · x^{cut(S)}`
in complex external field fugacity `z` and edge coupling `x` (`x = e^{-2βJ}`). -/
noncomputable def isingPoly {n : Nat} (G : SimpleGraphSpec n) (x z : ℂ) : ℂ :=
  ∑ S : Finset (Fin n), z ^ S.card * x ^ cutEdgeCount G S

/-- Rational Lee–Yang Ising polynomial `isingPolyQ G x ∈ ℚ[z]` for rational coupling `x : ℚ`. -/
noncomputable def isingPolyQ {n : Nat} (G : SimpleGraphSpec n) (x : ℚ) : Polynomial ℚ :=
  ∑ S : Finset (Fin n), Polynomial.C (x ^ cutEdgeCount G S) * Polynomial.X ^ S.card

/-- Exact agreement between `(isingPolyQ G x).map (ℚ → ℂ)` evaluated at `z` and
`isingPoly G (x : ℂ) z`. -/
theorem isingPolyQ_map_eval {n : Nat} (G : SimpleGraphSpec n) (x : ℚ) (z : ℂ) :
    ((isingPolyQ G x).map (algebraMap ℚ ℂ)).eval z = isingPoly G (x : ℂ) z := by
  unfold isingPolyQ isingPoly
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hcast : ((x ^ cutEdgeCount G S : ℚ) : ℂ) = (x : ℂ) ^ cutEdgeCount G S := by
    push_cast; rfl
  change algebraMap ℚ ℂ (x ^ cutEdgeCount G S) * z ^ S.card = _
  have ha : algebraMap ℚ ℂ (x ^ cutEdgeCount G S) = ((x ^ cutEdgeCount G S : ℚ) : ℂ) := rfl
  rw [ha, hcast]
  ring

/-- Constant-term normalization `isingPoly G x 0 = 1` and `(isingPolyQ G x).eval 0 = 1`. -/
@[simp] theorem isingPoly_zero {n : Nat} (G : SimpleGraphSpec n) (x : ℂ) :
    isingPoly G x 0 = 1 := by
  unfold isingPoly
  have hsplit : (Finset.univ : Finset (Finset (Fin n))) =
      insert ∅ (Finset.univ.erase ∅) := (Finset.insert_erase (Finset.mem_univ ∅)).symm
  rw [hsplit, Finset.sum_insert (Finset.notMem_erase _ _), Finset.card_empty, pow_zero,
    cutEdgeCount_empty, pow_zero, mul_one]
  have hrest : ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅,
      (0 : ℂ) ^ S.card * x ^ cutEdgeCount G S = 0 := by
    refine Finset.sum_eq_zero fun S hS => ?_
    have hne : S ≠ ∅ := (Finset.mem_erase.mp hS).1
    have h0 : (0 : ℂ) ^ S.card = 0 :=
      zero_pow (Nat.ne_of_gt (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)))
    rw [h0, zero_mul]
  rw [hrest, add_zero]

/-- Constant-term normalization `(isingPolyQ G x).eval 0 = 1` over `ℚ`. -/
@[simp] theorem isingPolyQ_eval_zero {n : Nat} (G : SimpleGraphSpec n) (x : ℚ) :
    (isingPolyQ G x).eval 0 = 1 := by
  have hc := eval_map_rat_complex (isingPolyQ G x) 0
  rw [Rat.cast_zero, isingPolyQ_map_eval, isingPoly_zero] at hc
  exact_mod_cast hc.symm

/-- Degree bound `(isingPolyQ G x).natDegree ≤ n`. -/
theorem isingPolyQ_natDegree_le {n : Nat} (G : SimpleGraphSpec n) (x : ℚ) :
    (isingPolyQ G x).natDegree ≤ n := by
  unfold isingPolyQ
  refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
  refine Finset.sup_le fun S _ => ?_
  refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
  refine le_trans (Polynomial.natDegree_X_pow_le S.card) ?_
  exact le_trans (Finset.card_le_univ S) (by simp [Fintype.card_fin])

/-- **Palindromic Inversion Symmetry (`isingPoly_palindromic`):**
For every `z ≠ 0`, `z ^ n * isingPoly G x z⁻¹ = isingPoly G x z`. -/
theorem isingPoly_palindromic {n : Nat} (G : SimpleGraphSpec n) (x : ℂ) {z : ℂ}
    (hz : z ≠ 0) :
    z ^ n * isingPoly G x z⁻¹ = isingPoly G x z := by
  unfold isingPoly
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun S _ => Finset.univ \ S)
    (fun _ _ => Finset.mem_univ _)
    (fun S₁ _ S₂ _ hEq => by
      have := congrArg (fun T => Finset.univ \ T) hEq
      simpa only [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)] using this)
    (fun T _ => ⟨Finset.univ \ T, Finset.mem_univ _,
      Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)⟩)
    (fun S _ => ?_)
  have hcard : S.card + (Finset.univ \ S).card = n := by
    have h := Finset.card_sdiff_add_card_inter Finset.univ S
    rw [Finset.univ_inter] at h
    simpa [Finset.card_univ, Fintype.card_fin, add_comm] using h
  rw [cutEdgeCount_compl, ← mul_assoc]
  congr 1
  calc
    z ^ n * (z⁻¹) ^ S.card
        = z ^ (S.card + (Finset.univ \ S).card) * (z⁻¹) ^ S.card := by rw [hcard]
    _ = z ^ S.card * z ^ (Finset.univ \ S).card * (z⁻¹) ^ S.card := by rw [pow_add]
    _ = z ^ S.card * (z⁻¹) ^ S.card * z ^ (Finset.univ \ S).card := by ring
    _ = (z * z⁻¹) ^ S.card * z ^ (Finset.univ \ S).card := by rw [← mul_pow]
    _ = z ^ (Finset.univ \ S).card := by rw [mul_inv_cancel₀ hz, one_pow, one_mul]

/-- **Lee–Yang Edge-Factor Zero-Freeness on the Open Unit Polydisk (`edge_factor_zeroFree_unit_disk`):**
For every real ferromagnetic/sub-unit coupling `|x| ≤ 1` and `u, v : ℂ` with `‖u‖ < 1`, `‖v‖ < 1`,
the two-spin Boltzmann factor `1 + x u + x v + u v` is nonzero. -/
theorem edge_factor_zeroFree_unit_disk {x : ℝ} (hx : |x| ≤ 1) {u v : ℂ}
    (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) :
    1 + (x : ℂ) * u + (x : ℂ) * v + u * v ≠ 0 := by
  intro heq
  have hmul : u * ((x : ℂ) + v) = -(1 + (x : ℂ) * v) := by
    linear_combination heq
  have hnorm_eq : ‖u‖ * ‖(x : ℂ) + v‖ = ‖1 + (x : ℂ) * v‖ := by
    rw [← norm_mul, hmul, norm_neg]
  have hx2 : x ^ 2 ≤ 1 := by
    have := abs_le.mp hx
    nlinarith
  have hv2 : ‖v‖ ^ 2 < 1 := by nlinarith [norm_nonneg v]
  have hdiff : Complex.normSq (1 + (x : ℂ) * v) - Complex.normSq ((x : ℂ) + v) =
      (1 - x ^ 2) * (1 - ‖v‖ ^ 2) := by
    have hvns : ‖v‖ ^ 2 = v.re ^ 2 + v.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re,
      Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero, zero_add]
    rw [hvns]
    ring
  have hns_le : Complex.normSq ((x : ℂ) + v) ≤ Complex.normSq (1 + (x : ℂ) * v) := by
    have hnn : 0 ≤ (1 - x ^ 2) * (1 - ‖v‖ ^ 2) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hnorm_le : ‖(x : ℂ) + v‖ ≤ ‖1 + (x : ℂ) * v‖ := by
    have hsq : ‖(x : ℂ) + v‖ ^ 2 ≤ ‖1 + (x : ℂ) * v‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      exact hns_le
    nlinarith [norm_nonneg ((x : ℂ) + v), norm_nonneg (1 + (x : ℂ) * v)]
  by_cases hxv0 : ‖(x : ℂ) + v‖ = 0
  · have hxv : (x : ℂ) + v = 0 := norm_eq_zero.mp hxv0
    have hveq : v = -(x : ℂ) := eq_neg_of_add_eq_zero_right hxv
    have hvnorm : ‖v‖ = |x| := by
      rw [hveq, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    have h1xv0 : 1 + (x : ℂ) * v = 0 := by
      rw [hxv0, mul_zero] at hnorm_eq
      exact norm_eq_zero.mp hnorm_eq.symm
    rw [hveq] at h1xv0
    have h1x2 : ((1 - x ^ 2 : ℝ) : ℂ) = 0 := by
      push_cast
      linear_combination h1xv0
    have h1x2_r : 1 - x ^ 2 = 0 := Complex.ofReal_eq_zero.mp h1x2
    have habs1 : |x| = 1 := by nlinarith [sq_abs x, abs_nonneg x]
    rw [hvnorm, habs1] at hv
    exact lt_irrefl 1 hv
  · have hxv_pos : 0 < ‖(x : ℂ) + v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hxv0)
    have hlt : ‖1 + (x : ℂ) * v‖ < ‖(x : ℂ) + v‖ := by
      rw [← hnorm_eq]
      nlinarith
    linarith

/-- **Multivariate Asano Contraction Lemma (`asano_contraction_unit_disk`):**
If a multiaffine form `A + B u + C v + D u v` is nonzero for all `u, v : ℂ` inside the open unit
disk (`‖u‖ < 1, ‖v‖ < 1`), then its diagonal contraction `A + D z` is nonzero for every `z : ℂ`
inside the open unit disk (`‖z‖ < 1`). -/
theorem asano_contraction_unit_disk {A B C D z : ℂ} (hz : ‖z‖ < 1)
    (hzf : ∀ u v : ℂ, ‖u‖ < 1 → ‖v‖ < 1 → A + B * u + C * v + D * u * v ≠ 0) :
    A + D * z ≠ 0 := by
  intro hAD
  by_cases hD0 : D = 0
  · have hA0 : A = 0 := by simpa [hD0] using hAD
    exact hzf 0 0 (by norm_num) (by norm_num) (by simp [hA0])
  · let Q : Polynomial ℂ := Polynomial.C D * Polynomial.X ^ 2 +
        Polynomial.C (B + C) * Polynomial.X + Polynomial.C A
    have hQ_ne : Q ≠ 0 := by
      intro hQ0
      have hcoeff2 := congrArg (fun p : Polynomial ℂ => p.coeff 2) hQ0
      simp [Q, hD0] at hcoeff2
    have hQsplits : Q.Splits := IsAlgClosed.splits Q
    have hQfac := hQsplits.eval_eq_prod_roots
    have hQ0 := hQfac 0
    have hQeval0 : Q.eval 0 = A := by simp [Q]
    have hQlc : Q.leadingCoeff = D := by
      have hdeg2 : Q.natDegree = 2 := by
        have hdeg_le : Q.natDegree ≤ 2 := by
          refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
          refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
          · refine le_trans (Polynomial.natDegree_C_mul_le D (Polynomial.X ^ 2)) ?_
            exact le_trans Polynomial.natDegree_pow_le (by simp)
          · refine le_trans (Polynomial.natDegree_C_mul_le (B + C) Polynomial.X) ?_
            exact le_trans Polynomial.natDegree_X_le (by norm_num)
        refine le_antisymm hdeg_le ?_
        refine Polynomial.le_natDegree_of_ne_zero (n := 2) ?_
        simp [Q, hD0]
      rw [Polynomial.leadingCoeff, hdeg2]
      simp [Q]
    rw [hQeval0, hQlc] at hQ0
    have hnorm_prod : (Q.roots.map fun w : ℂ => ‖w‖).prod = ‖z‖ := by
      have hneg_prod : D * (Q.roots.map fun w : ℂ => -w).prod = A := by
        simpa [sub_eq_add_neg] using hQ0.symm
      have hnorm_eq : ‖D‖ * ‖(Q.roots.map fun w : ℂ => -w).prod‖ = ‖A‖ := by
        rw [← norm_mul, hneg_prod]
      have hAz : A = -(D * z) := eq_neg_of_add_eq_zero_left hAD
      have hnorm_A : ‖A‖ = ‖D‖ * ‖z‖ := by rw [hAz, norm_neg, norm_mul]
      have hD_pos : 0 < ‖D‖ := norm_pos_iff.mpr hD0
      have hprod_z : ‖(Q.roots.map fun w : ℂ => -w).prod‖ = ‖z‖ := by
        rw [hnorm_A] at hnorm_eq
        exact mul_left_cancel₀ (ne_of_gt hD_pos) hnorm_eq
      have hnorm_mult : ∀ s : Multiset ℂ,
          ‖(s.map fun w : ℂ => -w).prod‖ = (s.map fun w : ℂ => ‖w‖).prod := fun s => by
        induction s using Multiset.induction with
        | empty => simp
        | cons a t ih =>
            simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul, norm_neg, ih]
      rwa [hnorm_mult] at hprod_z
    have hexists_lt : ∃ w ∈ Q.roots, ‖w‖ < 1 := by
      by_contra hnone
      push Not at hnone
      have hge1 : 1 ≤ (Q.roots.map fun w : ℂ => ‖w‖).prod := by
        have hprod_ge1 : ∀ s : Multiset ℝ, (∀ r ∈ s, 1 ≤ r) → 1 ≤ s.prod := fun s => by
          induction s using Multiset.induction with
          | empty => intro _; simp
          | cons a t ih =>
              intro hs
              rw [Multiset.prod_cons]
              have ha : 1 ≤ a := hs a (Multiset.mem_cons_self _ _)
              have ht : 1 ≤ t.prod := ih fun r hr => hs r (Multiset.mem_cons_of_mem hr)
              nlinarith
        refine hprod_ge1 _ fun r hr => ?_
        obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hr
        exact hnone w hw
      rw [hnorm_prod] at hge1
      linarith
    obtain ⟨w, hw, hwnorm⟩ := hexists_lt
    have hwroot : Q.eval w = 0 := (Polynomial.mem_roots hQ_ne).mp hw
    have heq0 : A + B * w + C * w + D * w * w = 0 := by
      have hQevalw : Q.eval w = A + B * w + C * w + D * w * w := by
        simp only [Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          Polynomial.eval_pow]
        ring
      rwa [hQevalw] at hwroot
    exact hzf w w hwnorm hwnorm heq0

-- Multivariate affine evaluation `∑_{S ⊆ Fin n} c(S) ∏_{w ∈ S} z_w`.
private noncomputable def evalMultilinear {n : Nat} (c : Finset (Fin n) → ℂ)
    (z : Fin n → ℂ) : ℂ :=
  ∑ S : Finset (Fin n), c S * ∏ w ∈ S, z w

/-- Base stage coefficient `c ≡ 1` evaluates to `∏_v (1 + z_v)`, nonzero on the unit polydisk. -/
private theorem evalMultilinear_one_zeroFree {n : Nat} (z : Fin n → ℂ)
    (hz : ∀ w, ‖z w‖ < 1) :
    evalMultilinear (fun _ => 1) z ≠ 0 := by
  have hprod : ∀ T : Finset (Fin n),
      ∑ S ∈ T.powerset, (∏ w ∈ S, z w) = ∏ w ∈ T, (1 + z w) := fun T => by
    induction T using Finset.induction with
    | empty => simp
    | @insert a T' ha ih =>
        rw [Finset.powerset_insert, Finset.sum_union, ih, Finset.sum_image]
        · have hterm : ∑ S ∈ T'.powerset, (∏ w ∈ insert a S, z w) =
              z a * ∑ S ∈ T'.powerset, (∏ w ∈ S, z w) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun S hS => ?_
            have haS : a ∉ S := fun h => ha (Finset.mem_powerset.mp hS h)
            exact Finset.prod_insert haS
          rw [hterm, ih, Finset.prod_insert ha]
          ring
        · intro S₁ hS₁ S₂ hS₂ hEq
          have ha₁ : a ∉ S₁ := fun h => ha (Finset.mem_powerset.mp hS₁ h)
          have ha₂ : a ∉ S₂ := fun h => ha (Finset.mem_powerset.mp hS₂ h)
          have := congrArg (fun U => U.erase a) hEq
          simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this
        · rw [Finset.disjoint_left]
          intro S hS₀ hS₁
          rw [Finset.mem_image] at hS₁
          obtain ⟨B, _, rfl⟩ := hS₁
          exact ha (Finset.mem_powerset.mp hS₀ (Finset.mem_insert_self a B))
  have heq : evalMultilinear (fun _ => 1) z = ∏ w : Fin n, (1 + z w) := by
    unfold evalMultilinear
    simp only [one_mul, ← Finset.powerset_univ]
    exact hprod Finset.univ
  rw [heq, Finset.prod_ne_zero_iff]
  intro w _ h1w
  have hzw : z w = -1 := eq_neg_of_add_eq_zero_right h1w
  have := hz w
  rw [hzw, norm_neg, norm_one] at this
  exact lt_irrefl 1 this

-- Single edge contraction step updating multilinear coefficients by multiplying by `x` on cut sets.
private noncomputable def contractEdgeCoeff {n : Nat} (e : UndirEdge n) (x : ℂ)
    (c : Finset (Fin n) → ℂ) (S : Finset (Fin n)) : ℂ :=
  if (e.1.1 ∈ S) ≠ (e.1.2 ∈ S) then x * c S else c S

private theorem evalMultilinear_split_two {n : Nat} (c : Finset (Fin n) → ℂ)
    (u v : Fin n) (huv : u ≠ v) (z : Fin n → ℂ) :
    let upd := fun a b => Function.update (Function.update z u a) v b
    let F00 := Finset.univ.filter (fun S : Finset (Fin n) => u ∉ S ∧ v ∉ S)
    let F10 := Finset.univ.filter (fun S : Finset (Fin n) => u ∈ S ∧ v ∉ S)
    let F01 := Finset.univ.filter (fun S : Finset (Fin n) => u ∉ S ∧ v ∈ S)
    let F11 := Finset.univ.filter (fun S : Finset (Fin n) => u ∈ S ∧ v ∈ S)
    let P00 := ∑ S ∈ F00, c S * ∏ w ∈ S, z w
    let P10 := ∑ S ∈ F10, c S * ∏ w ∈ S.erase u, z w
    let P01 := ∑ S ∈ F01, c S * ∏ w ∈ S.erase v, z w
    let P11 := ∑ S ∈ F11, c S * ∏ w ∈ (S.erase u).erase v, z w
    (∀ a b : ℂ, evalMultilinear c (upd a b) = P00 + P10 * a + P01 * b + P11 * a * b) ∧
    ∀ x : ℂ, evalMultilinear (fun S => if (u ∈ S) ≠ (v ∈ S) then x * c S else c S) z =
      P00 + (x * P10) * z u + (x * P01) * z v + P11 * z u * z v := by
  intro upd F00 F10 F01 F11 P00 P10 P01 P11
  have hpart : ∀ (f : Finset (Fin n) → ℂ),
      ∑ S : Finset (Fin n), f S =
        (∑ S ∈ F00, f S) + (∑ S ∈ F10, f S) + (∑ S ∈ F01, f S) + (∑ S ∈ F11, f S) := by
    intro f
    have hsplit_u : (Finset.univ : Finset (Finset (Fin n))) =
        Finset.univ.filter (fun S => u ∉ S) ∪ Finset.univ.filter (fun S => u ∈ S) := by
      ext S
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (iff_true_intro (Classical.em (u ∈ S)).symm).symm
    have hdisj_u : Disjoint (Finset.univ.filter (fun S : Finset (Fin n) => u ∉ S))
        (Finset.univ.filter (fun S : Finset (Fin n) => u ∈ S)) := by
      rw [Finset.disjoint_left]
      intro S h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact h1 h2
    have h00_01 : Finset.univ.filter (fun S : Finset (Fin n) => u ∉ S) = F00 ∪ F01 := by
      ext S; simp only [F00, F01, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    have hdisj_00_01 : Disjoint F00 F01 := by
      rw [Finset.disjoint_left]
      intro S h1 h2
      exact (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
    have h10_11 : Finset.univ.filter (fun S : Finset (Fin n) => u ∈ S) = F10 ∪ F11 := by
      ext S; simp only [F10, F11, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    have hdisj_10_11 : Disjoint F10 F11 := by
      rw [Finset.disjoint_left]
      intro S h1 h2
      exact (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
    rw [hsplit_u, Finset.sum_union hdisj_u, h00_01, Finset.sum_union hdisj_00_01,
      h10_11, Finset.sum_union hdisj_10_11]
    ring
  have hupd_ne : ∀ w (a b : ℂ), w ≠ u → w ≠ v → upd a b w = z w := fun w a b hwu hwv => by
    dsimp only [upd]
    rw [Function.update_of_ne hwv, Function.update_of_ne hwu]
  constructor
  · intro a b
    unfold evalMultilinear
    rw [hpart]
    have h00 : ∑ S ∈ F00, c S * ∏ w ∈ S, upd a b w = P00 := by
      refine Finset.sum_congr rfl fun S hS => ?_
      have hmem := (Finset.mem_filter.mp hS).2
      congr 1
      refine Finset.prod_congr rfl fun w hw => hupd_ne w a b (fun h => hmem.1 (h ▸ hw))
        (fun h => hmem.2 (h ▸ hw))
    have h10 : ∑ S ∈ F10, c S * ∏ w ∈ S, upd a b w = P10 * a := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hmem := (Finset.mem_filter.mp hS).2
      have hprod : ∏ w ∈ S, upd a b w = a * ∏ w ∈ S.erase u, z w := by
        rw [← Finset.mul_prod_erase S (upd a b) hmem.1]
        have hua : upd a b u = a := by
          dsimp only [upd]
          rw [Function.update_of_ne huv, Function.update_self]
        rw [hua]
        congr 1
        refine Finset.prod_congr rfl fun w hw => hupd_ne w a b (Finset.mem_erase.mp hw).1
          (fun h => hmem.2 (h ▸ Finset.mem_of_mem_erase hw))
      rw [hprod]
      ring
    have h01 : ∑ S ∈ F01, c S * ∏ w ∈ S, upd a b w = P01 * b := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hmem := (Finset.mem_filter.mp hS).2
      have hprod : ∏ w ∈ S, upd a b w = b * ∏ w ∈ S.erase v, z w := by
        rw [← Finset.mul_prod_erase S (upd a b) hmem.2]
        have hvb : upd a b v = b := by dsimp only [upd]; rw [Function.update_self]
        rw [hvb]
        congr 1
        refine Finset.prod_congr rfl fun w hw => hupd_ne w a b
          (fun h => hmem.1 (h ▸ Finset.mem_of_mem_erase hw)) (Finset.mem_erase.mp hw).1
      rw [hprod]
      ring
    have h11 : ∑ S ∈ F11, c S * ∏ w ∈ S, upd a b w = P11 * a * b := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hmem := (Finset.mem_filter.mp hS).2
      have hv_er : v ∈ S.erase u := Finset.mem_erase.mpr ⟨huv.symm, hmem.2⟩
      have hprod : ∏ w ∈ S, upd a b w = a * b * ∏ w ∈ (S.erase u).erase v, z w := by
        rw [← Finset.mul_prod_erase S (upd a b) hmem.1,
          ← Finset.mul_prod_erase (S.erase u) (upd a b) hv_er]
        have hua : upd a b u = a := by
          dsimp only [upd]
          rw [Function.update_of_ne huv, Function.update_self]
        have hvb : upd a b v = b := by dsimp only [upd]; rw [Function.update_self]
        rw [hua, hvb]
        have hsub : ∏ w ∈ (S.erase u).erase v, upd a b w = ∏ w ∈ (S.erase u).erase v, z w :=
          Finset.prod_congr rfl fun w hw =>
            hupd_ne w a b (Finset.mem_erase.mp (Finset.mem_of_mem_erase hw)).1
              (Finset.mem_erase.mp hw).1
        rw [hsub]
        ring
      rw [hprod]
      ring
    rw [h00, h10, h01, h11]
  · intro x
    unfold evalMultilinear
    rw [hpart]
    have h00 : ∑ S ∈ F00, (if (u ∈ S) ≠ (v ∈ S) then x * c S else c S) * ∏ w ∈ S, z w = P00 := by
      refine Finset.sum_congr rfl fun S hS => ?_
      have hmem := (Finset.mem_filter.mp hS).2
      simp [hmem.1, hmem.2]
    have h10 : ∑ S ∈ F10, (if (u ∈ S) ≠ (v ∈ S) then x * c S else c S) * ∏ w ∈ S, z w =
        (x * P10) * z u := by
      dsimp only [P10]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hmem := (Finset.mem_filter.mp hS).2
      have hne : (u ∈ S) ≠ (v ∈ S) := by simp [hmem.1, hmem.2]
      split_ifs
      rw [← Finset.mul_prod_erase S z hmem.1]
      ring
    have h01 : ∑ S ∈ F01, (if (u ∈ S) ≠ (v ∈ S) then x * c S else c S) * ∏ w ∈ S, z w =
        (x * P01) * z v := by
      dsimp only [P01]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hmem := (Finset.mem_filter.mp hS).2
      have hne : (u ∈ S) ≠ (v ∈ S) := by simp [hmem.1, hmem.2]
      split_ifs
      rw [← Finset.mul_prod_erase S z hmem.2]
      ring
    have h11 : ∑ S ∈ F11, (if (u ∈ S) ≠ (v ∈ S) then x * c S else c S) * ∏ w ∈ S, z w =
        P11 * z u * z v := by
      dsimp only [P11]
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hmem := (Finset.mem_filter.mp hS).2
      have hv_er : v ∈ S.erase u := Finset.mem_erase.mpr ⟨huv.symm, hmem.2⟩
      have hne : ¬((u ∈ S) ≠ (v ∈ S)) := by simp [hmem.1, hmem.2]
      split_ifs
      rw [← Finset.mul_prod_erase S z hmem.1, ← Finset.mul_prod_erase (S.erase u) z hv_er]
      ring
    rw [h00, h10, h01, h11]

/-- Asano contraction preserves zero-freeness on the open unit polydisk across edge steps. -/
private theorem evalMultilinear_contractEdgeCoeff_zeroFree {n : Nat} (e : UndirEdge n)
    {x : ℝ} (hx : |x| ≤ 1) {c : Finset (Fin n) → ℂ}
    (hc : ∀ z : Fin n → ℂ, (∀ w, ‖z w‖ < 1) → evalMultilinear c z ≠ 0) :
    ∀ z : Fin n → ℂ, (∀ w, ‖z w‖ < 1) →
      evalMultilinear (contractEdgeCoeff e (x : ℂ) c) z ≠ 0 := by
  intro z hz
  have huv : e.1.1 ≠ e.1.2 := ne_of_lt e.property
  obtain ⟨hupd, hcon⟩ := evalMultilinear_split_two c e.1.1 e.1.2 huv z
  set upd := fun a b => Function.update (Function.update z e.1.1 a) e.1.2 b
  set F00 := Finset.univ.filter (fun S : Finset (Fin n) => e.1.1 ∉ S ∧ e.1.2 ∉ S)
  set F10 := Finset.univ.filter (fun S : Finset (Fin n) => e.1.1 ∈ S ∧ e.1.2 ∉ S)
  set F01 := Finset.univ.filter (fun S : Finset (Fin n) => e.1.1 ∉ S ∧ e.1.2 ∈ S)
  set F11 := Finset.univ.filter (fun S : Finset (Fin n) => e.1.1 ∈ S ∧ e.1.2 ∈ S)
  set P00 := ∑ S ∈ F00, c S * ∏ w ∈ S, z w
  set P10 := ∑ S ∈ F10, c S * ∏ w ∈ S.erase e.1.1, z w
  set P01 := ∑ S ∈ F01, c S * ∏ w ∈ S.erase e.1.2, z w
  set P11 := ∑ S ∈ F11, c S * ∏ w ∈ (S.erase e.1.1).erase e.1.2, z w
  have hupd_lt : ∀ a b : ℂ, ‖a‖ < 1 → ‖b‖ < 1 → ∀ w, ‖upd a b w‖ < 1 := by
    intro a b ha hb w
    dsimp only [upd]
    by_cases hwv : w = e.1.2
    · subst hwv; simpa using hb
    · rw [Function.update_of_ne hwv]
      by_cases hwu : w = e.1.1
      · subst hwu; simpa using ha
      · rw [Function.update_of_ne hwu]
        exact hz w
  have hstep1 : ∀ b v' : ℂ, ‖b‖ < 1 → ‖v'‖ < 1 →
      (P00 + P01 * b) * (1 + (x : ℂ) * v') + (P10 + P11 * b) * ((x : ℂ) + v') * z e.1.1 ≠ 0 := by
    intro b v' hb hv'
    refine asano_contraction_unit_disk
      (B := (P10 + P11 * b) * (1 + (x : ℂ) * v'))
      (C := (P00 + P01 * b) * ((x : ℂ) + v'))
      (hz e.1.1) fun a u' ha hu' => ?_
    have hprod_ne : evalMultilinear c (upd a b) *
        (1 + (x : ℂ) * u' + (x : ℂ) * v' + u' * v') ≠ 0 :=
      mul_ne_zero (hc (upd a b) (hupd_lt a b ha hb))
        (edge_factor_zeroFree_unit_disk hx hu' hv')
    have heq_alg : evalMultilinear c (upd a b) * (1 + (x : ℂ) * u' + (x : ℂ) * v' + u' * v') =
        (P00 + P01 * b) * (1 + (x : ℂ) * v') +
        (P10 + P11 * b) * (1 + (x : ℂ) * v') * a +
        (P00 + P01 * b) * ((x : ℂ) + v') * u' +
        (P10 + P11 * b) * ((x : ℂ) + v') * a * u' := by
      rw [hupd a b]
      ring
    rwa [← heq_alg]
  have hstep2_alg : (P00 + (x : ℂ) * P10 * z e.1.1) +
      ((x : ℂ) * P01 + P11 * z e.1.1) * z e.1.2 ≠ 0 := by
    refine asano_contraction_unit_disk
      (B := P01 + (x : ℂ) * P11 * z e.1.1)
      (C := (x : ℂ) * P00 + P10 * z e.1.1)
      (hz e.1.2) fun b v' hb hv' => ?_
    have h1 := hstep1 b v' hb hv'
    have heq_alg : (P00 + P01 * b) * (1 + (x : ℂ) * v') +
        (P10 + P11 * b) * ((x : ℂ) + v') * z e.1.1 =
        (P00 + (x : ℂ) * P10 * z e.1.1) +
        (P01 + (x : ℂ) * P11 * z e.1.1) * b +
        ((x : ℂ) * P00 + P10 * z e.1.1) * v' +
        ((x : ℂ) * P01 + P11 * z e.1.1) * b * v' := by ring
    rwa [← heq_alg]
  have hstep2 : P00 + ((x : ℂ) * P10) * z e.1.1 + ((x : ℂ) * P01) * z e.1.2 +
      P11 * z e.1.1 * z e.1.2 ≠ 0 := by
    convert hstep2_alg using 1
    ring
  unfold contractEdgeCoeff
  rw [hcon (x : ℂ)]
  exact hstep2

/-- **Unconditional Lee–Yang Circle Theorem (`lee_yang_circle_theorem`):**
For every finite graph `G : SimpleGraphSpec n`, every real coupling `x : ℝ` with `|x| ≤ 1`
(covering all ferromagnetic couplings `x = e^{-2βJ} ∈ [0, 1]`), and every complex external
field fugacity `z : ℂ`:
1. `isingPoly G (x : ℂ) z ≠ 0` whenever `‖z‖ < 1` or `1 < ‖z‖`, so
2. every complex zero satisfies `‖z‖ = 1` strictly on the unit circle (`|z| = 1`). -/
theorem lee_yang_circle_theorem {n : Nat} (G : SimpleGraphSpec n) {x : ℝ} (hx : |x| ≤ 1) :
    (∀ z : ℂ, ‖z‖ < 1 → isingPoly G (x : ℂ) z ≠ 0) ∧
    (∀ z : ℂ, isingPoly G (x : ℂ) z = 0 → ‖z‖ = 1) := by
  have hdisk : ∀ z : ℂ, ‖z‖ < 1 → isingPoly G (x : ℂ) z ≠ 0 := by
    intro z hz
    let activeEdges : List (UndirEdge n) :=
      (Finset.univ.filter (fun e : UndirEdge n => G.adj e.1.1 e.1.2 = true)).toList
    have hfold_spec : ∀ (es : List (UndirEdge n)), es.Nodup →
        let c := es.foldl (fun acc e => contractEdgeCoeff e (x : ℂ) acc) (fun _ => 1)
        (∀ S : Finset (Fin n),
          c S = (x : ℂ) ^ (es.filter fun e => decide ((e.1.1 ∈ S) ≠ (e.1.2 ∈ S))).length) ∧
        (∀ w : Fin n → ℂ, (∀ i, ‖w i‖ < 1) → evalMultilinear c w ≠ 0) := by
      intro es hnodup
      have hgen : ∀ (es' : List (UndirEdge n)) (c₀ : Finset (Fin n) → ℂ) (base : Finset (Fin n) → Nat),
          (∀ S, c₀ S = (x : ℂ) ^ base S) →
          (∀ w : Fin n → ℂ, (∀ i, ‖w i‖ < 1) → evalMultilinear c₀ w ≠ 0) →
          let c := es'.foldl (fun acc e => contractEdgeCoeff e (x : ℂ) acc) c₀
          (∀ S : Finset (Fin n), c S = (x : ℂ) ^ (base S +
            (es'.filter fun e => decide ((e.1.1 ∈ S) ≠ (e.1.2 ∈ S))).length)) ∧
          (∀ w : Fin n → ℂ, (∀ i, ‖w i‖ < 1) → evalMultilinear c w ≠ 0) := by
        intro es'
        induction es' with
        | nil =>
            intro c₀ base hc₀ hzf₀
            simpa using ⟨hc₀, hzf₀⟩
        | cons e rest ih =>
            intro c₀ base hc₀ hzf₀
            dsimp only [List.foldl_cons]
            have hc₁ : ∀ S, contractEdgeCoeff e (x : ℂ) c₀ S =
                (x : ℂ) ^ (base S +
                  (if (e.1.1 ∈ S) ≠ (e.1.2 ∈ S) then 1 else 0)) := fun S => by
              unfold contractEdgeCoeff
              split_ifs
              · rw [hc₀ S, pow_add, pow_one, mul_comm]
              · rw [hc₀ S, add_zero]
            have hzf₁ : ∀ w : Fin n → ℂ, (∀ i, ‖w i‖ < 1) →
                evalMultilinear (contractEdgeCoeff e (x : ℂ) c₀) w ≠ 0 :=
              evalMultilinear_contractEdgeCoeff_zeroFree e hx hzf₀
            have hrec := ih (contractEdgeCoeff e (x : ℂ) c₀)
              (fun S => base S + (if (e.1.1 ∈ S) ≠ (e.1.2 ∈ S) then 1 else 0)) hc₁ hzf₁
            refine ⟨fun S => ?_, hrec.2⟩
            rw [hrec.1 S]
            congr 1
            rw [List.filter_cons]
            by_cases hcut : (e.1.1 ∈ S) ≠ (e.1.2 ∈ S)
            · simp [hcut]; omega
            · simp [hcut]
      have hrun := hgen es (fun _ => 1) (fun _ => 0) (fun _ => by simp) evalMultilinear_one_zeroFree
      simpa only [Nat.zero_add] using hrun
    have hspec := hfold_spec activeEdges (Finset.nodup_toList _)
    set cFinal := activeEdges.foldl (fun acc e => contractEdgeCoeff e (x : ℂ) acc) (fun _ => 1)
    have hcoeff_eq : ∀ S : Finset (Fin n), cFinal S = (x : ℂ) ^ cutEdgeCount G S := fun S => by
      rw [hspec.1 S]
      congr 1
      have hlen_eq : (activeEdges.filter fun e => decide ((e.1.1 ∈ S) ≠ (e.1.2 ∈ S))).length =
          ((activeEdges.filter fun e => decide ((e.1.1 ∈ S) ≠ (e.1.2 ∈ S))).toFinset).card :=
        (List.toFinset_card_of_nodup ((Finset.nodup_toList _).filter _)).symm
      rw [hlen_eq]
      unfold cutEdgeCount
      congr 1
      ext e
      simp only [List.mem_toFinset, List.mem_filter, activeEdges, Finset.mem_toList,
        Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
    have heval_eq : evalMultilinear cFinal (fun _ => z) = isingPoly G (x : ℂ) z := by
      unfold evalMultilinear isingPoly
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [hcoeff_eq S, Finset.prod_const, mul_comm]
    rw [← heval_eq]
    exact hspec.2 (fun _ => z) (fun _ => hz)
  refine ⟨hdisk, fun z hroot => ?_⟩
  by_contra hne1
  rcases lt_or_gt_of_ne hne1 with hlt | hgt
  · exact hdisk z hlt hroot
  · have hz_ne : z ≠ 0 := fun hz0 => by simp [hz0] at hgt; linarith
    have hinv_lt : ‖z⁻¹‖ < 1 := by
      rw [norm_inv]
      exact (inv_lt_one_of_one_lt₀ hgt)
    have hpal := isingPoly_palindromic G (x : ℂ) hz_ne
    rw [hroot] at hpal
    have hinv_zero : isingPoly G (x : ℂ) z⁻¹ = 0 := by
      have hzn : z ^ n ≠ 0 := pow_ne_zero n hz_ne
      exact (mul_eq_zero.mp hpal).resolve_left hzn
    exact hdisk z⁻¹ hinv_lt hinv_zero

/-- Disk zero-freeness corollary for `(isingPolyQ G x).map (ℚ → ℂ)` on the unit disk `D(0, 1)`
whenever `|x| ≤ 1`. -/
theorem isingPolyQ_lee_yang_disk_zeroFree {n : Nat} (G : SimpleGraphSpec n) {x : ℚ}
    (hx : |(x : ℝ)| ≤ 1) :
    IsZeroFreeOnDisk ((isingPolyQ G x).map (algebraMap ℚ ℂ)) 1 := by
  intro z hz
  rw [isingPolyQ_map_eval]
  exact (lee_yang_circle_theorem G hx).1 z hz

/-- Positivity of `isingPolyQ G x` at `0 ≤ z` (`1 ≤ Z_G(x, z)` and `2 ≤ Z_G(x, 1)` when `n ≥ 1`). -/
theorem isingPolyQ_eval_pos {n : Nat} (G : SimpleGraphSpec n) {x z : ℚ} (hx : 0 ≤ x)
    (hz : 0 ≤ z) :
    1 ≤ (isingPolyQ G x).eval z := by
  unfold isingPolyQ
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  have hsplit : (Finset.univ : Finset (Finset (Fin n))) = insert ∅ (Finset.univ.erase ∅) :=
    (Finset.insert_erase (Finset.mem_univ ∅)).symm
  rw [hsplit, Finset.sum_insert (Finset.notMem_erase _ _), Finset.card_empty, pow_zero,
    cutEdgeCount_empty, pow_zero, mul_one]
  have hnn : 0 ≤ ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅,
      x ^ cutEdgeCount G S * z ^ S.card :=
    Finset.sum_nonneg fun S _ => mul_nonneg (pow_nonneg hx _) (pow_nonneg hz _)
  linarith

/-- Zero-field positivity: at `z = 1` (`0 ≤ x`, `n ≥ 1`), `2 ≤ (isingPolyQ G x).eval 1`
(since both `∅` and `Finset.univ` have zero cut edges and are distinct). -/
theorem isingPolyQ_zeroField_ge_two {n : Nat} (hn : 1 ≤ n) (G : SimpleGraphSpec n) {x : ℚ}
    (hx : 0 ≤ x) :
    2 ≤ (isingPolyQ G x).eval 1 := by
  unfold isingPolyQ
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]
  have hne : (∅ : Finset (Fin n)) ≠ Finset.univ := by
    intro heq
    have hc := congrArg Finset.card heq
    simp [Finset.card_univ, Fintype.card_fin] at hc
    omega
  have hsplit1 : (Finset.univ : Finset (Finset (Fin n))) = insert ∅ (Finset.univ.erase ∅) :=
    (Finset.insert_erase (Finset.mem_univ ∅)).symm
  have huniv_er : Finset.univ ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅ :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
  have hsplit2 : (Finset.univ : Finset (Finset (Fin n))).erase ∅ =
      insert Finset.univ (((Finset.univ : Finset (Finset (Fin n))).erase ∅).erase Finset.univ) :=
    (Finset.insert_erase huniv_er).symm
  rw [hsplit1, Finset.sum_insert (Finset.notMem_erase _ _), cutEdgeCount_empty, pow_zero,
    hsplit2, Finset.sum_insert (Finset.notMem_erase _ _), cutEdgeCount_univ, pow_zero]
  have hnn : 0 ≤ ∑ S ∈ ((Finset.univ : Finset (Finset (Fin n))).erase ∅).erase Finset.univ,
      x ^ cutEdgeCount G S := Finset.sum_nonneg fun S _ => pow_nonneg hx _
  linarith

/-- **Liu–Sinclair–Srivastava (`FOCS '17`, `doi:10.1109/FOCS.2017.95`) External-Field Ising `FPTAS`
(`lss_ferro_external_field_fptas_bound`):**
For *every* finite graph `G : SimpleGraphSpec n` (`n ≥ 1`, no degree bound needed!), every
ferromagnetic coupling `0 ≤ x ≤ 1`, and every nonzero external field `0 ≤ z < 1`, Barvinok's
logarithmic truncation (`m = O_z(log(n / ε))`) via `isingPolyQ_lee_yang_disk_zeroFree` yields a
deterministic `(1 ± ε)` approximation to the ferromagnetic Ising partition function. -/
theorem lss_ferro_external_field_fptas_bound {n : Nat} (hn : 1 ≤ n) (G : SimpleGraphSpec n)
    {x z : ℚ} (hx0 : 0 ≤ x) (hx1 : |(x : ℝ)| ≤ 1) (hz0 : 0 ≤ z) (hz1 : |(z : ℝ)| < 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ m : Nat,
      let θ := |(z : ℝ)|
      let P := isingPolyQ G x
      m ≤ Nat.ceil (1 / (1 - θ)) *
            (Nat.log 2 (n + 2) + Nat.log 2 (Nat.ceil (2 / (ε * (1 - θ))) + 2) + 4) ∧
      (1 - ε) * ((P.eval z : ℚ) : ℝ) ≤
        Real.exp (barvinokTaylorLogQ (fun j => P.coeff j) m z : ℝ) ∧
      Real.exp (barvinokTaylorLogQ (fun j => P.coeff j) m z : ℝ) ≤
        (1 + ε) * ((P.eval z : ℚ) : ℝ) := by
  have hR_pos : (0 : ℝ) < 1 := by norm_num
  set θ := |(z : ℝ)| / 1
  have hθ0 : 0 ≤ θ := by simp [θ]
  have hθ1 : θ < 1 := by simpa [θ] using hz1
  have hdeg_le : ((isingPolyQ G x).map (algebraMap ℚ ℂ)).natDegree ≤ n :=
    le_trans Polynomial.natDegree_map_le (isingPolyQ_natDegree_le G x)
  obtain ⟨m, hm_le, hm_err⟩ := (barvinok_log_degree_threshold hn hθ0 hθ1
    (by linarith : 0 < ε / 2)).2
  have hm_le' : m ≤ Nat.ceil (1 / (1 - |(z : ℝ)|)) *
      (Nat.log 2 (n + 2) + Nat.log 2 (Nat.ceil (2 / (ε * (1 - |(z : ℝ)|))) + 2) + 4) := by
    have hθ_eq : θ = |(z : ℝ)| := by simp [θ]
    have heq : 1 / ((ε / 2) * (1 - |(z : ℝ)|)) = 2 / (ε * (1 - |(z : ℝ)|)) := by
      field_simp [ne_of_gt hε0, show 1 - |(z : ℝ)| ≠ 0 by linarith]
    rw [hθ_eq] at hm_le
    rwa [heq] at hm_le
  have hP0 : (isingPolyQ G x).eval 0 = 1 := isingPolyQ_eval_zero G x
  have hpos : 0 < (isingPolyQ G x).eval z := lt_of_lt_of_le (by norm_num) (isingPolyQ_eval_pos G hx0 hz0)
  have hzf := isingPolyQ_lee_yang_disk_zeroFree G hx1
  have hzℂ : ‖(z : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hz1
  have hPℂ0 : ((isingPolyQ G x).map (algebraMap ℚ ℂ)).eval 0 = 1 := by
    have hc := eval_map_rat_complex (isingPolyQ G x) 0
    rw [Rat.cast_zero, hP0, Rat.cast_one] at hc
    exact hc
  have herr_bd := barvinok_taylor_log_error_bound hPℂ0 hdeg_le hR_pos hzf hzℂ m
  have herr_trans : ‖rootBranchLog ((isingPolyQ G x).map (algebraMap ℚ ℂ)) (z : ℂ) -
      barvinokTaylorLog (fun j => ((isingPolyQ G x).map (algebraMap ℚ ℂ)).coeff j) m
        (z : ℂ)‖ ≤ ε / 2 := by
    have hnorm_eq : ‖(z : ℂ)‖ / 1 = θ := by simp [θ]
    dsimp only at herr_bd
    rw [hnorm_eq] at herr_bd
    exact le_trans herr_bd hm_err
  exact ⟨m, hm_le', barvinok_real_exp_taylor_mult_close hP0 hzf hz1 hpos m herr_trans le_rfl hε1⟩

/-- Zero-field strip certificate capturing **Liu–Sinclair–Srivastava (`FOCS '17`,
`doi:10.1109/FOCS.2017.95`)** zero-freeness in a complex neighborhood of the ferromagnetic
zero-field interval `x ∈ (-1, 1]` at `z = 1`, enabling Barvinok's polynomial-pullback `FPTAS`
on bounded-degree graphs even at zero external field (`z = 1`). -/
structure LSSZeroFieldStripCert (Δ : Nat) (x₀ : ℚ) where
  -- Ferromagnetic coupling `0 ≤ x₀ ≤ 1` (or `|x₀| < 1`).
  x_nonneg : 0 ≤ x₀
  x_le_one : x₀ ≤ 1
  -- Zero-free neighborhood `U ⊆ ℂ` of `[0, x₀]` for the zero-field edge-coupling polynomial.
  stripRegion : Set ℂ
  -- Zero-freeness of `isingPoly G (x : ℂ) 1` across all `HasMaxDeg G Δ` graphs for `x ∈ stripRegion`.
  zeroFree_on_strip : ∀ {n : Nat} (G : SimpleGraphSpec n),
    HasMaxDeg G Δ → ∀ x ∈ stripRegion, isingPoly G x 1 ≠ 0
  -- Explicit polynomial pullback `φ(0) = 1`, `φ(1) = x₀` mapping `D(0, r)` (`r > 1`) into `stripRegion`.
  pullbackPoly : Polynomial ℂ
  pullbackRadius : ℝ
  radius_gt_one : 1 < pullbackRadius
  pullback_zero : pullbackPoly.eval 0 = 1
  pullback_one : pullbackPoly.eval 1 = (x₀ : ℂ)
  pullback_maps_in : ∀ w : ℂ, ‖w‖ < pullbackRadius → pullbackPoly.eval w ∈ stripRegion

/-- Computable `List`-backed Lee–Yang cut-polynomial coefficient (scaled by `2^m` for `x = 1/2`,
choice-free, kernel reducible via `decide`) for small `n`-vertex graphs. -/
def isingHalfCoeffList {n : Nat} (G : SimpleGraphSpec n) (k : Nat) : Nat :=
  let edges := (List.finRange n).flatMap fun u =>
    ((List.finRange n).filter fun v => u.1 < v.1 && G.adj u v).map fun v => (u, v)
  let subsets := (List.finRange n).foldl (fun acc v => acc ++ acc.map (v :: ·)) [[]]
  let exactK := subsets.filter fun S => decide (S.length = k)
  exactK.foldl (fun acc S =>
    let cut := (edges.filter fun e => S.contains e.1 != S.contains e.2).length
    acc + 2 ^ (edges.length - cut)) 0

/-- Choice-free `decide` witnesses + analytic unit-circle proofs on `K_2` and `K_3` at `x = 1/2`:
- For `K_2`: `2 · Z_{K_2}(1/2, z) = 2 + 2 z + 2 z^2`, whose roots satisfy `‖z‖ = 1`.
- For `K_3`: `8 · Z_{K_3}(1/2, z) = 8 + 6 z + 6 z^2 + 8 z^3 = 2 (1 + z) (4 z^2 - z + 4)`, whose
  roots satisfy `‖z‖ = 1` unconditionally. -/
theorem ising_k2_k3_lee_yang_decide :
    (isingHalfCoeffList k2Graph 0 = 2 ∧
     isingHalfCoeffList k2Graph 1 = 2 ∧
     isingHalfCoeffList k2Graph 2 = 2) ∧
    (isingHalfCoeffList PNP.SlySunPhaseCoexistenceHardnessCore.k3Graph 0 = 8 ∧
     isingHalfCoeffList PNP.SlySunPhaseCoexistenceHardnessCore.k3Graph 1 = 6 ∧
     isingHalfCoeffList PNP.SlySunPhaseCoexistenceHardnessCore.k3Graph 2 = 6 ∧
     isingHalfCoeffList PNP.SlySunPhaseCoexistenceHardnessCore.k3Graph 3 = 8) := by
  decide

/-- Analytic unit-circle verification for the `K_2` and `K_3` roots from `ising_k2_k3_lee_yang_decide`:
every complex root of `1 + z + z^2 = 0` (`K_2`) or `8 + 6 z + 6 z^2 + 8 z^3 = 0` (`K_3`) satisfies
`‖z‖ = 1`. -/
theorem ising_k2_k3_roots_unit_circle :
    (∀ z : ℂ, (2 : ℂ) + 2 * z + 2 * z ^ 2 = 0 → ‖z‖ = 1) ∧
    (∀ z : ℂ, (8 : ℂ) + 6 * z + 6 * z ^ 2 + 8 * z ^ 3 = 0 → ‖z‖ = 1) := by
  constructor
  · intro z hz
    have hcube : z ^ 3 = 1 := by
      have : 2 * (z ^ 3 - 1) = (z - 1) * (2 + 2 * z + 2 * z ^ 2) := by ring
      rw [hz, mul_zero] at this
      linear_combination this / 2
    have hnorm3 : ‖z‖ ^ 3 = 1 := by
      rw [← norm_pow, hcube, norm_one]
    have hnn : 0 ≤ ‖z‖ := norm_nonneg z
    nlinarith [sq_nonneg (‖z‖ - 1)]
  · intro z hz
    have hfac : (8 : ℂ) + 6 * z + 6 * z ^ 2 + 8 * z ^ 3 = 2 * (1 + z) * (4 * z ^ 2 - z + 4) := by
      ring
    rw [hfac, mul_eq_zero, mul_eq_zero] at hz
    rcases hz with (h0 | hlin) | hquad
    · norm_num at h0
    · have hz1 : z = -1 := eq_neg_of_add_eq_zero_right hlin
      rw [hz1, norm_neg, norm_one]
    · have hconj : 4 * (star z) ^ 2 - star z + 4 = 0 := by
        have hst := congrArg (starRingEnd ℂ) hquad
        simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_zero] at hst
        exact hst
      have him_mul : (z - star z) * (4 * (z + star z) - 1) = 0 := by
        linear_combination hquad - hconj
      rcases mul_eq_zero.mp him_mul with hreal | him
      · exfalso
        have hzim : z.im = 0 := by
          have := congrArg Complex.im hreal
          rw [Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.zero_im] at this
          linarith
        have hz_eq : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl hzim
        rw [hz_eq] at hquad
        have hq_r : ((4 * z.re ^ 2 - z.re + 4 : ℝ) : ℂ) = 0 := by
          push_cast
          exact hquad
        have hre : 4 * z.re ^ 2 - z.re + 4 = 0 := Complex.ofReal_eq_zero.mp hq_r
        have hpos : 0 < 4 * z.re ^ 2 - z.re + 4 := by
          nlinarith [sq_nonneg (2 * z.re - 1 / 4)]
        linarith
      · have hsum_re : 4 * (z + star z) = 1 := sub_eq_zero.mp him
        have hnormSq : 4 * (z * star z) = 4 := by
          have hst_eq : star z = (1 / 4 : ℂ) - z := by linear_combination hsum_re / 4
          rw [hst_eq]
          linear_combination -hquad
        have hns : (Complex.normSq z : ℂ) = 1 := by
          have h1 : (z * star z) = (Complex.normSq z : ℂ) := Complex.mul_conj z
          linear_combination hnormSq / 4 - h1 / 1
        have hns_r : Complex.normSq z = 1 := Complex.ofReal_eq_one.mp hns
        have hnorm2 : ‖z‖ ^ 2 = 1 := by
          rw [← Complex.normSq_eq_norm_sq, hns_r]
        nlinarith [norm_nonneg z]

end LeeYangAndLSS

/-! ## Section 2: Antiferromagnetic Unit-Circle Violation, `Goldberg–Guo '17`, & `3-SAT` Pinch -/

section GoldbergGuoAndThreeSATPinch

/-- **Sharpness of `|x| ≤ 1` in Lee–Yang (`ising_k2_antiferro_unit_circle_violation`):**
On `K_2` at antiferromagnetic coupling `x = 2 > 1`, `isingPoly k2Graph 2 z = 1 + 4 z + z^2`, whose
real negative roots `-2 ± √3` violate the Lee–Yang unit-circle conclusion (`‖-2 + √3‖ < 1` and
`‖-2 - √3‖ > 1`). -/
theorem ising_k2_antiferro_unit_circle_violation :
    (∀ z : ℂ, isingPoly k2Graph 2 z = 1 + 4 * z + z ^ 2) ∧
    (let z₁ : ℂ := ((-2 + Real.sqrt 3 : ℝ) : ℂ)
     let z₂ : ℂ := ((-2 - Real.sqrt 3 : ℝ) : ℂ)
     isingPoly k2Graph 2 z₁ = 0 ∧ ‖z₁‖ < 1 ∧
     isingPoly k2Graph 2 z₂ = 0 ∧ 1 < ‖z₂‖) := by
  have hpoly : ∀ z : ℂ, isingPoly k2Graph 2 z = 1 + 4 * z + z ^ 2 := by
    intro z
    unfold isingPoly
    have hsets : (Finset.univ : Finset (Finset (Fin 2))) =
        {∅, {0}, {1}, ({0, 1} : Finset (Fin 2))} := by
      ext S
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
      · right; right; right; ext i; fin_cases i <;> simp [h0, h1]
      · right; left; ext i; fin_cases i <;> simp [h0, h1]
      · right; right; left; ext i; fin_cases i <;> simp [h0, h1]
      · left; ext i; fin_cases i <;> simp [h0, h1]
    have hc0 : cutEdgeCount k2Graph (∅ : Finset (Fin 2)) = 0 := cutEdgeCount_empty k2Graph
    have hc01 : cutEdgeCount k2Graph ({0} : Finset (Fin 2)) = 1 := by decide
    have hc10 : cutEdgeCount k2Graph ({1} : Finset (Fin 2)) = 1 := by decide
    have hc11 : cutEdgeCount k2Graph ({0, 1} : Finset (Fin 2)) = 1 - 1 := by decide
    have hne0_1 : (∅ : Finset (Fin 2)) ∉ ({({0} : Finset (Fin 2)), {1}, {0, 1}} :
        Finset (Finset (Fin 2))) := by decide
    have hne1_2 : ({0} : Finset (Fin 2)) ∉ ({({1} : Finset (Fin 2)), {0, 1}} :
        Finset (Finset (Fin 2))) := by decide
    have hne2_3 : ({1} : Finset (Fin 2)) ≠ ({0, 1} : Finset (Fin 2)) := by decide
    rw [hsets, Finset.sum_insert hne0_1, Finset.sum_insert hne1_2,
      Finset.sum_pair hne2_3, hc0, hc01, hc10, hc11]
    have hcard1 : ({0} : Finset (Fin 2)).card = 1 := Finset.card_singleton 0
    have hcard2 : ({1} : Finset (Fin 2)).card = 1 := Finset.card_singleton 1
    have hcard3 : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
    rw [Finset.card_empty, hcard1, hcard2, hcard3]
    ring
  refine ⟨hpoly, ?_⟩
  let z₁ : ℂ := ((-2 + Real.sqrt 3 : ℝ) : ℂ)
  let z₂ : ℂ := ((-2 - Real.sqrt 3 : ℝ) : ℂ)
  have hsqrt3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hlt2 : Real.sqrt 3 < 2 := by nlinarith [Real.sqrt_nonneg 3]
  have hgt1 : 1 < Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3]
  have hz1_0 : isingPoly k2Graph 2 z₁ = 0 := by
    rw [hpoly]
    have hreal : 1 + 4 * (-2 + Real.sqrt 3) + (-2 + Real.sqrt 3) ^ 2 = 0 := by
      linear_combination hsqrt3
    have hc : (1 + 4 * z₁ + z₁ ^ 2) = (((1 + 4 * (-2 + Real.sqrt 3) + (-2 + Real.sqrt 3) ^ 2 : ℝ) : ℂ)) := by
      dsimp only [z₁]; push_cast; ring
    rw [hc, hreal, Complex.ofReal_zero]
  have hz1_norm : ‖z₁‖ < 1 := by
    dsimp only [z₁]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  have hz2_0 : isingPoly k2Graph 2 z₂ = 0 := by
    rw [hpoly]
    have hreal : 1 + 4 * (-2 - Real.sqrt 3) + (-2 - Real.sqrt 3) ^ 2 = 0 := by
      linear_combination hsqrt3
    have hc : (1 + 4 * z₂ + z₂ ^ 2) = (((1 + 4 * (-2 - Real.sqrt 3) + (-2 - Real.sqrt 3) ^ 2 : ℝ) : ℂ)) := by
      dsimp only [z₂]; push_cast; ring
    rw [hc, hreal, Complex.ofReal_zero]
  have hz2_norm : 1 < ‖z₂‖ := by
    dsimp only [z₂]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  exact ⟨hz1_0, hz1_norm, hz2_0, hz2_norm⟩

/-- Complex Ising partition-function `#P`-hardness compiler capturing **Goldberg–Guo (`Comput.
Complex.` '17, `doi:10.1007/s00037-017-0162-2`, `arXiv:1409.5627`)**: outside the zero-free
ferromagnetic Lee–Yang / LSS region (e.g., antiferromagnetic `x > 1` or complex non-unit-circle
couplings where complex zeros accumulate densely across the plane), approximating `isingPoly G x z`
is `#P`-hard. -/
structure GoldbergGuoComplexIsingCompiler (x z : ℂ) where
  -- Witness that `(x, z)` lies outside the zero-free Lee–Yang unit-disk/ferromagnetic regime.
  outside_ferro_unit_disk : 1 < ‖x‖ ∨ 1 ≤ ‖z‖
  -- Explicit `#P`-hard counting target over finite graphs.
  targetCount : ∀ {n : Nat}, SimpleGraphSpec n → ℂ
  -- Polynomial-time reduction from approximating complex Ising `Z_G(x, z)`.
  reduces_sharpP : ∀ {n : Nat} (G : SimpleGraphSpec n), targetCount G = isingPoly G x z

/-- Number of clauses of a `3`-CNF formula `φ : KCNFFormula n 3` falsified by Boolean assignment
`σ : Fin n → Bool`. -/
def violatedClauseCount {n : Nat} (φ : KCNFFormula n 3) (σ : Fin n → Bool) : Nat :=
  (φ.filter fun C => !evalKCNFClause C σ).length

/-- `violatedClauseCount φ σ = 0` iff `evalKCNF φ σ = true` (`σ` satisfies `φ`). -/
theorem violatedClauseCount_eq_zero_iff {n : Nat} (φ : KCNFFormula n 3) (σ : Fin n → Bool) :
    violatedClauseCount φ σ = 0 ↔ evalKCNF φ σ = true := by
  unfold violatedClauseCount evalKCNF
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff, List.all_eq_true]
  constructor
  · intro h C hC
    by_cases hc : evalKCNFClause C σ = true
    · exact hc
    · exfalso
      have hb : (!evalKCNFClause C σ) = true := by simp [hc]
      exact (h C hC) hb
  · intro h C hC hb
    simp [h C hC] at hb

/-- Complex `3`-SAT clause-violation generating polynomial
`Z_φ(z) = ∑_{σ : Fin n → Bool} z^{viol(φ, σ)}` (`Z_φ(0) = #SAT(φ)` and `Z_φ(1) = 2^n`). -/
noncomputable def satViolationPolyC {n : Nat} (φ : KCNFFormula n 3) (z : ℂ) : ℂ :=
  ∑ σ : Fin n → Bool, z ^ violatedClauseCount φ σ

/-- At `z = 0`, `satViolationPolyC φ 0` equals `(ksatCount φ : ℂ)`. -/
@[simp] theorem satViolationPolyC_zero {n : Nat} (φ : KCNFFormula n 3) :
    satViolationPolyC φ 0 = (ksatCount φ : ℂ) := by
  unfold satViolationPolyC ksatCount ksatConfigs
  have hterm : ∀ σ : Fin n → Bool,
      (0 : ℂ) ^ violatedClauseCount φ σ = if evalKCNF φ σ = true then 1 else 0 := fun σ => by
    by_cases hsat : evalKCNF φ σ = true
    · simp [hsat, (violatedClauseCount_eq_zero_iff φ σ).mpr hsat]
    · have hne : violatedClauseCount φ σ ≠ 0 := fun h0 =>
        hsat ((violatedClauseCount_eq_zero_iff φ σ).mp h0)
      simp [hsat, zero_pow hne]
  simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- At `z = 1`, `satViolationPolyC φ 1` equals `2 ^ n`. -/
@[simp] theorem satViolationPolyC_one {n : Nat} (φ : KCNFFormula n 3) :
    satViolationPolyC φ 1 = (2 : ℂ) ^ n := by
  unfold satViolationPolyC
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_bool, Fintype.card_fin]

/-- Helper clause `A_i := (x_0 ∨ x_{i+1} ∨ x_{i+1})` in `m + 1` variables. -/
private def pinchClauseA (m : Nat) (i : Fin m) : KCNFClause (m + 1) 3 :=
  fun j => match j.1 with
    | 0 => ⟨0, true⟩
    | _ => ⟨⟨i.1 + 1, by omega⟩, true⟩

/-- Helper clause `B_i := (x_0 ∨ ¬x_{i+1} ∨ ¬x_{i+1})` in `m + 1` variables. -/
private def pinchClauseB (m : Nat) (i : Fin m) : KCNFClause (m + 1) 3 :=
  fun j => match j.1 with
    | 0 => ⟨0, true⟩
    | _ => ⟨⟨i.1 + 1, by omega⟩, false⟩

/-- Helper clause `C_i := (¬x_0 ∨ x_{i+1} ∨ x_{i+1})` in `m + 1` variables. -/
private def pinchClauseC (m : Nat) (i : Fin m) : KCNFClause (m + 1) 3 :=
  fun j => match j.1 with
    | 0 => ⟨0, false⟩
    | _ => ⟨⟨i.1 + 1, by omega⟩, true⟩

/-- Explicit satisfiable `3`-CNF pinch family `sat3PinchFamily m` on `m + 1` variables with
`3 * m` distinct clauses (`A_i`, `B_i`, `C_i` for `i : Fin m`), having unique satisfying
assignment (`#SAT = 1` for `m ≥ 1`) and violation polynomial `(1 + z)^m + (2 * z)^m`. -/
def sat3PinchFamily (m : Nat) : KCNFFormula (m + 1) 3 :=
  (List.finRange m).map (pinchClauseA m) ++
  (List.finRange m).map (pinchClauseB m) ++
  (List.finRange m).map (pinchClauseC m)

/-- Exact closed-form evaluation of `satViolationPolyC (sat3PinchFamily m) z` (`(1 + z)^m + (2 z)^m`)
and unique satisfiability `ksatCount (sat3PinchFamily m) = 1` for all `m ≥ 1`. -/
theorem sat3PinchFamily_poly_eq (m : Nat) (z : ℂ) :
    satViolationPolyC (sat3PinchFamily m) z = (1 + z) ^ m + (2 * z) ^ m ∧
    (1 ≤ m → ksatCount (sat3PinchFamily m) = 1) := by
  have heval_A : ∀ (i : Fin m) (σ : Fin (m + 1) → Bool),
      evalKCNFClause (pinchClauseA m i) σ = (σ 0 || σ ⟨i.1 + 1, by omega⟩) := fun i σ => by
    unfold evalKCNFClause pinchClauseA
    rw [show List.finRange 3 = [0, 1, 2] from rfl]
    simp only [List.any_cons, List.any_nil, Bool.or_false]
    cases σ 0 <;> cases σ ⟨i.1 + 1, by omega⟩ <;> rfl
  have heval_B : ∀ (i : Fin m) (σ : Fin (m + 1) → Bool),
      evalKCNFClause (pinchClauseB m i) σ = (σ 0 || !σ ⟨i.1 + 1, by omega⟩) := fun i σ => by
    unfold evalKCNFClause pinchClauseB
    rw [show List.finRange 3 = [0, 1, 2] from rfl]
    simp only [List.any_cons, List.any_nil, Bool.or_false]
    cases σ 0 <;> cases σ ⟨i.1 + 1, by omega⟩ <;> rfl
  have heval_C : ∀ (i : Fin m) (σ : Fin (m + 1) → Bool),
      evalKCNFClause (pinchClauseC m i) σ = (!σ 0 || σ ⟨i.1 + 1, by omega⟩) := fun i σ => by
    unfold evalKCNFClause pinchClauseC
    rw [show List.finRange 3 = [0, 1, 2] from rfl]
    simp only [List.any_cons, List.any_nil, Bool.or_false]
    cases σ 0 <;> cases σ ⟨i.1 + 1, by omega⟩ <;> rfl
  have hviol_split : ∀ σ : Fin (m + 1) → Bool,
      violatedClauseCount (sat3PinchFamily m) σ =
        if σ 0 = true then
          ((List.finRange m).filter fun i => !σ ⟨i.1 + 1, by omega⟩).length
        else m := fun σ => by
    unfold violatedClauseCount sat3PinchFamily
    simp only [List.filter_append, List.length_append, List.filter_map, Function.comp_def,
      List.length_map]
    by_cases h0 : σ 0 = true
    · simp only [h0, ↓reduceIte]
      have hA : ((List.finRange m).filter fun i => !evalKCNFClause (pinchClauseA m i) σ) = [] := by
        rw [List.filter_eq_nil_iff]
        intro i _; simp [heval_A, h0]
      have hB : ((List.finRange m).filter fun i => !evalKCNFClause (pinchClauseB m i) σ) = [] := by
        rw [List.filter_eq_nil_iff]
        intro i _; simp [heval_B, h0]
      have hC : ((List.finRange m).filter fun i => !evalKCNFClause (pinchClauseC m i) σ) =
          (List.finRange m).filter fun i => !σ ⟨i.1 + 1, by omega⟩ := by
        congr 1; funext i; simp [heval_C, h0]
      rw [hA, hB, hC, List.length_nil]
      omega
    · have h0f : σ 0 = false := Bool.eq_false_iff.mpr h0
      simp only [h0f, Bool.false_eq_true, ↓reduceIte]
      have hC : ((List.finRange m).filter fun i => !evalKCNFClause (pinchClauseC m i) σ) = [] := by
        rw [List.filter_eq_nil_iff]
        intro i _; simp [heval_C, h0f]
      have hA : ((List.finRange m).filter fun i => !evalKCNFClause (pinchClauseA m i) σ) =
          (List.finRange m).filter fun i => !σ ⟨i.1 + 1, by omega⟩ := by
        congr 1; funext i; simp [heval_A, h0f]
      have hB : ((List.finRange m).filter fun i => !evalKCNFClause (pinchClauseB m i) σ) =
          (List.finRange m).filter fun i => σ ⟨i.1 + 1, by omega⟩ := by
        congr 1; funext i; simp [heval_B, h0f]
      rw [hC, hA, hB, List.length_nil, add_zero]
      have hpart_len : ∀ l : List (Fin m),
          (l.filter fun i => !σ ⟨i.1 + 1, by omega⟩).length +
          (l.filter fun i => σ ⟨i.1 + 1, by omega⟩).length = l.length := fun l => by
        induction l with
        | nil => simp
        | cons a t ih =>
            cases ha : σ ⟨a.1 + 1, by omega⟩ <;> simp [ha] <;> omega
      rw [hpart_len (List.finRange m), List.length_finRange]
  let equivSpin : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) :=
    { toFun := fun σ => (σ 0, fun i => σ ⟨i.1 + 1, by omega⟩)
      invFun := fun p j => if h : j.1 = 0 then p.1 else p.2 ⟨j.1 - 1, by omega⟩
      left_inv := fun σ => by
        funext j
        by_cases hj : j.1 = 0
        · have : j = 0 := Fin.ext hj
          subst this; simp
        · simp only [hj, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp only; omega
      right_inv := fun p => by
        rcases p with ⟨b, τ⟩
        apply Prod.ext
        · simp
        · funext i
          have hne : i.1 + 1 ≠ 0 := by omega
          simp only [hne, ↓reduceDIte]
          rw [show (⟨i.1 + 1 - 1, by omega⟩ : Fin m) = i from Fin.ext (Nat.add_sub_cancel i.1 1)] }
  have hpoly : satViolationPolyC (sat3PinchFamily m) z = (1 + z) ^ m + (2 * z) ^ m := by
    unfold satViolationPolyC
    have hsum_eq : ∑ σ : Fin (m + 1) → Bool, z ^ violatedClauseCount (sat3PinchFamily m) σ =
        ∑ p : Bool × (Fin m → Bool),
          if p.1 = true then
            z ^ ((List.finRange m).filter fun i => !p.2 i).length
          else z ^ m := by
      refine Finset.sum_bij (fun σ _ => equivSpin σ)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => equivSpin.injective h)
        (fun p _ => ⟨equivSpin.symm p, Finset.mem_univ _, equivSpin.right_inv p⟩)
        (fun σ _ => ?_)
      simp only [equivSpin, Equiv.coe_fn_mk, hviol_split σ]
      by_cases h0 : σ 0 = true <;> simp [h0]
    rw [hsum_eq, Fintype.sum_prod_type, Fintype.sum_bool]
    have htrue : ∑ τ : Fin m → Bool, z ^ ((List.finRange m).filter fun i => !τ i).length =
        (1 + z) ^ m := by
      have hterm : ∀ τ : Fin m → Bool,
          z ^ ((List.finRange m).filter fun i => !τ i).length =
            ∏ i : Fin m, (if τ i = false then z else 1) := fun τ => by
        have hlen_card : ((List.finRange m).filter fun i => !τ i).length =
            (Finset.univ.filter fun i : Fin m => τ i = false).card := by
          have hnodup : ((List.finRange m).filter fun i => !τ i).Nodup :=
            (List.nodup_finRange m).filter _
          rw [← List.toFinset_card_of_nodup hnodup]
          congr 1
          ext i
          simp
        rw [hlen_card, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      simp_rw [hterm]
      rw [← Fintype.prod_sum (fun (_ : Fin m) (b : Bool) => if b = false then z else 1)]
      have hbool : (∑ b : Bool, if b = false then z else 1) = 1 + z := by
        rw [Fintype.sum_bool]
        simp only [Bool.true_eq_false, ite_false, ite_true]
      simp_rw [hbool, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hfalse : ∑ _ : Fin m → Bool, z ^ m = (2 * z) ^ m := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast
      rw [← mul_pow]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    rw [htrue, hfalse]
  refine ⟨hpoly, fun hm => ?_⟩
  exact (sat3PinchFamily_poly_eq_helper m) hpoly hm
where
  sat3PinchFamily_poly_eq_helper (m : Nat) :
      (satViolationPolyC (sat3PinchFamily m) z = (1 + z) ^ m + (2 * z) ^ m) →
      (1 ≤ m → ksatCount (sat3PinchFamily m) = 1) := by
    intro _ hm
    have hsat0 : ∀ σ : Fin (m + 1) → Bool,
        evalKCNF (sat3PinchFamily m) σ = true ↔ σ = fun _ => true := fun σ => by
      have h0eq : σ = (fun _ => true) ↔ σ 0 = true ∧ ∀ i : Fin m, σ ⟨i.1 + 1, by omega⟩ = true := by
        constructor
        · rintro rfl; exact ⟨rfl, fun _ => rfl⟩
        · rintro ⟨h0, hrest⟩
          funext j
          by_cases hj : j.1 = 0
          · have : j = 0 := Fin.ext hj; rw [this, h0]
          · have hlt : j.1 - 1 < m := by omega
            have hj' : j = ⟨(j.1 - 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hj', hrest ⟨j.1 - 1, hlt⟩]
      rw [h0eq]
      unfold evalKCNF sat3PinchFamily
      simp only [List.all_append, List.all_map, Function.comp_def, Bool.and_eq_true,
        List.all_eq_true, List.mem_finRange, true_implies]
      have hA : ∀ (i : Fin m),
          evalKCNFClause (pinchClauseA m i) σ = (σ 0 || σ ⟨i.1 + 1, by omega⟩) := fun i => by
        unfold evalKCNFClause pinchClauseA
        rw [show List.finRange 3 = [0, 1, 2] from rfl]
        simp only [List.any_cons, List.any_nil, Bool.or_false]
        cases σ 0 <;> cases σ ⟨i.1 + 1, by omega⟩ <;> rfl
      have hB : ∀ (i : Fin m),
          evalKCNFClause (pinchClauseB m i) σ = (σ 0 || !σ ⟨i.1 + 1, by omega⟩) := fun i => by
        unfold evalKCNFClause pinchClauseB
        rw [show List.finRange 3 = [0, 1, 2] from rfl]
        simp only [List.any_cons, List.any_nil, Bool.or_false]
        cases σ 0 <;> cases σ ⟨i.1 + 1, by omega⟩ <;> rfl
      have hC : ∀ (i : Fin m),
          evalKCNFClause (pinchClauseC m i) σ = (!σ 0 || σ ⟨i.1 + 1, by omega⟩) := fun i => by
        unfold evalKCNFClause pinchClauseC
        rw [show List.finRange 3 = [0, 1, 2] from rfl]
        simp only [List.any_cons, List.any_nil, Bool.or_false]
        cases σ 0 <;> cases σ ⟨i.1 + 1, by omega⟩ <;> rfl
      constructor
      · rintro ⟨⟨hAs, hBs⟩, hCs⟩
        have h0_true : σ 0 = true := by
          by_contra h0f
          have h0_eq : σ 0 = false := Bool.eq_false_iff.mpr h0f
          have ha0 := hAs ⟨0, hm⟩
          have hb0 := hBs ⟨0, hm⟩
          rw [hA, h0_eq, Bool.false_or] at ha0
          rw [hB, h0_eq, Bool.false_or] at hb0
          simp [ha0] at hb0
        refine ⟨h0_true, fun i => ?_⟩
        have hc := hCs i
        rw [hC, h0_true] at hc
        simpa using hc
      · rintro ⟨h0, hrest⟩
        refine ⟨⟨fun i => ?_, fun i => ?_⟩, fun i => ?_⟩
        · rw [hA, h0]; rfl
        · rw [hB, h0]; rfl
        · rw [hC, h0, hrest i]; rfl
    have hfilt : ksatConfigs (sat3PinchFamily m) =
        ({(fun _ : Fin (m + 1) => true)} : Finset (Fin (m + 1) → Bool)) := by
      ext σ
      simp only [ksatConfigs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact hsat0 σ
    unfold ksatCount
    rw [hfilt, Finset.card_singleton]

/-- Concrete `3`-variable `3`-CNF pinch formula `sat3ComplexPinchCNF := sat3PinchFamily 2`
(`6` distinct clauses on `Fin 3`, unique satisfying assignment `#SAT = 1`, violation polynomial
`1 + 2 z + 5 z^2`). -/
def sat3ComplexPinchCNF : KCNFFormula 3 3 :=
  sat3PinchFamily 2

/-- Computable `List`-backed clause-violation coefficient counter at degree `k` (choice-free,
kernel reducible via `decide`). -/
def satViolationCoeffList {n : Nat} (φ : KCNFFormula n 3) (k : Nat) : Nat :=
  let subsets := (List.finRange n).foldl (fun acc v => acc ++ acc.map (v :: ·)) [[]]
  let exactK := subsets.filter fun S =>
    let vcnt := (φ.filter fun C =>
      !((List.finRange 3).any fun i => S.contains (C i).var == (C i).pos)).length
    decide (vcnt = k)
  exactK.length

/-- Choice-free `decide` witness verifying `sat3ComplexPinchCNF` has exact clause-violation
coefficients `[1, 2, 5, 0]` (`Z(z) = 1 + 2 z + 5 z^2`, `#SAT = 1`). -/
theorem sat3ComplexPinchCNF_decide :
    satViolationCoeffList sat3ComplexPinchCNF 0 = 1 ∧
    satViolationCoeffList sat3ComplexPinchCNF 1 = 2 ∧
    satViolationCoeffList sat3ComplexPinchCNF 2 = 5 ∧
    satViolationCoeffList sat3ComplexPinchCNF 3 = 0 := by
  decide

/-- Complex roots of `sat3ComplexPinchCNF` (`1 + 2 z + 5 z^2`) lie strictly inside the open disk
`‖z‖ < 1 / 2` (`(-1 ± 2i)/5`, `‖z‖ = 1/√5 < 1/2`), directly breaking any Lee–Yang disk `‖z‖ ≥ 1`
even for a tiny satisfiable `3`-SAT formula. -/
theorem sat3ComplexPinchCNF_roots_inside_half_disk :
    (∀ z : ℂ, satViolationPolyC sat3ComplexPinchCNF z = 1 + 2 * z + 5 * z ^ 2) ∧
    (let z₁ : ℂ := (-1 + 2 * Complex.I) / 5
     satViolationPolyC sat3ComplexPinchCNF z₁ = 0 ∧ ‖z₁‖ < (1 / 2 : ℝ)) := by
  have hpoly : ∀ z : ℂ, satViolationPolyC sat3ComplexPinchCNF z = 1 + 2 * z + 5 * z ^ 2 := fun z => by
    unfold sat3ComplexPinchCNF
    rw [(sat3PinchFamily_poly_eq 2 z).1]
    ring
  refine ⟨hpoly, ?_⟩
  let z₁ : ℂ := (-1 + 2 * Complex.I) / 5
  have hz0 : satViolationPolyC sat3ComplexPinchCNF z₁ = 0 := by
    rw [hpoly]
    dsimp only [z₁]
    have hnum : 1 + 2 * ((-1 + 2 * Complex.I) / 5) + 5 * ((-1 + 2 * Complex.I) / 5) ^ 2 =
        (4 / 5 : ℂ) * (1 + Complex.I ^ 2) := by ring
    rw [hnum, Complex.I_sq]
    norm_num
  have hnorm : ‖z₁‖ < (1 / 2 : ℝ) := by
    have hns : Complex.normSq z₁ = 1 / 5 := by
      dsimp only [z₁]
      simp only [Complex.normSq_div, Complex.normSq_ofNat]
      have hnum : Complex.normSq (-1 + 2 * Complex.I) = 5 := by
        simp [Complex.normSq_apply]
        norm_num
      rw [hnum]
      norm_num
    have hsq : ‖z₁‖ ^ 2 < (1 / 2 : ℝ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, hns]
      norm_num
    nlinarith [norm_nonneg z₁]
  exact ⟨hz0, hnorm⟩

/-- **Asymptotic `3-SAT` Zero-Pinch Sharpness (`sat3PinchFamily_zero_pinch`):**
For every `m ≥ 1`, the satisfiable `3`-CNF formula `sat3PinchFamily m` (`#SAT = 1`, `3 m` distinct
clauses on `m + 1` variables) admits an explicit complex root `z_m` of `satViolationPolyC` with
`‖z_m - 1‖ ≤ 2 π / m → 0`. Hence **no** uniform positive complex disk around `1` (or open strip
around `[0, 1]`) is zero-free across satisfiable `3`-SAT, blocking Lee–Yang/Barvinok `FPTAS`
extensions to `#SAT` or `CAPP`. -/
theorem sat3PinchFamily_zero_pinch :
    (∀ m : Nat, 1 ≤ m → ∃ z : ℂ,
      ksatCount (sat3PinchFamily m) = 1 ∧
      satViolationPolyC (sat3PinchFamily m) z = 0 ∧
      ‖z - 1‖ ≤ 2 * Real.pi / (m : ℝ)) ∧
    (∀ R : ℝ, 0 < R → ∃ (m : Nat) (z : ℂ),
      1 ≤ m ∧ ksatCount (sat3PinchFamily m) = 1 ∧
      ‖z - 1‖ < R ∧ satViolationPolyC (sat3PinchFamily m) z = 0) := by
  have hmem : ∀ m : Nat, 1 ≤ m → ∃ z : ℂ,
      ksatCount (sat3PinchFamily m) = 1 ∧
      satViolationPolyC (sat3PinchFamily m) z = 0 ∧
      ‖z - 1‖ ≤ 2 * Real.pi / (m : ℝ) := by
    intro m hm
    let θ : ℝ := Real.pi / (m : ℝ)
    let ω : ℂ := Complex.exp (Complex.I * (θ : ℂ))
    let z : ℂ := ω / (2 - ω)
    have hω_norm : ‖ω‖ = 1 := by
      dsimp only [ω]
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    have hden_ge : 1 ≤ ‖(2 : ℂ) - ω‖ := by
      have h1 := norm_sub_norm_le (2 : ℂ) ω
      have h2n : ‖(2 : ℂ)‖ = 2 := by norm_num
      linarith
    have hden_ne : (2 : ℂ) - ω ≠ 0 := by
      intro hz0
      rw [hz0, norm_zero] at hden_ge
      linarith
    refine ⟨z, (sat3PinchFamily_poly_eq m z).2 hm, ?_, ?_⟩
    · rw [(sat3PinchFamily_poly_eq m z).1]
      have h1z : 1 + z = 2 / (2 - ω) := by
        dsimp only [z]; field_simp [hden_ne]; ring
      have h2z : 2 * z = (2 / (2 - ω)) * ω := by
        dsimp only [z]; field_simp [hden_ne]
      rw [h1z, h2z, mul_pow, ← mul_one_add]
      have hω_pow : ω ^ m = -1 := by
        dsimp only [ω]
        rw [← Complex.exp_nat_mul]
        have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have harg : (m : ℂ) * (Complex.I * (θ : ℂ)) = Real.pi * Complex.I := by
          dsimp only [θ]
          push_cast
          field_simp [hm_ne]
        rw [harg]
        exact Complex.exp_pi_mul_I
      rw [hω_pow]
      ring
    · have hz1 : z - 1 = 2 * (ω - 1) / (2 - ω) := by
        dsimp only [z]; field_simp [hden_ne]; ring
      have hω1 : ‖ω - 1‖ ≤ θ := by
        have hθ_nn : 0 ≤ θ := by dsimp only [θ]; positivity
        have hhalf_nn : 0 ≤ θ / 2 := by linarith
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have hhalf_le_pi : θ / 2 ≤ Real.pi := by
          dsimp only [θ]
          have h1 : Real.pi / (m : ℝ) ≤ Real.pi := div_le_self (le_of_lt Real.pi_pos) hm1
          linarith
        have hsin_nn : 0 ≤ Real.sin (θ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi hhalf_nn hhalf_le_pi
        have hsin_le : Real.sin (θ / 2) ≤ θ / 2 := Real.sin_le hhalf_nn
        have hcos2 : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
          have hc := Real.cos_two_mul (θ / 2)
          have h2h : 2 * (θ / 2) = θ := by ring
          rw [h2h] at hc
          have hcs := Real.cos_sq_add_sin_sq (θ / 2)
          linarith
        have hns : Complex.normSq (ω - 1) = 4 * Real.sin (θ / 2) ^ 2 := by
          dsimp only [ω]
          rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I]
          simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
            Complex.add_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re,
            Complex.sin_ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
            Complex.one_re, Complex.one_im]
          have hcs := Real.cos_sq_add_sin_sq θ
          nlinarith
        have hsq_le : ‖ω - 1‖ ^ 2 ≤ θ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, hns]
          have hsin_sq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 :=
            pow_le_pow_left₀ hsin_nn hsin_le 2
          linarith
        nlinarith [norm_nonneg (ω - 1)]
      rw [hz1, norm_div, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
      have hdiv_le : 2 * ‖ω - 1‖ / ‖(2 : ℂ) - ω‖ ≤ 2 * ‖ω - 1‖ :=
        div_le_self (mul_nonneg (by norm_num) (norm_nonneg _)) hden_ge
      have h2θ : 2 * θ = 2 * Real.pi / (m : ℝ) := by dsimp only [θ]; ring
      linarith
  refine ⟨hmem, fun R hR => ?_⟩
  let m : Nat := Nat.ceil (2 * Real.pi / R) + 1
  have hm1 : 1 ≤ m := by omega
  obtain ⟨z, hc, hz0, hbd⟩ := hmem m hm1
  have hm_gt : 2 * Real.pi / R < (m : ℝ) := by
    have := Nat.le_ceil (2 * Real.pi / R)
    dsimp only [m]
    push_cast
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hltR : 2 * Real.pi / (m : ℝ) < R := by
    rw [div_lt_iff₀ hm_pos]
    have hmul := (div_lt_iff₀ hR).mp hm_gt
    linarith
  exact ⟨m, z, hm1, hc, lt_of_le_of_lt hbd hltR, hz0⟩

end GoldbergGuoAndThreeSATPinch

end PNP.LeeYangIsingZeroAccumulationHardness
