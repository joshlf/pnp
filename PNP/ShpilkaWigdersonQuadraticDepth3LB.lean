/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ShpilkaWigdersonDepth3CircuitCore
import PNP.SWPartialDerivativeLinearRankCore
import PNP.NisanWigdersonESymDepth3LB
import PNP.NisanWigdersonDetPermDepth3LB

/-!
# Shpilka–Wigderson Quadratic Unrestricted Depth-3 Lower Bounds

This module establishes the main unconditional lower bounds of Shpilka & Wigderson
(*Comput. Complex.* 10(1):1–27, 2001, `doi:10.1007/pl00001609`; *CCC* 1999,
`doi:10.1109/ccc.1999.766267`) for **unrestricted non-homogeneous** depth-3 (`ΣΠΣ`) arithmetic
circuits over every characteristic-zero field `[Field F] [CharZero F]`:

1. **Unrestricted `Ω(d (n - d))` and `Ω(n²)` Lower Bounds for `ESym^d_n` (`Section 1`):**
   - `sw_esym_unrestricted_depth3_lb`: For every `2 ≤ d < n` and every unrestricted `ΣΠΣ` circuit
     `C : SigmaPiSigma F n` computing `esym F n d` over `[Field F] [CharZero F]`,
     `d * (n - d) ≤ 128 * sigmaPiSigmaBottomProdWires C` (and `≤ 128 * sigmaPiSigmaTotalSize C`).
     The proof combines the high-degree affine-projection `Q(y)` partial-derivative lower bound
     (`sw_esym_affine_pdDimEq_lb`, covering `n / 4 ≤ d < n`) with the low-degree Hessian-rank
     vanishing obstruction (`sw_esym_homog_vanish_codim_lb`, covering `2 ≤ d ≤ n / 4`) via Euler's
     homogeneous partial-derivative vanishing criterion (`eq_zero_of_isHomogeneous_pdDimEq_zero`).
   - `sw_esym_half_quadratic_depth3_lb`: At `d = n / 2` (`n ≥ 4`), every unrestricted `ΣΠΣ` circuit
     satisfies `n ^ 2 ≤ 640 * sigmaPiSigmaBottomProdWires C`.
   - `esym_half_depth3_tight_theta_n_sq` & `sw_homog_exp_vs_nonhomog_theta_n_sq`: Combines this
     unconditional `Ω(n²)` lower bound with Ben-Or's `O(n²)` construction
     (`benOr_esym_complete_ub_charZero`) to give a tight `Θ(n²)` characterization and an
     unconditional `2^{Ω(n)}` vs `Θ(n²)` homogeneous-vs-non-homogeneous depth-3 separation.

2. **Bounded-Bottom-Fan-In `Det_n` and `Perm_n` Depth-3 Lower Bounds (`Section 2`):**
   - `HasBottomFanInBound b C`: Every bottom linear form in `C` depends on at most `b` variables.
   - `sw_eliminate_bounded_forms`: Eliminates high-fan-in gates while maintaining sparse support
     `S.card ≤ (n₀ - m) * b` and zero-spill outside `S`.
   - `blockIdentity_weightedPermPoly`: Embeds an `(n - 2 |B₀|) × (n - 2 |B₀|)` free submatrix via
     two complementary `|B₀| × |B₀|` identity blocks so that for *every* matrix on `B₀ × B₀`,
     `permPoly` restricts to `permPoly F u` and `detPoly` restricts to `± detPoly F u`, preserving
     `pdDimEq F k = Nat.choose u k ^ 2` over **every** `[Field F]` (arbitrary characteristic).
   - `detPoly_bounded_bottom_depth3_lb`, `permPoly_bounded_bottom_depth3_lb`: Proves that every
     `b`-bounded-bottom-fan-in `ΣΠΣ` circuit over any `[Field F]` computing `detPoly F n` or
     `permPoly F n` (`n ≥ 24, b ≥ 1`) satisfies either `2 ^ (n / 12) ≤ C.size` or
     `n ^ 3 ≤ 1200 * b * (Nat.log 2 (C.size + 1) + 1) ^ 2 * sigmaPiSigmaBottomProdWires C`,
     yielding the unified `Ω(n³ / (b (log S)²))` total-size bound (`detPoly_bounded_bottom_totalSize_lb`,
     `permPoly_bounded_bottom_totalSize_lb`).
-/

namespace PNP.ShpilkaWigdersonQuadraticDepth3LB

open scoped BigOperators
open PNP.AlgebraicNaturalProofsCore
open PNP.Depth3HomogeneousCircuitAndPDCore
open PNP.MultilinearFormulaAndLogProdCore
open PNP.NisanWigdersonESymDepth3LB
open PNP.NisanWigdersonDetPermDepth3LB
open PNP.ShpilkaWigdersonDepth3CircuitCore
open PNP.SWPartialDerivativeLinearRankCore

/-! ## Section 1: Unrestricted `Ω(d (n - d))` and `Θ(n²)` Bounds for `ESym^d_n` -/

/- A `LinearForm F n` has `totalDegree ≤ 1`. -/
private theorem totalDegree_linearForm_le_one {F : Type} [CommSemiring F] {n : Nat}
    (L : LinearForm F n) : L.toMvPoly.totalDegree ≤ 1 := by
  unfold LinearForm.toMvPoly
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · exact (MvPolynomial.totalDegree_C L.const).le.trans (by omega)
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hC := (MvPolynomial.totalDegree_C (σ := Fin n) (L.coeffs i)).le
    have hX : (MvPolynomial.X i : MvPolynomial (Fin n) F).totalDegree ≤ 1 := by
      rcases subsingleton_or_nontrivial F with _ | _
      · simp [Subsingleton.elim (MvPolynomial.X i : MvPolynomial (Fin n) F) 0]
      · exact (MvPolynomial.totalDegree_X (R := F) i).le
    omega

/- Product of linear forms has `totalDegree ≤ factors.length`. -/
private theorem totalDegree_depth3ProdGate_le {F : Type} [CommSemiring F] {n : Nat}
    (G : Depth3ProdGate F n) : G.toMvPoly.totalDegree ≤ G.factors.length := by
  unfold Depth3ProdGate.toMvPoly
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hC : (MvPolynomial.C G.coeff : MvPolynomial (Fin n) F).totalDegree = 0 :=
    MvPolynomial.totalDegree_C G.coeff
  rw [hC, zero_add]
  have hprod : ∀ fs : List (LinearForm F n),
      (fs.map LinearForm.toMvPoly).prod.totalDegree ≤ fs.length := by
    intro fs
    induction fs with
    | nil => simp
    | cons L tl ih =>
        simp only [List.map_cons, List.prod_cons, List.length_cons]
        exact ((MvPolynomial.totalDegree_mul _ _).trans
          (Nat.add_le_add (totalDegree_linearForm_le_one L) ih)).trans (by omega)
  exact hprod G.factors

/-- Every `SigmaPiSigma F n` circuit satisfies
`C.toMvPoly.totalDegree ≤ sigmaPiSigmaBottomProdWires C`. -/
theorem depth3SPS_totalDegree_le_bottomWires {F : Type} [CommSemiring F] {n : Nat}
    (C : SigmaPiSigma F n) : C.toMvPoly.totalDegree ≤ sigmaPiSigmaBottomProdWires C := by
  unfold Depth3SPS.toMvPoly sigmaPiSigmaBottomProdWires
  induction C.gates with
  | nil => simp
  | cons G tl ih =>
      simp only [List.map_cons, List.sum_cons]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · exact (totalDegree_depth3ProdGate_le G).trans (Nat.le_add_right _ _)
      · exact ih.trans (Nat.le_add_left _ _)

/- Commuting `MvPolynomial.pderiv i` past `tuplePDeriv u`. -/
private theorem tuplePDeriv_pderiv_comm {F : Type} [CommSemiring F] {m : Nat} (i : Fin m) :
    ∀ {k : Nat} (u : Fin k → Fin m) (Q : MvPolynomial (Fin m) F),
      MvPolynomial.pderiv i (tuplePDeriv u Q) = tuplePDeriv u (MvPolynomial.pderiv i Q)
  | 0, _, Q => rfl
  | _ + 1, u, Q => by
      rw [tuplePDeriv_succ, tuplePDeriv_succ, pderiv_comm]
      exact congrArg (MvPolynomial.pderiv (u 0))
        (tuplePDeriv_pderiv_comm i (fun j => u j.succ) Q)

/- Peeling `Fin.cons i u` via `tuplePDeriv_pderiv_comm`. -/
private theorem tuplePDeriv_cons {F : Type} [CommSemiring F] {m d : Nat}
    (i : Fin m) (u : Fin d → Fin m) (P : MvPolynomial (Fin m) F) :
    tuplePDeriv (Fin.cons i u) P = tuplePDeriv u (MvPolynomial.pderiv i P) := by
  rw [tuplePDeriv_succ]
  have h0 : Fin.cons (α := fun _ => Fin m) i u 0 = i := rfl
  have htail : (fun j : Fin d => Fin.cons (α := fun _ => Fin m) i u j.succ) = u := by
    funext j
    simp only [Fin.cons_succ]
  change MvPolynomial.pderiv (Fin.cons (α := fun _ => Fin m) i u 0)
    (tuplePDeriv (fun j : Fin d => Fin.cons (α := fun _ => Fin m) i u j.succ) P) =
    tuplePDeriv u (MvPolynomial.pderiv i P)
  rw [h0, htail, tuplePDeriv_pderiv_comm]

/- Over `[Field F] [CharZero F]`, a homogeneous degree-`d` polynomial with zero `d`-th partial
derivative space is identically `0`. -/
private theorem eq_zero_of_isHomogeneous_pdDimEq_zero {F : Type} [Field F] [CharZero F] {m : Nat} :
    ∀ {d : Nat} (P : MvPolynomial (Fin m) F),
      P.IsHomogeneous d → pdDimEq F d P = 0 → P = 0
  | 0, P, _, hpd => by
      have := pdSpaceEq_finite F 0 P
      have hbot : pdSpaceEq F 0 P = ⊥ := Submodule.finrank_eq_zero.mp hpd
      have hmem : tuplePDeriv (Fin.elim0 : Fin 0 → Fin m) P ∈ pdSpaceEq F 0 P :=
        tuplePDeriv_mem_pdSpaceEq Fin.elim0 P
      rw [hbot, Submodule.mem_bot] at hmem
      exact hmem
  | d + 1, P, hhom, hpd => by
      have := pdSpaceEq_finite F (d + 1) P
      have hbot : pdSpaceEq F (d + 1) P = ⊥ := Submodule.finrank_eq_zero.mp hpd
      have hpderiv_zero : ∀ i : Fin m, MvPolynomial.pderiv i P = 0 := by
        intro i
        refine eq_zero_of_isHomogeneous_pdDimEq_zero (d := d) (MvPolynomial.pderiv i P) ?_ ?_
        · intro μ hμ
          rw [MvPolynomial.coeff_pderiv] at hμ
          have hP_ne : P.coeff (μ + Finsupp.single i (1 : Nat)) ≠ 0 := by
            intro h0
            apply hμ
            rw [h0, zero_mul]
          have hdeg := hhom hP_ne
          rw [map_add, Finsupp.weight_apply, Finsupp.weight_apply,
            Finsupp.sum_single_index (by simp)] at hdeg
          simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg
          rw [Finsupp.weight_apply]
          simp only [Pi.one_apply, smul_eq_mul, mul_one]
          omega
        · have := pdSpaceEq_finite F d (MvPolynomial.pderiv i P)
          rw [pdDimEq, Submodule.finrank_eq_zero, pdSpaceEq, Submodule.span_eq_bot]
          rintro _ ⟨u, rfl⟩
          have hmem : tuplePDeriv (Fin.cons i u) P ∈ pdSpaceEq F (d + 1) P :=
            tuplePDeriv_mem_pdSpaceEq (Fin.cons i u) P
          rw [hbot, Submodule.mem_bot] at hmem
          have hcons := tuplePDeriv_cons i u P
          dsimp only
          rw [← hcons, hmem]
      by_contra hPne
      have hsupp : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hPne
      obtain ⟨μ, hμ⟩ := hsupp
      have hμ_ne : P.coeff μ ≠ 0 := MvPolynomial.mem_support_iff.mp hμ
      have hwt : Finsupp.weight (1 : Fin m → Nat) μ = d + 1 := hhom hμ_ne
      have hex_i : ∃ i : Fin m, 0 < μ i := by
        by_contra hnot
        push Not at hnot
        have hμ0 : ∀ i, μ i = 0 := fun i => Nat.eq_zero_of_le_zero (hnot i)
        have hwt0 : Finsupp.weight (1 : Fin m → Nat) μ = 0 := by
          rw [Finsupp.weight_apply, Finsupp.sum]
          refine Finset.sum_eq_zero fun i _ => by simp [hμ0 i]
        omega
      obtain ⟨i, hi⟩ := hex_i
      let ν : Fin m →₀ Nat := μ - Finsupp.single i (1 : Nat)
      have hadd : ν + Finsupp.single i (1 : Nat) = μ := by
        ext j
        by_cases hj : j = i
        · subst hj; simp [ν, Finsupp.tsub_apply, Finsupp.add_apply]; omega
        · simp [ν, Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne hj]
      have hpd_coeff := congrArg (fun q : MvPolynomial (Fin m) F => q.coeff ν) (hpderiv_zero i)
      rw [MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero, hadd] at hpd_coeff
      have hcast : ((ν i : F) + 1) ≠ 0 := by
        have : ((ν i : F) + 1) = ((ν i + 1 : Nat) : F) := by push_cast; ring
        rw [this]
        exact Nat.cast_ne_zero.mpr (by omega)
      exact mul_ne_zero hμ_ne hcast hpd_coeff

/-- **High-Degree `ESym^d_n` `ΣΠΣ` Lower Bound (`n / 4 ≤ d < n`, `4 ≤ d`):**
Over every `[Field F] [CharZero F]`, every `C : SigmaPiSigma F n` computing `esym F n d`
satisfies `(min (n - d) (d / 4) + 1) * (d / 4) ≤ sigmaPiSigmaBottomProdWires C`, and hence
`d * (n - d) ≤ 128 * sigmaPiSigmaBottomProdWires C` whenever `n ≤ 4 * d + 3`. -/
theorem sw_esym_high_deg_depth3_lb {F : Type} [Field F] [CharZero F] [DecidableEq F]
    {n d : Nat} (hd4 : 4 ≤ d) (hdn : d < n) (hn4d : n ≤ 4 * d + 3)
    (C : SigmaPiSigma F n) (hC : C.toMvPoly = esym F n d) :
    (min (n - d) (d / 4) + 1) * (d / 4) ≤ sigmaPiSigmaBottomProdWires C ∧
    d * (n - d) ≤ 128 * sigmaPiSigmaBottomProdWires C := by
  let t : Nat := d / 4
  have ht : 1 ≤ t := by omega
  obtain ⟨m, freeIdx, φ, hmn, hW, hfree, _, hpd_zero⟩ :=
    sw_circuit_partition_after_elim ht C
  have hzero : pdDimEq F t (substLinearForm φ (esym F n d)) = 0 := by
    rw [← hC]
    exact hpd_zero t ht le_rfl
  have hcodim : min (n - d) (d / 4) + 1 ≤ n - m := by
    by_contra hnot
    have hle : n - m ≤ min (n - d) (d / 4) := by omega
    have hle1 : n - m ≤ n - d := hle.trans (min_le_left _ _)
    have hle2 : n - m ≤ d / 4 := hle.trans (min_le_right _ _)
    have hkd : 2 * t + 2 * (n - m) ≤ d := by omega
    have haff := sw_esym_affine_pdDimEq_lb freeIdx φ hfree hle1 hkd hdn.le
    rw [hzero] at haff
    have ht_le : t ≤ n - 2 * (n - m) := by omega
    have hpos : 0 < Nat.choose (n - 2 * (n - m)) t := Nat.choose_pos ht_le
    omega
  have hlb1 : (min (n - d) (d / 4) + 1) * (d / 4) ≤ sigmaPiSigmaBottomProdWires C :=
    (Nat.mul_le_mul_right t hcodim).trans hW
  have hlb2 : d * (n - d) ≤ 128 * sigmaPiSigmaBottomProdWires C := by
    by_cases hcmp : n - d ≤ d / 4
    · have hmin : min (n - d) (d / 4) = n - d := min_eq_left hcmp
      rw [hmin] at hlb1
      have hd_le : d ≤ 8 * (d / 4) := by omega
      calc d * (n - d)
          ≤ (8 * (d / 4)) * (n - d + 1) := Nat.mul_le_mul hd_le (Nat.le_succ _)
        _ = 8 * ((n - d + 1) * (d / 4)) := by ring
        _ ≤ 128 * sigmaPiSigmaBottomProdWires C := by omega
    · have hmin : min (n - d) (d / 4) = d / 4 := min_eq_right (by omega)
      rw [hmin] at hlb1
      by_cases hd8 : d < 8
      · have hnd_le : n - d ≤ 24 := by omega
        have h1 : d * (n - d) ≤ 7 * 24 := Nat.mul_le_mul (by omega) hnd_le
        have h2 : 2 ≤ (d / 4 + 1) * (d / 4) := by
          have : d / 4 = 1 := by omega
          rw [this]
        omega
      · have hd_le : d ≤ 6 * (d / 4) := by omega
        have hnd_le : n - d ≤ 20 * (d / 4) := by omega
        have hmul : d * (n - d) ≤ 120 * ((d / 4 + 1) * (d / 4)) := by
          calc d * (n - d)
              ≤ (6 * (d / 4)) * (20 * (d / 4)) := Nat.mul_le_mul hd_le hnd_le
            _ = 120 * ((d / 4) * (d / 4)) := by ring
            _ ≤ 120 * ((d / 4 + 1) * (d / 4)) :=
                Nat.mul_le_mul_left 120 (Nat.mul_le_mul_right _ (Nat.le_succ _))
        omega
  exact ⟨hlb1, hlb2⟩

/-- **Low-Degree `ESym^d_n` `ΣΠΣ` Lower Bound (`2 ≤ d`, `4 * d ≤ n`):**
Over every `[Field F] [CharZero F]`, every `C : SigmaPiSigma F n` computing `esym F n d`
satisfies `d * (n - d) ≤ 6 * sigmaPiSigmaBottomProdWires C`. -/
theorem sw_esym_low_deg_depth3_lb {F : Type} [Field F] [CharZero F] [DecidableEq F]
    {n d : Nat} (hd2 : 2 ≤ d) (h4dn : 4 * d ≤ n)
    (C : SigmaPiSigma F n) (hC : C.toMvPoly = esym F n d) :
    d * (n - d) ≤ 6 * sigmaPiSigmaBottomProdWires C := by
  have ht : 1 ≤ d := by omega
  obtain ⟨m, freeIdx, φ, hmn, hW, hfree, _, hpd_zero⟩ :=
    sw_circuit_partition_after_elim ht C
  have hpd_hom_zero : pdDimEq F d (substLinearForm (linearFormHomogPart φ) (esym F n d)) = 0 := by
    have hle := pdDimEq_homogeneousComponent_le (F := F) (d := d) (k := d) le_rfl
      (substLinearForm φ (esym F n d))
    rw [homogeneousComponent_subst_esym] at hle
    have hz : pdDimEq F d (substLinearForm φ (esym F n d)) = 0 := by
      rw [← hC]
      exact hpd_zero d ht le_rfl
    omega
  have hhom_deg : (substLinearForm (linearFormHomogPart φ) (esym F n d)).IsHomogeneous d := by
    rw [← homogeneousComponent_subst_esym]
    exact MvPolynomial.homogeneousComponent_isHomogeneous d _
  have hvanish : substLinearForm (linearFormHomogPart φ) (esym F n d) = 0 :=
    eq_zero_of_isHomogeneous_pdDimEq_zero _ hhom_deg hpd_hom_zero
  have hcodim := sw_esym_homog_vanish_codim_lb hd2 (by omega) freeIdx φ hfree hvanish
  have h3nm : n - 2 * d + 3 ≤ 3 * (n - m) := by omega
  have hmul : d * (n - 2 * d + 3) ≤ 3 * sigmaPiSigmaBottomProdWires C := by
    calc d * (n - 2 * d + 3)
        ≤ d * (3 * (n - m)) := Nat.mul_le_mul_left d h3nm
      _ = 3 * ((n - m) * d) := by ring
      _ ≤ 3 * sigmaPiSigmaBottomProdWires C := Nat.mul_le_mul_left 3 hW
  have hnd : n - d ≤ 2 * (n - 2 * d + 3) := by omega
  calc d * (n - d)
      ≤ d * (2 * (n - 2 * d + 3)) := Nat.mul_le_mul_left d hnd
    _ = 2 * (d * (n - 2 * d + 3)) := by ring
    _ ≤ 2 * (3 * sigmaPiSigmaBottomProdWires C) := Nat.mul_le_mul_left 2 hmul
    _ = 6 * sigmaPiSigmaBottomProdWires C := by ring

/-- **Main Unrestricted Shpilka–Wigderson Depth-3 Lower Bound (`sw_esym_unrestricted_depth3_lb`):**
Over every characteristic-zero field `[Field F] [CharZero F]`, every `2 ≤ d < n`, and every
unrestricted non-homogeneous `ΣΠΣ` circuit `C : SigmaPiSigma F n` computing `esym F n d`:
`d * (n - d) ≤ 128 * sigmaPiSigmaBottomProdWires C` (and `≤ 128 * sigmaPiSigmaTotalSize C`). -/
theorem sw_esym_unrestricted_depth3_lb {F : Type} [Field F] [CharZero F] [DecidableEq F]
    {n d : Nat} (hd2 : 2 ≤ d) (hdn : d < n)
    (C : SigmaPiSigma F n) (hC : C.toMvPoly = esym F n d) :
    d * (n - d) ≤ 128 * sigmaPiSigmaBottomProdWires C ∧
    d * (n - d) ≤ 128 * sigmaPiSigmaTotalSize C := by
  have hW : d * (n - d) ≤ 128 * sigmaPiSigmaBottomProdWires C := by
    by_cases h4dn : 4 * d ≤ n
    · exact (sw_esym_low_deg_depth3_lb hd2 h4dn C hC).trans (by omega)
    · by_cases hd4 : 4 ≤ d
      · exact (sw_esym_high_deg_depth3_lb hd4 hdn (by omega) C hC).2
      · have hdeg := depth3SPS_totalDegree_le_bottomWires C
        rw [hC, esym_totalDegree_eq F hdn.le] at hdeg
        have hsmall : d * (n - d) ≤ 24 := by
          have : d ≤ 3 := by omega
          have : n - d ≤ 8 := by omega
          nlinarith
        omega
  exact ⟨hW, hW.trans (Nat.mul_le_mul_left 128 (sigmaPiSigmaBottomProdWires_le_totalSize C))⟩

/-- **Unconditional `Ω(n²)` Unrestricted Depth-3 Lower Bound for `ESym^{⌊n/2⌋}_n`:**
Over every `[Field F] [CharZero F]` and `n ≥ 4`, every unrestricted `ΣΠΣ` circuit
`C : SigmaPiSigma F n` computing `esym F n (n / 2)` satisfies
`n ^ 2 ≤ 640 * sigmaPiSigmaBottomProdWires C` and `n ^ 2 ≤ 640 * sigmaPiSigmaTotalSize C`. -/
theorem sw_esym_half_quadratic_depth3_lb {F : Type} [Field F] [CharZero F] [DecidableEq F]
    {n : Nat} (hn : 4 ≤ n) (C : SigmaPiSigma F n) (hC : C.toMvPoly = esym F n (n / 2)) :
    n ^ 2 ≤ 640 * sigmaPiSigmaBottomProdWires C ∧
    n ^ 2 ≤ 640 * sigmaPiSigmaTotalSize C := by
  have hd2 : 2 ≤ n / 2 := by omega
  have hdn : n / 2 < n := by omega
  obtain ⟨hW, hS⟩ := sw_esym_unrestricted_depth3_lb hd2 hdn C hC
  have hsq : n ^ 2 ≤ 5 * ((n / 2) * (n - n / 2)) := by
    have hrem : n - n / 2 = (n + 1) / 2 := by omega
    rw [hrem]
    by_cases hpar : n % 2 = 0
    · have h1 : n / 2 * ((n + 1) / 2) = (n / 2) ^ 2 := by
        have : (n + 1) / 2 = n / 2 := by omega
        rw [this]; ring
      have h2 : 4 * (n / 2) ^ 2 = n ^ 2 := by
        have heq : 2 * (n / 2) = n := by omega
        calc 4 * (n / 2) ^ 2 = (2 * (n / 2)) ^ 2 := by ring
          _ = n ^ 2 := by rw [heq]
      omega
    · set q := n / 2
      have hq : 2 ≤ q := hd2
      have h1 : n / 2 * ((n + 1) / 2) = q * (q + 1) := by
        have : (n + 1) / 2 = q + 1 := by omega
        rw [this]
      have h2 : n = 2 * q + 1 := by omega
      rw [h1, h2]
      nlinarith
  exact ⟨hsq.trans (by omega), hsq.trans (by omega)⟩

/-- **Tight `Θ(n²)` Characterization of `ESym^{⌊n/2⌋}_n` in Unrestricted `ΣΠΣ` Circuits:**
Combines `sw_esym_half_quadratic_depth3_lb` (`Ω(n²)`) with Ben-Or's construction
(`benOr_esym_complete_ub_charZero`, `O(n²)`) over every `[Field F] [CharZero F]`. -/
theorem esym_half_depth3_tight_theta_n_sq (F : Type) [Field F] [CharZero F] [DecidableEq F] :
    (∀ {n : Nat}, 4 ≤ n → ∀ C : SigmaPiSigma F n, C.toMvPoly = esym F n (n / 2) →
      n ^ 2 ≤ 640 * sigmaPiSigmaBottomProdWires C ∧
      n ^ 2 ≤ 640 * sigmaPiSigmaTotalSize C) ∧
    (∀ n : Nat, ∃ C : SigmaPiSigma F n,
      C.toMvPoly = esym F n (n / 2) ∧
      C.size = n + 1 ∧
      sigmaPiSigmaBottomProdWires C ≤ 3 * n * (n + 1) ∧
      sigmaPiSigmaTotalSize C ≤ (n + 1) * (3 * n + 1) ∧
      sigmaPiSigmaGateCount C = (n + 1) ^ 2 + 1) := by
  refine ⟨fun hn C hC => sw_esym_half_quadratic_depth3_lb hn C hC, fun n => ?_⟩
  obtain ⟨C, h1, h2, h3, h4, h5, _, _⟩ := benOr_esym_complete_ub_charZero F n (n / 2)
  refine ⟨C, h1, h2, ?_, ?_, h5⟩
  · rw [h3, mul_assoc]
    exact Nat.le_mul_of_pos_left _ (by omega)
  · rw [h4, pow_two]
    exact Nat.mul_le_mul_left (n + 1) (by omega)

/-- **Exponential Homogeneous vs. Tight `Θ(n²)` Non-Homogeneous Depth-3 Separation:**
Over every `[Field F] [CharZero F]`:
1. Homogeneous `ΣΠΣ` circuits computing `esym F (2 * d) d` require `2 ^ (d / 2 - 1)` top fan-in
   and exceed every polynomial `c * (2 * d + 1) ^ p` for large `d`.
2. Non-homogeneous `ΣΠΣ` circuits computing `esym F (2 * d) d` have tight `Θ(d²)` complexity:
   Ben-Or achieves `(2 * d + 1)` top fan-in and `≤ (2 * d + 1) * (6 * d + 1)` total size, while
   every unrestricted `ΣΠΣ` circuit requires `(2 * d) ^ 2 ≤ 640 * W(C)`. -/
theorem sw_homog_exp_vs_nonhomog_theta_n_sq (F : Type) [Field F] [CharZero F] [DecidableEq F] :
    (∀ d : Nat, 2 ≤ d →
      (∃ C : SigmaPiSigma F (2 * d),
        C.toMvPoly = esym F (2 * d) d ∧
        C.size = 2 * d + 1 ∧
        sigmaPiSigmaTotalSize C ≤ (2 * d + 1) * (6 * d + 1)) ∧
      (∀ C : SigmaPiSigma F (2 * d), C.toMvPoly = esym F (2 * d) d →
        (2 * d) ^ 2 ≤ 640 * sigmaPiSigmaBottomProdWires C) ∧
      (∀ H : HomogSigmaPiSigma F (2 * d) d, H.eval = esym F (2 * d) d →
        2 ^ (d / 2 - 1) ≤ H.size)) ∧
    (∀ c p : Nat, ∃ d₀ : Nat, ∀ d ≥ d₀,
      ∀ H : HomogSigmaPiSigma F (2 * d) d, H.eval = esym F (2 * d) d →
        c * (2 * d + 1) ^ p < H.size) := by
  obtain ⟨hsep, hasym⟩ := homog_vs_nonhomog_depth3_exp_sep F
  refine ⟨fun d hd => ?_, hasym⟩
  obtain ⟨⟨C, hC1, hC2, _, hC5⟩, hNW⟩ := hsep d hd
  refine ⟨⟨C, hC1, hC2, (sigmaPiSigmaTotalSize_le_sparseWireSize C).trans hC5⟩,
    fun C' hC' => ?_, fun H hH => (hNW H hH).2⟩
  have hlb := (sw_esym_half_quadratic_depth3_lb (n := 2 * d) (by omega) C' (by
    simpa [Nat.mul_div_right d (by omega : 0 < 2)] using hC')).1
  exact hlb

/-! ## Section 2: Bounded-Bottom-Fan-In `Det_n` and `Perm_n` Depth-3 Lower Bounds -/

/-- Bottom fan-in bound `HasBottomFanInBound b C`: every bottom linear form `L` in every product
gate `G` of `C` depends on at most `b` input variables (`L.coeffs i ≠ 0`). -/
def HasBottomFanInBound {F : Type} [Zero F] [DecidableEq F] {n : Nat}
    (b : Nat) (C : SigmaPiSigma F n) : Prop :=
  ∀ G ∈ C.gates, ∀ L ∈ G.factors,
    (Finset.univ.filter fun i : Fin n => L.coeffs i ≠ 0).card ≤ b

/- Iterative gate elimination preserving an explicit sparse eliminated-variable support `S` of size
at most `(n₀ - m) * b` whenever every factor in `gs` has support cardinality at most `b`. -/
private theorem sw_eliminate_bounded_forms {F : Type} [Field F] [DecidableEq F] {n₀ b : Nat} :
    ∀ gs : List (Depth3ProdGate F n₀),
      (∀ G ∈ gs, ∀ L ∈ G.factors, (Finset.univ.filter fun i : Fin n₀ => L.coeffs i ≠ 0).card ≤ b) →
      ∃ (m : Nat) (freeIdx : Fin m ↪ Fin n₀) (φ : Fin n₀ → LinearForm F m)
        (S : Finset (Fin n₀)),
        m ≤ n₀ ∧
        n₀ - gs.length ≤ m ∧
        S.card ≤ (n₀ - m) * b ∧
        (∀ i : Fin n₀, i ∉ Set.range freeIdx → i ∈ S) ∧
        (∀ i : Fin n₀, ∀ j : Fin m, freeIdx j ∉ S → (φ i).coeffs j ≠ 0 → i = freeIdx j) ∧
        (∀ j : Fin m, φ (freeIdx j) = varLinearForm F j) ∧
        (∀ G ∈ gs, (substInProdGate φ G).toMvPoly = 0 ∨
          ∀ L ∈ (substInProdGate φ G).factors, linearFormIsConst L)
  | [], _ =>
      ⟨n₀, Function.Embedding.refl (Fin n₀), varLinearForm F, ∅,
        le_rfl, le_rfl, by simp, fun i hi => absurd ⟨i, rfl⟩ hi, fun i j _ hc => by
          change (varLinearForm F i).coeffs j ≠ 0 at hc
          simp only [varLinearForm, ne_eq, ite_eq_right_iff, one_ne_zero] at hc
          classical
          by_cases hij : j = i
          · subst hij; rfl
          · exfalso; apply hc; intro h; exact hij h,
        fun _ => rfl, fun _ hG => nomatch hG⟩
  | G :: tl, hgs => by
      have htl_bnd : ∀ G' ∈ tl, ∀ L ∈ G'.factors,
          (Finset.univ.filter fun i : Fin n₀ => L.coeffs i ≠ 0).card ≤ b :=
        fun G' hG' => hgs G' (List.mem_cons_of_mem G hG')
      obtain ⟨m, freeIdx, φ, S, hmn, hmlen, hScard, hrange, hstar, hfree, htl⟩ :=
        sw_eliminate_bounded_forms tl htl_bnd
      let G' := substInProdGate φ G
      by_cases hall : ∀ L' ∈ G'.factors, linearFormIsConst L'
      · refine ⟨m, freeIdx, φ, S, hmn, ?_, hScard, hrange, hstar, hfree, ?_⟩
        · simp only [List.length_cons]
          omega
        · intro G₀ hG₀
          rcases List.mem_cons.mp hG₀ with rfl | hG₀_tl
          · exact Or.inr hall
          · exact htl G₀ hG₀_tl
      · push Not at hall
        obtain ⟨L', hL'_mem, hL'_nc⟩ := hall
        simp only [G', substInProdGate, List.mem_map] at hL'_mem
        obtain ⟨L₀, hL₀_mem, rfl⟩ := hL'_mem
        have hmpos : 0 < m := by
          by_contra hm0
          have hm_eq : m = 0 := by omega
          subst hm_eq
          apply hL'_nc
          intro p
          exact Fin.elim0 p
        obtain ⟨m', hm_eq⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        subst hm_eq
        let φ' : Fin n₀ → LinearForm F (m' + 1) := φ
        have hnc : ∃ p : Fin (m' + 1), (substInLinearForm φ' L₀).coeffs p ≠ 0 := by
          by_contra hnot
          apply hL'_nc
          intro p
          by_contra hp
          exact hnot ⟨p, hp⟩
        obtain ⟨p, hp⟩ := hnc
        let S_L : Finset (Fin n₀) := Finset.univ.filter fun i : Fin n₀ => L₀.coeffs i ≠ 0
        have hSL_card : S_L.card ≤ b := hgs G List.mem_cons_self L₀ hL₀_mem
        let S' : Finset (Fin n₀) := S ∪ S_L
        have houtside : ∀ j : Fin (m' + 1), freeIdx j ∉ S' →
            (substInLinearForm φ' L₀).coeffs j = 0 := by
          intro j hj_not
          have hj_not_S : freeIdx j ∉ S := fun h => hj_not (Finset.mem_union_left _ h)
          have hj_not_SL : freeIdx j ∉ S_L := fun h => hj_not (Finset.mem_union_right _ h)
          change ∑ i : Fin n₀, L₀.coeffs i * (φ' i).coeffs j = 0
          refine Finset.sum_eq_zero fun i _ => ?_
          by_cases hci : L₀.coeffs i = 0
          · simp [hci]
          · have hi_SL : i ∈ S_L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩
            by_cases hφi : (φ' i).coeffs j = 0
            · simp [hφi]
            · have heq := hstar i j hj_not_S hφi
              exact absurd (heq ▸ hi_SL) hj_not_SL
        have hp_in_S' : freeIdx p ∈ S' := by
          by_contra hnot
          exact hp (houtside p hnot)
        let ψ : Fin (m' + 1) → LinearForm F m' := elimVarForm (substInLinearForm φ' L₀) p
        let freeIdx'' : Fin m' ↪ Fin n₀ := (Fin.succAboveEmb p).trans freeIdx
        let φ'' : Fin n₀ → LinearForm F m' := substComp φ' ψ
        refine ⟨m', freeIdx'', φ'', S', by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [List.length_cons]
          omega
        · have hU : S'.card ≤ S.card + S_L.card := Finset.card_union_le S S_L
          have hsub : (n₀ - (m' + 1)) * b + b = (n₀ - m') * b := by
            have : n₀ - m' = (n₀ - (m' + 1)) + 1 := by omega
            rw [this, Nat.add_mul, Nat.one_mul]
          omega
        · intro i hi_not
          by_cases hip : i = freeIdx p
          · subst hip; exact hp_in_S'
          · have hi_old : i ∉ Set.range freeIdx := by
              rintro ⟨j, hj⟩
              rcases Fin.exists_succAbove_eq (x := j) (y := p) (by
                intro hjp; apply hip; rw [← hj, hjp]) with ⟨j', rfl⟩
              exact hi_not ⟨j', hj⟩
            exact Finset.mem_union_left _ (hrange i hi_old)
        · intro i j' hj'_not hc_ne
          have hj_not : freeIdx (p.succAbove j') ∉ S' := hj'_not
          have hj_not_S : freeIdx (p.succAbove j') ∉ S :=
            fun h => hj_not (Finset.mem_union_left _ h)
          have hψ_p : (ψ p).coeffs j' = 0 := by
            change (elimVarForm (substInLinearForm φ' L₀) p p).coeffs j' = 0
            simp only [elimVarForm, ↓reduceDIte]
            rw [houtside (p.succAbove j') hj_not, mul_zero]
          change (substInLinearForm ψ (φ' i)).coeffs j' ≠ 0 at hc_ne
          have hcoeff_sum : (substInLinearForm ψ (φ' i)).coeffs j' =
              (φ' i).coeffs (p.succAbove j') := by
            change (∑ k : Fin (m' + 1), (φ' i).coeffs k * (ψ k).coeffs j') = _
            rw [Finset.sum_eq_single (p.succAbove j')]
            · have hfree_ψ : ψ (p.succAbove j') = varLinearForm F j' := by
                dsimp only [ψ]
                exact elimVarForm_succAbove (substInLinearForm φ' L₀) p j'
              rw [hfree_ψ]
              simp [varLinearForm]
            · intro k _ hk_ne
              by_cases hkp : k = p
              · subst hkp; simp [hψ_p]
              · obtain ⟨k', hk'⟩ := Fin.exists_succAbove_eq hkp
                subst hk'
                have hk_ψ : ψ (p.succAbove k') = varLinearForm F k' := by
                  dsimp only [ψ]
                  exact elimVarForm_succAbove (substInLinearForm φ' L₀) p k'
                rw [hk_ψ]
                have hk'j : k' ≠ j' := fun h => hk_ne (congrArg p.succAbove h)
                simp [varLinearForm, hk'j.symm]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          rw [hcoeff_sum] at hc_ne
          exact hstar i (p.succAbove j') hj_not_S hc_ne
        · intro j'
          change substInLinearForm ψ (φ' (freeIdx (p.succAbove j'))) = varLinearForm F j'
          dsimp only [φ']
          rw [hfree (p.succAbove j'), substInLinearForm_varLinearForm]
          dsimp only [ψ]
          exact elimVarForm_succAbove (substInLinearForm φ' L₀) p j'
        · intro G₀ hG₀
          have hG₀_comp :
              (substInProdGate φ'' G₀).toMvPoly =
                substLinearForm ψ (substInProdGate φ' G₀).toMvPoly := by
            rw [substInProdGate_toMvPoly, substInProdGate_toMvPoly]
            exact substLinearForm_comp φ' ψ G₀.toMvPoly
          rcases List.mem_cons.mp hG₀ with rfl | hG₀_tl
          · left
            have h0 := substInProdGate_elimVarForm_eq_zero G' (by
              simp only [G', substInProdGate, List.mem_map]
              exact ⟨L₀, hL₀_mem, rfl⟩) p hp
            have hG'_eq : (substInProdGate ψ G').toMvPoly = (substInProdGate φ'' G₀).toMvPoly := by
              rw [substInProdGate_toMvPoly, substInProdGate_toMvPoly, substInProdGate_toMvPoly]
              exact (substLinearForm_comp φ' ψ G₀.toMvPoly).symm
            rw [← hG'_eq]
            exact h0
          · rcases htl G₀ hG₀_tl with hzero | hconst₀
            · left; rw [hG₀_comp, hzero, map_zero]
            · right
              intro L' hL'
              simp only [substInProdGate, List.mem_map] at hL'
              obtain ⟨L₁, hL₁, rfl⟩ := hL'
              have hc₀ := hconst₀ (substInLinearForm φ' L₁) (by
                simp only [substInProdGate, List.mem_map]
                exact ⟨L₁, hL₁, rfl⟩)
              change linearFormIsConst (substInLinearForm φ'' L₁)
              dsimp only [φ'']
              rw [substInLinearForm_substComp]
              exact substInLinearForm_isConst hc₀ ψ

/- Block-identity restriction of `weightedPermPoly` over any `[CommRing F]`: setting two
disjoint index blocks `B₀ ≃ B₁` to `I` off-diagonal (`B₀ × B₁` and `B₁ × B₀`) and `0` on `B₀ × U`,
`B₁ × U`, `U × B₀`, `U × B₁` turns `weightedPermPoly n w` into `w invSwap • weightedPermPoly u w_u`
for *arbitrary* entries on `B₀ × B₀`. -/
private theorem blockIdentity_weightedPermPoly {F : Type} [CommRing F] {n u : Nat}
    (B₀ B₁ : Finset (Fin n)) (hdisj : Disjoint B₀ B₁) (ι : ↥B₀ ≃ ↥B₁)
    (eU : ↥((Finset.univ \ B₀) \ B₁) ≃ Fin u)
    (ψ : Fin (n * n) → MvPolynomial (Fin (u * u)) F)
    (hUU : ∀ (r c : Fin n) (hr : r ∈ (Finset.univ \ B₀) \ B₁)
      (hc : c ∈ (Finset.univ \ B₀) \ B₁),
      ψ (flatMatIdx r c) = MvPolynomial.X (flatMatIdx (eU ⟨r, hr⟩) (eU ⟨c, hc⟩)))
    (hB₀B₁ : ∀ (r : Fin n) (hr : r ∈ B₀) (c : Fin n) (_hc : c ∈ B₁),
      ψ (flatMatIdx r c) = if c = (ι ⟨r, hr⟩ : Fin n) then 1 else 0)
    (hB₁B₀ : ∀ (r : Fin n) (hr : r ∈ B₁) (c : Fin n) (_hc : c ∈ B₀),
      ψ (flatMatIdx r c) = if c = (ι.symm ⟨r, hr⟩ : Fin n) then 1 else 0)
    (hB₁_zero : ∀ r ∈ B₁, ∀ c ∉ B₀, ψ (flatMatIdx r c) = 0)
    (hB₀U_zero : ∀ r ∈ B₀, ∀ c ∈ (Finset.univ \ B₀) \ B₁, ψ (flatMatIdx r c) = 0)
    (hUB_zero : ∀ (r : Fin n), r ∈ (Finset.univ \ B₀) \ B₁ →
      ∀ c ∉ (Finset.univ \ B₀) \ B₁, ψ (flatMatIdx r c) = 0)
    (w : Equiv.Perm (Fin n) → F) (w_u : Equiv.Perm (Fin u) → F)
    (invSwap : Equiv.Perm (Fin n))
    (hinv_B₀ : ∀ (r : Fin n) (hr : r ∈ B₀), invSwap r = (ι ⟨r, hr⟩ : Fin n))
    (hinv_B₁ : ∀ (r : Fin n) (hr : r ∈ B₁), invSwap r = (ι.symm ⟨r, hr⟩ : Fin n))
    (hinv_U : ∀ r ∈ (Finset.univ \ B₀) \ B₁, invSwap r = r)
    (hw : ∀ τ : Equiv.Perm (Fin u),
      w (invSwap * τ.extendDomain eU.symm) = w invSwap * w_u τ) :
    MvPolynomial.eval₂Hom MvPolynomial.C ψ (weightedPermPoly n w) =
      MvPolynomial.C (w invSwap) * weightedPermPoly u w_u := by
  classical
  let U : Finset (Fin n) := (Finset.univ \ B₀) \ B₁
  have hU_mem : ∀ x : Fin n, x ∈ U ↔ x ∉ B₀ ∧ x ∉ B₁ := fun x => by
    simp [U, Finset.mem_sdiff]
  unfold weightedPermPoly
  rw [map_sum, Finset.mul_sum]
  have hterm_zero : ∀ σ : Equiv.Perm (Fin n),
      (¬ ∃ τ : Equiv.Perm (Fin u), σ = invSwap * τ.extendDomain eU.symm) →
      (MvPolynomial.eval₂Hom MvPolynomial.C ψ)
        (MvPolynomial.C (w σ) * ∏ i : Fin n, MvPolynomial.X (flatMatIdx i (σ i))) = 0 := by
    intro σ hnot
    rw [map_mul, MvPolynomial.eval₂Hom_C, map_prod]
    simp only [MvPolynomial.eval₂Hom_X']
    suffices hprod0 : (∏ i : Fin n, ψ (flatMatIdx i (σ i))) = 0 by
      rw [hprod0, mul_zero]
    by_contra hprod_ne
    have hnz : ∀ i : Fin n, ψ (flatMatIdx i (σ i)) ≠ 0 := by
      intro i hi
      exact hprod_ne (Finset.prod_eq_zero (Finset.mem_univ i) hi)
    have hσ_B₁ : ∀ (i : Fin n) (hi : i ∈ B₁), σ i = (ι.symm ⟨i, hi⟩ : Fin n) := by
      intro i hi
      by_cases hc : σ i ∈ B₀
      · have h1 := hnz i
        rw [hB₁B₀ i hi (σ i) hc] at h1
        by_contra hne
        simp [hne] at h1
      · exact absurd (hB₁_zero i hi (σ i) hc) (hnz i)
    have hσ_U : ∀ i ∈ U, σ i ∈ U := by
      intro i hi
      by_contra hc
      exact hnz i (hUB_zero i hi (σ i) hc)
    have hσ_B₀ : ∀ (i : Fin n) (hi : i ∈ B₀), σ i = (ι ⟨i, hi⟩ : Fin n) := by
      intro i hi
      have hnotU : σ i ∉ U := fun h => hnz i (hB₀U_zero i hi (σ i) h)
      have hnotB₀ : σ i ∉ B₀ := by
        intro hmem
        let b1 : Fin n := (ι ⟨σ i, hmem⟩ : Fin n)
        have hb1_B₁ : b1 ∈ B₁ := (ι ⟨σ i, hmem⟩).2
        have hσ_b1 : σ b1 = σ i := by
          rw [hσ_B₁ b1 hb1_B₁]
          simp [b1]
        have heq_b : b1 = i := σ.injective hσ_b1
        exact Finset.disjoint_left.mp hdisj hi (heq_b ▸ hb1_B₁)
      have hmemB₁ : σ i ∈ B₁ := by
        have := (hU_mem (σ i)).not.mp hnotU
        tauto
      have h1 := hnz i
      rw [hB₀B₁ i hi (σ i) hmemB₁] at h1
      by_contra hne
      simp [hne] at h1
    have h_inv_σ_fix : ∀ i : Fin n, i ∉ U → (invSwap⁻¹ * σ) i = i := by
      intro i hiU
      rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq]
      by_cases hi0 : i ∈ B₀
      · rw [hσ_B₀ i hi0, hinv_B₀ i hi0]
      · have hi1 : i ∈ B₁ := by
          have := (hU_mem i).not.mp hiU
          tauto
        rw [hσ_B₁ i hi1, hinv_B₁ i hi1]
    have h_inv_σ_U : ∀ i ∈ U, (invSwap⁻¹ * σ) i ∈ U := by
      intro i hiU
      have h1 : invSwap (σ i) = σ i := hinv_U (σ i) (hσ_U i hiU)
      have h2 : (invSwap⁻¹ * σ) i = σ i := by
        rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq]
        exact h1.symm
      rw [h2]
      exact hσ_U i hiU
    let τFun : Fin u → Fin u := fun j =>
      eU ⟨(invSwap⁻¹ * σ) (eU.symm j).1, h_inv_σ_U _ (eU.symm j).2⟩
    let τInvFun : Fin u → Fin u := fun j =>
      eU ⟨(invSwap⁻¹ * σ)⁻¹ (eU.symm j).1, by
        by_contra hnot
        have heq := h_inv_σ_fix _ hnot
        have hmem := (eU.symm j).2
        have hinj : (invSwap⁻¹ * σ)⁻¹ (eU.symm j).1 =
            (invSwap⁻¹ * σ) ((invSwap⁻¹ * σ)⁻¹ (eU.symm j).1) := heq.symm
        have hcancel : (invSwap⁻¹ * σ) ((invSwap⁻¹ * σ)⁻¹ (eU.symm j).1) = (eU.symm j).1 := by
          rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
        rw [hcancel] at hinj
        exact hnot (hinj.symm ▸ hmem)⟩
    let τ : Equiv.Perm (Fin u) :=
      { toFun := τFun
        invFun := τInvFun
        left_inv := fun j => by
          dsimp only [τFun, τInvFun]
          have hcancel : (invSwap⁻¹ * σ)⁻¹ ((invSwap⁻¹ * σ) (eU.symm j).1) = (eU.symm j).1 := by
            rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
          simp
        right_inv := fun j => by
          dsimp only [τFun, τInvFun]
          have hcancel : (invSwap⁻¹ * σ) ((invSwap⁻¹ * σ)⁻¹ (eU.symm j).1) = (eU.symm j).1 := by
            rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
          simp }
    apply hnot
    refine ⟨τ, ?_⟩
    apply Equiv.ext
    intro i
    rw [Equiv.Perm.mul_apply]
    by_cases hiU : i ∈ U
    · have hτ_ext : (τ.extendDomain eU.symm) i =
          (eU.symm (τ (eU ⟨i, hiU⟩)) : Fin n) := by
        simpa using Equiv.Perm.extendDomain_apply_subtype τ eU.symm hiU
      rw [hτ_ext]
      have hτ_val : τ (eU ⟨i, hiU⟩) = eU ⟨(invSwap⁻¹ * σ) i, h_inv_σ_U i hiU⟩ := by
        change τFun (eU ⟨i, hiU⟩) = _
        dsimp only [τFun]
        simp
      have hcoe : (eU.symm (τ (eU ⟨i, hiU⟩)) : Fin n) = (invSwap⁻¹ * σ) i := by
        rw [hτ_val, Equiv.symm_apply_apply]
      rw [hcoe, Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
    · rw [Equiv.Perm.extendDomain_apply_not_subtype τ eU.symm hiU]
      by_cases hi0 : i ∈ B₀
      · rw [hinv_B₀ i hi0, hσ_B₀ i hi0]
      · have hi1 : i ∈ B₁ := by
          have := (hU_mem i).not.mp hiU
          tauto
        rw [hinv_B₁ i hi1, hσ_B₁ i hi1]
  let embed : Equiv.Perm (Fin u) → Equiv.Perm (Fin n) :=
    fun τ => invSwap * τ.extendDomain eU.symm
  have hembed_inj : Function.Injective embed := by
    intro τ₁ τ₂ hEq
    have h1 : τ₁.extendDomain eU.symm = τ₂.extendDomain eU.symm :=
      mul_left_cancel hEq
    apply Equiv.ext
    intro j
    have h2 := congrArg (fun π : Equiv.Perm (Fin n) => π (eU.symm j).1) h1
    rw [Equiv.Perm.extendDomain_apply_image, Equiv.Perm.extendDomain_apply_image] at h2
    exact eU.symm.injective (Subtype.ext h2)
  have hsum_img :
      (∑ σ : Equiv.Perm (Fin n),
        (MvPolynomial.eval₂Hom MvPolynomial.C ψ)
          (MvPolynomial.C (w σ) * ∏ i : Fin n, MvPolynomial.X (flatMatIdx i (σ i)))) =
      ∑ τ : Equiv.Perm (Fin u),
        (MvPolynomial.eval₂Hom MvPolynomial.C ψ)
          (MvPolynomial.C (w (embed τ)) *
            ∏ i : Fin n, MvPolynomial.X (flatMatIdx i ((embed τ) i))) := by
    let term : Equiv.Perm (Fin n) → MvPolynomial (Fin (u * u)) F := fun σ =>
      (MvPolynomial.eval₂Hom MvPolynomial.C ψ)
        (MvPolynomial.C (w σ) * ∏ i : Fin n, MvPolynomial.X (flatMatIdx i (σ i)))
    change (∑ σ : Equiv.Perm (Fin n), term σ) = ∑ τ : Equiv.Perm (Fin u), term (embed τ)
    rw [← Finset.sum_image (f := term) (g := embed) (s := Finset.univ)
      (fun τ₁ _ τ₂ _ h => hembed_inj h)]
    refine (Finset.sum_subset (Finset.subset_univ _) fun σ _ hnot => ?_).symm
    apply hterm_zero σ
    rintro ⟨τ, rfl⟩
    exact hnot (Finset.mem_image.mpr ⟨τ, Finset.mem_univ τ, rfl⟩)
  rw [hsum_img]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [map_mul, MvPolynomial.eval₂Hom_C, map_prod, hw τ, map_mul, mul_assoc]
  congr 1
  simp only [MvPolynomial.eval₂Hom_X']
  have hprod_split :
      (∏ i : Fin n, ψ (flatMatIdx i ((embed τ) i))) =
        (∏ i ∈ B₀, ψ (flatMatIdx i ((embed τ) i))) *
        (∏ i ∈ B₁, ψ (flatMatIdx i ((embed τ) i))) *
        (∏ i ∈ U, ψ (flatMatIdx i ((embed τ) i))) := by
    have hB_disj : Disjoint B₀ B₁ := hdisj
    have hU_disj : Disjoint (B₀ ∪ B₁) U := by
      rw [Finset.disjoint_left]
      intro i hi
      rcases Finset.mem_union.mp hi with h | h <;> simp [U, h]
    have huniv : B₀ ∪ B₁ ∪ U = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_univ, U, Finset.mem_sdiff, iff_true]
      tauto
    conv_lhs => rw [← huniv, Finset.prod_union hU_disj, Finset.prod_union hB_disj]
  have hB₀_one : (∏ i ∈ B₀, ψ (flatMatIdx i ((embed τ) i))) = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    have hiU : i ∉ U := fun h => (hU_mem i).mp h |>.1 hi
    have hval : (embed τ) i = (ι ⟨i, hi⟩ : Fin n) := by
      dsimp only [embed]
      rw [Equiv.Perm.mul_apply, Equiv.Perm.extendDomain_apply_not_subtype τ eU.symm hiU,
        hinv_B₀ i hi]
    rw [hval, hB₀B₁ i hi _ (ι ⟨i, hi⟩).2, ite_eq_left_iff.mpr fun hc => absurd rfl hc]
  have hB₁_one : (∏ i ∈ B₁, ψ (flatMatIdx i ((embed τ) i))) = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    have hiU : i ∉ U := fun h => (hU_mem i).mp h |>.2 hi
    have hval : (embed τ) i = (ι.symm ⟨i, hi⟩ : Fin n) := by
      dsimp only [embed]
      rw [Equiv.Perm.mul_apply, Equiv.Perm.extendDomain_apply_not_subtype τ eU.symm hiU,
        hinv_B₁ i hi]
    rw [hval, hB₁B₀ i hi _ (ι.symm ⟨i, hi⟩).2, ite_eq_left_iff.mpr fun hc => absurd rfl hc]
  have hU_prod : (∏ i ∈ U, ψ (flatMatIdx i ((embed τ) i))) =
      ∏ j : Fin u, MvPolynomial.X (flatMatIdx j (τ j)) := by
    have heU_prod :
        (∏ i ∈ U, ψ (flatMatIdx i ((embed τ) i))) =
        ∏ x : ↥U, ψ (flatMatIdx x.1 ((embed τ) x.1)) := by
      rw [← Finset.prod_coe_sort U]
    rw [heU_prod]
    refine Fintype.prod_equiv eU _ _ fun x => ?_
    have hxt : (embed τ) x.1 = (eU.symm (τ (eU x)) : Fin n) := by
      dsimp only [embed]
      rw [Equiv.Perm.mul_apply, Equiv.Perm.extendDomain_apply_subtype τ eU.symm x.2]
      have hU2 : (eU.symm (τ (eU x))).1 ∈ U := (eU.symm (τ (eU x))).2
      exact hinv_U _ hU2
    rw [hxt, hUU x.1 _ x.2 (eU.symm (τ (eU x))).2]
    simp
  rw [hprod_split, hB₀_one, hB₁_one, one_mul, one_mul, hU_prod]

/- Elementary lower bound `m ^ k ≤ k ^ k * k! * Nat.choose m k` via `(m - k + 1)^k ≤ m.descFactorial k`
whenever `2 * k ≤ m`. -/
private theorem pow_half_le_pow_mul_choose {m k : Nat} (hk : 2 * k ≤ m) :
    (m / 2) ^ k ≤ k ^ k * Nat.choose m k := by
  have hdesc : (m - k + 1) ^ k ≤ m.descFactorial k := by
    have haux : ∀ r : Nat, r ≤ m → (m - r + 1) ^ r ≤ m.descFactorial r := by
      intro r hr
      induction r with
      | zero => simp
      | succ r ih =>
          rw [Nat.descFactorial_succ, pow_succ']
          have h1 : m - (r + 1) + 1 ≤ m - r := by omega
          have h2 : (m - (r + 1) + 1) ^ r ≤ (m - r + 1) ^ r := Nat.pow_le_pow_left (by omega) r
          exact Nat.mul_le_mul h1 (h2.trans (ih (by omega)))
    exact haux k (by omega)
  have hhalf : m / 2 ≤ m - k + 1 := by omega
  have hfac : Nat.factorial k ≤ k ^ k := by
    have haux : ∀ r s : Nat, r ≤ s → Nat.factorial r ≤ s ^ r := by
      intro r s hrs
      induction r with
      | zero => simp
      | succ r ih =>
          rw [Nat.factorial_succ, pow_succ']
          exact Nat.mul_le_mul (by omega) (ih (by omega))
    exact haux k k le_rfl
  calc (m / 2) ^ k
      ≤ (m - k + 1) ^ k := Nat.pow_le_pow_left hhalf k
    _ ≤ m.descFactorial k := hdesc
    _ = Nat.choose m k * Nat.factorial k := Nat.descFactorial_eq_factorial_mul_choose m k |>.trans
        (Nat.mul_comm _ _)
    _ ≤ Nat.choose m k * k ^ k := Nat.mul_le_mul_left _ hfac
    _ = k ^ k * Nat.choose m k := Nat.mul_comm _ _

/- Elementary upper bound `Nat.choose a k ≤ a ^ k`. -/
private theorem choose_le_pow_sw (a k : Nat) : Nat.choose a k ≤ a ^ k := by
  have h1 : Nat.choose a k * Nat.factorial k = a.descFactorial k := by
    rw [Nat.mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
  have h2 : a.descFactorial k ≤ a ^ k := Nat.descFactorial_le_pow a k
  have hpos : 0 < Nat.factorial k := Nat.factorial_pos k
  calc Nat.choose a k
      ≤ Nat.choose a k * Nat.factorial k := Nat.le_mul_of_pos_right _ hpos
    _ = a.descFactorial k := h1
    _ ≤ a ^ k := h2

/- Helper producing a `k ^ 2` elimination contradiction or a wire lower bound on `detPoly`/`permPoly`. -/
private theorem detOrPerm_bounded_bottom_core {F : Type} [Field F] [DecidableEq F]
    {n b : Nat} (_hb : 1 ≤ b) (hn : 24 ≤ n) (C : SigmaPiSigma F (n * n))
    (hfan : HasBottomFanInBound b C)
    (htarget : C.toMvPoly = detPoly F n ∨ C.toMvPoly = permPoly F n) :
    2 ^ (n / 12) ≤ C.size ∨
      n ^ 3 ≤ 1600 * b * (Nat.log 2 (C.size + 1) + 1) ^ 2 * sigmaPiSigmaBottomProdWires C := by
  classical
  by_cases hsize : 2 ^ (n / 12) ≤ C.size
  · exact Or.inl hsize
  · right
    have hlt_exp : C.size < 2 ^ (n / 12) := by omega
    let m₀ : Nat := n / 3
    let k : Nat := Nat.log 2 (C.size + 1) + 1
    have hk_pos : 1 ≤ k := by omega
    have hC_lt_pow : C.size < 2 ^ k := by
      have := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (C.size + 1)
      change C.size + 1 < 2 ^ k at this
      omega
    have hk_le_log : k ≤ n / 12 + 1 := by
      have h1 : C.size + 1 ≤ 2 ^ (n / 12) := by omega
      have h2 := Nat.log_mono_right (b := 2) h1
      rw [Nat.log_pow (by omega : 1 < 2)] at h2
      omega
    have hk_le_half : 2 * k ≤ m₀ := by
      have hk_def : k = Nat.log 2 (C.size + 1) + 1 := rfl
      have hm0_def : m₀ = n / 3 := rfl
      rw [hk_def, hm0_def]
      omega
    have hm₀_ge : 8 ≤ m₀ := by
      dsimp only [m₀]
      omega
    let t : Nat := (m₀ / 2) ^ 2 / (4 * k ^ 2) + 1
    have ht_pos : 1 ≤ t := Nat.succ_pos _
    have ht_mul_lb : (m₀ / 2) ^ 2 < 4 * k ^ 2 * t := by
      have hdiv := Nat.lt_div_mul_add (a := (m₀ / 2) ^ 2) (b := 4 * k ^ 2) (by positivity)
      change (m₀ / 2) ^ 2 < (m₀ / 2) ^ 2 / (4 * k ^ 2) * (4 * k ^ 2) + 4 * k ^ 2 at hdiv
      have hring : (m₀ / 2) ^ 2 / (4 * k ^ 2) * (4 * k ^ 2) + 4 * k ^ 2 = 4 * k ^ 2 * t := by
        dsimp only [t]; ring
      rw [← hring]
      exact hdiv
    have hgap_choose : C.size * Nat.choose (t - 1) k < Nat.choose m₀ k ^ 2 := by
      have ht_ub : 4 * k ^ 2 * (t - 1) ≤ (m₀ / 2) ^ 2 := by
        have h1 := Nat.div_mul_le_self ((m₀ / 2) ^ 2) (4 * k ^ 2)
        have ht1 : t - 1 = (m₀ / 2) ^ 2 / (4 * k ^ 2) := by simp [t]
        rw [ht1]
        nlinarith
      by_cases ht1 : t = 1
      · have hch0 : Nat.choose (t - 1) k = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [hch0, mul_zero]
        exact Nat.pow_pos (Nat.choose_pos (by omega : k ≤ m₀))
      · have ht1_pos : 1 ≤ t - 1 := by omega
        have hstrict : 2 * (t - 1) * k ^ 2 < (m₀ / 2) ^ 2 := by
          have h16 : 16 ≤ (m₀ / 2) ^ 2 := by
            have : 4 ≤ m₀ / 2 := by dsimp only [m₀]; omega
            nlinarith
          nlinarith
        have hpow_strict : (2 * (t - 1) * k ^ 2) ^ k < ((m₀ / 2) ^ 2) ^ k :=
          Nat.pow_lt_pow_left hstrict (by omega)
        have hLHS : C.size * Nat.choose (t - 1) k * (k ^ 2) ^ k < (2 * (t - 1) * k ^ 2) ^ k := by
          have h1 : C.size * Nat.choose (t - 1) k < 2 ^ k * (t - 1) ^ k := by
            have hch := choose_le_pow_sw (t - 1) k
            rcases Nat.eq_zero_or_pos (Nat.choose (t - 1) k) with hz | hpos
            · rw [hz, mul_zero]
              exact Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos ht1_pos)
            · exact (Nat.mul_lt_mul_of_pos_right hC_lt_pow hpos).trans_le
                (Nat.mul_le_mul_left _ hch)
          have h2 : (2 ^ k * (t - 1) ^ k) * (k ^ 2) ^ k = (2 * (t - 1) * k ^ 2) ^ k := by
            rw [Nat.mul_pow, Nat.mul_pow]
          calc C.size * Nat.choose (t - 1) k * (k ^ 2) ^ k
              < (2 ^ k * (t - 1) ^ k) * (k ^ 2) ^ k :=
                Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos (by positivity))
            _ = (2 * (t - 1) * k ^ 2) ^ k := h2
        have hRHS : ((m₀ / 2) ^ 2) ^ k ≤ Nat.choose m₀ k ^ 2 * (k ^ 2) ^ k := by
          have hpow_sq := pow_half_le_pow_mul_choose hk_le_half
          have hsq : ((m₀ / 2) ^ k) ^ 2 ≤ (k ^ k * Nat.choose m₀ k) ^ 2 :=
            Nat.pow_le_pow_left hpow_sq 2
          calc ((m₀ / 2) ^ 2) ^ k
              = ((m₀ / 2) ^ k) ^ 2 := by rw [← Nat.pow_mul, ← Nat.pow_mul, mul_comm 2 k]
            _ ≤ (k ^ k * Nat.choose m₀ k) ^ 2 := hsq
            _ = Nat.choose m₀ k ^ 2 * (k ^ 2) ^ k := by
                rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, mul_comm k 2]; ring
        have htot : C.size * Nat.choose (t - 1) k * (k ^ 2) ^ k <
            Nat.choose m₀ k ^ 2 * (k ^ 2) ^ k :=
          hLHS.trans (hpow_strict.trans_le hRHS)
        exact Nat.lt_of_mul_lt_mul_right htot
    let gs := C.gates.filter (fun G => t ≤ G.factors.length)
    have hgs_fan : ∀ G ∈ gs, ∀ L ∈ G.factors,
        (Finset.univ.filter fun i : Fin (n * n) => L.coeffs i ≠ 0).card ≤ b :=
      fun G hG => hfan G (List.mem_filter.mp hG).1
    obtain ⟨m, freeIdx, φ, S, hm_le, hmlen, hScard, hrange, hstar, hfree, helim⟩ :=
      sw_eliminate_bounded_forms gs hgs_fan
    have hgs_mul : gs.length * t ≤ sigmaPiSigmaBottomProdWires C := by
      have haux : ∀ ls : List (Depth3ProdGate F (n * n)),
          (ls.filter (fun G => t ≤ G.factors.length)).length * t ≤
            (ls.map fun G => G.factors.length).sum := by
        intro ls
        induction ls with
        | nil => simp
        | cons G tl ih =>
            simp only [List.filter_cons, List.map_cons, List.sum_cons]
            by_cases hG : t ≤ G.factors.length
            · simp only [decide_eq_true hG, ↓reduceIte, List.length_cons, Nat.succ_mul]
              omega
            · simp only [decide_eq_false hG, Bool.false_eq_true, ↓reduceIte]
              omega
      exact haux C.gates
    have hnm_mul : (n * n - m) * t ≤ sigmaPiSigmaBottomProdWires C :=
      (Nat.mul_le_mul_right t (by omega : n * n - m ≤ gs.length)).trans hgs_mul
    have hr_lb : n < 6 * (n * n - m) * b := by
      by_contra hnot
      have h6S : 6 * S.card ≤ n := by
        calc 6 * S.card ≤ 6 * ((n * n - m) * b) := Nat.mul_le_mul_left 6 hScard
          _ = 6 * (n * n - m) * b := by ring
          _ ≤ n := by omega
      let R_S : Finset (Fin n) := S.image flatMatRow
      let C_S : Finset (Fin n) := S.image flatMatCol
      let B₀ : Finset (Fin n) := R_S ∪ C_S
      have hB₀_card : B₀.card ≤ n / 3 := by
        dsimp only [B₀]
        have h1 := Finset.card_union_le R_S C_S
        have h2 : R_S.card ≤ S.card := Finset.card_image_le
        have h3 : C_S.card ≤ S.card := Finset.card_image_le
        omega
      have hrem_card : (Finset.univ \ B₀).card ≥ B₀.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨B₁, hB₁_sub, hB₁_card⟩ := Finset.exists_subset_card_eq hrem_card
      have hdisj : Disjoint B₀ B₁ := Finset.disjoint_left.mpr fun x hx0 hx1 =>
        (Finset.mem_sdiff.mp (hB₁_sub hx1)).2 hx0
      let ι : ↥B₀ ≃ ↥B₁ :=
        (B₀.orderIsoOfFin rfl).symm.toEquiv.trans (B₁.orderIsoOfFin hB₁_card).toEquiv
      let U : Finset (Fin n) := (Finset.univ \ B₀) \ B₁
      let u : Nat := U.card
      have hu_ge : m₀ ≤ u := by
        dsimp only [m₀, u, U]
        rw [Finset.card_sdiff_of_subset hB₁_sub,
          Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      let eU : ↥U ≃ Fin u := (U.orderIsoOfFin rfl).symm.toEquiv
      have hU_disj_S : ∀ r ∈ U, ∀ c ∈ U, flatMatIdx r c ∉ S := by
        intro r hr c hc hmem
        have hr_RS : r ∈ R_S := by
          have := Finset.mem_image_of_mem flatMatRow hmem
          simpa [R_S] using this
        exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hr).1).2 (Finset.mem_union_left _ hr_RS)
      have h_not_S_of_not_BB : ∀ r c : Fin n, (¬ (r ∈ B₀ ∧ c ∈ B₀)) → flatMatIdx r c ∉ S := by
        intro r c hnot hmem
        apply hnot
        refine ⟨Finset.mem_union_left _ ?_, Finset.mem_union_right _ ?_⟩
        · have := Finset.mem_image_of_mem flatMatRow hmem
          simpa [R_S] using this
        · have := Finset.mem_image_of_mem flatMatCol hmem
          simpa [C_S] using this
      let blockConst : Fin (n * n) → F := fun idx =>
        let r := flatMatRow idx
        let c := flatMatCol idx
        if hr0 : r ∈ B₀ then
          if hc1 : c ∈ B₁ then if c = (ι ⟨r, hr0⟩ : Fin n) then 1 else 0 else 0
        else if hr1 : r ∈ B₁ then
          if hc0 : c ∈ B₀ then if c = (ι.symm ⟨r, hr1⟩ : Fin n) then 1 else 0 else 0
        else 0
      let ψ_m : Fin m → LinearForm F (u * u) := fun j =>
        let idx := freeIdx j
        let r := flatMatRow idx
        let c := flatMatCol idx
        if hrU : r ∈ U then
          if hcU : c ∈ U then varLinearForm F (flatMatIdx (eU ⟨r, hrU⟩) (eU ⟨c, hcU⟩))
          else ⟨blockConst idx, 0⟩
        else ⟨blockConst idx, 0⟩
      let φ_final : Fin (n * n) → LinearForm F (u * u) := substComp φ ψ_m
      have hcirc_ub : pdDimEq F k (substLinearForm φ_final C.toMvPoly) ≤
          C.size * Nat.choose (t - 1) k := by
        have hpart : ∀ G' ∈ (substInDepth3SPS φ_final C).gates,
            pdDimEq F k G'.toMvPoly = 0 ∨ G'.factors.length < t := by
          intro G' hG'
          simp only [substInDepth3SPS, List.mem_map] at hG'
          obtain ⟨G, hG_mem, rfl⟩ := hG'
          by_cases hG_hi : t ≤ G.factors.length
          · left
            have hG_gs : G ∈ gs := List.mem_filter.mpr ⟨hG_mem, decide_eq_true hG_hi⟩
            have hG_comp : (substInProdGate φ_final G).toMvPoly =
                substLinearForm ψ_m (substInProdGate φ G).toMvPoly := by
              rw [substInProdGate_toMvPoly, substInProdGate_toMvPoly]
              exact substLinearForm_comp φ ψ_m G.toMvPoly
            rcases helim G hG_gs with hz | hconst
            · rw [hG_comp, hz, map_zero, pdDimEq_zero]
            · apply depth3ProdGate_pdDimEq_zero_of_all_const hk_pos
              intro L' hL'
              simp only [substInProdGate, List.mem_map] at hL'
              obtain ⟨L₀, hL₀, rfl⟩ := hL'
              have hc₀ := hconst (substInLinearForm φ L₀) (by
                simp only [substInProdGate, List.mem_map]
                exact ⟨L₀, hL₀, rfl⟩)
              change linearFormIsConst (substInLinearForm φ_final L₀)
              dsimp only [φ_final]
              rw [substInLinearForm_substComp]
              exact substInLinearForm_isConst hc₀ ψ_m
          · right
            rw [substInProdGate_factors_length]
            omega
        rw [← substInDepth3SPS_toMvPoly, ← substInDepth3SPS_size φ_final C]
        exact depth3SPS_pdDimEq_le_of_partition ht_pos (substInDepth3SPS φ_final C) hpart
      let ψ_poly : Fin (n * n) → MvPolynomial (Fin (u * u)) F :=
        fun idx => (φ_final idx).toMvPoly
      have hfree_of_not_S : ∀ idx : Fin (n * n), idx ∉ S →
          ∃ j : Fin m, freeIdx j = idx := by
        intro idx hnot
        by_contra hnone
        exact hnot (hrange idx hnone)
      have h_not_S_const : ∀ (idx : Fin (n * n)) (hnot : idx ∉ S),
          φ_final idx = ψ_m (hfree_of_not_S idx hnot).choose := by
        intro idx hnot
        let hex := hfree_of_not_S idx hnot
        change substInLinearForm ψ_m (φ idx) = ψ_m hex.choose
        conv_lhs => rw [← hex.choose_spec]
        rw [hfree hex.choose, substInLinearForm_varLinearForm]
      have hψ_UU : ∀ (r c : Fin n) (hr : r ∈ U) (hc : c ∈ U),
          ψ_poly (flatMatIdx r c) = MvPolynomial.X (flatMatIdx (eU ⟨r, hr⟩) (eU ⟨c, hc⟩)) := by
        intro r c hr hc
        have hnot : flatMatIdx r c ∉ S := hU_disj_S r hr c hc
        dsimp only [ψ_poly]
        rw [h_not_S_const (flatMatIdx r c) hnot]
        let hex := hfree_of_not_S (flatMatIdx r c) hnot
        have hj : flatMatIdx (flatMatRow (freeIdx hex.choose)) (flatMatCol (freeIdx hex.choose)) =
            flatMatIdx r c := by
          rw [flatMatIdx_row_col, hex.choose_spec]
        have hr_eq : flatMatRow (freeIdx hex.choose) = r := by
          rw [hex.choose_spec, flatMatRow_flatMatIdx]
        have hc_eq : flatMatCol (freeIdx hex.choose) = c := by
          rw [hex.choose_spec, flatMatCol_flatMatIdx]
        dsimp only [ψ_m]
        simp only [hr_eq, hc_eq, hr, hc, ↓reduceDIte, varLinearForm_toMvPoly]
      have hψ_not_UU_const : ∀ r c : Fin n, (¬ (r ∈ U ∧ c ∈ U)) →
          linearFormIsConst (φ_final (flatMatIdx r c)) := by
        intro r c hnotU u_idx
        change (substInLinearForm ψ_m (φ (flatMatIdx r c))).coeffs u_idx = 0
        change ∑ j : Fin m, (φ (flatMatIdx r c)).coeffs j * (ψ_m j).coeffs u_idx = 0
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hψ0 : (ψ_m j).coeffs u_idx = 0
        · simp [hψ0]
        · have hj_U : flatMatRow (freeIdx j) ∈ U ∧ flatMatCol (freeIdx j) ∈ U := by
            dsimp only [ψ_m] at hψ0
            by_cases hrU : flatMatRow (freeIdx j) ∈ U
            · by_cases hcU : flatMatCol (freeIdx j) ∈ U
              · exact ⟨hrU, hcU⟩
              · simp [hrU, hcU] at hψ0
            · simp [hrU] at hψ0
          have hj_not_S : freeIdx j ∉ S := by
            have := hU_disj_S _ hj_U.1 _ hj_U.2
            simpa [flatMatIdx_row_col] using this
          by_cases hφ0 : (φ (flatMatIdx r c)).coeffs j = 0
          · simp [hφ0]
          · have heq := hstar (flatMatIdx r c) j hj_not_S hφ0
            exfalso
            apply hnotU
            rw [← heq] at hj_U
            simpa [flatMatRow_flatMatIdx, flatMatCol_flatMatIdx] using hj_U
      have hψ_not_BB_val : ∀ r c : Fin n, (¬ (r ∈ B₀ ∧ c ∈ B₀)) → (¬ (r ∈ U ∧ c ∈ U)) →
          ψ_poly (flatMatIdx r c) = MvPolynomial.C (blockConst (flatMatIdx r c)) := by
        intro r c hnot hUrc
        have hnotS : flatMatIdx r c ∉ S := h_not_S_of_not_BB r c hnot
        dsimp only [ψ_poly]
        rw [h_not_S_const (flatMatIdx r c) hnotS]
        let hex := hfree_of_not_S (flatMatIdx r c) hnotS
        change (ψ_m hex.choose).toMvPoly = MvPolynomial.C (blockConst (flatMatIdx r c))
        have hidx : freeIdx hex.choose = flatMatIdx r c := hex.choose_spec
        have hr_row : flatMatRow (freeIdx hex.choose) = r := by rw [hidx, flatMatRow_flatMatIdx]
        have hc_col : flatMatCol (freeIdx hex.choose) = c := by rw [hidx, flatMatCol_flatMatIdx]
        dsimp only [ψ_m]
        rw [hr_row, hc_col, hidx]
        by_cases hrU : r ∈ U
        · have hcU : c ∉ U := fun hc => hUrc ⟨hrU, hc⟩
          simp only [hrU, hcU, ↓reduceDIte, LinearForm.toMvPoly]
          simp
        · simp only [hrU, ↓reduceDIte, LinearForm.toMvPoly]
          simp
      let invSwapFun : Fin n → Fin n := fun x =>
        if h0 : x ∈ B₀ then (ι ⟨x, h0⟩ : Fin n)
        else if h1 : x ∈ B₁ then (ι.symm ⟨x, h1⟩ : Fin n)
        else x
      have hinv_invol : Function.Involutive invSwapFun := by
        intro x
        dsimp only [invSwapFun]
        by_cases h0 : x ∈ B₀
        · have hb1 : (ι ⟨x, h0⟩ : Fin n) ∈ B₁ := (ι ⟨x, h0⟩).2
          have hnot0 : (ι ⟨x, h0⟩ : Fin n) ∉ B₀ := Finset.disjoint_right.mp hdisj hb1
          simp [h0, hnot0, hb1]
        · by_cases h1 : x ∈ B₁
          · have hb0 : (ι.symm ⟨x, h1⟩ : Fin n) ∈ B₀ := (ι.symm ⟨x, h1⟩).2
            simp [h0, h1, hb0]
          · simp [h0, h1]
      let invSwap : Equiv.Perm (Fin n) := ⟨invSwapFun, invSwapFun, hinv_invol, hinv_invol⟩
      have hinv_B₀ : ∀ (r : Fin n) (hr : r ∈ B₀), invSwap r = (ι ⟨r, hr⟩ : Fin n) := by
        intro r hr; change invSwapFun r = _; simp [invSwapFun, hr]
      have hinv_B₁ : ∀ (r : Fin n) (hr : r ∈ B₁), invSwap r = (ι.symm ⟨r, hr⟩ : Fin n) := by
        intro r hr
        change invSwapFun r = _
        have hnot0 : r ∉ B₀ := Finset.disjoint_right.mp hdisj hr
        simp [invSwapFun, hnot0, hr]
      have hinv_U : ∀ r ∈ U, invSwap r = r := by
        intro r hr
        change invSwapFun r = r
        have h1 : r ∉ B₀ := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hr).1).2
        have h2 : r ∉ B₁ := (Finset.mem_sdiff.mp hr).2
        simp [invSwapFun, h1, h2]
      have hB₀B₁ : ∀ (r : Fin n) (hr : r ∈ B₀) (c : Fin n) (hc : c ∈ B₁),
          ψ_poly (flatMatIdx r c) = if c = (ι ⟨r, hr⟩ : Fin n) then 1 else 0 := by
        intro r hr c hc
        have hnot : ¬ (r ∈ B₀ ∧ c ∈ B₀) := fun h => Finset.disjoint_right.mp hdisj hc h.2
        have hUrc : ¬ (r ∈ U ∧ c ∈ U) := fun h =>
          (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h.1).1).2 hr
        rw [hψ_not_BB_val r c hnot hUrc]
        simp only [blockConst, flatMatRow_flatMatIdx, flatMatCol_flatMatIdx, hr, hc, ↓reduceDIte]
        split_ifs <;> simp
      have hB₁B₀ : ∀ (r : Fin n) (hr : r ∈ B₁) (c : Fin n) (hc : c ∈ B₀),
          ψ_poly (flatMatIdx r c) = if c = (ι.symm ⟨r, hr⟩ : Fin n) then 1 else 0 := by
        intro r hr c hc
        have hnot : ¬ (r ∈ B₀ ∧ c ∈ B₀) := fun h => Finset.disjoint_right.mp hdisj hr h.1
        have hnotr0 : r ∉ B₀ := Finset.disjoint_right.mp hdisj hr
        have hUrc : ¬ (r ∈ U ∧ c ∈ U) := fun h => (Finset.mem_sdiff.mp h.1).2 hr
        rw [hψ_not_BB_val r c hnot hUrc]
        simp only [blockConst, flatMatRow_flatMatIdx, flatMatCol_flatMatIdx, hnotr0, hr, hc,
          ↓reduceDIte]
        split_ifs <;> simp
      have hB₁_zero : ∀ r ∈ B₁, ∀ c ∉ B₀, ψ_poly (flatMatIdx r c) = 0 := by
        intro r hr c hc
        have hnot : ¬ (r ∈ B₀ ∧ c ∈ B₀) := fun h => hc h.2
        have hnotr0 : r ∉ B₀ := Finset.disjoint_right.mp hdisj hr
        have hUrc : ¬ (r ∈ U ∧ c ∈ U) := fun h => (Finset.mem_sdiff.mp h.1).2 hr
        rw [hψ_not_BB_val r c hnot hUrc]
        simp only [blockConst, flatMatRow_flatMatIdx, flatMatCol_flatMatIdx, hnotr0, hr, hc,
          ↓reduceDIte, map_zero]
      have hB₀U_zero : ∀ r ∈ B₀, ∀ c ∈ U, ψ_poly (flatMatIdx r c) = 0 := by
        intro r hr c hc
        have hnotc0 : c ∉ B₀ := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hc).1).2
        have hnotc1 : c ∉ B₁ := (Finset.mem_sdiff.mp hc).2
        have hnot : ¬ (r ∈ B₀ ∧ c ∈ B₀) := fun h => hnotc0 h.2
        have hUrc : ¬ (r ∈ U ∧ c ∈ U) := fun h =>
          (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h.1).1).2 hr
        rw [hψ_not_BB_val r c hnot hUrc]
        simp only [blockConst, flatMatRow_flatMatIdx, flatMatCol_flatMatIdx, hr, hnotc1,
          ↓reduceDIte, map_zero]
      have hUB_zero : ∀ r ∈ U, ∀ c ∉ U, ψ_poly (flatMatIdx r c) = 0 := by
        intro r hr c hc
        have hnotr0 : r ∉ B₀ := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hr).1).2
        have hnotr1 : r ∉ B₁ := (Finset.mem_sdiff.mp hr).2
        have hnot : ¬ (r ∈ B₀ ∧ c ∈ B₀) := fun h => hnotr0 h.1
        have hUrc : ¬ (r ∈ U ∧ c ∈ U) := fun h => hc h.2
        rw [hψ_not_BB_val r c hnot hUrc]
        simp only [blockConst, flatMatRow_flatMatIdx, hnotr0, hnotr1, ↓reduceDIte, map_zero]
      have hsubst_eq : substLinearForm φ_final = MvPolynomial.eval₂Hom MvPolynomial.C ψ_poly := rfl
      have hpoly_lb : Nat.choose u k ^ 2 ≤ pdDimEq F k (substLinearForm φ_final C.toMvPoly) := by
        rw [hsubst_eq]
        rcases htarget with hdet | hperm
        · rw [hdet, ← weightedPermPoly_sign]
          have hblk := blockIdentity_weightedPermPoly B₀ B₁ hdisj ι eU ψ_poly hψ_UU
            hB₀B₁ hB₁B₀ hB₁_zero hB₀U_zero hUB_zero
            (fun σ => ((Equiv.Perm.sign σ : Int) : F))
            (fun τ => ((Equiv.Perm.sign τ : Int) : F)) invSwap hinv_B₀ hinv_B₁ hinv_U
            (fun τ => by simp [map_mul])
          rw [hblk, weightedPermPoly_sign]
          have hsign_ne : (((Equiv.Perm.sign invSwap : Int) : F)) ≠ 0 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign invSwap) with h | h <;> simp [h]
          have hdim_eq : pdDimEq F k (detPoly F u) =
              pdDimEq F k (MvPolynomial.C (((Equiv.Perm.sign invSwap : Int) : F)) * detPoly F u) := by
            refine le_antisymm ?_ (pdDimEq_C_mul_le F k _ _)
            have hinv_mul : detPoly F u =
                MvPolynomial.C ((((Equiv.Perm.sign invSwap : Int) : F))⁻¹) *
                  (MvPolynomial.C (((Equiv.Perm.sign invSwap : Int) : F)) * detPoly F u) := by
              rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hsign_ne, map_one, one_mul]
            conv_lhs => rw [hinv_mul]
            exact pdDimEq_C_mul_le F k _ _
          rw [← hdim_eq, detPoly_pdDimEq_eq]
        · rw [hperm, ← weightedPermPoly_one]
          have hblk := blockIdentity_weightedPermPoly B₀ B₁ hdisj ι eU ψ_poly hψ_UU
            hB₀B₁ hB₁B₀ hB₁_zero hB₀U_zero hUB_zero
            (fun _ => (1 : F)) (fun _ => (1 : F)) invSwap hinv_B₀ hinv_B₁ hinv_U
            (fun _ => by simp)
          rw [hblk, weightedPermPoly_one]
          simp only [map_one, one_mul]
          rw [permPoly_pdDimEq_eq]
      have hch_mono : Nat.choose m₀ k ≤ Nat.choose u k := Nat.choose_le_choose k hu_ge
      have hsq_mono : Nat.choose m₀ k ^ 2 ≤ Nat.choose u k ^ 2 := Nat.pow_le_pow_left hch_mono 2
      omega
    have hm₀_8 : n ≤ 8 * (m₀ / 2) := by
      dsimp only [m₀]
      omega
    have hn_sq_le : n ^ 2 ≤ 64 * (m₀ / 2) ^ 2 := by
      calc n ^ 2 ≤ (8 * (m₀ / 2)) ^ 2 := Nat.pow_le_pow_left hm₀_8 2
        _ = 64 * (m₀ / 2) ^ 2 := by ring
    calc n ^ 3 = n * n ^ 2 := by ring
      _ ≤ (6 * (n * n - m) * b) * (64 * (m₀ / 2) ^ 2) := Nat.mul_le_mul (by omega) hn_sq_le
      _ ≤ (6 * (n * n - m) * b) * (64 * (4 * k ^ 2 * t)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 64 ht_mul_lb.le)
      _ = 1536 * b * k ^ 2 * ((n * n - m) * t) := by ring
      _ ≤ 1600 * b * k ^ 2 * sigmaPiSigmaBottomProdWires C := by
          exact Nat.mul_le_mul (Nat.mul_le_mul_right (k ^ 2)
            (Nat.mul_le_mul_right b (by decide : 1536 ≤ 1600))) hnm_mul

/-- **Bounded-Bottom-Fan-In Depth-3 Lower Bound for the Determinant (`detPoly_bounded_bottom_depth3_lb`):**
Over **every** `[Field F]` (arbitrary characteristic), every `n ≥ 24`, `b ≥ 1`, and every
`C : SigmaPiSigma F (n * n)` with bottom fan-in `≤ b` computing `detPoly F n`:
either `2 ^ (n / 12) ≤ C.size` or
`n ^ 3 ≤ 1600 * b * (Nat.log 2 (C.size + 1) + 1) ^ 2 * sigmaPiSigmaBottomProdWires C`. -/
theorem detPoly_bounded_bottom_depth3_lb {F : Type} [Field F] [DecidableEq F]
    {n b : Nat} (hb : 1 ≤ b) (hn : 24 ≤ n) (C : SigmaPiSigma F (n * n))
    (hfan : HasBottomFanInBound b C) (hC : C.toMvPoly = detPoly F n) :
    2 ^ (n / 12) ≤ C.size ∨
      n ^ 3 ≤ 1600 * b * (Nat.log 2 (C.size + 1) + 1) ^ 2 * sigmaPiSigmaBottomProdWires C :=
  detOrPerm_bounded_bottom_core hb hn C hfan (Or.inl hC)

/-- **Bounded-Bottom-Fan-In Depth-3 Lower Bound for the Permanent (`permPoly_bounded_bottom_depth3_lb`):**
Over **every** `[Field F]` (arbitrary characteristic), every `n ≥ 24`, `b ≥ 1`, and every
`C : SigmaPiSigma F (n * n)` with bottom fan-in `≤ b` computing `permPoly F n`:
either `2 ^ (n / 12) ≤ C.size` or
`n ^ 3 ≤ 1600 * b * (Nat.log 2 (C.size + 1) + 1) ^ 2 * sigmaPiSigmaBottomProdWires C`. -/
theorem permPoly_bounded_bottom_depth3_lb {F : Type} [Field F] [DecidableEq F]
    {n b : Nat} (hb : 1 ≤ b) (hn : 24 ≤ n) (C : SigmaPiSigma F (n * n))
    (hfan : HasBottomFanInBound b C) (hC : C.toMvPoly = permPoly F n) :
    2 ^ (n / 12) ≤ C.size ∨
      n ^ 3 ≤ 1600 * b * (Nat.log 2 (C.size + 1) + 1) ^ 2 * sigmaPiSigmaBottomProdWires C :=
  detOrPerm_bounded_bottom_core hb hn C hfan (Or.inr hC)

/- Helper: `q ^ 3 ≤ 2 ^ q` for all `q ≥ 10`. -/
private theorem cube_le_two_pow {q : Nat} (hq : 10 ≤ q) : q ^ 3 ≤ 2 ^ q := by
  induction q, hq using Nat.le_induction with
  | base => decide
  | succ q hq ih =>
      have h2pow : (2 : Nat) ^ (q + 1) = 2 * 2 ^ q := by ring
      rw [h2pow]
      have hq2 : 10 * q ≤ q * q := Nat.mul_le_mul_right q hq
      have h1 : (q + 1) ^ 3 ≤ 2 * q ^ 3 := by nlinarith
      exact h1.trans (Nat.mul_le_mul_left 2 ih)

/- Helper: `(12 * q + 11) ^ 3 ≤ 2400 * 2 ^ q`? Wait: for `n ≥ 24`, compare `n ^ 3` against `2 ^ (n / 12)`. -/
private theorem cube_le_const_mul_two_pow_div12 (n : Nat) :
    n ^ 3 ≤ 22000000 * 2 ^ (n / 12) := by
  by_cases hn : n < 240
  · have h1 : n ^ 3 ≤ 240 ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h2 : 1 ≤ 2 ^ (n / 12) := Nat.one_le_two_pow
    nlinarith
  · have hq : 20 ≤ n / 12 := by omega
    have h1 := cube_le_two_pow (by omega : 10 ≤ n / 12)
    have h2 : n ≤ 13 * (n / 12) := by omega
    calc n ^ 3 ≤ (13 * (n / 12)) ^ 3 := Nat.pow_le_pow_left h2 3
      _ = 2197 * (n / 12) ^ 3 := by ring
      _ ≤ 2197 * 2 ^ (n / 12) := Nat.mul_le_mul_left 2197 h1
      _ ≤ 22000000 * 2 ^ (n / 12) := Nat.mul_le_mul_right _ (by omega)

/- Shared `Ω(n³ / (b (log S)²))` total-size bound helper for `Det_n` and `Perm_n`. -/
private theorem detOrPerm_bounded_bottom_totalSize_lb {F : Type} [Field F] [DecidableEq F]
    {n b : Nat} (hb : 1 ≤ b) (C : SigmaPiSigma F (n * n))
    (hfan : HasBottomFanInBound b C)
    (htarget : C.toMvPoly = detPoly F n ∨ C.toMvPoly = permPoly F n) :
    n ^ 3 ≤ 22000000 * b * (Nat.log 2 (sigmaPiSigmaTotalSize C + 2)) ^ 2 *
      (sigmaPiSigmaTotalSize C + 1) := by
  have hlog_ge : 1 ≤ Nat.log 2 (sigmaPiSigmaTotalSize C + 2) := by
    have h2 : 2 ≤ sigmaPiSigmaTotalSize C + 2 := by omega
    exact Nat.le_log_of_pow_le (by omega) (by rw [Nat.pow_one]; exact h2)
  by_cases hn24 : n < 24
  · have h1 : n ^ 3 ≤ 24 ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have hpos : 1 ≤ (Nat.log 2 (sigmaPiSigmaTotalSize C + 2)) ^ 2 :=
      Nat.one_le_pow 2 _ hlog_ge
    have h2 : 1 ≤ b * (Nat.log 2 (sigmaPiSigmaTotalSize C + 2)) ^ 2 *
        (sigmaPiSigmaTotalSize C + 1) :=
      Nat.mul_pos (Nat.mul_pos hb hpos) (Nat.succ_pos _)
    nlinarith
  · rcases detOrPerm_bounded_bottom_core hb (by omega) C hfan htarget with hsize | hwire
    · have h1 := cube_le_const_mul_two_pow_div12 n
      have h2 : 2 ^ (n / 12) ≤ sigmaPiSigmaTotalSize C + 1 :=
        hsize.trans ((sigmaPiSigmaSize_le_totalSize C).trans (Nat.le_succ _))
      have hpos : 1 ≤ (Nat.log 2 (sigmaPiSigmaTotalSize C + 2)) ^ 2 :=
        Nat.one_le_pow 2 _ hlog_ge
      have h3 : 1 ≤ b * (Nat.log 2 (sigmaPiSigmaTotalSize C + 2)) ^ 2 :=
        Nat.mul_pos hb hpos
      calc n ^ 3 ≤ 22000000 * 2 ^ (n / 12) := h1
        _ ≤ 22000000 * (sigmaPiSigmaTotalSize C + 1) := Nat.mul_le_mul_left _ h2
        _ = 22000000 * 1 * (sigmaPiSigmaTotalSize C + 1) := by ring
        _ ≤ 22000000 * (b * (Nat.log 2 (sigmaPiSigmaTotalSize C + 2)) ^ 2) *
            (sigmaPiSigmaTotalSize C + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h3)
        _ = 22000000 * b * (Nat.log 2 (sigmaPiSigmaTotalSize C + 2)) ^ 2 *
            (sigmaPiSigmaTotalSize C + 1) := by ring
    · have hlog_le : Nat.log 2 (C.size + 1) + 1 ≤
          2 * Nat.log 2 (sigmaPiSigmaTotalSize C + 2) := by
        have h1 : C.size + 1 ≤ sigmaPiSigmaTotalSize C + 2 := by
          have := sigmaPiSigmaSize_le_totalSize C
          omega
        have h2 : Nat.log 2 (C.size + 1) ≤ Nat.log 2 (sigmaPiSigmaTotalSize C + 2) :=
          Nat.log_mono_right h1
        omega
      have hlog_sq : (Nat.log 2 (C.size + 1) + 1) ^ 2 ≤
          4 * (Nat.log 2 (sigmaPiSigmaTotalSize C + 2)) ^ 2 := by
        calc (Nat.log 2 (C.size + 1) + 1) ^ 2
            ≤ (2 * Nat.log 2 (sigmaPiSigmaTotalSize C + 2)) ^ 2 :=
              Nat.pow_le_pow_left hlog_le 2
          _ = 4 * (Nat.log 2 (sigmaPiSigmaTotalSize C + 2)) ^ 2 := by ring
      have hW_le : sigmaPiSigmaBottomProdWires C ≤ sigmaPiSigmaTotalSize C + 1 :=
        (sigmaPiSigmaBottomProdWires_le_totalSize C).trans (Nat.le_succ _)
      calc n ^ 3
          ≤ 1600 * b * (Nat.log 2 (C.size + 1) + 1) ^ 2 * sigmaPiSigmaBottomProdWires C := hwire
        _ ≤ 1600 * b * (4 * (Nat.log 2 (sigmaPiSigmaTotalSize C + 2)) ^ 2) *
            (sigmaPiSigmaTotalSize C + 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hlog_sq) hW_le
        _ = 6400 * b * (Nat.log 2 (sigmaPiSigmaTotalSize C + 2)) ^ 2 *
            (sigmaPiSigmaTotalSize C + 1) := by ring
        _ ≤ 22000000 * b * (Nat.log 2 (sigmaPiSigmaTotalSize C + 2)) ^ 2 *
            (sigmaPiSigmaTotalSize C + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))

/-- **Unified `Ω(n³ / (b (log S)²))` Total-Size Bound for `Det_n` (`detPoly_bounded_bottom_totalSize_lb`):**
Over **every** `[Field F]` (arbitrary characteristic), every `n`, `b ≥ 1`, and every
`C : SigmaPiSigma F (n * n)` with bottom fan-in `≤ b` computing `detPoly F n`:
`n ^ 3 ≤ 22000000 * b * (Nat.log 2 (sigmaPiSigmaTotalSize C + 2)) ^ 2 * (sigmaPiSigmaTotalSize C + 1)`. -/
theorem detPoly_bounded_bottom_totalSize_lb {F : Type} [Field F] [DecidableEq F]
    {n b : Nat} (hb : 1 ≤ b) (C : SigmaPiSigma F (n * n))
    (hfan : HasBottomFanInBound b C) (hC : C.toMvPoly = detPoly F n) :
    n ^ 3 ≤ 22000000 * b * (Nat.log 2 (sigmaPiSigmaTotalSize C + 2)) ^ 2 *
      (sigmaPiSigmaTotalSize C + 1) :=
  detOrPerm_bounded_bottom_totalSize_lb hb C hfan (Or.inl hC)

/-- **Unified `Ω(n³ / (b (log S)²))` Total-Size Bound for `Perm_n` (`permPoly_bounded_bottom_totalSize_lb`):**
Over **every** `[Field F]` (arbitrary characteristic), every `n`, `b ≥ 1`, and every
`C : SigmaPiSigma F (n * n)` with bottom fan-in `≤ b` computing `permPoly F n`:
`n ^ 3 ≤ 22000000 * b * (Nat.log 2 (sigmaPiSigmaTotalSize C + 2)) ^ 2 * (sigmaPiSigmaTotalSize C + 1)`. -/
theorem permPoly_bounded_bottom_totalSize_lb {F : Type} [Field F] [DecidableEq F]
    {n b : Nat} (hb : 1 ≤ b) (C : SigmaPiSigma F (n * n))
    (hfan : HasBottomFanInBound b C) (hC : C.toMvPoly = permPoly F n) :
    n ^ 3 ≤ 22000000 * b * (Nat.log 2 (sigmaPiSigmaTotalSize C + 2)) ^ 2 *
      (sigmaPiSigmaTotalSize C + 1) :=
  detOrPerm_bounded_bottom_totalSize_lb hb C hfan (Or.inr hC)

end PNP.ShpilkaWigdersonQuadraticDepth3LB
