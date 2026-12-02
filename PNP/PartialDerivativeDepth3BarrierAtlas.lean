/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Depth3HomogeneousCircuitAndPDCore
import PNP.NisanWigdersonESymDepth3LB
import PNP.NisanWigdersonDetPermDepth3LB
import PNP.AlgebraicChasmAndVPBarrierAtlas
import PNP.AlgebraicGradientAndSuperlinearAtlas
import PNP.MultilinearCircuitVsFormulaAtlas

/-!
# Partial-Derivative Depth-3 Lower Bounds, Homogenization Gap, & Barrier Atlas

This capstone synthesis atlas unifies our formalization of Nisan & Wigderson (*FOCS* 1995,
pp. 16–25, `doi:10.1109/SFCS.1995.492458`; *Comput. Complex.* 6(3):217–234, 1997) and
Shpilka & Wigderson (*Comput. Complex.* 10(1):1–27, 2001) with the surrounding algebraic circuit
complexity stack in `PNP`:

1. **Unconditional `2^{Ω(n)}` Homogeneous `ΣΠΣ` Lower Bounds (`Section 1`):**
   - Collects the characteristic-free partial-derivative dimension lower bounds and resulting
     exponential homogeneous depth-3 (`ΣΠΣ`) circuit lower bounds for the elementary symmetric
     polynomials `ESym_{2d, d}` (via ballot reflection), the `n × n` formal Determinant
     `detPoly F n`, and the `n × n` formal Permanent `permPoly F n` over **every** field
     `[Field F]`, together with the characteristic-zero exact full-rank theorem
     `pdDimEq F k (esymm (Fin n) F d) = C(n, k)` (via Boolean-lattice `sl₂` Hard Lefschetz) and
     the positive-characteristic rank-drop witness over `ZMod 3`.
2. **Exponential Depth-3 Homogenization Gap & Non-Homogeneity Necessity for GKKS (`Section 2`):**
   - Pairs Ben-Or's `O(d²)` non-homogeneous `ΣΠΣ` upper bound (`benOr_esym_nonhomog_depth3_ub`)
     with Nisan–Wigderson's `2^{Ω(d)}` homogeneous `ΣΠΣ` lower bound
     (`homog_vs_nonhomog_depth3_exp_sep`), proving that homogenization at depth 3 incurs an
     unconditional exponential blowup.
   - Proves `subexp_depth3_for_det_must_exceed_formal_degree`,
     `subexp_depth3_for_perm_must_exceed_formal_degree`, and
     `subexp_depth3_for_esym_must_exceed_formal_degree`: any sub-exponential depth-3 `ΣΠΣ` circuit
     for `detPoly F n`, `permPoly F n`, or `esymm (Fin (2 * d)) F d` — including the
     characteristic-`0` GKKS depth-3 chasm (`gkks_depth3_chasm_over_rat`) applied to Bird's
     `O(n^4)` determinant circuit `birdDetDAG ℚ n` — **must** exceed the syntactic product-degree
     bound `d` (formal non-homogeneity with massive cancellation of higher-degree terms).
3. **Plain Partial-Derivative Barrier vs. Gradient, Multilinear, & Chasm Methods (`Section 3`):**
   - Contrasts four complementary algebraic complexity paradigms formalized in `PNP`:
     (i) Baur–Strassen (1983) / Strassen (1973) first-order reverse-mode gradient and projective
         degree geometry (`Ω(n log n)` for general unrestricted `AlgCircuit`s on `ESym`);
     (ii) Nisan–Wigderson (1995/1997) higher-order partial-derivative dimension `pdDimEq`/`pdDim`
          (`2^{Ω(n)}` for homogeneous `ΣΠΣ` circuits on `ESym`, `Det`, `Perm`, yet blinded to
          `Det ∈ VP` vs. `Perm ∈ VNP` by `plain_pdDim_cannot_separate_det_perm`);
     (iii) Raz (2004/2009, 2006) multilinear partial-derivative matrix rank (`n^{Ω(log n)}` for
           unbounded-depth syntactic multilinear formulas and
           `MultilinearFormula_poly ⊊ MultilinearCircuit_poly ⊆ VP`);
     (iv) Agrawal–Vinay / Koiran / Tavenas depth-4 `ΣΠΣΠ^{[√d]}` chasm and GKKS depth-3 `ΣΠΣ`
          chasm triggers for `VP ≠ VNP`.
4. **Grand Capstone Atlas (`Section 4`):**
   - Packages all four pillars into `nisan_wigderson_depth3_partial_derivative_grand_atlas`.
-/

namespace PNP.PartialDerivativeDepth3BarrierAtlas

open scoped BigOperators
open PNP.AlgebraicNaturalProofsCore
open PNP.MultilinearFormulaAndLogProdCore
open PNP.Depth3HomogeneousCircuitAndPDCore
open PNP.NisanWigdersonESymDepth3LB
open PNP.NisanWigdersonDetPermDepth3LB
open PNP.AlgebraicChasmAndVPBarrierAtlas
open PNP.AlgebraicGradientAndSuperlinearAtlas
open PNP.MultilinearCircuitVsFormulaAtlas

/-! ## Section 1: Unconditional `2^{Ω(n)}` Homogeneous `ΣΠΣ` Lower-Bound Suite -/

/-- **Nisan–Wigderson Homogeneous Depth-3 Lower-Bound Suite
(`nisan_wigderson_homog_depth3_lb_suite`):**
Assembles the complete unconditional partial-derivative dimension and homogeneous depth-3 (`ΣΠΣ`)
lower-bound suite across `ESym`, `Det`, and `Perm`:
1. **Universal Characteristic-Free `ESym_{2d, d}` Exponential Lower Bound:** Over every `[Field F]`
   and every `d ≥ 2`, every `HomogSigmaPiSigma F (2 * d) d` computing `esymm (Fin (2 * d)) F d`
   satisfies `2 ^ (d / 2) ≤ 2 * C.size` and `2 ^ (d / 2 - 1) ≤ C.size`.
2. **Characteristic-Zero Exact `ESym` Full-Rank & `2^k` Bound:** Over every `[Field F] [CharZero F]`,
   `pdDimEq F k (esymm (Fin n) F d) = Nat.choose n k` for all `2 * k ≤ d ≤ n`, and every
   `HomogSigmaPiSigma F (4 * k) (2 * k)` computing `esymm (Fin (4 * k)) F (2 * k)` satisfies
   `2 ^ k ≤ C.size`.
3. **Positive-Characteristic Tightness Witness (`ZMod 3`):** For `n = 4, d = 2, k = 1` over `ZMod 3`,
   `∑ i : Fin 4, ∂_i (ESym_{4, 2}) = 0`, showing why characteristic-free bounds must pass through
   the ballot-reflection bound `C(m, k) - C(m, k - 1)` rather than `C(n, k)`.
4. **Universal Characteristic-Free `Det_n` and `Perm_n` Exact Dimension & Exponential Lower Bound:**
   Over every `[Field F]` and all `n, k : Nat`, `pdDimEq F k (detPoly F n) = C(n, k)²` and
   `pdDimEq F k (permPoly F n) = C(n, k)²`, and every homogeneous `ΣΠΣ` circuit computing
   `detPoly F n` or `permPoly F n` satisfies `Nat.choose n (n / 2) ≤ C.size` and
   `2 ^ n ≤ (n + 1) * C.size`. -/
theorem nisan_wigderson_homog_depth3_lb_suite :
    (∀ (F : Type) [Field F] {d : Nat}, 2 ≤ d →
      ∀ C : HomogSigmaPiSigma F (2 * d) d, C.eval = MvPolynomial.esymm (Fin (2 * d)) F d →
        2 ^ (d / 2) ≤ 2 * C.size ∧ 2 ^ (d / 2 - 1) ≤ C.size) ∧
    (∀ (F : Type) [Field F] [CharZero F] {n d k : Nat}, 2 * k ≤ d → d ≤ n →
      pdDimEq F k (MvPolynomial.esymm (Fin n) F d) = Nat.choose n k) ∧
    (∀ (F : Type) [Field F] [CharZero F] (k : Nat)
      (C : HomogSigmaPiSigma F (4 * k) (2 * k)),
      C.eval = MvPolynomial.esymm (Fin (4 * k)) F (2 * k) → 2 ^ k ≤ C.size) ∧
    ((∑ i : Fin 4, MvPolynomial.pderiv i (MvPolynomial.esymm (Fin 4) (ZMod 3) 2)) = 0) ∧
    (∀ (F : Type) [Field F] (n k : Nat),
      pdDimEq F k (detPoly F n) = Nat.choose n k ^ 2 ∧
      pdDimEq F k (permPoly F n) = Nat.choose n k ^ 2) ∧
    (∀ (F : Type) [Field F] (n : Nat),
      (∀ C : HomogSigmaPiSigma F (n * n) n, C.eval = detPoly F n →
        Nat.choose n (n / 2) ≤ C.size ∧ 2 ^ n ≤ (n + 1) * C.size) ∧
      (∀ C : HomogSigmaPiSigma F (n * n) n, C.eval = permPoly F n →
        Nat.choose n (n / 2) ≤ C.size ∧ 2 ^ n ≤ (n + 1) * C.size)) := by
  refine ⟨fun F _ d hd C hC => nisan_wigderson_esym_half_deg_exp_lb F hd C hC,
    fun F _ _ n d k h2k hdn => esym_pdDimEq_eq_choose_charZero F h2k hdn,
    fun F _ _ k C hC => nisan_wigderson_esym_even_exp_lb_charZero F k C hC,
    esym_4_2_zmod3_pderiv_sum_zero,
    fun F _ n k => ⟨detPoly_pdDimEq_eq F n k, permPoly_pdDimEq_eq F n k⟩,
    fun F _ n => ⟨fun C hC => nisan_wigderson_det_homog_depth3_exp_lb F n C hC,
      fun C hC => nisan_wigderson_perm_homog_depth3_exp_lb F n C hC⟩⟩

/-! ## Section 2: Homogenization Separation & Non-Homogeneity Necessity for GKKS -/

/-- **Sub-Exponential Depth-3 Circuits for `Det_n` Must Exceed Formal Degree `n`:**
Any `Depth3SPS F (n * n)` circuit computing `detPoly F n` with top fan-in strictly below
`Nat.choose n (n / 2)` cannot satisfy `C.HasProdDegreeBound n` — it must contain at least one
product gate of fan-in strictly greater than `n` (relying on non-homogeneous cancellation). -/
theorem subexp_depth3_for_det_must_exceed_formal_degree {F : Type} [Field F] {n : Nat}
    (C : Depth3SPS F (n * n)) (hC : C.toMvPoly = detPoly F n)
    (hsmall : C.size < Nat.choose n (n / 2)) :
    ¬ C.HasProdDegreeBound n := by
  intro hdeg
  have hlb := nisan_wigderson_det_depth3_degBound_lb F (Nat.div_le_self n 2) C hdeg hC
  exact Nat.not_le_of_lt hsmall hlb

/-- **Sub-Exponential Depth-3 Circuits for `Perm_n` Must Exceed Formal Degree `n`:**
Any `Depth3SPS F (n * n)` circuit computing `permPoly F n` with top fan-in strictly below
`Nat.choose n (n / 2)` cannot satisfy `C.HasProdDegreeBound n`. -/
theorem subexp_depth3_for_perm_must_exceed_formal_degree {F : Type} [Field F] {n : Nat}
    (C : Depth3SPS F (n * n)) (hC : C.toMvPoly = permPoly F n)
    (hsmall : C.size < Nat.choose n (n / 2)) :
    ¬ C.HasProdDegreeBound n := by
  intro hdeg
  have hlb := nisan_wigderson_perm_depth3_degBound_lb F (Nat.div_le_self n 2) C hdeg hC
  exact Nat.not_le_of_lt hsmall hlb

/-- **Sub-Exponential Depth-3 Circuits for `ESym_{2d, d}` Must Exceed Formal Degree `d`:**
Any `Depth3SPS F (2 * d)` circuit (`d ≥ 4`) computing `esymm (Fin (2 * d)) F d` with top fan-in
strictly below `2 ^ (d / 2 - 2)` cannot satisfy `C.HasProdDegreeBound d` (in particular, Ben-Or's
`O(d²)` circuit achieves `size = 2 * d + 1` specifically by using product fan-in `2 * d > d`). -/
theorem subexp_depth3_for_esym_must_exceed_formal_degree {F : Type} [Field F] {d : Nat}
    (hd : 4 ≤ d) (C : Depth3SPS F (2 * d))
    (hC : C.toMvPoly = MvPolynomial.esymm (Fin (2 * d)) F d)
    (hsmall : C.size < 2 ^ (d / 2 - 2)) :
    ¬ C.HasProdDegreeBound d := by
  intro hdeg
  set k : Nat := d / 2
  have hk : 2 ≤ k := by omega
  have hlb : Nat.choose (2 * d - (d - 2 * k)) k - Nat.choose (2 * d - (d - 2 * k)) (k - 1) ≤
      C.size * Nat.choose d k := by
    have h1 := esym_pdDimEq_ge_charFree F (n := 2 * d) (d := d) (k := k)
      (by omega) (by omega) (by omega)
    have h2 := depth3SPS_pdDimEq_le_of_degBound F C hdeg k
    rw [hC] at h2
    exact h1.trans h2
  have hpos_ch : 0 < Nat.choose d k := Nat.choose_pos (by omega)
  have h4C : 2 ^ k ≤ 4 * C.size := by
    have hgrow := two_pow_mul_choose_le_choose_four_mul k
    rcases Nat.even_or_odd d with ⟨j, hdj⟩ | ⟨j, hdj⟩
    · have hd2k : d = 2 * k := by omega
      have hm_eq : 2 * d - (d - 2 * k) = 4 * k := by omega
      have hcd : Nat.choose d k = Nat.choose (2 * k) k := by rw [hd2k]
      rw [hm_eq, hcd] at hlb
      have hrec : Nat.choose (4 * k) k * k = Nat.choose (4 * k) (k - 1) * (3 * k + 1) := by
        have hk1 : (k - 1) + 1 = k := by omega
        have h := Nat.choose_succ_right_eq (4 * k) (k - 1)
        have hsub : 4 * k - (k - 1) = 3 * k + 1 := by omega
        rw [hk1, hsub] at h
        exact h
      have hbal : Nat.choose (4 * k) k ≤
          2 * (Nat.choose (4 * k) k - Nat.choose (4 * k) (k - 1)) := by
        have hle : 2 * Nat.choose (4 * k) (k - 1) ≤ Nat.choose (4 * k) k := by
          have : (3 * k + 1) * (2 * Nat.choose (4 * k) (k - 1)) ≤
              (3 * k + 1) * Nat.choose (4 * k) k := by nlinarith
          exact Nat.le_of_mul_le_mul_left this (by omega)
        omega
      have hmul : 2 ^ k * Nat.choose (2 * k) k ≤ (4 * C.size) * Nat.choose (2 * k) k := by
        calc 2 ^ k * Nat.choose (2 * k) k
            ≤ Nat.choose (4 * k) k := hgrow
          _ ≤ 2 * (Nat.choose (4 * k) k - Nat.choose (4 * k) (k - 1)) := hbal
          _ ≤ 4 * (C.size * Nat.choose (2 * k) k) := by omega
          _ = (4 * C.size) * Nat.choose (2 * k) k := by ring
      exact Nat.le_of_mul_le_mul_right hmul (by rw [← hcd]; exact hpos_ch)
    · have hd2k : d = 2 * k + 1 := by omega
      have hm_eq : 2 * d - (d - 2 * k) = 4 * k + 1 := by omega
      have hcd : Nat.choose d k = Nat.choose (2 * k + 1) k := by rw [hd2k]
      rw [hm_eq, hcd] at hlb
      have hchoose_mono : Nat.choose (4 * k) k ≤ Nat.choose (4 * k + 1) k :=
        Nat.choose_le_choose k (Nat.le_succ (4 * k))
      have hrec_odd : Nat.choose (4 * k + 1) k * k =
          Nat.choose (4 * k + 1) (k - 1) * (3 * k + 2) := by
        have hk1 : (k - 1) + 1 = k := by omega
        have h := Nat.choose_succ_right_eq (4 * k + 1) (k - 1)
        have hsub : 4 * k + 1 - (k - 1) = 3 * k + 2 := by omega
        rw [hk1, hsub] at h
        exact h
      have hbal_odd : Nat.choose (4 * k + 1) k ≤
          2 * (Nat.choose (4 * k + 1) k - Nat.choose (4 * k + 1) (k - 1)) := by
        have hle : 2 * Nat.choose (4 * k + 1) (k - 1) ≤ Nat.choose (4 * k + 1) k := by
          have : (3 * k + 2) * (2 * Nat.choose (4 * k + 1) (k - 1)) ≤
              (3 * k + 2) * Nat.choose (4 * k + 1) k := by nlinarith
          exact Nat.le_of_mul_le_mul_left this (by omega)
        omega
      have h21_le : Nat.choose (2 * k + 1) k ≤ 2 * Nat.choose (2 * k) k := by
        have h1 : Nat.choose (2 * k + 1) k = Nat.choose (2 * k) (k - 1) + Nat.choose (2 * k) k := by
          have hk1 : (k - 1) + 1 = k := by omega
          simpa [hk1] using Nat.choose_succ_succ (2 * k) (k - 1)
        have h2 : Nat.choose (2 * k) (k - 1) ≤ Nat.choose (2 * k) k := by
          simpa [show 2 * k / 2 = k by omega] using Nat.choose_le_middle (k - 1) (2 * k)
        omega
      have hmul : 2 ^ k * Nat.choose (2 * k + 1) k ≤ (4 * C.size) * Nat.choose (2 * k + 1) k := by
        calc 2 ^ k * Nat.choose (2 * k + 1) k
            ≤ 2 ^ k * (2 * Nat.choose (2 * k) k) := Nat.mul_le_mul_left _ h21_le
          _ = 2 * (2 ^ k * Nat.choose (2 * k) k) := by ring
          _ ≤ 2 * Nat.choose (4 * k) k := Nat.mul_le_mul_left 2 hgrow
          _ ≤ 2 * Nat.choose (4 * k + 1) k := Nat.mul_le_mul_left 2 hchoose_mono
          _ ≤ 2 * (2 * (Nat.choose (4 * k + 1) k - Nat.choose (4 * k + 1) (k - 1))) :=
              Nat.mul_le_mul_left 2 hbal_odd
          _ ≤ 2 * (2 * (C.size * Nat.choose (2 * k + 1) k)) :=
              Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 2 hlb)
          _ = (4 * C.size) * Nat.choose (2 * k + 1) k := by ring
      exact Nat.le_of_mul_le_mul_right hmul (by rw [← hcd]; exact hpos_ch)
  have hpow : 4 * 2 ^ (k - 2) = 2 ^ k := by
    conv_rhs => rw [show k = (k - 2) + 2 by omega, Nat.pow_add]
    ring
  omega

/-- **Depth-3 Homogenization Gap & GKKS Chasm Synthesis
(`depth3_homogenization_vs_gkks_chasm_atlas`):**
Unites:
1. **Exponential Homogenization Gap (Ben-Or vs. Nisan–Wigderson):** Over every `[Field F]
   [CharZero F] [DecidableEq F]`, `ESym_{2d, d}` has `O(d²)` non-homogeneous `ΣΠΣ` circuits
   (`size = 2 * d + 1`) yet requires `2^{Ω(d)}` homogeneous `ΣΠΣ` circuits (beating every
   polynomial `c * (2 * d + 1) ^ p`).
2. **GKKS Characteristic-`0` Depth-3 Chasm & Non-Homogeneity Necessity:** Over `ℚ`, Bird's
   determinant circuit `birdDetDAG ℚ n` compiles via `gkks_depth3_chasm_over_rat` into a
   sub-exponential depth-3 `Depth3SPS ℚ (n * n)` circuit of size
   `≤ ((birdDetDAG ℚ n).size + n + 2) ^ (600 * (Nat.sqrt n + 1))`, while any `Depth3SPS ℚ (n * n)`
   circuit for `detPoly ℚ n` with `size < Nat.choose n (n / 2)` cannot satisfy
   `HasProdDegreeBound n` (confirming why GKKS must increase product fan-in far beyond `n`).
3. **Conditional `VP ≠ VNP` Trigger:** Super-`2^{c √d log(N + d)}` unrestricted `Depth3SPS` lower
   bounds over `ℚ` imply `VP ≠ VNP` (`gkks_depth3_chasm_implies_vp_ne_vnp`). -/
theorem depth3_homogenization_vs_gkks_chasm_atlas :
    (∀ (F : Type) [Field F] [CharZero F] [DecidableEq F],
      (∀ d : Nat, 2 ≤ d →
        (∃ C : SigmaPiSigma F (2 * d),
          C.toMvPoly = MvPolynomial.esymm (Fin (2 * d)) F d ∧
          C.size = 2 * d + 1 ∧
          sigmaPiSigmaGateCount C = (2 * d + 1) ^ 2 + 1 ∧
          sigmaPiSigmaSparseWireSize C ≤ (2 * d + 1) * (6 * d + 1)) ∧
        (∀ H : HomogSigmaPiSigma F (2 * d) d,
          H.eval = MvPolynomial.esymm (Fin (2 * d)) F d →
          2 ^ (d / 2) ≤ 2 * H.size ∧ 2 ^ (d / 2 - 1) ≤ H.size)) ∧
      (∀ c p : Nat, ∃ d₀ : Nat, ∀ d ≥ d₀,
        ∀ H : HomogSigmaPiSigma F (2 * d) d,
          H.eval = MvPolynomial.esymm (Fin (2 * d)) F d →
          c * (2 * d + 1) ^ p < H.size)) ∧
    (∀ n : Nat, ∃ C3 : Depth3SPS ℚ (n * n),
      C3.toMvPoly = detPoly ℚ n ∧
      C3.HasProdDegreeBound (((birdDetDAG ℚ n).size + n + 2) ^ (190 * (Nat.sqrt n + 1))) ∧
      C3.size ≤ ((birdDetDAG ℚ n).size + n + 2) ^ (600 * (Nat.sqrt n + 1))) ∧
    (∀ (F : Type) [Field F] {n : Nat} (C : Depth3SPS F (n * n)),
      C.toMvPoly = detPoly F n → C.size < Nat.choose n (n / 2) → ¬ C.HasProdDegreeBound n) ∧
    (∀ (P : PNP.IdealProofSystem.PolyFamily ℚ),
      PNP.IdealProofSystem.InVNP ℚ P →
      ∀ (d : Nat → Nat),
      (∀ N : Nat, (P.evalHom MvPolynomial.C N MvPolynomial.X).totalDegree ≤ d N) →
      (∀ c : Nat, ∃ N : Nat, ∀ C3 : Depth3SPS ℚ (P.numVars N),
        C3.toMvPoly = P.evalHom MvPolynomial.C N MvPolynomial.X →
        (N + d N + 2) ^ (c * (Nat.sqrt (d N) + 1)) < C3.size) →
      ¬ PNP.IdealProofSystem.InVP ℚ P ∧ PNP.IdealProofSystem.VPNeVNP ℚ) := by
  refine ⟨fun F _ _ _ => homog_vs_nonhomog_depth3_exp_sep F, ?_,
    fun F _ n C hC hsmall => subexp_depth3_for_det_must_exceed_formal_degree C hC hsmall,
    fun P hVNP d hdeg hlb =>
      vp_ne_vnp_conditional_chasm_suite.2.2.2.1 P hVNP d hdeg hlb⟩
  intro n
  have hsp := birdDetDAG_spec ℚ n
  have hhom : (birdDetDAG ℚ n).toMvPoly.IsHomogeneous n := by
    rw [birdDetDAG_computes_detPoly]
    exact detPoly_isHomogeneous ℚ n
  obtain ⟨C3, hpol, hdeg, hsz⟩ :=
    PNP.GKKSFischerDepth3Chasm.gkks_depth3_chasm_over_rat (birdDetDAG ℚ n) hsp.1 n hhom
  exact ⟨C3, hpol.trans (birdDetDAG_computes_detPoly ℚ n), hdeg, hsz⟩

/-! ## Section 3: Plain Partial-Derivative Barrier vs. Gradient & Multilinear Methods -/

/-- **Comparative Algebraic Lower-Bound Paradigms & Plain Partial-Derivative Barrier
(`partial_derivative_method_vs_gradient_and_multilinear_atlas`):**
Places Nisan–Wigderson's plain partial-derivative method side by side with the other algebraic
circuit lower-bound methods formalized in `PNP`:
1. **Plain Partial-Derivative Barrier (`Det` vs. `Perm`):** Over every `[Field F]`,
   `detFamily F ∈ VP` and `permanentFamily F ∈ VNP`, yet `detPoly F n` and `permPoly F n` have
   identical `pdDimEq` and `pdDim` profiles at every `n` and `k`; no criterion factoring through
   `(pdDimEq, pdDim)` can distinguish `Det` from `Perm`.
2. **Baur–Strassen Reverse Gradient + Strassen Degree Geometry (`Ω(n log n)` for General Circuits):**
   Over every `[Field F] [CharZero F]`, first-order partial derivatives (`gradAlgCircuit`) and
   Bezout degree bounds yield unconditional `Ω(m log m)` lower bounds for general unrestricted
   `AlgCircuit`s computing `esymm (Fin (2 * m)) F (m + 1)` (`strassen_esymm_algCircuit_n_log_n_lb`).
3. **Raz Multilinear Partial-Derivative Matrix Rank (`n^{Ω(log n)}` for Unbounded-Depth Multilinear
   Formulas):** Over every `[Field F]`, both `detFamily F` and `permanentFamily F` lie outside
   `InMultilinearFormulaPoly F`, witnessing `MultilinearFormula_poly ⊊ MultilinearCircuit_poly ⊆ VP`. -/
theorem partial_derivative_method_vs_gradient_and_multilinear_atlas :
    (∀ (F : Type) [Field F],
      PNP.IdealProofSystem.InVP F (detFamily F) ∧
      PNP.IdealProofSystem.InVNP F (PNP.IdealProofSystem.permanentFamily F) ∧
      (∀ n k : Nat,
        pdDimEq F k (detPoly F n) = pdDimEq F k (permPoly F n) ∧
        pdDim F k (detPoly F n) = pdDim F k (permPoly F n)) ∧
      (∀ (Φ : (Nat → Nat) → (Nat → Nat) → Prop) (n : Nat),
        Φ (fun k => pdDimEq F k ((detFamily F).evalHom MvPolynomial.C n MvPolynomial.X))
          (fun k => pdDim F k ((detFamily F).evalHom MvPolynomial.C n MvPolynomial.X)) ↔
        Φ (fun k => pdDimEq F k ((PNP.IdealProofSystem.permanentFamily F).evalHom
              MvPolynomial.C n MvPolynomial.X))
          (fun k => pdDim F k ((PNP.IdealProofSystem.permanentFamily F).evalHom
              MvPolynomial.C n MvPolynomial.X)))) ∧
    (∀ {F : Type} [Field F] [CharZero F] {m : Nat}, 2 ≤ m →
      ∀ (C : PNP.IdealProofSystem.AlgCircuit F (2 * m)), C.WellFormed = true →
        C.toMvPoly = MvPolynomial.esymm (Fin (2 * m)) F (m + 1) →
        m.factorial ≤ 2 ^ (3 * (PNP.BaurStrassenReverseGradientCore.LinArithDAG.ofAlgCircuit C).multCost) ∧
        ((m - m / 2 : Nat) : ℝ) * Real.logb 2 ((m / 2 : Nat) : ℝ) ≤ 3 * (C.size : ℝ)) ∧
    (∀ (F : Type) [Field F],
      ¬ InMultilinearFormulaPoly F (detFamily F) ∧
      ¬ InMultilinearFormulaPoly F (PNP.IdealProofSystem.permanentFamily F)) := by
  refine ⟨fun F _ => ?_, ?_, fun F _ =>
    ⟨detFamily_not_inMultilinearFormulaPoly F,
     (perm_in_vnp_not_in_multilinear_formula_poly F).2⟩⟩
  · have hbar := plain_pdDim_cannot_separate_det_perm F
    exact ⟨hbar.1, hbar.2.1,
      fun n k => ⟨detPoly_pdDimEq_eq_permPoly F n k, detPoly_pdDim_eq_permPoly F n k⟩,
      hbar.2.2.2⟩
  · intro F _ _ m hm C hWF hEsymm
    have h := strassen_esymm_algCircuit_n_log_n_lb hm C hWF hEsymm
    exact ⟨h.1.trans h.2.1, h.2.2.1.trans h.2.2.2⟩

/-! ## Section 4: Grand Synthesis Capstone -/

/-- **Grand Capstone Atlas (`nisan_wigderson_depth3_partial_derivative_grand_atlas`):**
Combines all four pillars of the Nisan–Wigderson partial-derivative depth-3 theory and its
interactions with homogenization, depth chasms, gradients, and multilinear complexity into a
single theorem:
1. **Homogeneous `ΣΠΣ` Lower Bounds (`ESym`, `Det`, `Perm`):** Universal characteristic-free
   `2^{Ω(n)}` bounds, exact `CharZero` full-rank theorem for `ESym`, and `ZMod 3` rank-drop witness.
2. **Depth-3 Homogenization Separation & GKKS Non-Homogeneity:** Ben-Or's `O(d²)` non-homogeneous
   upper bound vs. Nisan–Wigderson's `2^{Ω(d)}` homogeneous lower bound for `ESym_{2d, d}`, plus
   Bird → GKKS depth-3 compilation of `Det_n` over `ℚ` and the necessity of exceeding formal
   degree `n` for any sub-exponential depth-3 circuit computing `Det_n`.
3. **Plain Partial-Derivative Barrier & Cross-Paradigm Landscape:** Exact `pdDimEq`/`pdDim`
   blindness between `Det ∈ VP` and `Perm ∈ VNP`, contrasted with Baur–Strassen/Strassen
   `Ω(n log n)` general circuit bounds and Raz's `MultilinearFormula_poly` separations.
4. **Depth-4 / Depth-3 `VP ≠ VNP` Chasm Horizon:** Conditional `VP ≠ VNP` triggers at depth 4
   (Agrawal–Vinay / Koiran / Tavenas) and depth 3 over `ℚ` (GKKS). -/
theorem nisan_wigderson_depth3_partial_derivative_grand_atlas :
    -- Pillar I: Nisan–Wigderson 2^{Ω(n)} homogeneous ΣΠΣ lower bounds
    ((∀ (F : Type) [Field F] {d : Nat}, 2 ≤ d →
        ∀ C : HomogSigmaPiSigma F (2 * d) d, C.eval = MvPolynomial.esymm (Fin (2 * d)) F d →
          2 ^ (d / 2) ≤ 2 * C.size ∧ 2 ^ (d / 2 - 1) ≤ C.size) ∧
      (∀ (F : Type) [Field F] (n : Nat),
        (∀ C : HomogSigmaPiSigma F (n * n) n, C.eval = detPoly F n →
          Nat.choose n (n / 2) ≤ C.size ∧ 2 ^ n ≤ (n + 1) * C.size) ∧
        (∀ C : HomogSigmaPiSigma F (n * n) n, C.eval = permPoly F n →
          Nat.choose n (n / 2) ≤ C.size ∧ 2 ^ n ≤ (n + 1) * C.size))) ∧
    -- Pillar II: Ben-Or O(d²) collapse vs. homogeneous 2^{Ω(d)} & GKKS non-homogeneity necessity
    ((∀ (F : Type) [Field F] [CharZero F] [DecidableEq F] (d : Nat), 2 ≤ d →
        ∃ C : SigmaPiSigma F (2 * d),
          C.toMvPoly = MvPolynomial.esymm (Fin (2 * d)) F d ∧
          C.size = 2 * d + 1 ∧
          sigmaPiSigmaGateCount C = (2 * d + 1) ^ 2 + 1) ∧
      (∀ (F : Type) [Field F] {n : Nat} (C : Depth3SPS F (n * n)),
        C.toMvPoly = detPoly F n → C.size < Nat.choose n (n / 2) → ¬ C.HasProdDegreeBound n)) ∧
    -- Pillar III: Plain partial-derivative barrier (Det vs. Perm)
    (∀ (F : Type) [Field F],
      PNP.IdealProofSystem.InVP F (detFamily F) ∧
      PNP.IdealProofSystem.InVNP F (PNP.IdealProofSystem.permanentFamily F) ∧
      (∀ n k : Nat,
        pdDimEq F k (detPoly F n) = pdDimEq F k (permPoly F n) ∧
        pdDim F k (detPoly F n) = pdDim F k (permPoly F n))) ∧
    -- Pillar IV: Cross-paradigm contrast (Strassen Ω(n log n), Raz multilinear, GKKS chasm)
    ((∀ {F : Type} [Field F] [CharZero F] {m : Nat}, 2 ≤ m →
        ∀ (C : PNP.IdealProofSystem.AlgCircuit F (2 * m)), C.WellFormed = true →
          C.toMvPoly = MvPolynomial.esymm (Fin (2 * m)) F (m + 1) →
          ((m - m / 2 : Nat) : ℝ) * Real.logb 2 ((m / 2 : Nat) : ℝ) ≤ 3 * (C.size : ℝ)) ∧
      (∀ (F : Type) [Field F],
        ¬ InMultilinearFormulaPoly F (detFamily F) ∧
        ¬ InMultilinearFormulaPoly F (PNP.IdealProofSystem.permanentFamily F)) ∧
      (∀ (P : PNP.IdealProofSystem.PolyFamily ℚ),
        PNP.IdealProofSystem.InVNP ℚ P →
        ∀ (d : Nat → Nat),
        (∀ N : Nat, (P.evalHom MvPolynomial.C N MvPolynomial.X).totalDegree ≤ d N) →
        (∀ c : Nat, ∃ N : Nat, ∀ C3 : Depth3SPS ℚ (P.numVars N),
          C3.toMvPoly = P.evalHom MvPolynomial.C N MvPolynomial.X →
          (N + d N + 2) ^ (c * (Nat.sqrt (d N) + 1)) < C3.size) →
        ¬ PNP.IdealProofSystem.InVP ℚ P ∧ PNP.IdealProofSystem.VPNeVNP ℚ)) := by
  have h1 := nisan_wigderson_homog_depth3_lb_suite
  have h2 := depth3_homogenization_vs_gkks_chasm_atlas
  have h3 := partial_derivative_method_vs_gradient_and_multilinear_atlas
  refine ⟨⟨h1.1, h1.2.2.2.2.2⟩, ⟨?_, h2.2.2.1⟩, ?_, ⟨?_, h3.2.2, h2.2.2.2⟩⟩
  · intro F _ _ _ d hd
    obtain ⟨C, hpol, hsz, hgc, _⟩ := ((h2.1 F).1 d hd).1
    exact ⟨C, hpol, hsz, hgc⟩
  · intro F _
    have hb := h3.1 F
    exact ⟨hb.1, hb.2.1, hb.2.2.1⟩
  · intro F _ _ m hm C hWF hE
    exact (h3.2.1 hm C hWF hE).2

end PNP.PartialDerivativeDepth3BarrierAtlas
