/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SpectralSensitivityAdv1EquivCore
import PNP.HadamardSchurGamma2ApproxDegCore
import PNP.ABKRT21ApproxDegQuarticAndReadOnceCore
import PNP.RobustApproxDegreeCompositionAtlas
import PNP.BunThalerDualCompositionCore
import PNP.QuantumPolyMethodBBCMW01Atlas
import PNP.QuantumSpanProgramAtlasAndBarriers
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Atlas: Spectral Sensitivity, Quartic Approximate-Degree Separation, and Read-Once Formulas

This atlas unifies the four-module formalization of the residual query-complexity, spectral
sensitivity, Schur/Hadamard factorization, quartic approximate-degree separation, read-once formula,
and composition results of Scott Aaronson, Shalev Ben-David, Robin Kothari, Shravas Rao, and
Avishay Tal, *"Degree vs. Approximate Degree and Quantum Implications of Huang's Sensitivity
Theorem"*, *STOC 2021*, pp. 1330–1342 (`doi:10.1145/3406325.3451047`, preprint `arXiv:2010.12629`),
verified in Lean 4 against only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Architecture

1. `PNP.SpectralSensitivityAdv1EquivCore`: exact nine-way equivalence of spectral sensitivity `λ(f)`
   with Koutsoupias complexity, the positive and negative-weight one-input adversary bounds, spectral
   and weighted adversary bounds, minimax, and geometric/dual SDP formulations (`Theorem 28`,
   `abkrt21_thm28_spectral_adv1_equiv`, building on Špalek–Szegedy, *Theory of Computing*
   2(1):1–18, 2006, `doi:10.4086/toc.2006.v002a001`, and Laplante–Lee–Szegedy, *Comput. Complexity*
   15(1):76–96, 2006, `doi:10.1007/s00037-006-0212-7`), exact multiplicativity under block
   composition `λ(f ◦ g) = λ(f) · λ(g)` (`Theorem 29`, `abkrt21_thm29_adv1_composition`), and
   `λ(f) ≤ √(s₀(f) · s₁(f))` (`Lemma 32`, `abkrt21_lem32_spectralSens_le_sqrt_s0_s1`).
2. `PNP.HadamardSchurGamma2ApproxDegCore`: Hadamard conjugation of the sensitivity matrix and
   `d`-banded Fourier structure (`Lemmas 11–12`), difference-commutator reduction (`Lemma 19`),
   Schur-product / `γ₂`-norm factorization (`Lemmas 20, 22, 23`), explicit `2d × (n + 1)` Toeplitz
   factorization `M = Sᵀ T` (`Lemma 24`, `abkrt21_lem24_toeplitz_ST_factorization`), optimal
   constant `λ(f) ≤ deg̃_ε(f) / (1 - 2ε)` (`Theorem 18`, `abkrt21_thm18_optimal_lambda_le_approxDeg`),
   the `ε = 1/3` bound `λ(f) ≤ 3 deg̃_{1/3}(f)` (`abkrt21_thm18_one_third`), and the exact-degree
   specialization `λ(f) ≤ deg(f)` (`Theorem 10`, `abkrt21_thm10_lambda_le_deg`).
3. `PNP.ABKRT21ApproxDegQuarticAndReadOnceCore`: self-contained supporting proofs of Huang's
   `deg(f) ≤ λ(f)²` (*Ann. of Math.* 190(3):949–955, 2019, `doi:10.4007/annals.2019.190.3.6`) and
   Midrijānis's `D(f) ≤ bs(f) · deg(f)` (`arXiv:quant-ph/0403168`, 2004); the noisy Hadamard
   log-factor bound (`Lemmas 15–16`) amplified via Sherstov's robust polynomial composition
   (*Theory of Computing* 9(18):593–615, 2013, `doi:10.4086/toc.2013.v009a018`) and the tensor-power
   trick (`Theorem 17`, `abkrt21_thm17_s13r_tensor`); the optimal quadratic degree separation
   `deg(f) ≤ 9 deg̃_{1/3}(f)²` (`Theorem 4`, `abkrt21_thm4_deg_le_9_approxDeg_sq`) and quartic
   query bounds `D(f) ≤ 45 deg̃_{1/3}(f)⁴ ≤ 54 deg̃_{1/3}(f)⁴` and `D(f) ≤ 720 Q₂(f)⁴` improving
   BBCMW's sextic `D(f) ≤ 8000 Q₂(f)⁶` (*J. ACM* 48(4):778–797, 2001,
   `doi:10.1145/502090.502097`); read-once De Morgan formulas `deg(f) = n` and
   `deg̃_{1/3}(f) ≥ √n / 3` (`Lemma 27`, `Theorem 6`); Tal's exact-degree composition identity
   `deg(f ◦ g) = deg(f) · deg(g)` (*ITCS 2013*, `doi:10.1145/2422436.2422485`); and the black-box
   derivation of `deg(f) ≤ s₀(f) · s₁(f)` (`Proposition 33`, `abkrt21_prop33_deg_le_s0_s1`,
   generalizing Kulkarni–Tal, *Chicago J. Theor. Comput. Sci.* 2016:8,
   `doi:10.4086/cjtcs.2016.008`).
4. `PNP.ABKRT21ResidualAndCompositionAtlas` (this module): packages the full theorem suite into
   `ABKRT21ApproxDegResidualPackage`, compiles every `ReadOnceFormula n` into a Reichardt–Špalek
   `Formula (Fin n)` of leaf size `n` to establish an unconditional two-sided `Θ(√n)` read-once
   sandwich (`abkrt21_thm6_readOnce_reichardt_theta_sqrt`), bridges to rational approximate degree
   (`BunThalerDualCompositionCore`), lowers BBCMW's lifted deterministic communication upper bound
   from `8000 T⁶ (log₂ m + 2)` to `720 T⁴ (log₂ m + 2)` (`abkrt21_quartic_lifted_cc_bridge`),
   connects to `RobustApproxDegreeCompositionAtlas`, `QuantumPolyMethodBBCMW01Atlas`,
   `QuantumSpanProgramAtlasAndBarriers`, and the four Peano-free complexity barriers, and isolates
   the single Peano-dependent barrier capstone theorem (`abkrt21_peano_capstone`).

## Scope, Prior Formalization Deductions, and Caveats

- **Prior formalization deductions:** Elementary spectral-sensitivity inequalities (`Theorems 1–3`
  and `Lemmas 9, 13–14, 26` of Aaronson–Ben-David–Kothari–Rao–Tal) have been formalized in
  `Qatlib/ApproxDegree20`, and Huang's sensitivity theorem (`deg ≤ λ²`), Midrijānis's
  `D ≤ bs · deg`, and formula approximate-degree basics appear in `cslib-frontier`. Where
  supporting lemmas (`abkrt21_lem14_band_quadForm_le`, `huang_exactDeg_le_spectralSens_sq`,
  `midrijanis_hasDTDepth_bs_mul_exactDeg`) are proved self-containedly in
  `PNP.ABKRT21ApproxDegQuarticAndReadOnceCore`, they are credited strictly as local dependencies
  supporting the genuinely residual results (`Theorems 28–29`, `Lemma 32`, `Lemmas 11–12, 19–24`,
  `Theorems 10, 17, 18, 4, 6`, `Lemma 27`, `Tal 2013`, `Proposition 33`, and the quartic
  query/lifted-communication and Reichardt span-program bridges).
- **Query-model relativity & barrier isolation:** Every query-complexity and communication-lifting
  theorem here is relativizing and unconditional (Peano-free). The consistency hypothesis
  `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` is isolated strictly to the
  standalone capstone theorem `abkrt21_peano_capstone`.
-/

set_option autoImplicit false

namespace PNP.ABKRT21ResidualAndCompositionAtlas

open PNP.FiniteSearch (Assignment)
open PNP.SpectralSensitivityAdv1EquivCore
open PNP.HadamardSchurGamma2ApproxDegCore
open PNP.ABKRT21ApproxDegQuarticAndReadOnceCore
open PNP.RobustApproxDegreeCompositionAtlas
open PNP.BunThalerDualCompositionCore
open PNP.BBCMWQuantumQueryPolyCore (Q2Le exactDeg)
open PNP.DeterministicQueryLiftingCore (HasDTDepth HasCCCost liftedFn gpw_trivial_cc_upper_bound_fn)
open PNP.BelovsLearningGraphsAndFormulaUB (Formula)
open PNP.QuantumSpanProgramDualityCore (DualWithin ofDual)
open PNP.ReichardtTwoReflectionsUpperBound (accProb scaleOf)

/-! ## Section 1: Master Residual Theorem Package -/

/-- Master theorem bundle covering the residual spectral-sensitivity equivalence, exact block
composition, Hadamard/Schur/Toeplitz `γ₂`-factorization, Sherstov tensor-power amplification,
optimal quadratic degree separation, quartic query bounds, read-once formulas, Tal's exact-degree
composition identity, and black-box one-sided sensitivity degree bound. -/
structure ABKRT21ApproxDegResidualPackage : Prop where
  -- `Theorem 28`: nine-way equivalence `λ = K = Adv₁ = Adv₁^± = SA₁ = SWA₁ = MM₁ = GSA₁ = GSA₁Dual`.
  thm28_spectral_adv1_equiv : type_of% @abkrt21_thm28_spectral_adv1_equiv
  -- `Theorem 29`: exact multiplicativity `λ(f ◦ g) = λ(f) · λ(g)` under block composition.
  thm29_adv1_composition : type_of% @abkrt21_thm29_adv1_composition
  -- `Lemma 32`: `λ(f) ≤ √(s₀(f) · s₁(f))` and `λ(f) ≤ maxSens f`.
  lem32_spectral_sens_s0_s1 : type_of% @abkrt21_lem32_spectralSens_le_sqrt_s0_s1
  -- `Lemma 11`: Hadamard conjugation `H A_f H = D_f H A H - H A H D_f` on the sensitivity matrix.
  lem11_hadamard_sens : type_of% @abkrt21_lem11_hadamard_sensMatrix
  -- `Lemma 12`: `d`-band structure of `H diag(p) H` for degree-`≤ d` polynomials.
  lem12_hadamard_band : type_of% @abkrt21_lem12_hadamardDiag_band
  -- `Lemma 19`: `λ(f) ≤ ‖B_q‖ / (1 - 2ε)` for `q` approximating `±1`-valued `f` to error `ε`.
  lem19_spectral_le_Bq : type_of% @abkrt21_lem19_spectralSens_le_Bq
  -- `Lemma 20`: Hadamard conjugation identifies `B_q` with a Schur product by the weight-difference matrix.
  lem20_hadamard_schur : type_of% @abkrt21_lem20_hadamard_Bq_eq_schur
  -- `Lemma 22`: Schur multiplier bound `‖B_q‖ ≤ γ₂(M_d) · ‖H diag(q) H‖`.
  lem22_Bq_le_gamma2 : type_of% @abkrt21_lem22_Bq_le_gamma2
  -- `Lemma 23`: duplicate-row/column lift invariance of `γ₂` from the `(n + 1) × (n + 1)` Toeplitz matrix.
  lem23_duplication_gamma2 : type_of% @abkrt21_lem23_duplication_gamma2
  -- `Lemma 24`: explicit `2d × (n + 1)` factorization `M = Sᵀ T` proving `γ₂(toeplitzBandMat n d) ≤ d`.
  lem24_toeplitz_ST : type_of% @abkrt21_lem24_toeplitz_ST_factorization
  -- `Theorem 18`: optimal bound `λ(f) ≤ deg̃_ε(f) / (1 - 2ε)` for all `0 ≤ ε < 1/2`.
  thm18_optimal_lambda : type_of% @abkrt21_thm18_optimal_lambda_le_approxDeg
  -- `Theorem 18` at `ε = 1/3`: `λ(f) ≤ 3 · boundedApproxDeg f (1 / 3)`.
  thm18_one_third : type_of% @abkrt21_thm18_one_third
  -- `Theorem 18` in `BunThaler` `±1`-error convention: `λ(f) ≤ 2 · BunThaler.approxDeg ℝ f (1/3)`.
  thm18_bunThaler : type_of% @abkrt21_thm18_bunThaler_one_third
  -- `Theorem 18` in `BBCMW` `{0, 1}`-error convention: `λ(f) ≤ 5 · BBCMW.approxDeg f`.
  thm18_bbcmw : type_of% @abkrt21_thm18_bbcmw_one_third
  -- `Theorem 10`: exact-degree specialization `λ(f) ≤ exactDeg f`.
  thm10_lambda_le_deg : type_of% @abkrt21_thm10_lambda_le_deg
  -- `Lemma 15`: noisy Hadamard bound with `√(log n)` overhead.
  lem15_noisy_hadamard_log : type_of% @abkrt21_lem15_lambda_le_approxDeg_log_n
  -- `Theorem 17`: Sherstov '13 robust composition + `Thm 29` + tensor-power trick removes `log n`.
  thm17_s13r_tensor : type_of% @abkrt21_thm17_s13r_tensor
  -- `Theorem 4`: optimal quadratic separation `exactDeg f ≤ 9 · boundedApproxDeg f (1 / 3)²`.
  thm4_deg_le_9_approxDeg_sq : type_of% @abkrt21_thm4_deg_le_9_approxDeg_sq
  -- `Theorem 4` (`BunThaler` and `BBCMW` conventions + `OR_n` tightness witness).
  thm4_bunThaler : type_of% @abkrt21_thm4_bunThaler
  thm4_bbcmw : type_of% @abkrt21_thm4_bbcmw
  thm4_or_tightness : type_of% @abkrt21_thm4_or_tightness
  -- Quartic deterministic query bounds `D(f) ≤ 45 deg̃⁴ ≤ 54 deg̃⁴` and `D(f) ≤ 720 Q₂(f)⁴`.
  quartic_det_approxDeg : type_of% @abkrt21_quartic_det_vs_approxDeg
  quartic_det_bunThaler : type_of% @abkrt21_quartic_det_vs_bunThaler
  quartic_det_bbcmw : type_of% @abkrt21_quartic_det_vs_bbcmw
  quartic_det_q2 : type_of% @abkrt21_quartic_det_vs_q2
  -- `Lemma 27`: every read-once De Morgan formula on `n` variables has `exactDeg f = n`.
  lem27_ro_deg_eq_n : type_of% @abkrt21_lem27_ro_deg_eq_n
  -- `Theorem 6`: every read-once De Morgan formula satisfies `√n / 3 ≤ boundedApproxDeg f (1 / 3)`.
  thm6_ro_approxDeg_lower : type_of% @abkrt21_thm6_ro_approxDeg_lower
  -- Two-sided `Θ(√n)` sandwich against any `O(√n)` quantum query upper bound.
  thm6_ro_tight_sandwich : type_of% @abkrt21_thm6_ro_tight_sandwich
  -- Non-read-once top-monomial cancellation counterexample showing read-once is necessary for `Lem 27`.
  non_read_once_counterexample : type_of% @nonReadOnce_cancellation_counterexample
  -- Tal (2013): exact-degree multiplicativity `exactDeg (compBlock f g) = exactDeg f · exactDeg g`.
  tal13_exactDeg_comp : type_of% @tal13_exactDeg_compBlock
  -- `Proposition 33`: black-box derivation of `deg(f) ≤ s₀(f) · s₁(f)` from `deg ≤ s²` via `AND ◦ OR ◦ f`.
  prop33_blackbox_s0_s1 : type_of% @abkrt21_prop33_deg_le_s0_s1
  -- Unconditional one-sided sensitivity degree bound `exactDeg f ≤ sens0 f · sens1 f`.
  deg_le_s0_s1 : type_of% @abkrt21_deg_le_s0_s1

/-- **Grand Atlas:** Every field of `ABKRT21ApproxDegResidualPackage` is verified outright without
any consistency assumption. -/
theorem abkrt21_residual_grand_atlas : ABKRT21ApproxDegResidualPackage where
  thm28_spectral_adv1_equiv := @abkrt21_thm28_spectral_adv1_equiv
  thm29_adv1_composition := @abkrt21_thm29_adv1_composition
  lem32_spectral_sens_s0_s1 := @abkrt21_lem32_spectralSens_le_sqrt_s0_s1
  lem11_hadamard_sens := @abkrt21_lem11_hadamard_sensMatrix
  lem12_hadamard_band := @abkrt21_lem12_hadamardDiag_band
  lem19_spectral_le_Bq := @abkrt21_lem19_spectralSens_le_Bq
  lem20_hadamard_schur := @abkrt21_lem20_hadamard_Bq_eq_schur
  lem22_Bq_le_gamma2 := @abkrt21_lem22_Bq_le_gamma2
  lem23_duplication_gamma2 := @abkrt21_lem23_duplication_gamma2
  lem24_toeplitz_ST := @abkrt21_lem24_toeplitz_ST_factorization
  thm18_optimal_lambda := @abkrt21_thm18_optimal_lambda_le_approxDeg
  thm18_one_third := @abkrt21_thm18_one_third
  thm18_bunThaler := @abkrt21_thm18_bunThaler_one_third
  thm18_bbcmw := @abkrt21_thm18_bbcmw_one_third
  thm10_lambda_le_deg := @abkrt21_thm10_lambda_le_deg
  lem15_noisy_hadamard_log := @abkrt21_lem15_lambda_le_approxDeg_log_n
  thm17_s13r_tensor := @abkrt21_thm17_s13r_tensor
  thm4_deg_le_9_approxDeg_sq := @abkrt21_thm4_deg_le_9_approxDeg_sq
  thm4_bunThaler := @abkrt21_thm4_bunThaler
  thm4_bbcmw := @abkrt21_thm4_bbcmw
  thm4_or_tightness := @abkrt21_thm4_or_tightness
  quartic_det_approxDeg := @abkrt21_quartic_det_vs_approxDeg
  quartic_det_bunThaler := @abkrt21_quartic_det_vs_bunThaler
  quartic_det_bbcmw := @abkrt21_quartic_det_vs_bbcmw
  quartic_det_q2 := @abkrt21_quartic_det_vs_q2
  lem27_ro_deg_eq_n := @abkrt21_lem27_ro_deg_eq_n
  thm6_ro_approxDeg_lower := @abkrt21_thm6_ro_approxDeg_lower
  thm6_ro_tight_sandwich := @abkrt21_thm6_ro_tight_sandwich
  non_read_once_counterexample := @nonReadOnce_cancellation_counterexample
  tal13_exactDeg_comp := @tal13_exactDeg_compBlock
  prop33_blackbox_s0_s1 := @abkrt21_prop33_deg_le_s0_s1
  deg_le_s0_s1 := @abkrt21_deg_le_s0_s1

/-! ## Section 2: Cross-Module Bridges (Read-Once Reichardt `Θ(√n)`, Rational Transfer, Lifting) -/

/-- Compile a `ReadOnceFormula n` (with optional outer negation pushed down by De Morgan's laws
and variable embedding `e : Fin n → V`) into a negation-normal-form `Formula V` for the
Reichardt–Špalek span-program compiler (`BelovsLearningGraphsAndFormulaUB`). -/
def compileReadOnceToSpanFormula {V : Type} :
    {n : ℕ} → ReadOnceFormula n → Bool → (Fin n → V) → Formula V
  | _, .var, neg, e => .lit (e ⟨0, Nat.zero_lt_one⟩) (!neg)
  | _, .not φ, neg, e => compileReadOnceToSpanFormula φ (!neg) e
  | _, @ReadOnceFormula.and n m φ ψ, false, e =>
      .and (compileReadOnceToSpanFormula φ false (fun i => e (Fin.castAdd m i)))
           (compileReadOnceToSpanFormula ψ false (fun j => e (Fin.natAdd n j)))
  | _, @ReadOnceFormula.and n m φ ψ, true, e =>
      .or (compileReadOnceToSpanFormula φ true (fun i => e (Fin.castAdd m i)))
          (compileReadOnceToSpanFormula ψ true (fun j => e (Fin.natAdd n j)))
  | _, @ReadOnceFormula.or n m φ ψ, false, e =>
      .or (compileReadOnceToSpanFormula φ false (fun i => e (Fin.castAdd m i)))
          (compileReadOnceToSpanFormula ψ false (fun j => e (Fin.natAdd n j)))
  | _, @ReadOnceFormula.or n m φ ψ, true, e =>
      .and (compileReadOnceToSpanFormula φ true (fun i => e (Fin.castAdd m i)))
           (compileReadOnceToSpanFormula ψ true (fun j => e (Fin.natAdd n j)))

/-- Exact leaf count preservation: `compileReadOnceToSpanFormula φ neg e` has exactly `n` leaves. -/
theorem compileReadOnceToSpanFormula_leaves {V : Type} {n : ℕ}
    (φ : ReadOnceFormula n) (neg : Bool) (e : Fin n → V) :
    (compileReadOnceToSpanFormula φ neg e).leaves = n := by
  induction φ generalizing neg with
  | var => rfl
  | not φ ih => exact ih (!neg) e
  | and φ ψ ihφ ihψ =>
      cases neg
      · simp only [compileReadOnceToSpanFormula, Formula.leaves, ihφ, ihψ]
      · simp only [compileReadOnceToSpanFormula, Formula.leaves, ihφ, ihψ]
  | or φ ψ ihφ ihψ =>
      cases neg
      · simp only [compileReadOnceToSpanFormula, Formula.leaves, ihφ, ihψ]
      · simp only [compileReadOnceToSpanFormula, Formula.leaves, ihφ, ihψ]

/-- Exact semantic preservation under De Morgan pushdown: evaluating
`compileReadOnceToSpanFormula φ neg e` on `x` equals `xor neg (φ.eval (fun i => x (e i)))`. -/
theorem compileReadOnceToSpanFormula_eval {V : Type} {n : ℕ}
    (φ : ReadOnceFormula n) (neg : Bool) (e : Fin n → V) (x : V → Bool) :
    (compileReadOnceToSpanFormula φ neg e).eval x = xor neg (φ.eval (fun i => x (e i))) := by
  induction φ generalizing neg with
  | var =>
      cases neg <;> cases x (e ⟨0, Nat.zero_lt_one⟩) <;>
        simp [compileReadOnceToSpanFormula, Formula.eval, ReadOnceFormula.eval]
  | not φ ih =>
      rw [compileReadOnceToSpanFormula, ih (!neg) e]
      simp only [ReadOnceFormula.eval]
      cases neg <;> cases φ.eval (fun i => x (e i)) <;> rfl
  | and φ ψ ihφ ihψ =>
      cases neg
      · simp only [compileReadOnceToSpanFormula, Formula.eval, ReadOnceFormula.eval, ihφ, ihψ]
        cases φ.eval (fun i => x (e (Fin.castAdd _ i))) <;>
          cases ψ.eval (fun j => x (e (Fin.natAdd _ j))) <;> rfl
      · simp only [compileReadOnceToSpanFormula, Formula.eval, ReadOnceFormula.eval, ihφ, ihψ]
        cases φ.eval (fun i => x (e (Fin.castAdd _ i))) <;>
          cases ψ.eval (fun j => x (e (Fin.natAdd _ j))) <;> rfl
  | or φ ψ ihφ ihψ =>
      cases neg
      · simp only [compileReadOnceToSpanFormula, Formula.eval, ReadOnceFormula.eval, ihφ, ihψ]
        cases φ.eval (fun i => x (e (Fin.castAdd _ i))) <;>
          cases ψ.eval (fun j => x (e (Fin.natAdd _ j))) <;> rfl
      · simp only [compileReadOnceToSpanFormula, Formula.eval, ReadOnceFormula.eval, ihφ, ihψ]
        cases φ.eval (fun i => x (e (Fin.castAdd _ i))) <;>
          cases ψ.eval (fun j => x (e (Fin.natAdd _ j))) <;> rfl

/-- **Unconditional End-to-End Read-Once `Θ(√n)` Bridge (`abkrt21_thm6_readOnce_reichardt_theta_sqrt`):**
For every read-once De Morgan formula `f : Assignment n → Bool`:
1. Exact degree is `exactDeg f = n` (`abkrt21_lem27_ro_deg_eq_n`).
2. Approximate degree and quantum query complexity satisfy `√n / 3 ≤ boundedApproxDeg f (1 / 3)`
   and `√n / 6 ≤ T` for every `Q2Le f T` (`abkrt21_thm6_ro_approxDeg_lower`).
3. Compiling into `BelovsLearningGraphsAndFormulaUB.Formula (Fin n)` yields a dual adversary
   solution (and span program) of witness size `√n`, together with a Reichardt two-reflections
   quantum walk of length `T ≤ 4 √n + 8` deciding `f` with error `≤ 1/4` (`Formula.query_bound`),
   establishing the matching `Θ(√n)` upper and lower bounds in the same repo. -/
theorem abkrt21_thm6_readOnce_reichardt_theta_sqrt {n : ℕ} {f : Assignment n → Bool}
    (hro : IsReadOnceDeMorgan f) :
    exactDeg f = n ∧
    Real.sqrt (n : ℝ) / 3 ≤ (boundedApproxDeg f (1 / 3) : ℝ) ∧
    (∀ T : ℕ, Q2Le f T → Real.sqrt (n : ℝ) / 6 ≤ (T : ℝ)) ∧
    (∃ (K : Type) (_ : Fintype K) (u : (Fin n → Bool) → Fin n → K → ℝ),
      DualWithin f u (Real.sqrt (n : ℝ)) (Real.sqrt (n : ℝ))) ∧
    (∃ (K : Type) (_ : Fintype K) (u : (Fin n → Bool) → Fin n → K → ℝ) (T : ℕ),
      (T : ℝ) ≤ 4 * Real.sqrt (n : ℝ) + 8 ∧ ∀ x,
        (f x = true → 3 / 4 ≤ accProb (ofDual f u) (scaleOf (Real.sqrt (n : ℝ))) x T) ∧
        (f x = false → accProb (ofDual f u) (scaleOf (Real.sqrt (n : ℝ))) x T ≤ 1 / 4)) := by
  obtain ⟨φ, σ, hφ⟩ := hro
  let ψ : Formula (Fin n) := compileReadOnceToSpanFormula φ false (fun i => σ i)
  have hleaves : ψ.leaves = n := compileReadOnceToSpanFormula_leaves φ false (fun i => σ i)
  have heval : ψ.eval = f := funext fun x => by
    rw [hφ x]
    simpa [ψ] using compileReadOnceToSpanFormula_eval φ false (fun i => σ i) x
  have hlow := abkrt21_thm6_ro_approxDeg_lower ⟨φ, σ, hφ⟩
  refine ⟨abkrt21_lem27_ro_deg_eq_n ⟨φ, σ, hφ⟩, hlow.1, hlow.2.2.2, ?_, ?_⟩
  · obtain ⟨K, hK, u, hdual⟩ := ψ.exists_dual_sqrt
    rw [heval, hleaves] at hdual
    exact ⟨K, hK, u, hdual⟩
  · obtain ⟨K, hK, u, T, hT, hacc⟩ := ψ.query_bound
    rw [hleaves] at hT
    rw [heval, hleaves] at hacc
    exact ⟨K, hK, u, T, hT, hacc⟩

/-- **Rational-to-Real Approximate-Degree Bridge (`abkrt21_rational_approxDeg_spectral_bridge`):**
Transfers ABKRT '21 `Theorem 18`, `Theorem 4`, and the quartic deterministic query bound across
Bun–Thaler's exact `ℚ ↔ ℝ` identity (`approxDeg_rat_eq_real`). -/
theorem abkrt21_rational_approxDeg_spectral_bridge {n : ℕ} (f : Assignment n → Bool) :
    spectralSens f ≤ 2 * (approxDeg ℚ f (1 / 3) : ℝ) ∧
    exactDeg f ≤ 4 * approxDeg ℚ f (1 / 3) ^ 2 ∧
    HasDTDepth f (20 * approxDeg ℚ f (1 / 3) ^ 4) := by
  have h13 : (0 : ℚ) ≤ 1 / 3 := by norm_num
  have hcast : ((1 / 3 : ℚ) : ℝ) = (1 / 3 : ℝ) := by norm_num
  have heq : approxDeg ℚ f (1 / 3) = approxDeg ℝ f (1 / 3) := by
    rw [approxDeg_rat_eq_real f h13, hcast]
  rw [heq]
  exact ⟨(abkrt21_thm18_bunThaler_one_third f).1, (abkrt21_thm4_bunThaler f).1,
    (abkrt21_quartic_det_vs_bunThaler f).1⟩

/-- **Quartic Lifted Communication Upper Bound (`abkrt21_quartic_lifted_cc_bridge`):**
Composing `abkrt21_quartic_det_vs_q2` (`D(f) ≤ 720 T⁴`) and `abkrt21_quartic_det_vs_approxDeg`
(`D(f) ≤ 45 deg̃_{1/3}(f)⁴`) with the index-gadget simulation (`gpw_trivial_cc_upper_bound_fn`)
strictly lowers `QuantumPolyMethodBBCMW01Atlas.lifted_cc_le_of_q2Le` from `8000 T⁶ (log₂ m + 2)`
to **`720 T⁴ (log₂ m + 2)`**. -/
theorem abkrt21_quartic_lifted_cc_bridge {n m : ℕ} (hm : 0 < m) (f : Assignment n → Bool) :
    HasCCCost (liftedFn f m) (45 * boundedApproxDeg f (1 / 3) ^ 4 * (Nat.log 2 m + 2)) ∧
    (∀ T : ℕ, Q2Le f T → HasCCCost (liftedFn f m) (720 * T ^ 4 * (Nat.log 2 m + 2))) :=
  ⟨gpw_trivial_cc_upper_bound_fn hm (abkrt21_quartic_det_vs_approxDeg f).1,
    fun _ hQ => gpw_trivial_cc_upper_bound_fn hm (abkrt21_quartic_det_vs_q2 hQ).1⟩

/-- **Unified Block-Composition Bridge (`abkrt21_composed_measures_bridge`):**
Combines exact multiplicativity of spectral sensitivity (`Theorem 29`) and exact polynomial degree
(`Tal 2013`) with Sherstov's multiplicative approximate-degree composition upper bound (`ℝ` and `ℚ`). -/
theorem abkrt21_composed_measures_bridge {m n : ℕ}
    (f : Assignment m → Bool) (g : Assignment n → Bool) :
    spectralSens (compBlock f g) = spectralSens f * spectralSens g ∧
    exactDeg (compBlock f g) = exactDeg f * exactDeg g ∧
    approxDeg ℝ (compBlock f g) (1 / 3) ≤
      102000 * approxDeg ℝ f (1 / 3) * approxDeg ℝ g (1 / 3) ∧
    approxDeg ℚ (compBlock f g) (1 / 3) ≤
      102000 * approxDeg ℚ f (1 / 3) * approxDeg ℚ g (1 / 3) :=
  ⟨abkrt21_thm29_adv1_composition f g,
    tal13_exactDeg_compBlock f g,
    PNP.CoordinatedErrorCancellationCore.approxDeg_compBlock_one_third_le f g,
    approxDeg_rat_compBlock_one_third_le f g⟩

/-! ## Section 3: Published Bridges and Standalone Peano-Consistent Capstone -/

/-- **Published Cross-Module & Peano-Free Complexity Barrier Bridges:**
Connects `ABKRT21ApproxDegResidualPackage` and its concrete cross-module bridges with Sherstov's
robust approximate-degree composition atlas, Bun–Thaler dual block composition, BBCMW's quantum
polynomial method atlas, the quantum span-program atlas, and the four Peano-free complexity-theoretic
barriers (relativization and algebrization, Razborov–Rudich natural proofs, `VTC⁰` circuit
lower-bound unprovability, and the `V⁰`/`VTC⁰`/`VNC¹` witnessing contrast). -/
theorem abkrt21_published_bridges :
    ABKRT21ApproxDegResidualPackage ∧
    type_of% @abkrt21_thm6_readOnce_reichardt_theta_sqrt ∧
    type_of% @abkrt21_rational_approxDeg_spectral_bridge ∧
    type_of% @abkrt21_quartic_lifted_cc_bridge ∧
    type_of% @abkrt21_composed_measures_bridge ∧
    type_of% @robust_approx_degree_composition_grand_atlas ∧
    type_of% @robust_approx_degree_published_bridges ∧
    type_of% @approxDeg_rat_eq_real ∧
    type_of% @dualBlockCompose_l1Norm_eq ∧
    type_of% @dualBlockCompose_pureHighDeg ∧
    type_of% @dualBlockCompose_corr_general ∧
    type_of% @dualBlockCompose_one_sided_and_corr ∧
    type_of% @PNP.QuantumPolyMethodBBCMW01Atlas.bbcmw_grand_atlas ∧
    type_of% @PNP.QuantumSpanProgramAtlasAndBarriers.quantum_span_program_atlas ∧
    type_of% @PNP.QuantumSpanProgramAtlasAndBarriers.bridge_reflection_is_query_oracle ∧
    type_of% @PNP.QuantumSpanProgramAtlasAndBarriers.bridge_or_tight ∧
    type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis ∧
    type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast :=
  ⟨abkrt21_residual_grand_atlas,
    @abkrt21_thm6_readOnce_reichardt_theta_sqrt,
    @abkrt21_rational_approxDeg_spectral_bridge,
    @abkrt21_quartic_lifted_cc_bridge,
    @abkrt21_composed_measures_bridge,
    @robust_approx_degree_composition_grand_atlas,
    @robust_approx_degree_published_bridges,
    @approxDeg_rat_eq_real,
    @dualBlockCompose_l1Norm_eq,
    @dualBlockCompose_pureHighDeg,
    @dualBlockCompose_corr_general,
    @dualBlockCompose_one_sided_and_corr,
    @PNP.QuantumPolyMethodBBCMW01Atlas.bbcmw_grand_atlas,
    @PNP.QuantumSpanProgramAtlasAndBarriers.quantum_span_program_atlas,
    @PNP.QuantumSpanProgramAtlasAndBarriers.bridge_reflection_is_query_oracle,
    @PNP.QuantumSpanProgramAtlasAndBarriers.bridge_or_tight,
    @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
    @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
    @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant,
    @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast⟩

/-- **Standalone Peano-Consistent Capstone:**
Isolates the sole `FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano` dependency outside
`ABKRT21ApproxDegResidualPackage` and `abkrt21_published_bridges`, connecting the residual ABKRT '21
query-complexity and approximate-degree suite with the four-barrier and escape-route synthesis
(`GrandBarrierSynthesis`) and the non-extensional three-barrier counterexample
(`AlgebrizationBarrier`). -/
theorem abkrt21_peano_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ABKRT21ApproxDegResidualPackage ∧
      type_of% PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis ∧
      type_of% PNP.AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample :=
  ⟨abkrt21_residual_grand_atlas,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis,
    PNP.AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample⟩

end PNP.ABKRT21ResidualAndCompositionAtlas
