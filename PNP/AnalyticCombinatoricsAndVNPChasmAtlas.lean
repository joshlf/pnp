/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.AnalyticDFiniteAndAlgebraicSeriesCore
import PNP.NFAHardnessACJRAndNonHolonomyCore
import PNP.LipshitzDiagonalAndMacMahonVNPChasm
import PNP.MacMahonMasterVNPChasmCore
import PNP.WeightedAutomataSchutzenberger61Atlas
import PNP.CS63ChomskySchutzenbergerTheorem
import PNP.BerkowitzNC2DeterminantCore
import PNP.ValiantPermanentAssembly
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Analytic Combinatorics, `D`-Finiteness, Lacunary Non-Holonomy, and the `VP → VNP` Chasm Atlas

This top-level synthesis module unites all four analytic-combinatorics core developments
(`PNP.AnalyticDFiniteAndAlgebraicSeriesCore`, `PNP.NFAHardnessACJRAndNonHolonomyCore`,
`PNP.LipshitzDiagonalAndMacMahonVNPChasm`, and `PNP.MacMahonMasterVNPChasmCore`) with six live
cross-module theorem clusters in `PNP`, strictly isolating all `[Entailment.Consistent Peano]`
dependencies into Bridge 6 and Capstone 2:

1. **Unconditional Analytic Combinatorics Core (`analytic_combinatorics_core_bundle`):**
   - `C`-finite ↔ Rational Power Series ↔ Unary `WFA` (`isCFiniteSeq_iff_rationalPowerSeries`,
     `isCFiniteSeq_iff_exists_unaryWFA`) and Algebraic ⊆ `D`-finite ↔ `P`-recursive
     (`algebraic_implies_dfinite`, `dfinite_iff_precursive`), separated unconditionally by
     `n!` (`factorial_isPRecursive_not_cfinite`) and the Catalan generating function
     (`catalanPowerSeries_isAlgebraic`, `catalan_flajolet_sedgewick_bounds`).
   - Bostan–Gaudry–Schost `O(√N)` unary BSGS versus exponential binary-length complexity
     (`bgs_unary_sqrt_ops_bound`, `bgs_unary_sqrt_is_exp_in_binary_length`) and Shamir '79
     polylog modular-factorial semiprime factoring (`shamir79_polylog_factorial_mod_factors_semiprime`).
   - `#DFA` matrix-power squaring vs. `#NFA` path/word separation, KLM finite Chebyshev union
     estimation, ACJR '21 trim NFA slice union, Flajolet '87 lacunary non-holonomy & non-CFL jumps
     (`lacunaryPow2Series_not_dfinite`, `lacunaryPow2Lang_not_cfl`, `doubleExpPowerSeries_not_dfinite`).
   - Lipshitz multivariate rational → `D`-finite → diagonal ODE `(1 - 4t) D' - 2D = 0` and
     constant-`k` `lipshitz_diagonal_dfinite`, MacMahon `macMahonFamily ∈ VP` vs. `Matrix.permanent`
     extraction (`macMahon_coeff_prod_eq_perm`, `macMahon_det_inv_diag_coeff_eq_perm`), and all
     three choice-free `decide` witnesses.
2. **Bridge 1 — Weighted Automata & `LayeredABP` (`bridge_schutzenberger_wfa_abp_cfinite`):**
   Compiles every `C`-finite sequence via `isCFiniteSeq_iff_exists_unaryWFA` and
   `wfaToLayeredABP` into exact width-`d` `LayeredABP` evaluation, paired with exponential
   palindrome cut-rank lower bounds (`palindrome_abp_width_lower_bound`).
3. **Bridge 2 — Chomsky–Schützenberger & Analytic Non-CFL Jumps (`bridge_chomsky_schutzenberger_nonholonomy`):**
   Contrasts unambiguous algebraic CFL representations (`cs63_chomsky_schutzenberger_representation`,
   Catalan `D`-finite core) against non-CFL intersection / pumping witnesses and Flajolet '87
   lacunary non-holonomic & non-CFL barriers.
4. **Bridge 3 — Berkowitz `NC²`/`VNC² ⊆ VP` vs. MacMahon `VP → VNP` (`bridge_berkowitz_det_nc2_vs_macMahon_chasm`):**
   Unites `Det_n ∈ VNC² ⊆ VP` (`det_in_log2_depth_vp`), `Det_{𝔽₂} ∈ NC²` (`detF2_in_NC2`), and
   `macMahonFamily ∈ VP` against `[x_0 ⋯ x_{n-1}] det(I - diag(x) A)^{-1} = permanentFamily`.
5. **Bridge 4 — Valiant `#3SAT → Permanent` via MacMahon Extraction (`bridge_valiant_permanent_macMahon_reduction`):**
   Proves `valiant_threeCNF_macMahon_extraction` and `valiant_formula_unsat_iff_macMahon_det_inv_zero`:
   extracting `[x_0 ⋯ x_{N-1}]` from either `∏_i ∑_j A_{ij} x_j` or `det(I - diag(x) A)^{-1}` on
   `A = valiantMatrix Φ` equals `4^(3m) * #SAT(Φ)` (and vanishes iff `Φ` is unsatisfiable).
6. **Bridge 5 & Capstone 1 — Peano-Free Natural Proofs & Unconditional Atlas:**
   Unites constructive circuit lower bounds, Razborov–Rudich barriers, non-extensionality, and all
   analytic separations strictly without `Entailment.Consistent Peano`
   (`analytic_combinatorics_unconditional_atlas`).
7. **Bridge 6 & Capstone 2 — Isolated `Peano` Incompleteness Synthesis (`analytic_combinatorics_grand_atlas`):**
   Guards `switchedHardTable`, `pa_cannot_prove_no_contradiction_trigger`, Friedman `Π₂⁰`
   conservativity, and `four_barrier_and_escape_route_synthesis` behind
   `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`.
-/

namespace PNP.AnalyticCombinatoricsAndVNPChasmAtlas

open PNP.AnalyticDFiniteAndAlgebraicSeriesCore
open PNP.NFAHardnessACJRAndNonHolonomyCore
open PNP.MacMahonMasterVNPChasmCore
open PNP.LipshitzDiagonalAndMacMahonVNPChasm hiding macMahonExpr macMahonFamily macMahon_in_vp
  diagMask macMahon_coeff_prod_eq_perm macMahon_det_inv_diag_coeff_eq_perm
  permanentFamily_eval_eq_matrix_permanent witness_macMahon_decide
open PNP.Schutz61WeightedAutomataCore
open PNP.IdealProofSystem
open scoped PowerSeries

private theorem list_ofFn_unit : ∀ m : ℕ, List.ofFn (fun _ : Fin m => ()) = List.replicate m ()
  | 0 => rfl
  | m + 1 => by rw [List.ofFn_succ, List.replicate_succ, list_ofFn_unit m]

/-! ## Section 1: Unconditional Analytic Combinatorics Core Synthesis -/

/-- Master bundle covering all four analytic-combinatorics core modules unconditionally (`Prop`, Peano-free). -/
def AnalyticCombinatoricsCoreProp : Prop :=
  -- (1) C-finite ↔ Rational ↔ Unary WFA; Algebraic ⊆ D-finite ↔ P-recursive; n! & Catalan:
  ((∀ {K : Type} [Field K] (a : ℕ → K),
      IsCFiniteSeq a ↔ IsRationalPowerSeries (PowerSeries.mk a)) ∧
    (∀ {K : Type} [Field K] (a : ℕ → K),
      IsCFiniteSeq a ↔ ∃ (d : ℕ) (A : WFA Unit K d), ∀ n : ℕ, unaryWFASeq A n = a n) ∧
    (∀ {K : Type} [Field K] [CharZero K] (f : PowerSeries K),
      IsAlgebraicPowerSeries f → IsDFinitePowerSeries f) ∧
    (∀ {K : Type} [Field K] [CharZero K] (f : PowerSeries K),
      IsDFinitePowerSeries f ↔ IsPRecursiveSeq (fun n => PowerSeries.coeff n f)) ∧
    (IsPRecursiveSeq (factorialSeq ℚ) ∧
      ¬ IsCFiniteSeq (factorialSeq ℚ) ∧
      IsDFinitePowerSeries (expGenFun ℚ) ∧
      ¬ IsRationalPowerSeries (expGenFun ℚ)) ∧
    (IsAlgebraicPowerSeries (catalanPowerSeries ℚ) ∧
      IsDFinitePowerSeries (catalanPowerSeries ℚ) ∧
      (∀ n : ℕ, (n + 2) * catalan (n + 1) = (4 * n + 2) * catalan n) ∧
      (∀ n : ℕ, 4 ^ n ≤ (n + 1) ^ 2 * catalan n ∧ catalan n ≤ 4 ^ n))) ∧
  -- (2) BGS '07 O(√N) unary BSGS vs binary-input exponential wall & Shamir '79 factoring:
  ((∀ {K : Type} [CommRing K] {d : ℕ} (R : PolyMatrixRecurrence K d) (N : ℕ),
      bsgsRecProd R (Nat.sqrt N + 1) (N / (Nat.sqrt N + 1)) (N % (Nat.sqrt N + 1)) =
        recRangeProd R 0 N ∧
      bgsEvalCount (N / (Nat.sqrt N + 1)) (N % (Nat.sqrt N + 1)) ≤ 2 * Nat.sqrt N) ∧
    ((∀ N : ℕ, 1 ≤ N → 2 ^ ((binLen N - 1) / 2) ≤ Nat.sqrt N) ∧
      (∀ d C : ℕ, ∃ N : ℕ, 1 ≤ N ∧ C * (binLen N) ^ d < Nat.sqrt N)) ∧
    (∀ (facMod : ℕ → ℕ → ℕ) (p q : ℕ), Nat.Prime p → Nat.Prime q → p < q →
      (∀ k, facMod k (p * q) = Nat.factorial k % (p * q)) →
      let N := p * q
      let factor := shamirBinarySearch facMod N (binLen N) 0 N
      1 < factor ∧ factor ∣ N ∧ factor < N ∧ factor = p)) ∧
  -- (3) #DFA vs #NFA separation, KLM Monte Carlo / ACJR '21 trim NFA, & Flajolet '87 non-holonomy:
  ((∀ {q : ℕ} (D : BoolDFA q) (n : ℕ),
      dfaCountLen D n =
        ∑ t : Fin q, (dfaTransMat D ^ n) D.start t * (if D.accept t then 1 else 0)) ∧
    (∀ {m len : ℕ} (φ : DNFFormula m (len + 1)),
      nfaAcceptedCountLen (dnfToNFA φ) (len + 1) = dnfSatCount φ) ∧
    ((∀ {k : ℕ} {D : Type} [Fintype D] [DecidableEq D] (A : Fin k → Finset D),
        ∑ p ∈ klmSampleFinset A, klmInd A p = (unionCard A : ℚ)) ∧
      (∀ {k : ℕ} {D : Type} [Fintype D] [DecidableEq D] (A : Fin k → Finset D),
        0 < k → (∀ t : Fin k, (A t).Nonempty) →
        let S := klmSampleFinset A
        let μ : ℚ := (unionCard A : ℚ) / (S.card : ℚ)
        0 < S.card ∧ (1 : ℚ) / (k : ℚ) ≤ μ ∧ μ ≤ 1)) ∧
    (¬ IsDFinitePowerSeries (lacunaryPow2Series ℚ) ∧
      ¬ PNP.CS63DyckAndCFGCore.IsCFL LacunaryPow2Lang ∧
      ¬ IsDFinitePowerSeries (squareLacunarySeries ℚ) ∧
      ¬ IsDFinitePowerSeries (doubleExpPowerSeries ℚ))) ∧
  -- (4) Lipshitz multivariate diagonal & MacMahon Master VP → VNP separation + decide witnesses:
  ((∀ {σ K : Type} [CommRing K] [DecidableEq σ] (F : MvPowerSeries σ K),
      IsMvRational F → IsMvDFinite F) ∧
    IsMvRational (geom2Series ℚ) ∧
    ((1 - 4 * PowerSeries.X) * d⁄dX (diag2Series (geom2Series ℚ)) -
      2 * diag2Series (geom2Series ℚ) = 0) ∧
    IsDFinitePowerSeries (diag2Series (geom2Series ℚ)) ∧
    (∀ {k : ℕ} {K : Type} [Field K] [CharZero K] (F : MvPowerSeries (Fin (k + 1)) K),
      IsMvDFinite F → IsDFinitePowerSeries (fullDiag F)) ∧
    (∀ (R : Type) [CommRing R], InVP R (macMahonFamily R)) ∧
    (∀ {n : ℕ} {R : Type} [CommRing R] (A : Matrix (Fin n) (Fin n) R),
      (∏ i : Fin n, ∑ j : Fin n, MvPolynomial.C (A i j) * MvPolynomial.X j).coeff
          (diagMask (Finset.univ : Finset (Fin n))) =
        Matrix.permanent A) ∧
    (∀ {n : ℕ} {R : Type} [CommRing R] (A : Matrix (Fin n) (Fin n) R),
      MvPowerSeries.coeff (diagMask (Finset.univ : Finset (Fin n)))
        (MvPowerSeries.invOfUnit
          (1 - Matrix.diagonal (fun i => (MvPowerSeries.X i : MvPowerSeries (Fin n) R)) *
            A.map MvPowerSeries.C).det 1) =
        Matrix.permanent A) ∧
    (type_of% @witness_analytic_dfinite_decide ∧
      type_of% @witness_nfa_acjr_nonholonomy_decide ∧
      type_of% @witness_macMahon_decide))

/-- **Analytic Combinatorics Core Synthesis (`analytic_combinatorics_core_bundle`):**
Proves `AnalyticCombinatoricsCoreProp` unconditionally without `Classical.choice` leakage on the
witnesses or any `Peano` consistency assumption. -/
theorem analytic_combinatorics_core_bundle : AnalyticCombinatoricsCoreProp := by
  refine ⟨⟨fun a => isCFiniteSeq_iff_rationalPowerSeries a,
      fun a => isCFiniteSeq_iff_exists_unaryWFA a,
      fun _ hf => algebraic_implies_dfinite hf,
      fun f => dfinite_iff_precursive f,
      factorial_isPRecursive_not_cfinite,
      catalanPowerSeries_isAlgebraic ℚ,
      catalanPowerSeries_isDFinite ℚ,
      catalan_precursive_exact,
      catalan_flajolet_sedgewick_bounds⟩,
    ⟨fun R N => bgs_unary_sqrt_ops_bound R N,
      bgs_unary_sqrt_is_exp_in_binary_length,
      fun facMod _ _ hp hq hpq hfac => shamir79_polylog_factorial_mod_factors_semiprime facMod hp hq hpq hfac⟩,
    ⟨fun D n => dfaCountLen_eq_matrix_pow D n,
      fun φ => nfaAcceptedCountLen_dnfToNFA φ,
      ⟨fun A => klm_sum_eq_union_card A, fun A hk hne => klm_mean_bounds hk A hne⟩,
      ⟨lacunaryPow2Series_not_dfinite ℚ, lacunaryPow2Lang_not_cfl,
        squareLacunarySeries_not_dfinite ℚ, doubleExpPowerSeries_not_dfinite⟩⟩,
    ⟨fun F hF => mvRational_implies_mvDFinite F hF,
      geom2Series_isMvRational ℚ,
      diag2Series_geom2Series_ode ℚ,
      diag2Series_geom2Series_dfinite ℚ,
      fun F hF => lipshitz_diagonal_dfinite F hF,
      fun R => macMahon_in_vp R,
      fun A => macMahon_coeff_prod_eq_perm A,
      fun A => macMahon_det_inv_diag_coeff_eq_perm A,
      ⟨witness_analytic_dfinite_decide, witness_nfa_acjr_nonholonomy_decide, witness_macMahon_decide⟩⟩⟩

/-! ## Section 2: Bridge 1 — Weighted Automata & `LayeredABP` (`WeightedAutomataSchutzenberger61Atlas`) -/

/-- **Bridge 1 (`bridge_schutzenberger_wfa_abp_cfinite`):**
Every `C`-finite sequence `a : ℕ → K` over a field `K` compiles through `isCFiniteSeq_iff_exists_unaryWFA`
and `wfaToLayeredABP` into a fixed-width `LayeredABP Unit K m d` evaluating to `a m` on the length-`m`
unary input word, whose formal generating series is rational; contrasted with exponential `2^r ≤ w`
cut-rank width lower bounds for non-`C`-finite palindrome ABPs and time-space tradeoffs. -/
theorem bridge_schutzenberger_wfa_abp_cfinite :
    (∀ {K : Type} [Field K] (a : ℕ → K), IsCFiniteSeq a →
      ∃ (d : ℕ) (A : WFA Unit K d),
        (∀ n : ℕ, unaryWFASeq A n = a n) ∧
        IsRationalPowerSeries (PowerSeries.mk (unaryWFASeq A)) ∧
        ∀ m : ℕ, PNP.WeightedAutomataSchutzenberger61Atlas.abpEval
            (PNP.WeightedAutomataSchutzenberger61Atlas.wfaToLayeredABP A m) (fun _ : Fin m => ()) = a m) ∧
    (∀ {K : Type*} [Field K] {r w : ℕ}
        (P : PNP.WeightedAutomataSchutzenberger61Atlas.LayeredABP Bool K (2 * r) w),
      (∀ x : Fin (2 * r) → Bool,
        PNP.WeightedAutomataSchutzenberger61Atlas.abpEval P x =
          by classical exact if PNP.WeightedAutomataSchutzenberger61Atlas.IsPalindromeWord x then 1 else 0) →
      2 ^ r ≤ w) ∧
    type_of% @PNP.WeightedAutomataSchutzenberger61Atlas.bridge_satTimeSpaceTradeoff_wfa := by
  refine ⟨fun a ha => ?_, fun P hP =>
      PNP.WeightedAutomataSchutzenberger61Atlas.palindrome_abp_width_lower_bound P hP,
    PNP.WeightedAutomataSchutzenberger61Atlas.bridge_satTimeSpaceTradeoff_wfa⟩
  obtain ⟨d, A, hA⟩ := (isCFiniteSeq_iff_exists_unaryWFA a).mp ha
  refine ⟨d, A, hA, unaryWFA_powerSeries_rational A, fun m => ?_⟩
  rw [PNP.WeightedAutomataSchutzenberger61Atlas.wfaToLayeredABP_eval, list_ofFn_unit]
  exact hA m

/-! ## Section 3: Bridge 2 — Chomsky–Schützenberger & Non-CFL Jumps (`CS63ChomskySchutzenbergerTheorem`) -/

/-- **Bridge 2 (`bridge_chomsky_schutzenberger_nonholonomy`):**
Combines Chomsky–Schützenberger's representation of context-free languages as homomorphic images of
`Dyck_k ∩ R` (`cs63_chomsky_schutzenberger_representation`), the context-free pumping lemma and
sharpness witnesses (`anbncn_not_cfl`, `cfl_not_closed_under_inter`,
`cs63_sharpness_and_concrete_witnesses`), and the algebraic/`D`-finite Dyck-1 Catalan core
(`catalanPowerSeries_isAlgebraic`, `catalanPowerSeries_isDFinite`) with Flajolet '87's lacunary
separation proving `LacunaryPow2Lang` lies outside `IsCFL` while `∑ X^{2^k}` drops simultaneously
out of `IsDFinitePowerSeries`. -/
theorem bridge_chomsky_schutzenberger_nonholonomy :
    (∀ {T : Type} [DecidableEq T] (L : Language T),
      PNP.CS63DyckAndCFGCore.IsCFL L ↔
        ∃ (k : ℕ) (R : Language (PNP.CS63DyckAndCFGCore.Bracket k))
          (h : PNP.CS63DyckAndCFGCore.Bracket k → List T),
          R.IsRegular ∧ PNP.CS63ParseTreeBracketEncodingCore.IsErasingHom h ∧
          L = PNP.CS63DyckAndCFGCore.homWord h ''
            (PNP.CS63DyckAndCFGCore.DyckLang k ⊓ R)) ∧
    type_of% @PNP.CS63ChomskySchutzenbergerTheorem.cs63_sharpness_and_concrete_witnesses ∧
    (¬ PNP.CS63DyckAndCFGCore.IsCFL PNP.CS63ChomskySchutzenbergerTheorem.LangAnBnCn) ∧
    (¬ PNP.CS63DyckAndCFGCore.IsCFL LacunaryPow2Lang) ∧
    (¬ IsDFinitePowerSeries (lacunaryPow2Series ℚ)) ∧
    (IsAlgebraicPowerSeries (catalanPowerSeries ℚ) ∧
      IsDFinitePowerSeries (catalanPowerSeries ℚ)) :=
  ⟨fun L => PNP.CS63ChomskySchutzenbergerTheorem.cs63_chomsky_schutzenberger_representation L,
   PNP.CS63ChomskySchutzenbergerTheorem.cs63_sharpness_and_concrete_witnesses,
   PNP.CS63ChomskySchutzenbergerTheorem.anbncn_not_cfl,
   lacunaryPow2Lang_not_cfl,
   lacunaryPow2Series_not_dfinite ℚ,
   ⟨catalanPowerSeries_isAlgebraic ℚ, catalanPowerSeries_isDFinite ℚ⟩⟩

/-! ## Section 4: Bridge 3 — Berkowitz `VNC² ⊆ VP` & `NC²` vs. MacMahon Chasm (`BerkowitzNC2DeterminantCore`) -/

/-- **Bridge 3 (`bridge_berkowitz_det_nc2_vs_macMahon_chasm`):**
Places `detFamily R ∈ InVNC2 R ⊆ InVP R` (via Berkowitz's `O(log² n)`-depth determinant circuits),
Boolean `detF2Bool ∈ InBoolNC2`, and `macMahonFamily R ∈ InVP R` cleanly inside the tractable
circuit world, while proving that multilinear `[x_0 ⋯ x_{n-1}]` extraction from
`det(I - diag(x) A)^{-1}` recovers `(permanentFamily R).evalHom (RingHom.id R) n v` for every
flattened `n × n` matrix `v`. -/
theorem bridge_berkowitz_det_nc2_vs_macMahon_chasm :
    (∀ (R : Type) [CommRing R],
      PNP.BerkowitzNC2Determinant.InVNC2 R (PNP.MultilinearCircuitVsFormulaAtlas.detFamily R) ∧
      InVP R (PNP.MultilinearCircuitVsFormulaAtlas.detFamily R) ∧
      InVP R (macMahonFamily R)) ∧
    PNP.BerkowitzNC2Determinant.InBoolNC2 (fun n => n * n) PNP.BerkowitzNC2Determinant.detF2Bool ∧
    (∀ (R : Type) [CommRing R] (n : Nat) (v : Fin (n * n) → R),
      let A : Matrix (Fin n) (Fin n) R := Matrix.of fun i j : Fin n => v (matEntryIdx n i j)
      MvPowerSeries.coeff (diagMask (Finset.univ : Finset (Fin n)))
        (MvPowerSeries.invOfUnit
          (1 - Matrix.diagonal (fun i => (MvPowerSeries.X i : MvPowerSeries (Fin n) R)) *
            A.map MvPowerSeries.C).det 1) =
        (permanentFamily R).evalHom (RingHom.id R) n v) := by
  refine ⟨fun R => ⟨(PNP.BerkowitzNC2Determinant.det_in_log2_depth_vp R).1,
      (PNP.BerkowitzNC2Determinant.det_in_log2_depth_vp R).2, macMahon_in_vp R⟩,
    PNP.BerkowitzNC2Determinant.detF2_in_NC2, fun R _ n v => ?_⟩
  dsimp only
  rw [macMahon_det_inv_diag_coeff_eq_perm, permanentFamily_eval_eq_matrix_permanent]

/-! ## Section 5: Bridge 4 — Valiant `#3SAT → Permanent` via MacMahon Extraction (`ValiantPermanentAssembly`) -/

/-- **Valiant–MacMahon `#3SAT` Extraction (`valiant_threeCNF_macMahon_extraction`):**
For every `3-CNF` formula `Φ : ThreeCNF n`, let `N = valiantDim n Φ.length` and
`A = Matrix.of (valiantMatrix Φ)`. Extracting `[x_0 ⋯ x_{N-1}]` from BOTH the MacMahon linear
product `∏_i ∑_j A_{ij} x_j` and the MacMahon inverse determinant `det(I - diag(x) A)^{-1}` yields
exactly `4 ^ (3 * Φ.length) * (satCount3 Φ : ℤ)`. -/
theorem valiant_threeCNF_macMahon_extraction {n : Nat}
    (Φ : PNP.ValiantPermanentSelfReduce.ThreeCNF n) :
    let N := PNP.ValiantPermanentAssembly.valiantDim n Φ.length
    let A : Matrix (Fin N) (Fin N) ℤ := Matrix.of (PNP.ValiantPermanentAssembly.valiantMatrix Φ)
    (∏ i : Fin N, ∑ j : Fin N, MvPolynomial.C (A i j) * MvPolynomial.X j).coeff
        (diagMask (Finset.univ : Finset (Fin N))) =
      4 ^ (3 * Φ.length) * (PNP.ValiantPermanentSelfReduce.satCount3 Φ : ℤ) ∧
    MvPowerSeries.coeff (diagMask (Finset.univ : Finset (Fin N)))
      (MvPowerSeries.invOfUnit
        (1 - Matrix.diagonal (fun i => (MvPowerSeries.X i : MvPowerSeries (Fin N) ℤ)) *
          A.map MvPowerSeries.C).det 1) =
      4 ^ (3 * Φ.length) * (PNP.ValiantPermanentSelfReduce.satCount3 Φ : ℤ) := by
  intro N A
  have hperm : Matrix.permanent A =
      4 ^ (3 * Φ.length) * (PNP.ValiantPermanentSelfReduce.satCount3 Φ : ℤ) := by
    have h1 := permanentFamily_eval_eq_matrix_permanent (RingHom.id ℤ) N
      (PNP.ValiantPermanentSelfReduce.flatMat (PNP.ValiantPermanentAssembly.valiantMatrix Φ))
    have hmat : (Matrix.of fun i j : Fin N =>
        PNP.ValiantPermanentSelfReduce.flatMat (PNP.ValiantPermanentAssembly.valiantMatrix Φ)
          (matEntryIdx N i j)) = A := by
      ext i j
      simp only [Matrix.of_apply, A]
      exact PNP.ValiantPermanentSelfReduce.flatMat_matEntryIdx _ i j
    rw [hmat] at h1
    rw [← h1]
    exact PNP.ValiantPermanentAssembly.valiant_threeCNF_permanentFamily_eq Φ
  exact ⟨(macMahon_coeff_prod_eq_perm A).trans hperm,
    (macMahon_det_inv_diag_coeff_eq_perm A).trans hperm⟩

/-- **Unsatisfiability ↔ Vanishing MacMahon Determinant–Inverse Coefficient:**
A Boolean formula `f : Formula n` is unsatisfiable iff `[x_0 ⋯ x_{N-1}]` vanishes in
`det(I - diag(x) · valiantMatrix (formulaTo3CNF f))^{-1}`. -/
theorem valiant_formula_unsat_iff_macMahon_det_inv_zero {n : Nat}
    (f : PNP.FiniteSearch.Formula n) :
    ¬ PNP.FiniteSearch.Satisfiable f ↔
      let Φ := PNP.ValiantPermanentSelfReduce.formulaTo3CNF f
      let N := PNP.ValiantPermanentAssembly.valiantDim
        (PNP.ValiantPermanentSelfReduce.formula3CNFVars f) Φ.length
      let A : Matrix (Fin N) (Fin N) ℤ := Matrix.of (PNP.ValiantPermanentAssembly.valiantMatrix Φ)
      MvPowerSeries.coeff (diagMask (Finset.univ : Finset (Fin N)))
        (MvPowerSeries.invOfUnit
          (1 - Matrix.diagonal (fun i => (MvPowerSeries.X i : MvPowerSeries (Fin N) ℤ)) *
            A.map MvPowerSeries.C).det 1) = 0 := by
  have hex := (valiant_threeCNF_macMahon_extraction
    (PNP.ValiantPermanentSelfReduce.formulaTo3CNF f)).2
  have hperm := PNP.ValiantPermanentAssembly.valiant_threeCNF_perm_eq
    (PNP.ValiantPermanentSelfReduce.formulaTo3CNF f)
  exact (PNP.ValiantPermanentAssembly.valiant_formula_unsat_iff f).trans
    (iff_of_eq (congrArg (· = 0) (hperm.trans hex.symm)))

/-- **Bridge 4 (`bridge_valiant_permanent_macMahon_reduction`):**
Packages `permanentFamily R ∈ VNP`, `VP ⊆ VNP`, the exact `#3SAT` MacMahon coefficient extractions
(`valiant_threeCNF_macMahon_extraction`), formula unsatisfiability equivalence, Cook–Levin tableau
reduction (`valiant_tableauDAG_perm_eq`), and mod-`2^B` verified permanent extraction. -/
theorem bridge_valiant_permanent_macMahon_reduction :
    (∀ (R : Type) [CommRing R], InVNP R (permanentFamily R)) ∧
    (∀ (R : Type) [CommRing R] (P : PolyFamily R), InVP R P → InVNP R P) ∧
    (∀ {n : Nat} (Φ : PNP.ValiantPermanentSelfReduce.ThreeCNF n),
      let N := PNP.ValiantPermanentAssembly.valiantDim n Φ.length
      let A : Matrix (Fin N) (Fin N) ℤ := Matrix.of (PNP.ValiantPermanentAssembly.valiantMatrix Φ)
      (∏ i : Fin N, ∑ j : Fin N, MvPolynomial.C (A i j) * MvPolynomial.X j).coeff
          (diagMask (Finset.univ : Finset (Fin N))) =
        4 ^ (3 * Φ.length) * (PNP.ValiantPermanentSelfReduce.satCount3 Φ : ℤ) ∧
      MvPowerSeries.coeff (diagMask (Finset.univ : Finset (Fin N)))
        (MvPowerSeries.invOfUnit
          (1 - Matrix.diagonal (fun i => (MvPowerSeries.X i : MvPowerSeries (Fin N) ℤ)) *
            A.map MvPowerSeries.C).det 1) =
        4 ^ (3 * Φ.length) * (PNP.ValiantPermanentSelfReduce.satCount3 Φ : ℤ)) ∧
    (∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
      ¬ PNP.FiniteSearch.Satisfiable f ↔
        let Φ := PNP.ValiantPermanentSelfReduce.formulaTo3CNF f
        let N := PNP.ValiantPermanentAssembly.valiantDim
          (PNP.ValiantPermanentSelfReduce.formula3CNFVars f) Φ.length
        let A : Matrix (Fin N) (Fin N) ℤ := Matrix.of (PNP.ValiantPermanentAssembly.valiantMatrix Φ)
        MvPowerSeries.coeff (diagMask (Finset.univ : Finset (Fin N)))
          (MvPowerSeries.invOfUnit
            (1 - Matrix.diagonal (fun i => (MvPowerSeries.X i : MvPowerSeries (Fin N) ℤ)) *
              A.map MvPowerSeries.C).det 1) = 0) ∧
    type_of% @PNP.ValiantPermanentAssembly.valiant_tableauDAG_perm_eq ∧
    type_of% @PNP.ValiantPermanentAssembly.valiant_circuit_mod2Pow_exact :=
  ⟨fun R => permanent_in_vnp R,
   fun _ _ _ hP => inVP_subset_inVNP hP,
   fun Φ => valiant_threeCNF_macMahon_extraction Φ,
   fun f => valiant_formula_unsat_iff_macMahon_det_inv_zero f,
   PNP.ValiantPermanentAssembly.valiant_tableauDAG_perm_eq,
   PNP.ValiantPermanentAssembly.valiant_circuit_mod2Pow_exact⟩

/-! ## Section 6: Bridge 5 & Unconditional Atlas Capstone (Zero `Peano` Consistency) -/

/-- **Bridge 5 (`bridge_unconditional_natural_proofs_and_nonholonomy`, Peano-free):**
Combines Peano-free unconditional circuit-barrier results from `PNP.NaturalProofsBarrier` and
`PNP.GrandBarrierSynthesis` (Razborov–Rudich barrier, anti-large `firstHardTable`, non-extensional
tableau compilation, and `[propext, Quot.sound]` constructive lower bounds) with our unconditional
analytic non-holonomy & binary-input complexity walls. -/
theorem bridge_unconditional_natural_proofs_and_nonholonomy :
    type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free ∧
    type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier ∧
    type_of% @PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large ∧
    type_of% @PNP.NaturalProofsBarrier.firstHardTable_anti_large_against_quasipoly ∧
    type_of% @PNP.NaturalProofsBarrier.compileTableauWord_non_extensional ∧
    ((∀ d C : ℕ, ∃ N : ℕ, 1 ≤ N ∧ C * (binLen N) ^ d < Nat.sqrt N) ∧
      ¬ IsDFinitePowerSeries (lacunaryPow2Series ℚ) ∧
      ¬ IsDFinitePowerSeries (doubleExpPowerSeries ℚ) ∧
      (∀ (R : Type) [CommRing R], InVP R (macMahonFamily R)) ∧
      (∀ {n : ℕ} {R : Type} [CommRing R] (A : Matrix (Fin n) (Fin n) R),
        MvPowerSeries.coeff (diagMask (Finset.univ : Finset (Fin n)))
          (MvPowerSeries.invOfUnit
            (1 - Matrix.diagonal (fun i => (MvPowerSeries.X i : MvPowerSeries (Fin n) R)) *
              A.map MvPowerSeries.C).det 1) =
          Matrix.permanent A)) :=
  ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large,
   PNP.NaturalProofsBarrier.firstHardTable_anti_large_against_quasipoly,
   PNP.NaturalProofsBarrier.compileTableauWord_non_extensional,
   ⟨bgs_unary_sqrt_is_exp_in_binary_length.2,
    lacunaryPow2Series_not_dfinite ℚ,
    doubleExpPowerSeries_not_dfinite,
    fun R => macMahon_in_vp R,
    fun A => macMahon_det_inv_diag_coeff_eq_perm A⟩⟩

/-- **Unconditional Grand Atlas (`analytic_combinatorics_unconditional_atlas`, Zero `Peano`):**
Unites the entire analytic-combinatorics core (`AnalyticCombinatoricsCoreProp`) and Bridges 1–5
without introducing `FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano` or `Peano` anywhere
in its type or proof. -/
theorem analytic_combinatorics_unconditional_atlas :
    AnalyticCombinatoricsCoreProp ∧
    (∀ {K : Type} [Field K] (a : ℕ → K), IsCFiniteSeq a →
      ∃ (d : ℕ) (A : WFA Unit K d),
        (∀ n : ℕ, unaryWFASeq A n = a n) ∧
        IsRationalPowerSeries (PowerSeries.mk (unaryWFASeq A)) ∧
        ∀ m : ℕ, PNP.WeightedAutomataSchutzenberger61Atlas.abpEval
            (PNP.WeightedAutomataSchutzenberger61Atlas.wfaToLayeredABP A m) (fun _ : Fin m => ()) = a m) ∧
    type_of% @PNP.CS63ChomskySchutzenbergerTheorem.cs63_sharpness_and_concrete_witnesses ∧
    (∀ (R : Type) [CommRing R],
      PNP.BerkowitzNC2Determinant.InVNC2 R (PNP.MultilinearCircuitVsFormulaAtlas.detFamily R) ∧
      InVP R (PNP.MultilinearCircuitVsFormulaAtlas.detFamily R) ∧ InVP R (macMahonFamily R)) ∧
    PNP.BerkowitzNC2Determinant.InBoolNC2 (fun n => n * n) PNP.BerkowitzNC2Determinant.detF2Bool ∧
    (∀ {n : Nat} (Φ : PNP.ValiantPermanentSelfReduce.ThreeCNF n),
      let N := PNP.ValiantPermanentAssembly.valiantDim n Φ.length
      let A : Matrix (Fin N) (Fin N) ℤ := Matrix.of (PNP.ValiantPermanentAssembly.valiantMatrix Φ)
      MvPowerSeries.coeff (diagMask (Finset.univ : Finset (Fin N)))
        (MvPowerSeries.invOfUnit
          (1 - Matrix.diagonal (fun i => (MvPowerSeries.X i : MvPowerSeries (Fin N) ℤ)) *
            A.map MvPowerSeries.C).det 1) =
        4 ^ (3 * Φ.length) * (PNP.ValiantPermanentSelfReduce.satCount3 Φ : ℤ)) ∧
    type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free :=
  ⟨analytic_combinatorics_core_bundle,
   bridge_schutzenberger_wfa_abp_cfinite.{0}.1,
   bridge_chomsky_schutzenberger_nonholonomy.2.1,
   bridge_berkowitz_det_nc2_vs_macMahon_chasm.1,
   bridge_berkowitz_det_nc2_vs_macMahon_chasm.2.1,
   fun Φ => (valiant_threeCNF_macMahon_extraction Φ).2,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

/-! ## Section 7: Bridge 6 & Capstone 2 — Strictly Isolated `Peano` Incompleteness Synthesis -/

/-- **Bridge 6 (`bridge_peano_incompleteness_and_switched_barriers`):**
Isolates all theorems requiring `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`
or `Peano` arithmetic (`RelativizedQ4`, 7-way `satWord`, switched non-collapse truth tables,
Gödel-II unprovability of contradiction triggers, Friedman `Π₂⁰` conservativity, and the
four-barrier panorama) cleanly behind this explicit boundary. -/
theorem bridge_peano_incompleteness_and_switched_barriers
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((∀ n : Nat, PNP.NaturalProofsBarrier.switchedCollapseTrigger n = false) ∧
      (∀ n S : Nat,
        PNP.NaturalProofsBarrier.switchedHardTable n S =
          PNP.ConstructiveKarpLipton.firstHardTable n S) ∧
      (∀ n S : Nat, S + 1 ≤ 2 ^ n →
        ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
          (PNP.ConstructiveKarpLipton.evalTable n (PNP.NaturalProofsBarrier.switchedHardTable n S)) n S)) ∧
    ((∀ K : ℕ, FFL.FirstOrder.Arithmetic.Peano ⊢ ∼PNP.FiniteObstruction.boundedProofLE K) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.NaturalProofsBarrier.switchedGuardASTSentence) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.NaturalProofsBarrier.switchedGuardBlueprintSentence) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.NaturalProofsBarrier.switchedNonCollapsePiSentence)) ∧
    (PNP.WeightedAutomataSchutzenberger61Atlas.WeightedAutomataSchutzenberger61AtlasPackage ∧
      type_of% @PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence ∧
      type_of% @PNP.GrandBarrierSynthesis.unconditional_proved_separations_and_conservativity_panorama ∧
      type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨PNP.NaturalProofsBarrier.switchedHardTable_genuinely_hard_in_nat,
   ⟨(PNP.NaturalProofsBarrier.pa_cannot_prove_no_contradiction_trigger).1,
    (PNP.NaturalProofsBarrier.pa_cannot_prove_no_contradiction_trigger).2.1,
    (PNP.NaturalProofsBarrier.pa_cannot_prove_no_contradiction_trigger).2.2.1,
    (PNP.NaturalProofsBarrier.pa_cannot_prove_no_contradiction_trigger).2.2.2.1⟩,
   ⟨PNP.WeightedAutomataSchutzenberger61Atlas.weighted_automata_schutzenberger61_atlas,
    PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence,
    PNP.GrandBarrierSynthesis.unconditional_proved_separations_and_conservativity_panorama,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩⟩

/-- **Grand Analytic Combinatorics & `VP → VNP` Chasm Atlas (`analytic_combinatorics_grand_atlas`):**
Top-level capstone combining the unconditionally proved Peano-free atlas
(`analytic_combinatorics_unconditional_atlas`) with the explicitly guarded `Peano` incompleteness and
four-barrier synthesis (`bridge_peano_incompleteness_and_switched_barriers`). -/
theorem analytic_combinatorics_grand_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    AnalyticCombinatoricsCoreProp ∧
    (∀ {K : Type} [Field K] (a : ℕ → K), IsCFiniteSeq a →
      ∃ (d : ℕ) (A : WFA Unit K d),
        (∀ n : ℕ, unaryWFASeq A n = a n) ∧
        IsRationalPowerSeries (PowerSeries.mk (unaryWFASeq A)) ∧
        ∀ m : ℕ, PNP.WeightedAutomataSchutzenberger61Atlas.abpEval
            (PNP.WeightedAutomataSchutzenberger61Atlas.wfaToLayeredABP A m) (fun _ : Fin m => ()) = a m) ∧
    type_of% @PNP.CS63ChomskySchutzenbergerTheorem.cs63_sharpness_and_concrete_witnesses ∧
    (∀ (R : Type) [CommRing R],
      PNP.BerkowitzNC2Determinant.InVNC2 R (PNP.MultilinearCircuitVsFormulaAtlas.detFamily R) ∧
      InVP R (PNP.MultilinearCircuitVsFormulaAtlas.detFamily R) ∧ InVP R (macMahonFamily R)) ∧
    PNP.BerkowitzNC2Determinant.InBoolNC2 (fun n => n * n) PNP.BerkowitzNC2Determinant.detF2Bool ∧
    (∀ {n : Nat} (Φ : PNP.ValiantPermanentSelfReduce.ThreeCNF n),
      let N := PNP.ValiantPermanentAssembly.valiantDim n Φ.length
      let A : Matrix (Fin N) (Fin N) ℤ := Matrix.of (PNP.ValiantPermanentAssembly.valiantMatrix Φ)
      MvPowerSeries.coeff (diagMask (Finset.univ : Finset (Fin N)))
        (MvPowerSeries.invOfUnit
          (1 - Matrix.diagonal (fun i => (MvPowerSeries.X i : MvPowerSeries (Fin N) ℤ)) *
            A.map MvPowerSeries.C).det 1) =
        4 ^ (3 * Φ.length) * (PNP.ValiantPermanentSelfReduce.satCount3 Φ : ℤ)) ∧
    type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free ∧
    type_of% @PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence ∧
    ((∀ n : Nat, PNP.NaturalProofsBarrier.switchedCollapseTrigger n = false) ∧
      (∀ n S : Nat,
        PNP.NaturalProofsBarrier.switchedHardTable n S =
          PNP.ConstructiveKarpLipton.firstHardTable n S) ∧
      (∀ n S : Nat, S + 1 ≤ 2 ^ n →
        ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
          (PNP.ConstructiveKarpLipton.evalTable n (PNP.NaturalProofsBarrier.switchedHardTable n S)) n S)) ∧
    ((FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.NaturalProofsBarrier.switchedGuardASTSentence) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.NaturalProofsBarrier.switchedGuardBlueprintSentence) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.NaturalProofsBarrier.switchedNonCollapsePiSentence)) :=
  ⟨analytic_combinatorics_unconditional_atlas.1,
   analytic_combinatorics_unconditional_atlas.2.1,
   analytic_combinatorics_unconditional_atlas.2.2.1,
   analytic_combinatorics_unconditional_atlas.2.2.2.1,
   analytic_combinatorics_unconditional_atlas.2.2.2.2.1,
   analytic_combinatorics_unconditional_atlas.2.2.2.2.2.1,
   analytic_combinatorics_unconditional_atlas.2.2.2.2.2.2,
   bridge_peano_incompleteness_and_switched_barriers.2.2.2.1,
   bridge_peano_incompleteness_and_switched_barriers.1,
   ⟨bridge_peano_incompleteness_and_switched_barriers.2.1.2.1,
    bridge_peano_incompleteness_and_switched_barriers.2.1.2.2.1,
    bridge_peano_incompleteness_and_switched_barriers.2.1.2.2.2⟩⟩

end PNP.AnalyticCombinatoricsAndVNPChasmAtlas
