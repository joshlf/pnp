/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.StrassenDivisionEliminationTheorem
import PNP.BerkowitzNC2DeterminantCore
import PNP.NonCommDivisionCircuitsCore
import PNP.HrubesWigdersonMatrixInvFormulaLB
import PNP.NonCommDivisionAndCircuitAtlas
import PNP.HomogeneousFormulaComplexityAtlas
import PNP.SchwartzZippelAndPITCore
import PNP.MultilinearCircuitVsFormulaAtlas

/-!
# Strassen (1973) Division Elimination & Homogenization Grand Atlas

This capstone atlas integrates Volker Strassen's foundational *Crelle* 1973 theorem
(*Vermeidung von Divisionen*, *J. Reine Angew. Math.* 264:184–202, 1973,
`doi:10.1515/crll.1973.264.184`) across our four-module formalization together with live
complexity-theoretic bridges to algebraic circuit homogenization, determinant parallelization,
and non-commutative division complexity:

1. **Pillar I — Strassen Homogenization vs. Restricted Homogeneous Models
   (`strassen_homogenization_vs_restricted_models_atlas`):**
   - General division-free circuits homogenize with exact polynomial overhead
     `≤ (d + 1)^2 * C.size` (constant `1`, `strassen_homogenization`) and exact single-output
     recovery (`strassen_homogenization_sum`), plus linear-cost coordinate shifting
     `x ↦ x + a` (`shiftArithCircuit_spec`).
   - Contrasted against `HomogeneousFormulaComplexityAtlas`: homogeneous depth-3 circuits
     suffer exponential `2^{Ω(d)}` blowup on `esymm` (`Homog-ΣΠΣ ⊊ Homog-Formula`), and
     homogeneous formulas require `Ω(d(n - d))` leaves even when homogeneous DAGs take `O(nd)`
     gates.
2. **Pillar II — Truncated Power-Series Algebra, Neumann Equivalence, & `O(d²)` Compilation
   (`strassen_truncated_series_engine_atlas`):**
   - Full `CommRing (TruncSeries R n d)`, truncation homomorphism `truncPolyHom d`, exact
     polynomial recovery (`sumTrunc_truncPoly_eq_of_totalDegree_le`), nilpotency
     (`pow_succ_eq_zero_of_comp_zero`), recursive `seriesInv` two-sided invertibility &
     uniqueness, Neumann geometric-series equivalence (`seriesInv_eq_geomSeries`), exact
     `FractionRing` compatibility (`truncFrac_*`), and `≤ 3 * (d + 1)^2` homogeneous gate
     compilation (`emitSeriesInvHomog_spec`, `emitTruncDivHomog_spec`).
3. **Pillar III — Full Commutative Division Elimination, Generic Shift Points, & `𝔽₂` Obstruction
   (`strassen_division_elimination_field_regime_atlas`):**
   - Pointwise division elimination (`strassen_division_elimination_at_point`,
     `≤ 3 * (d + 1)^2 * C.size + d + 2 * n`), `AlgCircuit` bridge
     (`strassen_division_elimination_algCircuit`), Schwartz–Zippel generic shift-point existence
     over grids and infinite fields (`exists_generic_shift_point_grid`,
     `exists_generic_shift_point_infinite`), infinite-field and large/reduced finite-field
     elimination (`strassen_division_elimination_infinite_field`,
     `strassen_division_elimination_large_finite_field`,
     `strassen_division_elimination_finite_field_reduced`), sharp `𝔽₂` vs. `𝔽₃` small-field
     obstruction (`f2_small_field_obstruction`), and explicit geometric-sum & origin-singular
     shifted-cancellation compilations (`strassen_geom_sum_div_free`,
     `strassen_shifted_cancel_div_free`).
4. **Pillar IV — Dual Determinant Compilation: Strassen (1973) vs. Berkowitz (1984) `VNC²`
   (`determinant_strassen_vs_berkowitz_atlas`):**
   - Pairs Strassen's rational Gaussian elimination / Schur complement → `O(n^5)` division-free
     circuit (`strassen_det_div_free_ub`, valid over every field `F` including `𝔽₂` at shift
     point `I_n`) directly with Samuelson–Berkowitz's division-free `O(log² n)`-depth `VNC²`
     circuit (`berkowitzDetCirc_computes_det`, `det_in_log2_depth_vp`, `detF2_in_NC2`),
     verifying exact formal polynomial agreement `detPoly F n` across both constructions.
5. **Pillar V — Commutative vs. Non-Commutative Division Dichotomy
   (`commutative_vs_noncommutative_division_dichotomy_atlas`):**
   - Bridges directly to `NonCommDivisionCircuitsCore`, `HrubesWigdersonMatrixInvFormulaLB`,
     and `NonCommDivisionAndCircuitAtlas`, contrasting Strassen's universal `O(d² · s)`
     commutative division elimination against the strict non-commutative hierarchy
     `NCFormula ⊊ NCDivFormula ⊊ NCDivCircuit`, exponential `2^{Ω(n)}` `NCDivFormula` lower
     bounds for `palPoly`/`ncPermPoly`/`ncDetPoly`/`recPalPoly`, and the commutator-inverse
     domain dichotomy `(x₀ x₁ - x₁ x₀)⁻¹` (undefined at every commutative scalar point yet
     defined on `2 × 2` matrices!).
-/

namespace PNP.DivisionEliminationStrassenAtlas

open scoped BigOperators
open MvPolynomial
open PNP.StrassenHomogenizationCore
open PNP.StrassenTruncatedSeriesInversionCore
open PNP.StrassenDivisionEliminationTheorem
open PNP.BerkowitzNC2Determinant
open PNP.NonCommDivisionCircuitsCore
open PNP.HrubesWigdersonMatrixInvFormulaLB
open PNP.NonCommDivisionAndCircuitAtlas
open PNP.HomogeneousFormulaComplexityAtlas
open PNP.HomogeneousFormulaDecompCore
open PNP.HYElementarySymmetricFormulaLB
open PNP.Depth3HomogeneousCircuitAndPDCore
open PNP.NonCommutativeFormulaAndABP

/-! ## Section 1: Pillar I — Homogenization vs. Restricted Homogeneous Models -/

/-- **Pillar I (`strassen_homogenization_vs_restricted_models_atlas`):**
Unifies Strassen's unconditional `≤ (d + 1)^2 * C.size` circuit homogenization (and coordinate
shifting) with the restricted-model separation landscape of `HomogeneousFormulaComplexityAtlas`:
1. Every division-free `ArithCircuit R n` homogenizes to a syntactically homogeneous multi-output
   circuit of size `≤ (d + 1)^2 * C.size` computing all components `homogComp k C.toMvPoly`
   simultaneously, and recombines in `≤ (d + 1)^2 * C.size + d` gates when `totalDegree ≤ d`;
2. Every `ArithCircuit R n` translates by any `a : Fin n → R` in `C.size + 2 * n` gates;
3. In sharp contrast, homogeneous depth-3 circuits suffer exponential `2^{Ω(d)}` lower bounds
   on `esymm` (`Homog-ΣΠΣ ⊊ Homog-Formula`), and homogeneous formulas require `Ω(d(n - d))`
   leaves even though homogeneous DAGs compute `esymm` in `≤ 2 * n * d + n + 1` gates. -/
theorem strassen_homogenization_vs_restricted_models_atlas :
    -- (1) Strassen homogenization (exact constant 1) & single-output recombination
    ((∀ {R : Type} [CommRing R] {n : Nat} (C : ArithCircuit R n) (d : Nat),
        C.WellFormed = true →
        let H := homogenizeArithCircuit d C
        H.WellFormed = true ∧
        H.size ≤ (d + 1) ^ 2 * C.size ∧
        (∀ i < H.size,
          ((evalHomogGates MvPolynomial.C MvPolynomial.X [] H.gates).getD i 0).IsHomogeneous
            ((evalHomogDegs [] H.gates).getD i 0)) ∧
        (∀ k : Fin (d + 1), H.evalOut k = homogComp k.val C.toMvPoly)) ∧
      (∀ {R : Type} [CommRing R] {n : Nat} (C : ArithCircuit R n) (d : Nat),
        C.WellFormed = true → C.toMvPoly.totalDegree ≤ d →
        let C' := (homogenizeArithCircuit d C).sumOutputsToArith
        C'.WellFormed = true ∧
        C'.size ≤ (d + 1) ^ 2 * C.size + d ∧
        C'.toMvPoly = C.toMvPoly) ∧
      (∀ {R : Type} [CommRing R] {n : Nat} (a : Fin n → R) (C : ArithCircuit R n),
        C.WellFormed = true →
        (shiftArithCircuit a C).WellFormed = true ∧
        (shiftArithCircuit a C).size = 2 * n + C.size ∧
        (shiftArithCircuit a C).toMvPoly = shiftPoly a C.toMvPoly)) ∧
    -- (2) Contrast: Homog-ΣΠΣ exponential LB & Homog-Formula quadratic LB vs. O(nd) Homog-DAG
    ((∀ {F : Type} [Field F] {n d : Nat}, 2 ≤ d → d ≤ n →
        ∀ Φ : HomogFormula F n d,
          Φ.eval = MvPolynomial.esymm (Fin n) F d →
          (n - d + 1) * (d / 2) ≤ 2 * Φ.leafSize) ∧
      (∀ (F : Type) [CommRing F] {n d : Nat}, d ≤ n →
        ∃ D : HomogArithDAG F n d,
          D.circuit.toMvPoly = MvPolynomial.esymm (Fin n) F d ∧
          D.circuit.numGates ≤ 2 * n * d + n + 1) ∧
      (∀ (F : Type) [Field F] {d : Nat}, 2 ≤ d →
        ∀ H : HomogSigmaPiSigma F (2 * d) d,
          H.eval = MvPolynomial.esymm (Fin (2 * d)) F d →
          2 ^ (d / 2) ≤ 2 * H.size ∧ 2 ^ (d / 2 - 1) ≤ H.size) ∧
      (∀ (F : Type) [Field F] (c p : Nat), ∃ d₀ : Nat, ∀ d ≥ d₀,
        ∃ Φ : HomogFormula F (2 * d) d,
          Φ.eval = MvPolynomial.esymm (Fin (2 * d)) F d ∧
          ∀ H : HomogSigmaPiSigma F (2 * d) d,
            H.eval = MvPolynomial.esymm (Fin (2 * d)) F d →
            c * Φ.leafSize ^ p < H.size)) := by
  have hhom := homogeneous_formula_complexity_grand_atlas
  refine ⟨⟨fun C d hWF => strassen_homogenization C d hWF,
      fun C d hWF hdeg => strassen_homogenization_sum C d hWF hdeg,
      fun a C hWF => shiftArithCircuit_spec a C hWF⟩,
    ⟨hhom.1.2.1, hhom.1.2.2, hhom.2.2.1.1, hhom.2.1.2⟩⟩

/-! ## Section 2: Pillar II — Truncated Power-Series Algebra & `O(d²)` Inversion Engine -/

/-- **Pillar II (`strassen_truncated_series_engine_atlas`):**
Collects the algebraic and circuit-compilation core of `StrassenTruncatedSeriesInversionCore`:
1. Exact polynomial recovery `sumTrunc (truncPolyHom d p) = p` for `p.totalDegree ≤ d` and
   nilpotency `u.comp 0 = 0 → u ^ (d + 1) = 0`;
2. Two-sided invertibility, uniqueness, homogeneity preservation, and exact Neumann geometric
   series equivalence `seriesInv d c v = truncC d c⁻¹ * ∑_{m=0}^d (1 - truncC d c⁻¹ * v)^m`;
3. Exact `FractionRing` compatibility (`sumTrunc_truncFrac_of_eq_poly`,
   `sumTrunc_truncFrac_algebraMap`);
4. Exact `O(d²)` homogeneous circuit compilation (`d * (d + 1) + 2 ≤ 2 * (d + 1)^2` for
   `emitSeriesInvHomog`, `≤ 3 * (d + 1)^2` for `emitTruncDivHomog`). -/
theorem strassen_truncated_series_engine_atlas :
    -- (1) Exact polynomial recovery & nilpotency in TruncSeries
    ((∀ {R : Type} [CommRing R] {n d : Nat} {p : MvPolynomial (Fin n) R},
        p.totalDegree ≤ d → sumTrunc (truncPolyHom d p) = p) ∧
      (∀ {R : Type} [CommRing R] {n d : Nat} {u : TruncSeries R n d},
        u.comp 0 = 0 → u ^ (d + 1) = 0)) ∧
    -- (2) Recursive inversion: two-sided inverse, uniqueness, homogeneity, & Neumann equivalence
    ((∀ {F : Type} [Field F] {n d : Nat} {c : F} {v : TruncSeries F n d},
        v.comp 0 = MvPolynomial.C c → c ≠ 0 →
        v * seriesInv d c v = 1 ∧
        seriesInv d c v * v = 1 ∧
        seriesInv d c v =
          truncC d c⁻¹ * ∑ m ∈ Finset.range (d + 1), (1 - truncC d c⁻¹ * v) ^ m) ∧
      (∀ {F : Type} [Field F] {n d : Nat} (c : F) {v : TruncSeries F n d},
        IsHomogSeries v → IsHomogSeries (seriesInv d c v))) ∧
    -- (3) Exact quotient polynomial recovery & FractionRing compatibility
    ((∀ {F : Type} [Field F] {n d : Nat} {p q f : MvPolynomial (Fin n) F},
        q.coeff 0 ≠ 0 → p = q * f → f.totalDegree ≤ d →
        truncPolyHom d f = truncFracPair d p q ∧ sumTrunc (truncFracPair d p q) = f) ∧
      (∀ {F : Type} [Field F] {n d : Nat}
          {r : FractionRing (MvPolynomial (Fin n) F)} (hr : DefinedAtOriginFrac r)
          {f : MvPolynomial (Fin n) F},
        r = algebraMap (MvPolynomial (Fin n) F) _ f → f.totalDegree ≤ d →
        sumTrunc (truncFrac d r hr) = f)) ∧
    -- (4) O(d^2) homogeneous circuit compilation of inversion & division
    ((∀ {F : Type} [Field F] {n : Nat} (d : Nat) (c : F)
          (v : TruncSeries F n d) (wv : Fin (d + 1) → Nat) (gs : List (HomogGate F n)),
        homogGatesValid [] gs = true →
        (∀ j : Fin (d + 1), wv j < gs.length ∧
          (evalHomogDegs [] gs).getD (wv j) 0 = j.val ∧
          (evalHomogGates MvPolynomial.C MvPolynomial.X [] gs).getD (wv j) 0 = v.comp j) →
        let res := emitSeriesInvHomog d c wv gs
        ∃ ext : List (HomogGate F n),
          res.1 = gs ++ ext ∧ ext.length = d * (d + 1) + 2 ∧ ext.length ≤ 2 * (d + 1) ^ 2 ∧
          homogGatesValid [] res.1 = true ∧
          ∀ k : Fin (d + 1), res.2 k < res.1.length ∧
            (evalHomogDegs [] res.1).getD (res.2 k) 0 = k.val ∧
            (evalHomogGates MvPolynomial.C MvPolynomial.X [] res.1).getD (res.2 k) 0 =
              (seriesInv d c v).comp k) ∧
      (∀ {F : Type} [Field F] {n : Nat} (d : Nat) (c : F)
          (u v : TruncSeries F n d) (wu wv : Fin (d + 1) → Nat) (gs : List (HomogGate F n)),
        homogGatesValid [] gs = true →
        (∀ j : Fin (d + 1), wu j < gs.length ∧
          (evalHomogDegs [] gs).getD (wu j) 0 = j.val ∧
          (evalHomogGates MvPolynomial.C MvPolynomial.X [] gs).getD (wu j) 0 = u.comp j) →
        (∀ j : Fin (d + 1), wv j < gs.length ∧
          (evalHomogDegs [] gs).getD (wv j) 0 = j.val ∧
          (evalHomogGates MvPolynomial.C MvPolynomial.X [] gs).getD (wv j) 0 = v.comp j) →
        let res := emitTruncDivHomog d c wu wv gs
        ∃ ext : List (HomogGate F n),
          res.1 = gs ++ ext ∧ ext.length ≤ 3 * (d + 1) ^ 2 ∧
          homogGatesValid [] res.1 = true ∧
          ∀ k : Fin (d + 1), res.2 k < res.1.length ∧
            (evalHomogDegs [] res.1).getD (res.2 k) 0 = k.val ∧
            (evalHomogGates MvPolynomial.C MvPolynomial.X [] res.1).getD (res.2 k) 0 =
              (u * seriesInv d c v).comp k)) := by
  refine ⟨⟨fun hd => sumTrunc_truncPoly_eq_of_totalDegree_le hd,
      fun hu0 => pow_succ_eq_zero_of_comp_zero hu0⟩,
    ⟨fun hv0 hc => ⟨truncMul_seriesInv_right hv0 hc, truncMul_seriesInv_left hv0 hc,
        seriesInv_eq_geomSeries hv0 hc⟩,
      isHomogSeries_seriesInv⟩,
    ⟨fun hq heq hdeg => sumTrunc_truncFrac_of_eq_poly hq heq hdeg,
      sumTrunc_truncFrac_algebraMap⟩,
    ⟨fun d c v wv gs hval hwv => emitSeriesInvHomog_spec d c v wv gs hval hwv,
      fun d c u v wu wv gs hval hwu hwv => emitTruncDivHomog_spec d c u v wu wv gs hval hwu hwv⟩⟩

/-! ## Section 3: Pillar III — Full Division Elimination, Field Regimes, & `𝔽₂` Obstruction -/

/-- **Pillar III (`strassen_division_elimination_field_regime_atlas`):**
Unifies all field-regime formulations of Strassen's 1973 division-elimination theorem, the sharp
`𝔽₂` vs. `𝔽₃` small-field obstruction, and the explicit geometric-sum and shifted-cancellation
compilations:
1. Pointwise Strassen elimination (`≤ 3 * (d + 1)^2 * C.size + d + 2 * n`) + `AlgCircuit` bridge;
2. Infinite-field, large finite-field (`|F| > ∑ deg(canonDenom)`), and reduced-witness finite-field
   elimination via Schwartz–Zippel generic shift points;
3. Sharp `𝔽₂` vs. `𝔽₃` obstruction (`(x² + x)/(x² + x)` vanishes everywhere on `𝔽₂¹` yet compiles
   at `a = 1` over `𝔽₃`);
4. Concrete `O(log d)` 1-division geometric sum and origin-singular shifted cancellation compiled
   division-free over every field `F`. -/
theorem strassen_division_elimination_field_regime_atlas :
    -- (1) Pointwise elimination & AlgCircuit bridge
    ((∀ {F : Type} [Field F] [DecidableEq F] {n : Nat}
          (C : DivArithCircuit F n) (a : Fin n → F) (d : Nat),
        C.WellFormed = true → C.DefinedAtPoint a →
        let C' := strassenElimDivAt C a d
        C'.WellFormed = true ∧
        C'.size ≤ 3 * (d + 1) ^ 2 * C.size + d + 2 * n ∧
        C'.size ≤ 3 * (d + 1) ^ 2 * (C.size + n + 1) ∧
        ∀ f : MvPolynomial (Fin n) F, f.totalDegree ≤ d →
          C.evalFrac? = some (algebraMap (MvPolynomial (Fin n) F) _ f) →
          C'.toMvPoly = f ∧ ∀ x : Fin n → F, C'.eval x = MvPolynomial.eval x f) ∧
      (∀ {F : Type} [Field F] [DecidableEq F] {n : Nat}
          (C : DivArithCircuit F n) (a : Fin n → F) (d : Nat),
        C.WellFormed = true → C.DefinedAtPoint a →
        let A := (strassenElimDivAt C a d).toAlgCircuit
        A.WellFormed = true ∧
        A.numGates ≤ 6 * (d + 1) ^ 2 * C.size + 2 * d + 4 * n + 1 ∧
        ∀ f : MvPolynomial (Fin n) F, f.totalDegree ≤ d →
          C.evalFrac? = some (algebraMap (MvPolynomial (Fin n) F) _ f) →
          A.toMvPoly = f)) ∧
    -- (2) Infinite-field & finite-field (canonical and reduced) Schwartz-Zippel elimination
    ((∀ {F : Type} [Field F] [Infinite F] [DecidableEq F] {n : Nat}
          (C : DivArithCircuit F n) (d : Nat) (f : MvPolynomial (Fin n) F),
        C.WellFormed = true → f.totalDegree ≤ d →
        C.evalFrac? = some (algebraMap (MvPolynomial (Fin n) F) _ f) →
        ∃ C' : ArithCircuit F n, C'.WellFormed = true ∧
          C'.size ≤ 3 * (d + 1) ^ 2 * C.size + d + 2 * n ∧ C'.toMvPoly = f) ∧
      (∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : Nat}
          (C : DivArithCircuit F n) (d : Nat) (f : MvPolynomial (Fin n) F),
        C.WellFormed = true → f.totalDegree ≤ d →
        C.evalFrac? = some (algebraMap (MvPolynomial (Fin n) F) _ f) →
        (C.canonDenomList.map MvPolynomial.totalDegree).sum < Fintype.card F →
        ∃ C' : ArithCircuit F n, C'.WellFormed = true ∧
          C'.size ≤ 3 * (d + 1) ^ 2 * C.size + d + 2 * n ∧ C'.toMvPoly = f) ∧
      (∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] {n D : Nat}
          (C : DivArithCircuit F n) (d : Nat) (f : MvPolynomial (Fin n) F),
        C.WellFormed = true → f.totalDegree ≤ d →
        C.evalFrac? = some (algebraMap (MvPolynomial (Fin n) F) _ f) →
        (W : ReducedRationalWitness C) →
        (W.nonvanishingPolys.map MvPolynomial.totalDegree).sum ≤ D →
        D < Fintype.card F →
        ∃ C' : ArithCircuit F n, C'.WellFormed = true ∧
          C'.size ≤ 3 * (d + 1) ^ 2 * C.size + d + 2 * n ∧ C'.toMvPoly = f)) ∧
    -- (3) Sharp F_2 vs. F_3 small-field obstruction
    ((quadObstructionPoly (ZMod 2) ≠ 0 ∧
      (quadObstructionPoly (ZMod 2)).totalDegree = 2 ∧
      (∀ a : Fin 1 → ZMod 2, MvPolynomial.eval a (quadObstructionPoly (ZMod 2)) = 0) ∧
      (quadObstructionCircuit (ZMod 2)).WellFormed = true ∧
      (quadObstructionCircuit (ZMod 2)).evalFrac? =
        some (algebraMap (MvPolynomial (Fin 1) (ZMod 2)) _ 1) ∧
      (∀ a : Fin 1 → ZMod 2, ¬ (quadObstructionCircuit (ZMod 2)).DefinedAtPoint a)) ∧
      ((quadObstructionCircuit (ZMod 3)).WellFormed = true ∧
      (quadObstructionCircuit (ZMod 3)).DefinedAtPoint (fun _ => (1 : ZMod 3)) ∧
      (quadObstructionCircuit (ZMod 3)).evalFrac? =
        some (algebraMap (MvPolynomial (Fin 1) (ZMod 3)) _ 1) ∧
      (strassenElimDivAt (quadObstructionCircuit (ZMod 3)) (fun _ => (1 : ZMod 3)) 0).toMvPoly =
        1)) ∧
    -- (4) Concrete applications: geometric sum & origin-singular shifted cancellation
    ((∀ (F : Type) [Field F] [DecidableEq F] (d : Nat),
        let C := geomSumDivCircuit F d
        let target : MvPolynomial (Fin 1) F := ∑ k ∈ Finset.range (d + 1), (MvPolynomial.X 0) ^ k
        let C' := strassenElimDivAt C (fun _ => 0) d
        C.WellFormed = true ∧ C.divCount = 1 ∧ C.size ≤ 2 * Nat.log2 (d + 1) + 7 ∧
        C.DefinedAtPoint (fun _ => 0) ∧
        C.evalFrac? = some (algebraMap (MvPolynomial (Fin 1) F) _ target) ∧
        C'.WellFormed = true ∧ C'.toMvPoly = target) ∧
      (∀ (F : Type) [Field F] [DecidableEq F],
        let C := shiftedCancelDivCircuit F
        let target : MvPolynomial (Fin 1) F := MvPolynomial.X 0 - MvPolynomial.C 2
        let C' := strassenElimDivAt C (fun _ => 1) 1
        C.WellFormed = true ∧ ¬ C.DefinedAtPoint (fun _ => 0) ∧ C.DefinedAtPoint (fun _ => 1) ∧
        C.evalFrac? = some (algebraMap (MvPolynomial (Fin 1) F) _ target) ∧
        C'.WellFormed = true ∧ C'.toMvPoly = target ∧ C'.eval (fun _ => 0) = (-2 : F))) :=
  ⟨⟨fun C a d hWF hDef => strassen_division_elimination_at_point C a d hWF hDef,
      fun C a d hWF hDef => strassen_division_elimination_algCircuit C a d hWF hDef⟩,
    ⟨fun C d f hWF hdeg hC => strassen_division_elimination_infinite_field C d f hWF hdeg hC,
      fun C d f hWF hdeg hC hcard =>
        strassen_division_elimination_large_finite_field C d f hWF hdeg hC hcard,
      fun C d f hWF hdeg hC W hWdeg hcard =>
        strassen_division_elimination_finite_field_reduced C d f hWF hdeg hC W hWdeg hcard⟩,
    f2_small_field_obstruction,
    ⟨fun F _ _ d => strassen_geom_sum_div_free F d,
      fun F _ _ => strassen_shifted_cancel_div_free F⟩⟩

/-! ## Section 4: Pillar IV — Dual Determinant Compilation (Strassen 1973 vs. Berkowitz 1984) -/

/-- Exact polynomial identity between Strassen's Gaussian-elimination division-free determinant
circuit and Berkowitz's `O(log² n)`-depth division-free determinant circuit over every field `F`:
both compute `detPoly F n` identically in `MvPolynomial (Fin (n * n)) F`. -/
theorem strassenDet_eq_berkowitzDet_toMvPoly (F : Type) [Field F] [DecidableEq F] (n : Nat) :
    (strassenDetDivFreeCircuit F n).toMvPoly =
      PNP.MultilinearFormulaAndLogProdCore.detPoly F n ∧
    (berkowitzDetCirc F n).toMvPoly =
      PNP.MultilinearFormulaAndLogProdCore.detPoly F n ∧
    (strassenDetDivFreeCircuit F n).toMvPoly = (berkowitzDetCirc F n).toMvPoly := by
  have hs := (strassen_det_div_free_ub F n).2.2.2.2.2.2
  have hb : (berkowitzDetCirc F n).toMvPoly = PNP.MultilinearFormulaAndLogProdCore.detPoly F n := by
    have hcomp := (berkowitzDetCirc_computes_det F n).2.2.2 MvPolynomial.C MvPolynomial.X
    exact hcomp
  exact ⟨hs, hb, hs.trans hb.symm⟩

/-- **Pillar IV (`determinant_strassen_vs_berkowitz_atlas`):**
Pairs two classical division-free determinant constructions over every field `F` (including `𝔽₂`):
1. **Strassen (1973):** `O(n^3)` rational Gaussian elimination / Schur complement around `I_n`
   compiled via Strassen division elimination into an `O(n^5)` division-free circuit computing
   `detPoly F n`;
2. **Samuelson–Berkowitz (1984):** direct division-free `O(n^5)`-size, `O(log² n)`-depth circuit
   placing `detFamily F ∈ VNC² ⊆ VP` (and Boolean `detF2Bool ∈ NC²`);
3. **Exact Polynomial Equivalence:** both division-free circuits compute the exact same formal
   polynomial `detPoly F n` in `MvPolynomial (Fin (n * n)) F`. -/
theorem determinant_strassen_vs_berkowitz_atlas :
    (∀ (F : Type) [Field F] [DecidableEq F] (n : Nat),
      let G := gaussianDetDivCircuit F n
      let D := strassenDetDivFreeCircuit F n
      let I_n := PNP.AlgebraicNaturalProofsCore.flatMat (1 : Matrix (Fin n) (Fin n) F)
      G.WellFormed = true ∧
      G.size ≤ n ^ 3 + n ^ 2 + 1 ∧
      G.DefinedAtPoint I_n ∧
      G.evalFrac? = some (algebraMap (MvPolynomial (Fin (n * n)) F) _
        (PNP.MultilinearFormulaAndLogProdCore.detPoly F n)) ∧
      D.WellFormed = true ∧
      D.size ≤ 3 * (n + 1) ^ 2 * (n ^ 3 + n ^ 2 + 1) + n + 2 * (n * n) ∧
      D.toMvPoly = PNP.MultilinearFormulaAndLogProdCore.detPoly F n ∧
      (berkowitzDetCirc F n).size ≤ 18 * (n + 2) ^ 5 ∧
      (berkowitzDetCirc F n).depth ≤ 10 * (Nat.log2 (n + 2) + 1) ^ 2 ∧
      D.toMvPoly = (berkowitzDetCirc F n).toMvPoly) ∧
    (∀ (R : Type) [CommRing R],
      InVNC2 R (PNP.MultilinearCircuitVsFormulaAtlas.detFamily R) ∧
      PNP.IdealProofSystem.InVP R (PNP.MultilinearCircuitVsFormulaAtlas.detFamily R)) ∧
    InBoolNC2 (fun n => n * n) detF2Bool := by
  refine ⟨fun F _ _ n => ?_, fun R _ => det_in_log2_depth_vp R, detF2_in_NC2⟩
  have hs := strassen_det_div_free_ub F n
  have hb := berkowitzDetCirc_computes_det F n
  have heq := (strassenDet_eq_berkowitzDet_toMvPoly F n).2.2
  exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2,
    hb.1, hb.2.1, heq⟩

/-! ## Section 5: Pillar V — Commutative vs. Non-Commutative Division Dichotomy -/

/-- **Pillar V (`commutative_vs_noncommutative_division_dichotomy_atlas`):**
Contrasts Strassen's polynomial `O(d² · s)` commutative division elimination directly against the
non-commutative division landscape of `NonCommDivisionCircuitsCore`,
`HrubesWigdersonMatrixInvFormulaLB`, and `NonCommDivisionAndCircuitAtlas`:
1. **Commutative side:** arbitrary-shift-point `O(d² · s)` division elimination over every field
   (plus the origin-only `CommDivCircuit` → `VSBR` `O(log d)`-depth bridge over `ℚ`);
2. **Non-commutative hierarchy:** strict inclusions `NCFormula ⊊ NCDivFormula ⊊ NCDivCircuit`
   with explicit `7n + 1`-gate `recPalCircuit` vs. `2^{n-1}` `NCDivFormula` lower bound;
3. **Exponential `NCDivFormula` lower bounds:** `2^{Ω(n)}` formula size lower bounds even WITH
   unrestricted divisions for `palPoly`, `ncPermPoly`, and `ncDetPoly`;
4. **Domain dichotomy (`commutator_inv_undefined_scalar_defined_matrix`):** `(x₀ x₁ - x₁ x₀)⁻¹`
   is undefined at *every* commutative scalar shift point `x : Fin 2 → F` yet IS defined on
   `2 × 2` matrices, pinpointing why commutative shift-point evaluation cannot capture general
   non-commutative rational functions. -/
theorem commutative_vs_noncommutative_division_dichotomy_atlas
    (F : Type) [Field F] [DecidableEq F] :
    -- (1) Commutative Strassen arbitrary-shift division elimination
    (∀ {n : Nat} (C : DivArithCircuit F n) (a : Fin n → F) (d : Nat),
      C.WellFormed = true → C.DefinedAtPoint a →
      let C' := strassenElimDivAt C a d
      C'.WellFormed = true ∧
      C'.size ≤ 3 * (d + 1) ^ 2 * C.size + d + 2 * n ∧
      ∀ f : MvPolynomial (Fin n) F, f.totalDegree ≤ d →
        C.evalFrac? = some (algebraMap (MvPolynomial (Fin n) F) _ f) →
        C'.toMvPoly = f) ∧
    -- (2) Non-commutative strict hierarchy: NCFormula ⊊ NCDivFormula ⊊ NCDivCircuit
    ((∀ {m : Nat} (P : NCFormula F m),
        (NCDivFormula.ofNCFormula P).invHeight = 0 ∧
        ∀ {S : Type} [Ring S] [Algebra F S] (x : Fin m → S),
          NCDivFormula.EvalInAlg (NCDivFormula.ofNCFormula P) x
            (evalNCPolyAlg x P.evalFormal)) ∧
      (∀ D : Nat, NCDivFormula.EvalInAlg (invOneSubFormula F) TruncNCSeries.var
        (invOneSubSeries F D)) ∧
      (∀ n : Nat,
        (recPalCircuit F n).WellFormed = true ∧
        (recPalCircuit F n).isDivFree = true ∧
        (recPalCircuit F n).numGates = 7 * n + 1 ∧
        (∀ D : Nat, 2 * n ≤ D → ∀ (φ : NCDivFormula F (2 * n))
          (b : Fin (2 * n) → F) (v₀ : F),
          NCDivFormula.EvalInAlg φ b v₀ →
          NCDivFormula.EvalInAlg φ
            (fun i => algebraMap F (TruncNCSeries F (2 * n) D) (b i) + TruncNCSeries.var i)
            (evalNCPolyAlg
              (fun i => algebraMap F (TruncNCSeries F (2 * n) D) (b i) + TruncNCSeries.var i)
              (recPalPoly F n)) →
          2 ^ n ≤ 2 * φ.size))) ∧
    -- (3) Exponential NCDivFormula lower bounds for palPoly, ncPermPoly, and ncDetPoly
    ((∀ (n D : Nat), 2 * n ≤ D → ∀ (φ : NCDivFormula F 2) (b : Fin 2 → F) (v₀ : F),
        NCDivFormula.EvalInAlg φ b v₀ →
        NCDivFormula.EvalInAlg φ
          (fun i => algebraMap F (TruncNCSeries F 2 D) (b i) + TruncNCSeries.var i)
          (evalNCPolyAlg
            (fun i => algebraMap F (TruncNCSeries F 2 D) (b i) + TruncNCSeries.var i)
            (palPoly F n)) →
        2 ^ n ≤ 2 * φ.size) ∧
      (∀ (m D : Nat), 2 * m ≤ D → ∀ (φ : NCDivFormula F ((2 * m) * (2 * m)))
        (b : Fin ((2 * m) * (2 * m)) → F) (v₀ : F),
        NCDivFormula.EvalInAlg φ b v₀ →
        NCDivFormula.EvalInAlg φ
          (fun i => algebraMap F (TruncNCSeries F ((2 * m) * (2 * m)) D) (b i) +
            TruncNCSeries.var i)
          (evalNCPolyAlg
            (fun i => algebraMap F (TruncNCSeries F ((2 * m) * (2 * m)) D) (b i) +
              TruncNCSeries.var i)
            (ncPermPoly F (2 * m))) →
        2 ^ m ≤ 2 * φ.size) ∧
      (∀ (m D : Nat), 2 * m ≤ D → ∀ (φ : NCDivFormula F ((2 * m) * (2 * m)))
        (b : Fin ((2 * m) * (2 * m)) → F) (v₀ : F),
        NCDivFormula.EvalInAlg φ b v₀ →
        NCDivFormula.EvalInAlg φ
          (fun i => algebraMap F (TruncNCSeries F ((2 * m) * (2 * m)) D) (b i) +
            TruncNCSeries.var i)
          (evalNCPolyAlg
            (fun i => algebraMap F (TruncNCSeries F ((2 * m) * (2 * m)) D) (b i) +
              TruncNCSeries.var i)
            (ncDetPoly F (2 * m))) →
        2 ^ m ≤ 2 * φ.size)) ∧
    -- (4) Sharp scalar-vs-matrix domain dichotomy on (x_0 x_1 - x_1 x_0)^{-1}
    ((∀ x : Fin 2 → F, ¬ NCDivFormula.DefinedAtAlg (commutatorInvFormula F) x) ∧
      ∃ M : Fin 2 → Matrix (Fin 2) (Fin 2) F,
        NCDivFormula.DefinedAtAlg (commutatorInvFormula F) M) ∧
    -- (5) Rational Q bridge from origin-defined CommDivCircuit to O(log d)-depth VSBR
    (∀ {n : Nat} (C : CommDivCircuit ℚ n) (d : Nat), C.DefinedAtOrigin = true →
      (strassenElimDiv C d).toMvPoly.IsHomogeneous d →
      let C0 := strassenElimDiv C d
      let A := PNP.VSBRDepthReduction.algCircuitToArithDAG C0
      let H := PNP.VSBRDepthReduction.strassenHomogenizeAt A d d
      let D := PNP.VSBRBalancedCompilation.balancedHomogToArithDAG
        (PNP.VSBRMainTheorem.vsbrCompile H)
      D.WellFormed ∧
        PNP.VSBRDepthReduction.arithDAGMultDepth D ≤
          3 * PNP.VSBRDepthReduction.ceilLog2 d + 1 ∧
        D.toMvPoly = C0.toMvPoly) := by
  have hhw := hrubes_wigderson_noncomm_division_grand_atlas F
  refine ⟨fun C a d hWF hDef => ?_, hhw.1, hhw.2.1, ?_,
    fun C d hDef hhom => strassen_commDiv_to_vsbr_depth_reduction_bridge C d hDef hhom⟩
  · have hs := strassen_division_elimination_at_point C a d hWF hDef
    exact ⟨hs.1, hs.2.1, fun f hdeg hC => (hs.2.2.2 f hdeg hC).1⟩
  · exact ⟨hhw.2.2.2.2.1.2.1, ⟨_, hhw.2.2.2.2.1.2.2⟩⟩

/-! ## Section 6: Master Grand Atlas (`strassen_division_elimination_grand_atlas`) -/

/-- **Strassen (1973) Division Elimination & Homogenization Grand Atlas
(`strassen_division_elimination_grand_atlas`):**
Master five-pillar synthesis of Volker Strassen's *Vermeidung von Divisionen* (*Crelle* 1973):
1. **Homogenization & Restricted-Model Contrast:** unconditional `≤ (d + 1)^2 * C.size`
   homogenization vs. `2^{Ω(d)}` `Homog-ΣΠΣ` and `Ω(d(n-d))` `Homog-Formula` lower bounds;
2. **Truncated Power-Series Inversion Engine:** `CommRing (TruncSeries R n d)`, recursive
   `seriesInv` = truncated Neumann geometric series, exact `FractionRing` compatibility, and
   `≤ 3 * (d + 1)^2` homogeneous gate compilation;
3. **Full Commutative Division Elimination & Field Regimes:** pointwise, infinite-field, large
   finite-field, and reduced-witness finite-field elimination, sharp `𝔽₂` vs. `𝔽₃` obstruction,
   and explicit geometric-sum & shifted-cancellation applications;
4. **Dual Determinant Compilation:** Strassen's Gaussian-elimination → `O(n^5)` division-free
   determinant circuit paired with Berkowitz's `O(log² n)`-depth `VNC²` (`DET_{𝔽₂} ∈ NC²`)
   circuit, proving identical formal polynomial output `detPoly F n`;
5. **Commutative vs. Non-Commutative Division Dichotomy:** Strassen's `O(d² · s)` commutative
   elimination contrasted with Hrubeš–Wigderson's `NCFormula ⊊ NCDivFormula ⊊ NCDivCircuit`
   hierarchy, `2^{Ω(n)}` `NCDivFormula` lower bounds, and the commutator-inverse domain chasm. -/
theorem strassen_division_elimination_grand_atlas :
    -- Pillar I: Homogenization (constant 1) & restricted homogeneous lower bounds
    ((∀ {R : Type} [CommRing R] {n : Nat} (C : ArithCircuit R n) (d : Nat),
        C.WellFormed = true →
        let H := homogenizeArithCircuit d C
        H.WellFormed = true ∧ H.size ≤ (d + 1) ^ 2 * C.size ∧
        ∀ k : Fin (d + 1), H.evalOut k = homogComp k.val C.toMvPoly) ∧
      (∀ (F : Type) [Field F] {d : Nat}, 2 ≤ d →
        ∀ H : HomogSigmaPiSigma F (2 * d) d,
          H.eval = MvPolynomial.esymm (Fin (2 * d)) F d →
          2 ^ (d / 2) ≤ 2 * H.size ∧ 2 ^ (d / 2 - 1) ≤ H.size)) ∧
    -- Pillar II: Truncated power-series inversion = Neumann geometric series & O(d^2) compilation
    ((∀ {F : Type} [Field F] {n d : Nat} {c : F} {v : TruncSeries F n d},
        v.comp 0 = MvPolynomial.C c → c ≠ 0 →
        v * seriesInv d c v = 1 ∧
        seriesInv d c v =
          truncC d c⁻¹ * ∑ m ∈ Finset.range (d + 1), (1 - truncC d c⁻¹ * v) ^ m) ∧
      (∀ {F : Type} [Field F] {n d : Nat} {p q f : MvPolynomial (Fin n) F},
        q.coeff 0 ≠ 0 → p = q * f → f.totalDegree ≤ d →
        sumTrunc (truncFracPair d p q) = f)) ∧
    -- Pillar III: Full division elimination (pointwise, infinite, finite) & sharp F_2 obstruction
    ((∀ {F : Type} [Field F] [DecidableEq F] {n : Nat}
          (C : DivArithCircuit F n) (a : Fin n → F) (d : Nat),
        C.WellFormed = true → C.DefinedAtPoint a →
        let C' := strassenElimDivAt C a d
        C'.WellFormed = true ∧
        C'.size ≤ 3 * (d + 1) ^ 2 * C.size + d + 2 * n ∧
        ∀ f : MvPolynomial (Fin n) F, f.totalDegree ≤ d →
          C.evalFrac? = some (algebraMap (MvPolynomial (Fin n) F) _ f) →
          C'.toMvPoly = f) ∧
      (∀ {F : Type} [Field F] [Infinite F] [DecidableEq F] {n : Nat}
          (C : DivArithCircuit F n) (d : Nat) (f : MvPolynomial (Fin n) F),
        C.WellFormed = true → f.totalDegree ≤ d →
        C.evalFrac? = some (algebraMap (MvPolynomial (Fin n) F) _ f) →
        ∃ C' : ArithCircuit F n, C'.WellFormed = true ∧
          C'.size ≤ 3 * (d + 1) ^ 2 * C.size + d + 2 * n ∧ C'.toMvPoly = f) ∧
      (∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : Nat}
          (C : DivArithCircuit F n) (d : Nat) (f : MvPolynomial (Fin n) F),
        C.WellFormed = true → f.totalDegree ≤ d →
        C.evalFrac? = some (algebraMap (MvPolynomial (Fin n) F) _ f) →
        (C.canonDenomList.map MvPolynomial.totalDegree).sum < Fintype.card F →
        ∃ C' : ArithCircuit F n, C'.WellFormed = true ∧
          C'.size ≤ 3 * (d + 1) ^ 2 * C.size + d + 2 * n ∧ C'.toMvPoly = f) ∧
      ((∀ a : Fin 1 → ZMod 2, ¬ (quadObstructionCircuit (ZMod 2)).DefinedAtPoint a) ∧
        (quadObstructionCircuit (ZMod 3)).DefinedAtPoint (fun _ => (1 : ZMod 3)))) ∧
    -- Pillar IV: Dual determinant compilation (Strassen O(n^5) & Berkowitz VNC^2 / NC^2)
    ((∀ (F : Type) [Field F] [DecidableEq F] (n : Nat),
        (strassenDetDivFreeCircuit F n).WellFormed = true ∧
        (strassenDetDivFreeCircuit F n).size ≤
          3 * (n + 1) ^ 2 * (n ^ 3 + n ^ 2 + 1) + n + 2 * (n * n) ∧
        (strassenDetDivFreeCircuit F n).toMvPoly =
          PNP.MultilinearFormulaAndLogProdCore.detPoly F n ∧
        (strassenDetDivFreeCircuit F n).toMvPoly = (berkowitzDetCirc F n).toMvPoly) ∧
      (∀ (R : Type) [CommRing R],
        InVNC2 R (PNP.MultilinearCircuitVsFormulaAtlas.detFamily R)) ∧
      InBoolNC2 (fun n => n * n) detF2Bool) ∧
    -- Pillar V: Commutative vs. non-commutative division dichotomy
    (∀ (F : Type) [Field F] [DecidableEq F],
      (∀ x : Fin 2 → F, ¬ NCDivFormula.DefinedAtAlg (commutatorInvFormula F) x) ∧
      (∃ M : Fin 2 → Matrix (Fin 2) (Fin 2) F,
        NCDivFormula.DefinedAtAlg (commutatorInvFormula F) M) ∧
      (∀ (m D : Nat), 2 * m ≤ D → ∀ (φ : NCDivFormula F ((2 * m) * (2 * m)))
        (b : Fin ((2 * m) * (2 * m)) → F) (v₀ : F),
        NCDivFormula.EvalInAlg φ b v₀ →
        NCDivFormula.EvalInAlg φ
          (fun i => algebraMap F (TruncNCSeries F ((2 * m) * (2 * m)) D) (b i) +
            TruncNCSeries.var i)
          (evalNCPolyAlg
            (fun i => algebraMap F (TruncNCSeries F ((2 * m) * (2 * m)) D) (b i) +
              TruncNCSeries.var i)
            (ncDetPoly F (2 * m))) →
        2 ^ m ≤ 2 * φ.size)) := by
  have p1 := strassen_homogenization_vs_restricted_models_atlas
  have p2 := strassen_truncated_series_engine_atlas
  have p3 := strassen_division_elimination_field_regime_atlas
  have p4 := determinant_strassen_vs_berkowitz_atlas
  refine ⟨⟨fun C d hWF => by
        have h := p1.1.1 C d hWF
        exact ⟨h.1, h.2.1, h.2.2.2⟩,
      p1.2.2.2.1⟩,
    ⟨fun hv0 hc => by
        have h := p2.2.1.1 hv0 hc
        exact ⟨h.1, h.2.2⟩,
      fun hq heq hdeg => (p2.2.2.1.1 hq heq hdeg).2⟩,
    ⟨fun C a d hWF hDef => by
        have h := p3.1.1 C a d hWF hDef
        exact ⟨h.1, h.2.1, fun f hdeg hC => (h.2.2.2 f hdeg hC).1⟩,
      p3.2.1.1, p3.2.1.2.1, ⟨p3.2.2.1.1.2.2.2.2.2, p3.2.2.1.2.2.1⟩⟩,
    ⟨fun F _ _ n => by
        have h := p4.1 F n
        exact ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩,
      fun R _ => (p4.2.1 R).1, p4.2.2⟩,
    fun F _ _ => by
      have p5 := commutative_vs_noncommutative_division_dichotomy_atlas F
      exact ⟨p5.2.2.2.1.1, p5.2.2.2.1.2, p5.2.2.1.2.2⟩⟩

end PNP.DivisionEliminationStrassenAtlas
