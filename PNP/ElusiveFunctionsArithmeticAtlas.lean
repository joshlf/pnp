/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ElusivePolynomialMapsCore
import PNP.RazElusiveExistenceAndDepthReduction
import PNP.RazElusiveToCircuitLowerBounds
import PNP.AlgebraicGradientAndSuperlinearAtlas
import PNP.PartialDerivativeDepth3BarrierAtlas
import PNP.ShiftedPartialDerivativesAtlas
import PNP.VSBRDepthReductionCore

/-!
# Atlas: Elusive Functions and Arithmetic Circuit Lower Bounds

This capstone module collects the results on Ran Raz's elusive polynomial maps (*Elusive
Functions and Lower Bounds for Arithmetic Circuits*, Theory of Computing 6(7):135–177, 2010) proved
in

* `PNP.ElusivePolynomialMapsCore` (definitions, closure properties, cut lemmas),
* `PNP.RazElusiveExistenceAndDepthReduction` (existence and explicit constructions), and
* `PNP.RazElusiveToCircuitLowerBounds` (lower bounds and the Baur–Strassen lift),

and places them next to the published algebraic-complexity atlases they connect to:

* `PNP.AlgebraicGradientAndSuperlinearAtlas` (Baur–Strassen gradients, Strassen's degree bound,
  Morgenstern's bound, and the `VP`/`VNP` chasm interfaces),
* `PNP.PartialDerivativeDepth3BarrierAtlas` (Nisan–Wigderson partial-derivative lower bounds for
  homogeneous depth-3 circuits),
* `PNP.ShiftedPartialDerivativesAtlas` (shifted partial derivatives), and
* `PNP.VSBRDepthReductionCore` (Strassen homogenization for the depth-reduction pipeline).

Bridges proved here:

* `algCircuit_selector_reduction`, `arithDAG_selector_reduction`: the Baur–Strassen lift of
  `PNP.RazElusiveToCircuitLowerBounds` applies verbatim to the circuit models
  `IdealProofSystem.AlgCircuit` and `AlgebraicNaturalProofsCore.ArithDAG` used by the published
  atlases, so an `(s, 1)`-elusive `f` forces every such circuit for `P_f = ∑_j z_j · f_j` to have
  more than `s / 5` gates.
* `raz_elusive_existence_suite`, `raz_elusive_lower_bound_suite`: the unconditional statements.
* `elusive_functions_arithmetic_atlas`: the grand conjunction.

The step from explicit elusive maps to super-polynomial lower bounds for general circuits (and to
`VP ≠ VNP`) is recorded only conditionally (`CutHypothesis` in
`PNP.RazElusiveToCircuitLowerBounds`); explicit low-degree `(s, 2)`-elusive maps with large `s`
are not constructed.
-/

namespace PNP.ElusiveFunctionsArithmeticAtlas

open MvPolynomial
open PNP.BaurStrassenReverseGradientCore
open PNP.ElusivePolynomialMapsCore
open PNP.RazElusiveExistenceAndDepthReduction
open PNP.RazElusiveToCircuitLowerBounds

/-! ## Section 1: Bridges to the published circuit models -/

/-- **Selector reduction for `IdealProofSystem.AlgCircuit` (`algCircuit_selector_reduction`).** A
well-formed algebraic circuit with `L` gates computing `P_f = ∑_j z_j · f_j(x)` yields a well-formed
multi-output circuit with at most `5 · L` gates computing `f_1, …, f_m`; hence if `f` is
`(s, 1)`-elusive then `s < 5 · L`. -/
theorem algCircuit_selector_reduction {F : Type} [Field F] {n m s : ℕ} (f : PolyMap F n m)
    (C : PNP.IdealProofSystem.AlgCircuit F (n + m)) (hWF : C.WellFormed = true)
    (hP : C.toMvPoly = selectorPoly f) :
    (∃ G : MultiOutLinArithDAG F n m, G.WellFormed = true ∧ G.size ≤ 5 * C.numGates ∧
      ∀ j, G.toMvPolyVec j = f j) ∧
    (IsElusive f s 1 → s < 5 * C.numGates) := by
  have hWF' : (LinArithDAG.ofAlgCircuit C).WellFormed = true := by
    rw [LinArithDAG.ofAlgCircuit_wellFormed]
    exact hWF
  have hP' : (LinArithDAG.ofAlgCircuit C).toMvPoly = selectorPoly f := by
    rw [LinArithDAG.ofAlgCircuit_toMvPoly]
    exact hP
  have hsize := LinArithDAG.ofAlgCircuit_size C
  refine ⟨?_, fun he => ?_⟩
  · obtain ⟨G, hG, hGs, -, hGf⟩ := baur_strassen_multi_output_reduction f _ hWF' hP'
    exact ⟨G, hG, hsize ▸ hGs, hGf⟩
  · have h := elusive_map_to_single_poly he _ hWF' hP'
    rwa [hsize] at h

/-- **Selector reduction for `ArithDAG` (`arithDAG_selector_reduction`).** The same statement for
the `AlgebraicNaturalProofsCore.ArithDAG` model used by the depth-reduction modules. -/
theorem arithDAG_selector_reduction {F : Type} [Field F] {n m s : ℕ} (f : PolyMap F n m)
    (C : PNP.AlgebraicNaturalProofsCore.ArithDAG F (n + m)) (hWF : C.WellFormed)
    (hP : C.toMvPoly = selectorPoly f) :
    (∃ G : MultiOutLinArithDAG F n m, G.WellFormed = true ∧ G.size ≤ 5 * C.size ∧
      ∀ j, G.toMvPolyVec j = f j) ∧
    (IsElusive f s 1 → s < 5 * C.size) := by
  have hWF' : (LinArithDAG.ofArithDAG C).WellFormed = true :=
    (LinArithDAG.ofArithDAG_wellFormed C).mpr hWF
  have hP' : (LinArithDAG.ofArithDAG C).toMvPoly = selectorPoly f := by
    rw [LinArithDAG.ofArithDAG_toMvPoly]
    exact hP
  have hsize := LinArithDAG.ofArithDAG_size C
  refine ⟨?_, fun he => ?_⟩
  · obtain ⟨G, hG, hGs, -, hGf⟩ := baur_strassen_multi_output_reduction f _ hWF' hP'
    exact ⟨G, hG, hsize ▸ hGs, hGf⟩
  · have h := elusive_map_to_single_poly he _ hWF' hP'
    rwa [hsize] at h

/-! ## Section 2: Suites -/

/-- **Existence suite (`raz_elusive_existence_suite`).**
1. Over every infinite field, for all `s < m` and all `r`, the Kronecker curve is
   `(s, r)`-elusive.
2. Over every infinite field, the moment curve `(t, …, t^m)` is `(s, 1)`-elusive for `s < m`.
3. Over every infinite field, `(t, …, t^{r+1})` is `(1, r)`-elusive.
4. Over every field, `(1, t, …, t^{m'})` is not `(m', 1)`-elusive.
5. Over every finite field, for `s < n ≤ m` some degree-1 map `F^n → F^m` is `(s, r)`-elusive for
   all `r`. -/
theorem raz_elusive_existence_suite :
    (∀ (F : Type) [Field F] [Infinite F] {m s : ℕ} (r : ℕ), s < m →
      IsElusive (kroneckerMap (F := F) m ((m * r + 1) ^ s)) s r) ∧
    (∀ (F : Type) [Field F] [Infinite F] {m s : ℕ}, s < m →
      IsElusive (momentCurve (F := F) m) s 1) ∧
    (∀ (F : Type) [Field F] [Infinite F] (r : ℕ), IsElusive (momentCurve (F := F) (r + 1)) 1 r) ∧
    (∀ (F : Type) [Field F] (m' : ℕ), ¬ IsElusive (momentCurveWithOne (F := F) m') m' 1) ∧
    (∀ (F : Type) [Field F] [Fintype F] {n m s : ℕ}, s < n → n ≤ m →
      ∃ f : PolyMap F n m, PolyMap.DegLE f 1 ∧ ∀ r, IsElusive f s r) :=
  ⟨fun _ _ _ _ _ r hs => kronecker_elusive r hs,
    fun _ _ _ _ _ hs => momentCurve_elusive hs,
    fun _ _ _ r => univariate_elusive_deg_gt_r r,
    fun _ _ m' => momentCurve_with_constant_not_elusive m',
    fun _ _ _ _ _ _ hs hnm => exists_elusive_poly_map_finite hs hnm⟩

/-- **Lower-bound suite (`raz_elusive_lower_bound_suite`).** Over every field:
1. a top-sum (`ΣΠ`/`ΣΠΣ`/`ΣΠΣΠ`) circuit computing an `(s, 1)`-elusive map has top fan-in `> s`;
2. a layered circuit with layers of degree `≤ δ` and depth `≥ K` computing an
   `(s, δ ^ (K - 1))`-elusive map has size `≥ K * (s + 1)`;
3. a straight-line circuit computing an `(s, 1)`-elusive map has more than `s` gates;
4. a straight-line circuit computing `P_f` for `(s, 1)`-elusive `f` has more than `s / 5` gates;
5. an `(s, r)`-elusive map has no circuit with an `(s, r)`-cut;
6. a straight-line circuit with `n` inputs computing an `(s, 1)`-elusive map has `s < n + multCost`;
7. over an infinite field, computing `t, …, t^m` needs `m - 1` multiplications, and `m - 1`
   suffice. -/
theorem raz_elusive_lower_bound_suite :
    (∀ {F : Type} [Field F] {n m k s : ℕ} {f : PolyMap F n m} (Φ : TopSumCircuit F n m k),
      (∀ x, Φ.evalAt x = PolyMap.evalAt f x) → IsElusive f s 1 → s < k) ∧
    (∀ {F : Type} [Field F] {n m s δ K : ℕ} {f : PolyMap F n m} (C : LayeredCircuit F n m),
      C.LayerDegLE δ → 1 ≤ δ → (∀ x, C.evalAt x = PolyMap.evalAt f x) → K ≤ C.depth →
      IsElusive f s (δ ^ (K - 1)) → K * (s + 1) ≤ C.size) ∧
    (∀ {F : Type} [Field F] {n m s : ℕ} {f : PolyMap F n m} (G : MultiOutLinArithDAG F n m),
      G.WellFormed = true → (∀ j, G.toMvPolyVec j = f j) → IsElusive f s 1 → s < G.size) ∧
    (∀ {F : Type} [Field F] {n m s : ℕ} {f : PolyMap F n m}, IsElusive f s 1 →
      ∀ Cc : LinArithDAG F (n + m), Cc.WellFormed = true → Cc.toMvPoly = selectorPoly f →
        s < 5 * Cc.size) ∧
    (∀ {F : Type} [Field F] {n m s r : ℕ} {f : PolyMap F n m}, IsElusive f s r →
      ¬ HasCut f s r) ∧
    (∀ {F : Type} [Field F] {n m s : ℕ} {f : PolyMap F n m} (G : MultiOutLinArithDAG F n m),
      (∀ j, G.toMvPolyVec j = f j) → IsElusive f s 1 → s < n + G.multCost) ∧
    ((∀ {F : Type} [Field F] [Infinite F] {m : ℕ} (G : MultiOutLinArithDAG F 1 m),
        (∀ j, G.toMvPolyVec j = momentCurve (F := F) m j) → m - 1 ≤ G.multCost) ∧
      (∀ {F : Type} [Field F] (m : ℕ), (powCircuit (F := F) m).multCost = m ∧
        ∀ j, (powCircuit (F := F) m).toMvPolyVec j = momentCurve (F := F) (m + 1) j)) :=
  ⟨fun Φ hf he => topSum_fanin_gt Φ hf he,
    fun C hC hδ hf hK he => layered_size_lb C hC hδ hf hK he,
    fun G hG hf he => (circuit_image_parametrized_by_deg_one G hG hf).2 he,
    fun he Cc hWF hP => elusive_map_to_single_poly he Cc hWF hP,
    fun he => not_hasCut_of_elusive he,
    fun G hf he => (circuit_mult_cut G hf).2 he,
    fun G hf => momentCurve_multCost_lb G hf,
    fun m => powCircuit_spec m⟩

/-! ## Section 3: The grand atlas -/

/-- **Grand atlas (`elusive_functions_arithmetic_atlas`).** The conjunction of
`raz_elusive_existence_suite`, `raz_elusive_lower_bound_suite`, the two selector bridges, and the
capstone statements of the published atlases on algebraic gradients
(`algebraic_gradient_superlinear_landscape_atlas`), Nisan–Wigderson depth-3 partial derivatives
(`nisan_wigderson_depth3_partial_derivative_grand_atlas`), shifted partial derivatives
(`shifted_partial_derivatives_grand_atlas`), and Strassen homogenization
(`strassen_homogenization`). -/
theorem elusive_functions_arithmetic_atlas :
    type_of% raz_elusive_existence_suite ∧
    type_of% raz_elusive_lower_bound_suite ∧
    type_of% @algCircuit_selector_reduction ∧
    type_of% @arithDAG_selector_reduction ∧
    type_of% PNP.AlgebraicGradientAndSuperlinearAtlas.algebraic_gradient_superlinear_landscape_atlas ∧
    type_of% PNP.PartialDerivativeDepth3BarrierAtlas.nisan_wigderson_depth3_partial_derivative_grand_atlas ∧
    type_of% PNP.ShiftedPartialDerivativesAtlas.shifted_partial_derivatives_grand_atlas ∧
    type_of% @PNP.VSBRDepthReduction.strassen_homogenization :=
  ⟨raz_elusive_existence_suite, raz_elusive_lower_bound_suite, @algCircuit_selector_reduction,
    @arithDAG_selector_reduction,
    PNP.AlgebraicGradientAndSuperlinearAtlas.algebraic_gradient_superlinear_landscape_atlas,
    PNP.PartialDerivativeDepth3BarrierAtlas.nisan_wigderson_depth3_partial_derivative_grand_atlas,
    PNP.ShiftedPartialDerivativesAtlas.shifted_partial_derivatives_grand_atlas,
    @PNP.VSBRDepthReduction.strassen_homogenization⟩

end PNP.ElusiveFunctionsArithmeticAtlas
