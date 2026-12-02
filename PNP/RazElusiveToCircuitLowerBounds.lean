/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ElusivePolynomialMapsCore
import PNP.RazElusiveExistenceAndDepthReduction
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Variables

/-!
# From Elusive Maps to Arithmetic Circuit Lower Bounds

This module derives circuit lower bounds from elusive polynomial maps, following the program of
Ran Raz, *Elusive Functions and Lower Bounds for Arithmetic Circuits*, Theory of Computing
6(7):135–177, 2010. The elusiveness notions and cut lemmas come from
`PNP.ElusivePolynomialMapsCore`; explicit elusive maps come from
`PNP.RazElusiveExistenceAndDepthReduction`.

## Constant-depth circuits

* `SigmaPiSigma`: multi-output depth-3 circuits `Σ ∘ Π ∘ Σ` (affine output gates over `k` products
  of affine forms) and `SigmaPi`: depth-2 circuits (affine output gates over `k` monomials).
* `elusive_implies_depth3_lb`, `elusive_implies_depth2_lb`: an `(s, 1)`-elusive map needs more
  than `s` product gates in either model.
* `elusive_implies_circuit_lb`: an `(s, 1)`-elusive map needs more than `s` gates in any
  straight-line circuit, and an `(s, δ ^ (K - 1))`-elusive map needs size `≥ K * (s + 1)` in any
  layered circuit with layers of degree `≤ δ` and depth `≥ K`.

## From many outputs to one polynomial: the Baur–Strassen lift

Raz turns a polynomial map `f : F^n → F^m` into the single polynomial
`P_f(x, z) = ∑_j z_j · f_j(x)` in `n + m` variables (`selectorPoly`). Since `∂P_f/∂z_j = f_j`
(`pderiv_selectorPoly`), the reverse-mode gradient theorem of Baur and Strassen
(`PNP.BaurStrassenReverseGradientCore.baur_strassen_reverse_gradient`) converts any circuit of size
`S` for `P_f` into a multi-output circuit of size `≤ 5 · S` computing all of `f_1, …, f_m`, after
setting the `z`-inputs to zero (`baur_strassen_multi_output_reduction`).

Consequences:

* `elusive_map_to_single_poly`: if `f` is `(s, 1)`-elusive then every circuit for `P_f` has more
  than `s / 5` gates. Instantiated with the moment curve (`momentCurve_selector_lb`): every circuit
  for `∑_{j<m} z_j t^{j+1}` over an infinite field has more than `(m - 1) / 5` gates.
* `elusive_selector_multCost_lb`: if `f : F^n → F^m` is `(s, 1)`-elusive then every circuit for `P_f`
  has `s < n + 3 · multCost`; for the moment curve, `momentCurve_selector_multCost_lb`.
* `explicit_elusive_implies_superpoly_circuit_lb`: if `f` is `(s, r)`-elusive, no circuit computing
  `f` can be cut at `s` wires with a top part of syntactic degree `≤ r`; therefore, under the
  explicitly stated hypothesis `CutHypothesis` that all circuits of size `≤ L` for `f` have such a
  cut, every circuit for `P_f` has more than `L / 5` gates.

## What is not proved here

Raz's reduction of super-polynomial circuit lower bounds (and of `VP ≠ VNP`) to explicit elusive
maps uses a universal-circuit argument showing that small circuits for low-degree polynomials
always have `(s, r)`-cuts with `s` polynomial in the size and small `r`. That argument is **not**
formalized: it appears here only as the hypothesis `CutHypothesis`. Likewise, explicit
`(s, 2)`-elusive maps with `s` super-linear in `n` and polynomial degree remain open; the explicit
maps of `PNP.RazElusiveExistenceAndDepthReduction` either have huge degree or tiny `s`.
-/

namespace PNP.RazElusiveToCircuitLowerBounds

open MvPolynomial
open scoped BigOperators
open PNP.BaurStrassenReverseGradientCore
open PNP.ElusivePolynomialMapsCore
open PNP.ElusivePolynomialMapsCore.PolyMap
open PNP.RazElusiveExistenceAndDepthReduction

variable {F : Type} [Field F]

/-! ## Section 1: Depth-2 and depth-3 circuits -/

/-- A multi-output depth-3 `ΣΠΣ` circuit: `k` product gates, each multiplying `D` affine forms
`lin i t`, followed by affine output gates. -/
structure SigmaPiSigma (F : Type) [Field F] (n m k D : ℕ) where
  -- The affine forms feeding product gate `i`.
  lin : Fin k → Fin D → MvPolynomial (Fin n) F
  -- Every inner form is affine.
  lin_deg : ∀ i t, (lin i t).totalDegree ≤ 1
  -- Coefficient of product gate `i` in output `j`.
  coef : Fin m → Fin k → F
  -- Constant term of output `j`.
  bias : Fin m → F

/-- A `ΣΠΣ` circuit is a top-sum circuit whose sub-polynomials are products of affine forms. -/
noncomputable def SigmaPiSigma.toTopSum {n m k D : ℕ} (Φ : SigmaPiSigma F n m k D) :
    TopSumCircuit F n m k where
  sub := fun i => ∏ t, Φ.lin i t
  coef := Φ.coef
  bias := Φ.bias

/-- A multi-output depth-2 `ΣΠ` circuit: affine output gates over `k` monomials. -/
structure SigmaPi (F : Type) [Field F] (n m k : ℕ) where
  -- Exponent vector of monomial gate `i`.
  mono : Fin k → (Fin n →₀ ℕ)
  -- Coefficient of monomial `i` in output `j`.
  coef : Fin m → Fin k → F
  -- Constant term of output `j`.
  bias : Fin m → F

/-- A `ΣΠ` circuit is a top-sum circuit whose sub-polynomials are monomials. -/
noncomputable def SigmaPi.toTopSum {n m k : ℕ} (Φ : SigmaPi F n m k) : TopSumCircuit F n m k where
  sub := fun i => monomial (Φ.mono i) 1
  coef := Φ.coef
  bias := Φ.bias

/-- **Depth-3 lower bound (`elusive_implies_depth3_lb`).** A `ΣΠΣ` circuit computing an
`(s, 1)`-elusive map has more than `s` product gates. -/
theorem elusive_implies_depth3_lb {n m k D s : ℕ} {f : PolyMap F n m}
    (Φ : SigmaPiSigma F n m k D) (hf : ∀ x, Φ.toTopSum.evalAt x = f.evalAt x)
    (he : IsElusive f s 1) : s < k :=
  topSum_fanin_gt Φ.toTopSum hf he

/-- **Depth-2 lower bound (`elusive_implies_depth2_lb`).** A `ΣΠ` circuit computing an
`(s, 1)`-elusive map has more than `s` monomial gates. -/
theorem elusive_implies_depth2_lb {n m k s : ℕ} {f : PolyMap F n m} (Φ : SigmaPi F n m k)
    (hf : ∀ x, Φ.toTopSum.evalAt x = f.evalAt x) (he : IsElusive f s 1) : s < k :=
  topSum_fanin_gt Φ.toTopSum hf he

/-- **General circuit lower bounds from elusiveness (`elusive_implies_circuit_lb`).**
1. A well-formed straight-line circuit computing an `(s, 1)`-elusive map has more than `s` gates.
2. A layered circuit with layers of degree `≤ δ` (`δ ≥ 1`) and depth `≥ K` computing an
   `(s, δ ^ (K - 1))`-elusive map has size at least `K * (s + 1)`. -/
theorem elusive_implies_circuit_lb {n m s : ℕ} {f : PolyMap F n m} :
    (∀ G : MultiOutLinArithDAG F n m, G.WellFormed = true → (∀ j, G.toMvPolyVec j = f j) →
      IsElusive f s 1 → s < G.size) ∧
    (∀ (δ K : ℕ) (C : LayeredCircuit F n m), C.LayerDegLE δ → 1 ≤ δ →
      (∀ x, C.evalAt x = f.evalAt x) → K ≤ C.depth → IsElusive f s (δ ^ (K - 1)) →
      K * (s + 1) ≤ C.size) :=
  ⟨fun G hG hf => (circuit_image_parametrized_by_deg_one G hG hf).2,
    fun _ _ C hC hδ hf hK he => layered_size_lb C hC hδ hf hK he⟩

/-! ## Section 2: The selector polynomial and its partial derivatives -/

/-- Raz's single-polynomial encoding `P_f(x, z) = ∑_j z_j · f_j(x)` of a polynomial map `f`, in the
`n + m` variables `x_0, …, x_{n-1}, z_0, …, z_{m-1}`. -/
noncomputable def selectorPoly {n m : ℕ} (f : PolyMap F n m) : MvPolynomial (Fin (n + m)) F :=
  ∑ j, X (Fin.natAdd n j) * rename (Fin.castAdd m) (f j)

/-- A polynomial in the `x`-variables does not depend on any `z`-variable. -/
theorem pderiv_natAdd_rename_castAdd {n m : ℕ} (j : Fin m) (p : MvPolynomial (Fin n) F) :
    pderiv (Fin.natAdd n j) (rename (Fin.castAdd m) p) = 0 := by
  classical
  apply pderiv_eq_zero_of_notMem_vars
  intro hmem
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (vars_rename _ _ hmem)
  have h := congrArg Fin.val hi
  simp only [Fin.val_castAdd, Fin.val_natAdd] at h
  have := i.isLt
  omega

/-- **`∂P_f/∂z_j = f_j` (`pderiv_selectorPoly`).** -/
theorem pderiv_selectorPoly {n m : ℕ} (f : PolyMap F n m) (j : Fin m) :
    pderiv (Fin.natAdd n j) (selectorPoly f) = rename (Fin.castAdd m) (f j) := by
  classical
  unfold selectorPoly
  rw [map_sum]
  simp only [pderiv_mul, pderiv_natAdd_rename_castAdd, mul_zero, add_zero, pderiv_X]
  rw [Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'
    have hne : Fin.natAdd n j ≠ Fin.natAdd n j' := by
      intro h
      apply hj'
      have h' := congrArg Fin.val h
      simp only [Fin.val_natAdd] at h'
      exact Fin.ext (by omega)
    simp [Ne.symm hne]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-! ## Section 3: Setting the selector inputs to zero -/

/-- Replace each `z`-input gate (index `≥ n`) by the constant `0`, keeping `x`-inputs. -/
def zeroExtraGate {n m : ℕ} : LinArithGate F (n + m) → LinArithGate F n
  | .const c => .const c
  | .var i => if h : (i : ℕ) < n then .var ⟨i, h⟩ else .const 0
  | .add u v => .add u v
  | .sub u v => .sub u v
  | .smul c u => .smul c u
  | .mul u v => .mul u v

/-- Extend an input vector of length `n` by zeros to length `n + m`. -/
def zeroExtend {S : Type} [Zero S] {n m : ℕ} (x : Fin n → S) : Fin (n + m) → S :=
  fun i => if h : (i : ℕ) < n then x ⟨i, h⟩ else 0

private theorem evalStep_zeroExtraGate {S : Type} [Ring S] {n m : ℕ} (φ : F →+* S)
    (x : Fin n → S) (vals : List S) (g : LinArithGate F (n + m)) :
    (zeroExtraGate g).evalStep φ x vals = g.evalStep φ (zeroExtend x) vals := by
  cases g with
  | var i =>
      simp only [zeroExtraGate]
      split_ifs with h <;> simp [LinArithGate.evalStep, zeroExtend, h]
  | const c => rfl
  | add u v => rfl
  | sub u v => rfl
  | smul c u => rfl
  | mul u v => rfl

private theorem foldl_zeroExtra {S : Type} [Ring S] {n m : ℕ} (φ : F →+* S) (x : Fin n → S) :
    ∀ (gs : List (LinArithGate F (n + m))) (acc : List S),
      (gs.map zeroExtraGate).foldl (fun vals g => vals ++ [g.evalStep φ x vals]) acc =
        gs.foldl (fun vals g => vals ++ [g.evalStep φ (zeroExtend x) vals]) acc
  | [], _ => rfl
  | g :: gs, acc => by
      simp only [List.map_cons, List.foldl_cons, evalStep_zeroExtraGate]
      exact foldl_zeroExtra φ x gs _

private theorem valid_zeroExtraGate {n m : ℕ} (idx : ℕ) (g : LinArithGate F (n + m)) :
    (zeroExtraGate g).valid idx = g.valid idx := by
  cases g with
  | var i =>
      simp only [zeroExtraGate]
      split_ifs <;> rfl
  | const c => rfl
  | add u v => rfl
  | sub u v => rfl
  | smul c u => rfl
  | mul u v => rfl

private theorem linGatesValidFrom_zeroExtra {n m : ℕ} :
    ∀ (gs : List (LinArithGate F (n + m))) (idx : ℕ),
      linGatesValidFrom idx (gs.map zeroExtraGate) = linGatesValidFrom idx gs
  | [], _ => rfl
  | g :: gs, idx => by
      simp only [List.map_cons, linGatesValidFrom, valid_zeroExtraGate,
        linGatesValidFrom_zeroExtra gs (idx + 1)]

private theorem countMulGates_zeroExtra {n m : ℕ} :
    ∀ gs : List (LinArithGate F (n + m)), countMulGates (gs.map zeroExtraGate) = countMulGates gs
  | [] => rfl
  | g :: gs => by
      have hw : (zeroExtraGate g).mulWeight = g.mulWeight := by
        cases g with
        | var i =>
            simp only [zeroExtraGate]
            split_ifs <;> rfl
        | const c => rfl
        | add u v => rfl
        | sub u v => rfl
        | smul c u => rfl
        | mul u v => rfl
      simp only [List.map_cons, countMulGates, hw, countMulGates_zeroExtra gs]

/-- Keep the `z_j`-partial-derivative outputs of an `(n + m)`-variable gradient circuit and set the
`z`-inputs to zero, giving an `n`-variable circuit with `m` outputs. -/
def restrictGrad {n m : ℕ} (G : MultiOutLinArithDAG F (n + m) (n + m + 1)) :
    MultiOutLinArithDAG F n m where
  gates := G.gates.map zeroExtraGate
  outputs := fun j => G.outputs (Fin.natAdd n j).succ

/-- Evaluating `restrictGrad G` is evaluating the selected outputs of `G` at the zero-extended
input. -/
theorem evalRingVec_restrictGrad {S : Type} [Ring S] {n m : ℕ}
    (G : MultiOutLinArithDAG F (n + m) (n + m + 1)) (φ : F →+* S) (x : Fin n → S) (j : Fin m) :
    (restrictGrad G).evalRingVec φ x j = G.evalRingVec φ (zeroExtend x) (Fin.natAdd n j).succ := by
  simp only [MultiOutLinArithDAG.evalRingVec, restrictGrad, evalLinWires]
  rw [foldl_zeroExtra]

/-! ## Section 4: The Baur–Strassen multi-output reduction -/

/-- **Baur–Strassen reduction from one polynomial to many outputs
(`baur_strassen_multi_output_reduction`).** If a well-formed straight-line circuit `Cc` of size
`S` computes `P_f = ∑_j z_j · f_j(x)`, then some well-formed multi-output circuit of size
`≤ 5 · S` with at most `3 · multCost(Cc)` non-scalar multiplications computes `f_1, …, f_m`. -/
theorem baur_strassen_multi_output_reduction {n m : ℕ} (f : PolyMap F n m)
    (Cc : LinArithDAG F (n + m)) (hWF : Cc.WellFormed = true)
    (hP : Cc.toMvPoly = selectorPoly f) :
    ∃ G : MultiOutLinArithDAG F n m, G.WellFormed = true ∧ G.size ≤ 5 * Cc.size ∧
      G.multCost ≤ 3 * Cc.multCost ∧ ∀ j, G.toMvPolyVec j = f j := by
  obtain ⟨hGWF, hGsize, hGmul, -, hGder, -⟩ := baur_strassen_reverse_gradient Cc hWF
  set G := gradCircuit Cc with hGdef
  refine ⟨restrictGrad G, ?_, ?_, ?_, fun j => ?_⟩
  · simp only [MultiOutLinArithDAG.WellFormed, Bool.and_eq_true, List.all_eq_true,
      List.mem_finRange, decide_eq_true_eq, true_implies] at hGWF ⊢
    refine ⟨?_, fun j => ?_⟩
    · simp only [restrictGrad]
      rw [linGatesValidFrom_zeroExtra]
      exact hGWF.1
    · simp only [restrictGrad, List.length_map]
      exact hGWF.2 _
  · simpa [MultiOutLinArithDAG.size, restrictGrad] using hGsize
  · simpa [MultiOutLinArithDAG.multCost, restrictGrad, countMulGates_zeroExtra] using hGmul
  · let ψ : MvPolynomial (Fin (n + m)) F →+* MvPolynomial (Fin n) F :=
      (aeval (zeroExtend (X : Fin n → MvPolynomial (Fin n) F))).toRingHom
    have hψC : ψ.comp (C : F →+* MvPolynomial (Fin (n + m)) F) = C := by
      ext c
      simp [ψ]
    have hψX : (ψ ∘ (X : Fin (n + m) → MvPolynomial (Fin (n + m)) F)) =
        zeroExtend (X : Fin n → MvPolynomial (Fin n) F) := by
      funext i
      simp [ψ]
    have h1 := MultiOutLinArithDAG.map_evalRingVec G ψ C X (Fin.natAdd n j).succ
    rw [hψC, hψX] at h1
    have h2 : G.toMvPolyVec (Fin.natAdd n j).succ = rename (Fin.castAdd m) (f j) := by
      rw [hGder, hP, pderiv_selectorPoly]
    have h3 : ψ (rename (Fin.castAdd m) (f j)) = f j := by
      have hcomp : (zeroExtend (X : Fin n → MvPolynomial (Fin n) F) : Fin (n + m) → _) ∘
          Fin.castAdd m = X := by
        funext i
        simp [zeroExtend]
      simp only [ψ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_rename, hcomp, aeval_X_left,
        AlgHom.coe_id, id_eq]
    unfold MultiOutLinArithDAG.toMvPolyVec
    rw [evalRingVec_restrictGrad, ← h1]
    exact (congrArg ψ h2).trans h3

/-- **Raz's single-polynomial lift (`elusive_map_to_single_poly`).** If `f` is `(s, 1)`-elusive,
then every well-formed straight-line circuit computing `P_f = ∑_j z_j · f_j(x)` has more than
`s / 5` gates (precisely, `s < 5 · size`). -/
theorem elusive_map_to_single_poly {n m s : ℕ} {f : PolyMap F n m} (he : IsElusive f s 1)
    (Cc : LinArithDAG F (n + m)) (hWF : Cc.WellFormed = true)
    (hP : Cc.toMvPoly = selectorPoly f) : s < 5 * Cc.size := by
  obtain ⟨G, hGWF, hGsize, -, hG⟩ := baur_strassen_multi_output_reduction f Cc hWF hP
  exact lt_of_lt_of_le ((circuit_image_parametrized_by_deg_one G hGWF hG).2 he) hGsize

/-- **An unconditional end-to-end instance (`momentCurve_selector_lb`).** Over an infinite field,
every well-formed straight-line circuit computing `∑_{j<m} z_j · t^{j+1}` (the selector polynomial
of the moment curve) has more than `(m - 1) / 5` gates. -/
theorem momentCurve_selector_lb [Infinite F] {m : ℕ} (hm : 0 < m) (Cc : LinArithDAG F (1 + m))
    (hWF : Cc.WellFormed = true) (hP : Cc.toMvPoly = selectorPoly (momentCurve (F := F) m)) :
    m - 1 < 5 * Cc.size :=
  elusive_map_to_single_poly (momentCurve_elusive (Nat.sub_lt hm Nat.one_pos)) Cc hWF hP

/-- **Multiplicative version of the single-polynomial lift (`elusive_selector_multCost_lb`).** If
`f : F^n → F^m` is `(s, 1)`-elusive, every straight-line circuit computing
`P_f = ∑_j z_j · f_j(x)` has `s < n + 3 · multCost`: the Baur–Strassen circuit for `f_1, …, f_m`
has at most `3 · multCost` non-scalar multiplications, and `circuit_mult_cut` applies to it. -/
theorem elusive_selector_multCost_lb {n m s : ℕ} {f : PolyMap F n m} (he : IsElusive f s 1)
    (Cc : LinArithDAG F (n + m)) (hWF : Cc.WellFormed = true)
    (hP : Cc.toMvPoly = selectorPoly f) : s < n + 3 * Cc.multCost := by
  obtain ⟨G, -, -, hGmul, hG⟩ := baur_strassen_multi_output_reduction f Cc hWF hP
  have h := (circuit_mult_cut G hG).2 he
  omega

/-- **Moment-curve instance (`momentCurve_selector_multCost_lb`).** Over an infinite field, every
straight-line circuit computing `∑_{j<m} z_j · t^{j+1}` uses more than `(m - 2) / 3` non-scalar
multiplications (precisely `m - 1 < 1 + 3 · multCost`). -/
theorem momentCurve_selector_multCost_lb [Infinite F] {m : ℕ} (hm : 0 < m)
    (Cc : LinArithDAG F (1 + m)) (hWF : Cc.WellFormed = true)
    (hP : Cc.toMvPoly = selectorPoly (momentCurve (F := F) m)) : m - 1 < 1 + 3 * Cc.multCost :=
  elusive_selector_multCost_lb (momentCurve_elusive (Nat.sub_lt hm Nat.one_pos)) Cc hWF hP

/-! ## Section 5: Cuts of higher degree and the conditional super-polynomial reduction -/

/-- `f` is computed by a circuit cut at `s` wires whose top part has syntactic degree `≤ r`. -/
def HasCut {n m : ℕ} (f : PolyMap F n m) (s r : ℕ) : Prop :=
  ∃ (T : MultiOutLinArithDAG F s m) (B : MultiOutLinArithDAG F n s), B.WellFormed = true ∧
    (∀ j, StraightLine.outDeg T j ≤ r) ∧ ∀ j, (StraightLine.compose T B).toMvPolyVec j = f j

/-- An `(s, r)`-elusive map has no circuit with an `(s, r)`-cut. -/
theorem not_hasCut_of_elusive {n m s r : ℕ} {f : PolyMap F n m} (he : IsElusive f s r) :
    ¬ HasCut f s r := by
  rintro ⟨T, B, hB, hT, hf⟩
  have h := (arithCircuit_eval_in_poly_image T B hB hT).2.2.2
  have hfeq : ((StraightLine.compose T B).toMvPolyVec : PolyMap F n m) = f := funext hf
  rw [hfeq] at h
  exact h he

/-- **Raz's universal-parametrization hypothesis, as an explicit assumption.** Every well-formed
circuit of size at most `L` computing `f` can be re-expressed with an `(s, r)`-cut. Raz proves
statements of this shape (with `s` polynomial in `L` and small `r`) via universal circuits; that
argument is not formalized here. -/
def CutHypothesis {n m : ℕ} (f : PolyMap F n m) (L s r : ℕ) : Prop :=
  ∀ G : MultiOutLinArithDAG F n m, G.WellFormed = true → G.size ≤ L →
    (∀ j, G.toMvPolyVec j = f j) → HasCut f s r

/-- **Conditional reduction (`explicit_elusive_implies_superpoly_circuit_lb`).** If `f` is
`(s, r)`-elusive, then (1) `f` has no circuit with an `(s, r)`-cut, and (2) under
`CutHypothesis f L s r`, every well-formed circuit for the single polynomial
`P_f = ∑_j z_j · f_j(x)` has more than `L / 5` gates. Choosing an explicit family of elusive maps for
which the hypothesis holds with super-polynomial `L` would give super-polynomial lower bounds for
an explicit polynomial; neither the hypothesis nor such a family is established here. -/
theorem explicit_elusive_implies_superpoly_circuit_lb {n m s r L : ℕ} {f : PolyMap F n m}
    (he : IsElusive f s r) :
    ¬ HasCut f s r ∧
    (CutHypothesis f L s r → ∀ Cc : LinArithDAG F (n + m), Cc.WellFormed = true →
      Cc.toMvPoly = selectorPoly f → L < 5 * Cc.size) := by
  refine ⟨not_hasCut_of_elusive he, fun hyp Cc hWF hP => ?_⟩
  obtain ⟨G, hGWF, hGsize, -, hG⟩ := baur_strassen_multi_output_reduction f Cc hWF hP
  by_contra hle
  exact not_hasCut_of_elusive he (hyp G hGWF (by omega) hG)

end PNP.RazElusiveToCircuitLowerBounds
