/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GrigorievKnapsackSoSLowerBound
import PNP.AtseriasHakoniemiSizeDegree
import PNP.SemanticVsSyntacticCuttingPlanes
import PNP.BitPigeonholeCPLowerBound
import PNP.AlekhnovichRazborovExpanderPC
import PNP.CliqueCardinalityLSPlusSeparation
import PNP.ChvatalGomoryRankBounds

/-!
# Knapsack `1`-Division Cutting Planes vs. Sum-of-Squares Incomparability (`CP ⋈_p SoS`)

This module establishes the sharp separation and unconditional mutual polynomial incomparability
between Cutting Planes (`CP`) and static Sum-of-Squares (`SoS`) / dynamic `LS₊` lift-and-project
proof systems:

## Main Results

1. **Constant-Line, `1`-Division Cutting Planes Refutation of Knapsack & Linear `LS₊` Round LB
   (`cp_knapsack_one_division_linear_refutation`, `knapsack_lsPlus_linear_round_lb`):**
   - Formalizes the integer linear-inequality system `knapsackPolySystem n k` encoding
     `2 · ∑_{i < n} x_i ≥ 2k + 1` and `-2 · ∑_{i < n} x_i ≥ -(2k + 1)`.
   - Constructs an explicit `5`-line `SyntacticCPLineqProof (knapsackPolySystem n k)` (`HasCGRefutation 1`)
     applying two Chvátal–Gomory division steps by `2` to derive `∑ x_i ≥ k + 1` and
     `-∑ x_i ≥ -k`, whose sum is `0 ≥ 1`.
   - Embeds `r`-round `LSPlusProof (polySystemToQMLAxioms P)` into degree-`(2r + 2)`
     `PolySoSRefutation P`, forcing `min (k + 1) (n - k) ≤ π.rounds + 1` (linear `n / 2 - 1`
     `LS₊` rounds at `k = n / 2`).

2. **Exponential `2 ^ Ω(n)` `SoS` Size Lower Bound on Knapsack via Atserias–Hakoniemi
   (`knapsack_sos_degree_to_monomial_size_lb`, `grigoriev_knapsack_sos_exp_size_lb`):**
   - Adapts the Atserias–Hakoniemi conditioning and heavy-monomial degree–size trade-off to
     `KnapsackSoSPseudoExp n D (k + 1 / 2)` and `PolySoSRefutation (knapsackPolySystem n k)`.
   - Combines this trade-off with `knapsackPE_is_pseudoExp` to prove an unconditional
     `2 ^ (n / C) ≤ π.monomialSize ≤ π.size` lower bound at `k = n / 2` (`C = 256`).

3. **Polynomial-Size `SoS` Refutation of Weak `BPHP_n^M` (`bphp_sos_poly_refutation`):**
   - Constructs an explicit `SoSProof (bphpCNF n n (2 ^ (2 * n) + 1))` of total size `≤ 2 ^ (13 * n)`
     (polynomial in `cnfSize (bphpCNF n n M) = O(M ^ 3)`) using `2n`-bit hole indicators
     `I(i, a_0, a_1)` and the algebraic identity `(1 - S_a)^2 - (S_a^2 - S_a) = 1 - S_a`.
   - Compiles any `SoSProof cnf` to `PolySoSRefutation (cnfToPolySystem cnf)` without increasing size.

4. **Unconditional Mutual Incomparability (`CP ⋈_p SoS`, `CP / CG ⋈ LS₊`):**
   - **`cp_cannot_p_simulate_sos`**: `¬ PSimulates cuttingPlanesSystem sosSystem` on `CNFProofSystem`
     via `bphpCNF n n (2 ^ (2 * n) + 1)`.
   - **`polyCP_incomparable_polySoS`**: `PolyPIncomparable polyCPSystem polySoSSystem` (`CP ⋈_p SoS`
     over `PolySystem n`), combining Knapsack (`5`-line `CP` vs. `2 ^ Ω(n)` `SoS`) with `BPHP_n^M`
     (`poly(M)` `SoS` vs. `2 ^ (2 ^ Ω(n))` `CP`).
   - **`cp_lsPlus_round_incomparable`**: mutual round separation between `CP`/`CG` (`1` round on
     Knapsack, `Θ(log n)` rounds on `Clique_n`) and `LS₊` (`n / 2 - 1` rounds on Knapsack, `1`
     round on `Clique_n`).

External Lean 4 prior art in related algebraic proof complexity includes
`cslib-community/cslib-frontier` (`Logics/Propositional/Algebraic/SumOfSquares/` and
`Logics/Propositional/Algebraic/SubsetSum.lean`) and `open-goat/pequalnp-proofs`
(`Defs/SearchSoS.lean`); this module builds on `PNP.KnapsackSymmetricPseudoExpCore`,
`PNP.GrigorievKnapsackSoSLowerBound`, `PNP.AtseriasHakoniemiSizeDegree`,
`PNP.SemanticVsSyntacticCuttingPlanes`, `PNP.BitPigeonholeCPLowerBound`,
`PNP.CliqueCardinalityLSPlusSeparation`, and `PNP.ChvatalGomoryRankBounds`.

## References

- Dima Grigoriev, *Complexity of Positivstellensatz proofs for the knapsack*,
  Comput. Complex. 10(2):139–154, 2001 (DOI 10.1007/s00037-001-8192-0).
- Dima Grigoriev, Edward A. Hirsch, and Dmitrii V. Pasechnik, *Complexity of semi-algebraic
  proofs*, Mosc. Math. J. 2(4):647–679, 2002.
- Albert Atserias and Tuomas Hakoniemi, *Size–degree trade-offs for sums-of-squares and
  Positivstellensatz*, SIAM J. Comput. 50(4):1143–1170, 2021.
- Pavel Hrubeš and Pavel Pudlák, *Random formulas, monotone circuits, and interpolation*,
  in Proc. 58th IEEE FOCS, pp. 121–131, 2017.
-/

set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.KnapsackCPVsSoSIncomparability

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.BussFregePHP (cnfSize cnfSize_le PSimulates)
open PNP.DAGResolutionWidthSize (dedupLits mem_dedupLits nodup_dedupLits)
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons intSum_append intSum_map
  intSum_congr intSum_add intSum_sub intSum_neg intSum_mul_left intSum_mul_right intSum_const
  intSum_comm)
open PNP.ChvatalGomoryRankCore hiding ratSum ratSum_nil ratSum_cons ratSum_append ratSum_map
  ratSum_congr ratSum_add ratSum_mul_left ratSum_mul_right ratSum_const ratSum_zero ratSum_comm
  ratSum_nonneg_of_forall
open PNP.ChvatalGomoryRankBounds
open PNP.SheraliAdamsCore
open PNP.SumOfSquaresCoreAndDuality
open PNP.AtseriasHakoniemiSizeDegree
open PNP.LovaszSchrijverPSDCore
open PNP.CliqueCardinalityLSPlusSeparation
open PNP.SemanticVsSyntacticCuttingPlanes
open PNP.BitPigeonholeCPLowerBound
open PNP.MonotoneUnsatCertificateCore
open PNP.AlekhnovichRazborovExpanderPC
open PNP.KnapsackSymmetricPseudoExpCore
open PNP.GrigorievKnapsackSoSLowerBound

/-! ## Section 1: `1`-Division `O(1)`-Line Cutting Planes Refutation & `LS₊` Round Lower Bound -/

/-- Divided lower Knapsack cut `∑_{i < n} x_i ≥ k + 1` obtained from `knapsackLowerIneq n k` by
Chvátal–Gomory division by `2`. -/
def knapsackHalfCutLower (n k : Nat) : CPLineq n :=
  ⟨fun _ => 1, (k : Int) + 1⟩

/-- Divided upper Knapsack cut `-∑_{i < n} x_i ≥ -k` obtained from `knapsackUpperIneq n k` by
Chvátal–Gomory division by `2`. -/
def knapsackHalfCutUpper (n k : Nat) : CPLineq n :=
  ⟨fun _ => -1, -(k : Int)⟩

/-- Dividing `knapsackLowerIneq n k` by `2` yields `knapsackHalfCutLower n k`. -/
theorem knapsackLowerIneq_div_two (n k : Nat) :
    (knapsackLowerIneq n k).div 2 = knapsackHalfCutLower n k := by
  dsimp only [knapsackLowerIneq, CPLineq.div, knapsackHalfCutLower]
  congr 1
  dsimp only [ceilDiv]
  have hdiv : -(((2 * (k : Int) + 1 : Int))) / ((2 : Nat) : Int) = -((k : Int) + 1) := by omega
  rw [hdiv]
  omega

/-- Dividing `knapsackUpperIneq n k` by `2` yields `knapsackHalfCutUpper n k`. -/
theorem knapsackUpperIneq_div_two (n k : Nat) :
    (knapsackUpperIneq n k).div 2 = knapsackHalfCutUpper n k := by
  dsimp only [knapsackUpperIneq, CPLineq.div, knapsackHalfCutUpper]
  congr 1
  dsimp only [ceilDiv]
  have hdiv : (-(-(2 * (k : Int) + 1))) / ((2 : Nat) : Int) = (k : Int) := by omega
  rw [hdiv]

/-- Adding the two halved Knapsack cuts gives the syntactic contradiction `0 ≥ 1`. -/
theorem knapsackHalfCuts_add_contra (n k : Nat) :
    ((knapsackHalfCutLower n k).add (knapsackHalfCutUpper n k)).isContradiction = true := by
  dsimp only [CPLineq.add, knapsackHalfCutLower, knapsackHalfCutUpper, CPLineq.isContradiction]
  refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr fun _ _ => ?_, decide_eq_true (by omega)⟩
  simp only [Int.add_right_neg, beq_self_eq_true]

/-- Explicit `5`-step, `1`-division Cutting Planes refutation (`SyntacticCPLineqProof`) of
`knapsackPolySystem n k`. -/
def knapsackCPProof (n k : Nat) : SyntacticCPLineqProof (knapsackPolySystem n k) where
  steps :=
    [ .axiomIneq (knapsackLowerIneq n k)
    , .div 2 0
    , .axiomIneq (knapsackUpperIneq n k)
    , .div 2 2
    , .add 1 3 ]
  valid := by
    simp only [cpLineqStepsValid, cpLineqRun, CPLineqStep.isValid, CPLineqStep.ineq]
    have hlow : knapsackLowerIneq n k ∈ knapsackPolySystem n k := by
      simp [knapsackPolySystem]
    have hupp : knapsackUpperIneq n k ∈ knapsackPolySystem n k := by
      simp [knapsackPolySystem]
    have hmod_low : ∀ v ∈ List.finRange n, (knapsackLowerIneq n k).coeffs v % (2 : Int) = 0 := by
      intro _ _; simp [knapsackLowerIneq]
    have hmod_upp : ∀ v ∈ List.finRange n, (knapsackUpperIneq n k).coeffs v % (2 : Int) = 0 := by
      intro _ _; simp [knapsackUpperIneq]
    simp [hlow, hupp, hmod_low, hmod_upp]
  nonempty := List.cons_ne_nil _ _
  last_contra := by
    have hrun : cpLineqRun ([] : List (CPLineq n))
        [ .axiomIneq (knapsackLowerIneq n k), .div 2 0
        , .axiomIneq (knapsackUpperIneq n k), .div 2 2, .add 1 3 ] =
        [ knapsackLowerIneq n k
        , knapsackHalfCutLower n k
        , knapsackUpperIneq n k
        , knapsackHalfCutUpper n k
        , (knapsackHalfCutLower n k).add (knapsackHalfCutUpper n k) ] := by
      simp [cpLineqRun, CPLineqStep.ineq, knapsackLowerIneq_div_two, knapsackUpperIneq_div_two]
    rw [hrun]
    simpa [List.getD] using knapsackHalfCuts_add_contra n k

/-- The explicit `SyntacticCPLineqProof` of `knapsackPolySystem n k` has exact size `5`. -/
theorem knapsackCPProof_size (n k : Nat) : (knapsackCPProof n k).size = 5 := rfl

/-- `knapsackPolySystem n k` is refuted in Chvátal–Gomory rank `1` (`HasCGRefutation 1`). -/
theorem knapsack_cg_rank_one_refutation (n k : Nat) :
    HasCGRefutation 1 (knapsackPolySystem n k) := by
  have hlow1 : CGClosure 1 (knapsackPolySystem n k) (knapsackHalfCutLower n k) := by
    rw [← knapsackLowerIneq_div_two n k]
    exact cgClosure_div 2 (by decide) (fun _ => by simp [knapsackLowerIneq])
      (cgClosure_mem_init 0 (by simp [knapsackPolySystem]))
  have hupp1 : CGClosure 1 (knapsackPolySystem n k) (knapsackHalfCutUpper n k) := by
    rw [← knapsackUpperIneq_div_two n k]
    exact cgClosure_div 2 (by decide) (fun _ => by simp [knapsackUpperIneq])
      (cgClosure_mem_init 0 (by simp [knapsackPolySystem]))
  exact ⟨(knapsackHalfCutLower n k).add (knapsackHalfCutUpper n k),
    cgClosure_add hlow1 hupp1, knapsackHalfCuts_add_contra n k⟩

private structure PolySoSRep {n : Nat} (P : PolySystem n) (d : Nat) (target : QMLPoly n) where
  sqTerms : List (SoSSquareTerm n)
  axTerms : List (PolySoSAxiomTerm n)
  ineqs_valid : ∀ t ∈ axTerms, t.ineq ∈ P
  sq_deg : ∀ t ∈ sqTerms, 2 * t.poly.maxDeg ≤ d
  ax_deg : ∀ t ∈ axTerms, 2 * t.mult.maxDeg + 1 ≤ d
  equiv : (polySoSCombPoly sqTerms axTerms).Equiv target

private theorem polySoSCombPoly_append_equiv {n : Nat}
    (s₁ s₂ : List (SoSSquareTerm n)) (a₁ a₂ : List (PolySoSAxiomTerm n)) :
    (polySoSCombPoly (s₁ ++ s₂) (a₁ ++ a₂)).Equiv
      ((polySoSCombPoly s₁ a₁).add (polySoSCombPoly s₂ a₂)) := by
  refine qmlPoly_equiv_of_evalQ_eq fun x => ?_
  have hsq : ∀ (xs ys : List (SoSSquareTerm n)),
      (sqTermsPoly (xs ++ ys)).evalQ x = (sqTermsPoly xs).evalQ x + (sqTermsPoly ys).evalQ x := by
    intro xs ys
    dsimp only [sqTermsPoly]
    induction xs with
    | nil => simp
    | cons t rest ih =>
        simp only [List.cons_append, List.foldr_cons, QMLPoly.evalQ_add, QMLPoly.evalQ_scale,
          QMLPoly.evalQ_mul] at ih ⊢
        rw [ih]
        ring
  have hax : ∀ (xs ys : List (PolySoSAxiomTerm n)),
      ((xs ++ ys).foldr
        (fun t acc => (((t.mult.mul t.mult).mul (cpLineqToQMLPoly t.ineq)).scale t.coeff).add acc)
        (QMLPoly.zero n)).evalQ x =
      (xs.foldr
        (fun t acc => (((t.mult.mul t.mult).mul (cpLineqToQMLPoly t.ineq)).scale t.coeff).add acc)
        (QMLPoly.zero n)).evalQ x +
      (ys.foldr
        (fun t acc => (((t.mult.mul t.mult).mul (cpLineqToQMLPoly t.ineq)).scale t.coeff).add acc)
        (QMLPoly.zero n)).evalQ x := by
    intro xs ys
    induction xs with
    | nil => simp
    | cons t rest ih =>
        simp only [List.cons_append, List.foldr_cons, QMLPoly.evalQ_add, QMLPoly.evalQ_scale,
          QMLPoly.evalQ_mul, ih]
        ring
  simp only [polySoSCombPoly, QMLPoly.evalQ_add]
  rw [hsq s₁ s₂, hax a₁ a₂]
  ring

private theorem polySoSCombPoly_scale_equiv {n : Nat} (c : ℚ) (hc : 0 ≤ c)
    (s : List (SoSSquareTerm n)) (a : List (PolySoSAxiomTerm n)) :
    (polySoSCombPoly
      (s.map (fun t : SoSSquareTerm n => (⟨c * t.coeff, mul_nonneg hc t.coeff_nonneg, t.poly⟩ : SoSSquareTerm n)))
      (a.map (fun t : PolySoSAxiomTerm n =>
        (⟨c * t.coeff, mul_nonneg hc t.coeff_nonneg, t.mult, t.ineq⟩ : PolySoSAxiomTerm n)))).Equiv
      ((polySoSCombPoly s a).scale c) := by
  refine qmlPoly_equiv_of_evalQ_eq fun x => ?_
  have hsq : ∀ ts : List (SoSSquareTerm n),
      (sqTermsPoly (ts.map (fun t : SoSSquareTerm n =>
        (⟨c * t.coeff, mul_nonneg hc t.coeff_nonneg, t.poly⟩ : SoSSquareTerm n)))).evalQ x =
      c * (sqTermsPoly ts).evalQ x := by
    intro ts
    dsimp only [sqTermsPoly]
    induction ts with
    | nil => simp
    | cons t rest ih =>
        simp only [List.map_cons, List.foldr_cons, QMLPoly.evalQ_add,
          QMLPoly.evalQ_scale, QMLPoly.evalQ_mul] at ih ⊢
        rw [ih]; ring
  have hax : ∀ ts : List (PolySoSAxiomTerm n),
      ((ts.map (fun t : PolySoSAxiomTerm n =>
        (⟨c * t.coeff, mul_nonneg hc t.coeff_nonneg, t.mult, t.ineq⟩ : PolySoSAxiomTerm n))).foldr
        (fun t acc => (((t.mult.mul t.mult).mul (cpLineqToQMLPoly t.ineq)).scale t.coeff).add acc)
        (QMLPoly.zero n)).evalQ x =
      c * (ts.foldr
        (fun t acc => (((t.mult.mul t.mult).mul (cpLineqToQMLPoly t.ineq)).scale t.coeff).add acc)
        (QMLPoly.zero n)).evalQ x := by
    intro ts
    induction ts with
    | nil => simp
    | cons t rest ih =>
        simp only [List.map_cons, List.foldr_cons, QMLPoly.evalQ_add, QMLPoly.evalQ_scale,
          QMLPoly.evalQ_mul, ih]
        ring
  simp only [polySoSCombPoly, QMLPoly.evalQ_add, QMLPoly.evalQ_scale]
  rw [hsq s, hax a]
  ring

private theorem polySoSCombPoly_liftLit_equiv {n : Nat} (l : Lit n)
    (s : List (SoSSquareTerm n)) (a : List (PolySoSAxiomTerm n)) :
    (polySoSCombPoly
      (s.map (fun t : SoSSquareTerm n => (⟨t.coeff, t.coeff_nonneg, (QMLPoly.ofLit l).mul t.poly⟩ : SoSSquareTerm n)))
      (a.map (fun t : PolySoSAxiomTerm n =>
        (⟨t.coeff, t.coeff_nonneg, (QMLPoly.ofLit l).mul t.mult, t.ineq⟩ : PolySoSAxiomTerm n)))).Equiv
      ((QMLPoly.ofLit l).mul (polySoSCombPoly s a)) := by
  refine qmlPoly_equiv_of_evalQ_eq fun x => ?_
  have hl2 : (QMLPoly.ofLit l).evalQ x * (QMLPoly.ofLit l).evalQ x = (QMLPoly.ofLit l).evalQ x := by
    rw [← QMLPoly.evalQ_mul]
    exact QMLPoly.evalQ_eq_of_equiv (QMLPoly.ofLit_mul_self_equiv l) x
  have hsq : ∀ ts : List (SoSSquareTerm n),
      (sqTermsPoly (ts.map (fun t : SoSSquareTerm n =>
        (⟨t.coeff, t.coeff_nonneg, (QMLPoly.ofLit l).mul t.poly⟩ : SoSSquareTerm n)))).evalQ x =
      (QMLPoly.ofLit l).evalQ x * (sqTermsPoly ts).evalQ x := by
    intro ts
    dsimp only [sqTermsPoly]
    induction ts with
    | nil => simp
    | cons t rest ih =>
        simp only [List.map_cons, List.foldr_cons, QMLPoly.evalQ_add,
          QMLPoly.evalQ_scale, QMLPoly.evalQ_mul] at ih ⊢
        rw [ih]
        calc
          t.coeff * ((QMLPoly.ofLit l).evalQ x * t.poly.evalQ x *
              ((QMLPoly.ofLit l).evalQ x * t.poly.evalQ x)) +
            (QMLPoly.ofLit l).evalQ x * (List.foldr _ (QMLPoly.zero n) rest).evalQ x
              = t.coeff * (((QMLPoly.ofLit l).evalQ x * (QMLPoly.ofLit l).evalQ x) *
                  (t.poly.evalQ x * t.poly.evalQ x)) +
                (QMLPoly.ofLit l).evalQ x * (List.foldr _ (QMLPoly.zero n) rest).evalQ x := by ring
          _ = t.coeff * ((QMLPoly.ofLit l).evalQ x * (t.poly.evalQ x * t.poly.evalQ x)) +
                (QMLPoly.ofLit l).evalQ x * (List.foldr _ (QMLPoly.zero n) rest).evalQ x := by rw [hl2]
          _ = (QMLPoly.ofLit l).evalQ x * (t.coeff * (t.poly.evalQ x * t.poly.evalQ x) +
                (List.foldr _ (QMLPoly.zero n) rest).evalQ x) := by ring
  have hax : ∀ ts : List (PolySoSAxiomTerm n),
      ((ts.map (fun t : PolySoSAxiomTerm n =>
        (⟨t.coeff, t.coeff_nonneg, (QMLPoly.ofLit l).mul t.mult, t.ineq⟩ : PolySoSAxiomTerm n))).foldr
        (fun t acc => (((t.mult.mul t.mult).mul (cpLineqToQMLPoly t.ineq)).scale t.coeff).add acc)
        (QMLPoly.zero n)).evalQ x =
      (QMLPoly.ofLit l).evalQ x * (ts.foldr
        (fun t acc => (((t.mult.mul t.mult).mul (cpLineqToQMLPoly t.ineq)).scale t.coeff).add acc)
        (QMLPoly.zero n)).evalQ x := by
    intro ts
    induction ts with
    | nil => simp
    | cons t rest ih =>
        simp only [List.map_cons, List.foldr_cons, QMLPoly.evalQ_add, QMLPoly.evalQ_scale,
          QMLPoly.evalQ_mul, ih]
        let tailAx := (rest.foldr
          (fun t acc => (((t.mult.mul t.mult).mul (cpLineqToQMLPoly t.ineq)).scale t.coeff).add acc)
          (QMLPoly.zero n)).evalQ x
        change t.coeff * ((QMLPoly.ofLit l).evalQ x * t.mult.evalQ x *
              ((QMLPoly.ofLit l).evalQ x * t.mult.evalQ x) *
              (cpLineqToQMLPoly t.ineq).evalQ x) +
            (QMLPoly.ofLit l).evalQ x * tailAx =
          (QMLPoly.ofLit l).evalQ x * (t.coeff *
              (t.mult.evalQ x * t.mult.evalQ x * (cpLineqToQMLPoly t.ineq).evalQ x) + tailAx)
        calc
          t.coeff * ((QMLPoly.ofLit l).evalQ x * t.mult.evalQ x *
              ((QMLPoly.ofLit l).evalQ x * t.mult.evalQ x) *
              (cpLineqToQMLPoly t.ineq).evalQ x) +
            (QMLPoly.ofLit l).evalQ x * tailAx
              = t.coeff * (((QMLPoly.ofLit l).evalQ x * (QMLPoly.ofLit l).evalQ x) *
                  (t.mult.evalQ x * t.mult.evalQ x * (cpLineqToQMLPoly t.ineq).evalQ x)) +
                (QMLPoly.ofLit l).evalQ x * tailAx := by ring
          _ = t.coeff * ((QMLPoly.ofLit l).evalQ x *
                  (t.mult.evalQ x * t.mult.evalQ x * (cpLineqToQMLPoly t.ineq).evalQ x)) +
                (QMLPoly.ofLit l).evalQ x * tailAx := by rw [hl2]
          _ = (QMLPoly.ofLit l).evalQ x * (t.coeff *
                  (t.mult.evalQ x * t.mult.evalQ x * (cpLineqToQMLPoly t.ineq).evalQ x) +
                tailAx) := by ring
  simp only [polySoSCombPoly, QMLPoly.evalQ_mul, QMLPoly.evalQ_add]
  rw [hsq s, hax a]
  ring

private theorem lsPlusSteps_to_polySoS_inv {n : Nat} (P : PolySystem n)
    (steps : List (LSPlusStep n)) :
    ∀ (prev : List (LSPlusLine n)),
      lsPlusStepsValid (polySystemToQMLAxioms P) prev steps = true →
      (∀ k < prev.length, Nonempty (PolySoSRep P (2 * (prev.getD k (.zero n)).round + 2)
        (prev.getD k (.zero n)).poly)) →
      ∀ k < (lsPlusRun prev steps).length,
        Nonempty (PolySoSRep P
          (2 * ((lsPlusRun prev steps).getD k (.zero n)).round + 2)
          ((lsPlusRun prev steps).getD k (.zero n)).poly) := by
  induction steps with
  | nil => intro prev _ hprev k hk; exact hprev k hk
  | cons s ss ih =>
      intro prev hv hprev
      simp only [lsPlusStepsValid, Bool.and_eq_true] at hv
      refine ih (prev ++ [s.evalLine prev]) hv.2 (fun k hk => ?_)
      rw [List.length_append, List.length_singleton] at hk
      by_cases hlt : k < prev.length
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
        exact hprev k hlt
      · have heq : k = prev.length := by omega
        subst heq
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        have hsv := hv.1
        cases s with
        | axiomPoly p =>
            simp only [LSPlusStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hsv
            obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hsv.1
            refine ⟨⟨[], [⟨1, zero_le_one, QMLPoly.one n, l⟩], ?_, ?_, ?_, ?_⟩⟩
            · intro t ht; rcases List.mem_singleton.mp ht with rfl; exact hl
            · intro _ h; cases h
            · intro t ht; rcases List.mem_singleton.mp ht with rfl
              simp [LSPlusStep.evalLine]
            · refine qmlPoly_equiv_of_evalQ_eq fun a => ?_
              simp [polySoSCombPoly, sqTermsPoly, LSPlusStep.evalLine]
        | axiomLit l =>
            refine ⟨⟨[⟨1, zero_le_one, QMLPoly.ofLit l⟩], [], ?_, ?_, ?_, ?_⟩⟩
            · intro _ h; cases h
            · intro t ht; rcases List.mem_singleton.mp ht with rfl
              have := QMLPoly.maxDeg_ofLit_le l
              simp [LSPlusStep.evalLine]; omega
            · intro _ h; cases h
            · refine qmlPoly_equiv_of_evalQ_eq fun a => ?_
              have hl : (QMLPoly.ofLit l).evalQ a * (QMLPoly.ofLit l).evalQ a =
                  (QMLPoly.ofLit l).evalQ a := by
                rw [← QMLPoly.evalQ_mul]
                exact QMLPoly.evalQ_eq_of_equiv (QMLPoly.ofLit_mul_self_equiv l) a
              simp [polySoSCombPoly, sqTermsPoly, LSPlusStep.evalLine, hl]
        | axiomOne =>
            refine ⟨⟨[⟨1, zero_le_one, QMLPoly.one n⟩], [], ?_, ?_, ?_, ?_⟩⟩
            · intro _ h; cases h
            · intro t ht; rcases List.mem_singleton.mp ht with rfl
              simp [LSPlusStep.evalLine]
            · intro _ h; cases h
            · refine qmlPoly_equiv_of_evalQ_eq fun _ => ?_
              simp [polySoSCombPoly, sqTermsPoly, LSPlusStep.evalLine]
        | add a b =>
            simp only [LSPlusStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hsv
            obtain ⟨ra⟩ := hprev a hsv.1
            obtain ⟨rb⟩ := hprev b hsv.2
            refine ⟨⟨ra.sqTerms ++ rb.sqTerms, ra.axTerms ++ rb.axTerms, ?_, ?_, ?_, ?_⟩⟩
            · intro t ht; rcases List.mem_append.mp ht with h | h
              · exact ra.ineqs_valid t h
              · exact rb.ineqs_valid t h
            · intro t ht; rcases List.mem_append.mp ht with h | h
              · exact le_trans (ra.sq_deg t h) (by simp [LSPlusStep.evalLine])
              · exact le_trans (rb.sq_deg t h) (by simp [LSPlusStep.evalLine])
            · intro t ht; rcases List.mem_append.mp ht with h | h
              · exact le_trans (ra.ax_deg t h) (by simp [LSPlusStep.evalLine])
              · exact le_trans (rb.ax_deg t h) (by simp [LSPlusStep.evalLine])
            · exact (polySoSCombPoly_append_equiv _ _ _ _).trans
                ((QMLPoly.equiv_add ra.equiv rb.equiv).trans (QMLPoly.compress_equiv _).symm)
        | scale c a =>
            simp only [LSPlusStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hsv
            obtain ⟨ra⟩ := hprev a hsv.1
            refine ⟨⟨ra.sqTerms.map (fun t => ⟨c * t.coeff, mul_nonneg hsv.2 t.coeff_nonneg, t.poly⟩),
              ra.axTerms.map (fun t => ⟨c * t.coeff, mul_nonneg hsv.2 t.coeff_nonneg, t.mult, t.ineq⟩),
              ?_, ?_, ?_, ?_⟩⟩
            · intro t ht; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht; exact ra.ineqs_valid x hx
            · intro t ht; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht; exact ra.sq_deg x hx
            · intro t ht; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht; exact ra.ax_deg x hx
            · exact (polySoSCombPoly_scale_equiv c hsv.2 _ _).trans
                ((QMLPoly.equiv_scale c ra.equiv).trans (QMLPoly.compress_equiv _).symm)
        | liftLit l a =>
            simp only [LSPlusStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hsv
            obtain ⟨ra⟩ := hprev a hsv.1
            refine ⟨⟨ra.sqTerms.map (fun t => ⟨t.coeff, t.coeff_nonneg, (QMLPoly.ofLit l).mul t.poly⟩),
              ra.axTerms.map (fun t => ⟨t.coeff, t.coeff_nonneg, (QMLPoly.ofLit l).mul t.mult, t.ineq⟩),
              ?_, ?_, ?_, ?_⟩⟩
            · intro t ht; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht; exact ra.ineqs_valid x hx
            · intro t ht; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
              have h1 := QMLPoly.maxDeg_mul_le (QMLPoly.ofLit l) x.poly
              have h2 := QMLPoly.maxDeg_ofLit_le l
              have h3 := ra.sq_deg x hx
              dsimp only [LSPlusStep.evalLine]
              omega
            · intro t ht; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
              have h1 := QMLPoly.maxDeg_mul_le (QMLPoly.ofLit l) x.mult
              have h2 := QMLPoly.maxDeg_ofLit_le l
              have h3 := ra.ax_deg x hx
              dsimp only [LSPlusStep.evalLine]
              omega
            · exact (polySoSCombPoly_liftLit_equiv l _ _).trans
                ((QMLPoly.equiv_mul (QMLPoly.Equiv.refl _) ra.equiv).trans
                  (QMLPoly.compress_equiv _).symm)
        | sqCut c q =>
            simp only [LSPlusStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hsv
            exact ⟨⟨[⟨c, hsv.1, q⟩], [], (fun _ h => nomatch h),
              (fun t ht => by
                rcases List.mem_singleton.mp ht with rfl
                simp only [LSPlusStep.evalLine]
                have := hsv.2
                omega),
              (fun _ h => nomatch h),
              qmlPoly_equiv_of_evalQ_eq fun a => by
                simp [polySoSCombPoly, sqTermsPoly, LSPlusStep.evalLine,
                  QMLPoly.evalQ_eq_of_equiv (QMLPoly.compress_equiv _)]⟩⟩
        | projectLinear a =>
            simp only [LSPlusStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hsv
            obtain ⟨ra⟩ := hprev a hsv.1
            exact ⟨⟨ra.sqTerms, ra.axTerms, ra.ineqs_valid, ra.sq_deg, ra.ax_deg,
              ra.equiv.trans (QMLPoly.compress_equiv _).symm⟩⟩

/-- Compile any `r`-round `LSPlusProof (polySystemToQMLAxioms P)` into a static
`PolySoSRefutation P` of degree at most `2 * r + 2`. -/
noncomputable def lsPlusPolyToSoS {n : Nat} {P : PolySystem n}
    (π : LSPlusProof (polySystemToQMLAxioms P)) : PolySoSRefutation P :=
  let hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  let hlt : π.steps.length - 1 < (lsPlusRun [] π.steps).length := by
    rw [lsPlusRun_length, List.length_nil, Nat.zero_add]
    exact Nat.sub_lt hpos Nat.one_pos
  let rep := Classical.choice (lsPlusSteps_to_polySoS_inv P π.steps [] π.valid
    (fun _ h => False.elim (Nat.not_lt_zero _ h)) (π.steps.length - 1) hlt)
  let cInv : ℚ := 1 / π.denom
  have hcInv : 0 ≤ cInv := div_nonneg zero_le_one (le_of_lt π.denom_pos)
  { sqTerms := rep.sqTerms.map (fun t => ⟨cInv * t.coeff, mul_nonneg hcInv t.coeff_nonneg, t.poly⟩)
    axTerms := rep.axTerms.map (fun t => ⟨cInv * t.coeff, mul_nonneg hcInv t.coeff_nonneg, t.mult, t.ineq⟩)
    ineqs_valid := fun t ht => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
      exact rep.ineqs_valid x hx
    refutes := by
      have href := (QMLPoly.equivBool_eq_true_iff _ _).mp π.last_refutes
      refine (polySoSCombPoly_scale_equiv cInv hcInv _ _).trans ?_
      refine (QMLPoly.equiv_scale cInv (rep.equiv.trans href)).trans ?_
      intro m
      have hden_ne : π.denom ≠ 0 := ne_of_gt π.denom_pos
      simp only [QMLPoly.coeff_scale, QMLPoly.coeff_const]
      by_cases hm : m = Monomial.one n
      · subst hm; simp [cInv, hden_ne]
      · have hm' : Monomial.one n ≠ m := fun e => hm e.symm
        simp [hm, hm'] }

/-- Degree of `lsPlusPolyToSoS π` is at most `2 * π.rounds + 2`. -/
theorem lsPlusPolyToSoS_degree_le {n : Nat} {P : PolySystem n}
    (π : LSPlusProof (polySystemToQMLAxioms P)) :
    (lsPlusPolyToSoS π).degree ≤ 2 * π.rounds + 2 := by
  dsimp only [lsPlusPolyToSoS, PolySoSRefutation.degree, polySoSDegree]
  set hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  set hlt : π.steps.length - 1 < (lsPlusRun [] π.steps).length := by
    rw [lsPlusRun_length, List.length_nil, Nat.zero_add]
    exact Nat.sub_lt hpos Nat.one_pos
  set rep := Classical.choice (lsPlusSteps_to_polySoS_inv P π.steps [] π.valid
    (fun _ h => False.elim (Nat.not_lt_zero _ h)) (π.steps.length - 1) hlt)
  refine max_le ?_ ?_
  · rw [sqTermsDegree_le_iff]
    intro t ht
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
    have hdx := rep.sq_deg x hx
    dsimp only [LSPlusProof.rounds]
    omega
  · have hfold : ∀ (ts : List (PolySoSAxiomTerm n)) (init : Nat),
        init ≤ 2 * π.rounds + 2 →
        (∀ t ∈ ts, 2 * t.mult.maxDeg + 1 ≤ 2 * π.rounds + 2) →
        ts.foldl (fun d t => max d (2 * t.mult.maxDeg + 1)) init ≤ 2 * π.rounds + 2 := by
      intro ts
      induction ts with
      | nil => intro init hi _; exact hi
      | cons t rest ih =>
          intro init hi hts
          simp only [List.foldl_cons]
          exact ih (max init (2 * t.mult.maxDeg + 1))
            (max_le hi (hts t List.mem_cons_self))
            (fun y hy => hts y (List.mem_cons_of_mem _ hy))
    refine hfold _ 0 (Nat.zero_le _) ?_
    intro t ht
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
    have hdx := rep.ax_deg x hx
    dsimp only [LSPlusProof.rounds]
    omega

/-- **Linear `Ω(n)`-Round `LS₊` Lower Bound on Knapsack (`knapsack_lsPlus_linear_round_lb`):**
For every `0 ≤ k < n`, every dynamic `LS₊` refutation of `knapsackPolySystem n k` requires
`2 * min (k + 1) (n - k) ≤ 2 * π.rounds + 2` (and hence `n ≤ 2 * π.rounds + 2`, i.e.,
`n / 2 - 1 ≤ π.rounds` at `k = n / 2`). -/
theorem knapsack_lsPlus_linear_round_lb {n k : Nat} (hk : k < n)
    (π : LSPlusProof (polySystemToQMLAxioms (knapsackPolySystem n k))) :
    2 * min (k + 1) (n - k) ≤ 2 * π.rounds + 2 :=
  le_trans (grigoriev_knapsack_poly_sos_degree_lb hk (lsPlusPolyToSoS π))
    (lsPlusPolyToSoS_degree_le π)

/-- **Combined Knapsack `1`-Division `CP` Upper Bound vs. `LS₊` Linear Round LB
(`cp_knapsack_one_division_linear_refutation`):**
1. Cutting Planes refutes `knapsackPolySystem n k` in `5` lines (`knapsackCPProof`) and
   Chvátal–Gomory rank `1` (`HasCGRefutation 1`).
2. Every `LSPlusProof` on `knapsackPolySystem n (n / 2)` (`1 ≤ n`) requires `n ≤ 2 * π.rounds + 2`
   (at least `n / 2 - 1` `LS₊` rounds). -/
theorem cp_knapsack_one_division_linear_refutation (n k : Nat) :
    ((knapsackCPProof n k).size = 5 ∧ HasCGRefutation 1 (knapsackPolySystem n k)) ∧
    (1 ≤ n → ∀ π : LSPlusProof (polySystemToQMLAxioms (knapsackPolySystem n (n / 2))),
      n ≤ 2 * π.rounds + 2) := by
  refine ⟨⟨rfl, knapsack_cg_rank_one_refutation n k⟩, fun hn π => ?_⟩
  have hk : n / 2 < n := Nat.div_lt_self hn (by decide)
  have h1 := knapsack_lsPlus_linear_round_lb hk π
  have h2 : n ≤ 2 * min (n / 2 + 1) (n - n / 2) := by omega
  omega

/-! ## Section 2: Atserias–Hakoniemi Conditioning & Exponential `2 ^ Ω(n)` Knapsack `SoS` Size LB -/

private theorem qmlPoly_cons_equiv {n : Nat} (mc : Monomial n × ℚ)
    (rest : List (Monomial n × ℚ)) :
    (⟨mc :: rest⟩ : QMLPoly n).Equiv (((QMLPoly.ofMono mc.1 1).scale mc.2).add ⟨rest⟩) := by
  intro m'
  rw [QMLPoly.coeff_add, QMLPoly.coeff_scale, QMLPoly.coeff_ofMono]
  unfold QMLPoly.coeff
  rw [PNP.SheraliAdamsCore.ratSum_cons]
  by_cases hm : mc.1 = m'
  · subst hm; simp [QMLPoly.coeff]
  · simp [QMLPoly.coeff, hm, Ne.symm hm]

private theorem knapsackPseudo_zero_idem_annihilates {n D : Nat} {b : ℚ}
    (E : KnapsackSoSPseudoExp n D b) (y : QMLPoly n) (hy_deg : y.maxDeg ≤ 1)
    (hy_idem : (y.mul y).Equiv y) (hy0 : E.eval y = 0) :
    ∀ p : QMLPoly n, p.maxDeg + 1 ≤ 2 * (D / 2) → E.eval (y.mul p) = 0 := by
  have hmono : ∀ k : Nat, ∀ m : Monomial n, m.deg = k → k + 1 ≤ 2 * (D / 2) →
      E.eval (y.mul (QMLPoly.ofMono m 1)) = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro m hdeg hkbound
      by_cases hk0 : k = 0
      · subst hk0
        have hm1 : m = Monomial.one n := by
          apply Monomial.ext_mem
          intro v
          have hnil : m.vars = [] := List.eq_nil_of_length_eq_zero hdeg
          simp [Monomial.one, hnil]
        subst hm1
        have heq : (y.mul (QMLPoly.ofMono (Monomial.one n) 1)).Equiv y := by
          refine (QMLPoly.equiv_mul (QMLPoly.Equiv.refl y) ?_).trans (QMLPoly.mul_one_equiv y)
          intro m'; simp [QMLPoly.ofMono, QMLPoly.one]
        rw [E.eval_eq_of_equiv heq, hy0]
      · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
        let j := k / 2
        have hjlt : j < k := Nat.div_lt_self hkpos (by decide)
        let vs₁ := m.vars.take j
        let vs₂ := m.vars.drop j
        have hs₁ : IsMonoSorted vs₁ = true := by
          have htake : ∀ {xs : List (Fin n)} (r : Nat), IsMonoSorted xs = true →
              IsMonoSorted (xs.take r) = true := by
            intro xs
            induction xs with
            | nil => intro r _; simp [IsMonoSorted]
            | cons a rest ihx =>
                intro r hs
                cases r with
                | zero => simp [IsMonoSorted]
                | succ r' =>
                    cases rest with
                    | nil => simp [IsMonoSorted]
                    | cons b rest' =>
                        cases r' with
                        | zero => simp [IsMonoSorted]
                        | succ r'' =>
                            simp only [List.take_succ_cons, IsMonoSorted, Bool.and_eq_true,
                              decide_eq_true_eq] at hs ⊢
                            exact ⟨hs.1, ihx (r'' + 1) hs.2⟩
          exact htake j m.sorted
        have hs₂ : IsMonoSorted vs₂ = true := by
          have hdrop : ∀ {xs : List (Fin n)} (r : Nat), IsMonoSorted xs = true →
              IsMonoSorted (xs.drop r) = true := by
            intro xs
            induction xs with
            | nil => intro r _; simp [IsMonoSorted]
            | cons a rest ihx =>
                intro r hs
                cases r with
                | zero => simpa using hs
                | succ r' =>
                    cases rest with
                    | nil => simp [IsMonoSorted]
                    | cons b rest' =>
                        simp only [List.drop_succ_cons]
                        simp only [IsMonoSorted, Bool.and_eq_true, decide_eq_true_eq] at hs
                        exact ihx r' hs.2
          exact hdrop j m.sorted
        let m₁ : Monomial n := ⟨vs₁, hs₁⟩
        let m₂ : Monomial n := ⟨vs₂, hs₂⟩
        have hm_split : (QMLPoly.ofMono m 1).Equiv
            ((QMLPoly.ofMono m₁ 1).mul (QMLPoly.ofMono m₂ 1)) := by
          refine qmlPoly_equiv_of_evalQ_eq fun a => ?_
          rw [QMLPoly.evalQ_mul]
          have hofm : ∀ x : Monomial n, (QMLPoly.ofMono x 1).evalQ a = monoEvalQ x a := by
            intro x; simp [QMLPoly.ofMono, QMLPoly.evalQ, ratSum]
          rw [hofm m, hofm m₁, hofm m₂]
          simp only [monoEvalQ, Monomial.eval]
          have hcon : m.vars = vs₁ ++ vs₂ := (List.take_append_drop j m.vars).symm
          have hbool : (vs₁ ++ vs₂).all a = (vs₁.all a && vs₂.all a) := by
            induction vs₁ with
            | nil => simp
            | cons x xs ihx => simp [List.all_cons, ihx, Bool.and_assoc]
          change (if m.vars.all a then (1 : ℚ) else 0) =
            (if vs₁.all a then (1 : ℚ) else 0) * (if vs₂.all a then (1 : ℚ) else 0)
          rw [hcon, hbool]
          cases vs₁.all a <;> cases vs₂.all a <;> simp
        have hlen₁ : m₁.deg = j := by
          dsimp only [m₁, Monomial.deg, vs₁]
          rw [List.length_take]
          have : j ≤ m.vars.length := by rw [show m.vars.length = k from hdeg]; omega
          omega
        have hlen₂ : m₂.deg = k - j := by
          dsimp only [m₂, Monomial.deg, vs₂]
          rw [List.length_drop, show m.vars.length = k from hdeg]
        have hm2_deg : 2 * (QMLPoly.ofMono m₂ 1).maxDeg ≤ D := by
          have hm2 : (QMLPoly.ofMono m₂ 1).maxDeg ≤ m₂.deg := QMLPoly.maxDeg_ofMono_le m₂ 1
          have hd2 : 2 * (D / 2) ≤ D := Nat.mul_div_le D 2
          omega
        have hym1_deg : 2 * (y.mul (QMLPoly.ofMono m₁ 1)).maxDeg ≤ D := by
          have hmul := QMLPoly.maxDeg_mul_le y (QMLPoly.ofMono m₁ 1)
          have hm1 : (QMLPoly.ofMono m₁ 1).maxDeg ≤ m₁.deg := QMLPoly.maxDeg_ofMono_le m₁ 1
          have hd2 : 2 * (D / 2) ≤ D := Nat.mul_div_le D 2
          omega
        have hcs := knapsackPseudo_cauchy_schwarz E (y.mul (QMLPoly.ofMono m₁ 1))
          (QMLPoly.ofMono m₂ 1) hym1_deg hm2_deg
        have hm1_lt : m₁.deg < k := by rw [hlen₁]; omega
        have hm1_bound : m₁.deg + 1 ≤ 2 * (D / 2) := by omega
        have hy1_0 : E.eval ((y.mul (QMLPoly.ofMono m₁ 1)).mul (y.mul (QMLPoly.ofMono m₁ 1))) = 0 := by
          have hidem1 : ((y.mul (QMLPoly.ofMono m₁ 1)).mul (y.mul (QMLPoly.ofMono m₁ 1))).Equiv
              (y.mul (QMLPoly.ofMono m₁ 1)) := by
            refine qmlPoly_equiv_of_evalQ_eq fun a => ?_
            have hya : (y.mul y).evalQ a = y.evalQ a := QMLPoly.evalQ_eq_of_equiv hy_idem a
            simp only [QMLPoly.evalQ_mul] at hya ⊢
            have hm1a : (QMLPoly.ofMono m₁ 1).evalQ a * (QMLPoly.ofMono m₁ 1).evalQ a =
                (QMLPoly.ofMono m₁ 1).evalQ a := by
              simp [QMLPoly.ofMono, QMLPoly.evalQ, PNP.SheraliAdamsCore.ratSum, monoEvalQ]
            calc
              (y.evalQ a * (QMLPoly.ofMono m₁ 1).evalQ a) *
                  (y.evalQ a * (QMLPoly.ofMono m₁ 1).evalQ a)
                  = (y.evalQ a * y.evalQ a) *
                      ((QMLPoly.ofMono m₁ 1).evalQ a * (QMLPoly.ofMono m₁ 1).evalQ a) := by ring
              _ = y.evalQ a * (QMLPoly.ofMono m₁ 1).evalQ a := by rw [hya, hm1a]
          rw [E.eval_eq_of_equiv hidem1]
          exact ih m₁.deg hm1_lt m₁ rfl hm1_bound
        rw [hy1_0, zero_mul] at hcs
        have heq_target : (y.mul (QMLPoly.ofMono m 1)).Equiv
            ((y.mul (QMLPoly.ofMono m₁ 1)).mul (QMLPoly.ofMono m₂ 1)) := by
          refine (QMLPoly.equiv_mul (QMLPoly.Equiv.refl y) hm_split).trans ?_
          exact (QMLPoly.mul_assoc_equiv y (QMLPoly.ofMono m₁ 1) (QMLPoly.ofMono m₂ 1)).symm
        rw [E.eval_eq_of_equiv heq_target]
        nlinarith
  intro p hp
  have hp_terms : ∀ ts : List (Monomial n × ℚ),
      (∀ mc ∈ ts, mc.2 ≠ 0 → mc.1.deg + 1 ≤ 2 * (D / 2)) →
      E.eval (y.mul ⟨ts⟩) = 0 := by
    intro ts hts
    induction ts with
    | nil =>
        have hz : (y.mul ⟨[]⟩).Equiv (QMLPoly.zero n) := by
          intro m; simp [QMLPoly.coeff_mul, PNP.SheraliAdamsCore.ratSum]
          exact ratSum_zero_of_all fun _ _ => rfl
        rw [E.eval_eq_of_equiv hz]
        rfl
    | cons mc rest ih =>
        have hhead : (y.mul ⟨mc :: rest⟩).Equiv
            (((y.mul (QMLPoly.ofMono mc.1 1)).scale mc.2).add (y.mul ⟨rest⟩)) := by
          intro m
          rw [QMLPoly.equiv_mul (QMLPoly.Equiv.refl y) (qmlPoly_cons_equiv mc rest) m,
            QMLPoly.mul_add_equiv _ _ _ m, QMLPoly.coeff_add,
            QMLPoly.mul_scale_equiv mc.2 y (QMLPoly.ofMono mc.1 1) m,
            QMLPoly.coeff_add]
        rw [E.eval_eq_of_equiv hhead]
        dsimp only [KnapsackSoSPseudoExp.eval]
        rw [evalLinearQ_add, evalLinearQ_scale]
        have h1 : mc.2 * E.eval (y.mul (QMLPoly.ofMono mc.1 1)) = 0 := by
          by_cases hc : mc.2 = 0
          · rw [hc, zero_mul]
          · rw [hmono mc.1.deg mc.1 rfl (hts mc List.mem_cons_self hc), mul_zero]
        have h2 : E.eval (y.mul ⟨rest⟩) = 0 := ih (fun x hx hnz => hts x (List.mem_cons_of_mem _ hx) hnz)
        change mc.2 * E.eval (y.mul (QMLPoly.ofMono mc.1 1)) + E.eval (y.mul ⟨rest⟩) = 0
        rw [h1, h2, add_zero]
  exact hp_terms p.terms (fun mc hmc hnz =>
    Nat.le_trans (Nat.succ_le_succ ((QMLPoly.maxDeg_le_iff p p.maxDeg).mp (le_refl _) mc hmc hnz)) hp)

private theorem knapsackPseudo_eval_mul_terms {n D : Nat} {b : ℚ}
    (E : KnapsackSoSPseudoExp n D b) (y p : QMLPoly n) :
    evalLinearQ (fun m => E.eval (y.mul (QMLPoly.ofMono m 1)) / E.eval y) p =
      E.eval (y.mul p) / E.eval y := by
  cases p with
  | mk ts =>
      induction ts with
      | nil =>
          have hz : (y.mul ⟨[]⟩).Equiv (QMLPoly.zero n) := by
            intro m; simp [QMLPoly.coeff_mul, PNP.SheraliAdamsCore.ratSum]
            exact ratSum_zero_of_all fun _ _ => rfl
          rw [E.eval_eq_of_equiv hz]
          change evalLinearQ (fun m => E.eval (y.mul (QMLPoly.ofMono m 1)) / E.eval y) (QMLPoly.zero n) =
            E.eval (QMLPoly.zero n) / E.eval y
          dsimp only [KnapsackSoSPseudoExp.eval]
          rw [evalLinearQ_zero, evalLinearQ_zero, zero_div]
      | cons mc rest ih =>
          have h1 : (y.mul ⟨mc :: rest⟩).Equiv
              (((y.mul (QMLPoly.ofMono mc.1 1)).scale mc.2).add (y.mul ⟨rest⟩)) := by
            intro m
            rw [QMLPoly.equiv_mul (QMLPoly.Equiv.refl y) (qmlPoly_cons_equiv mc rest) m,
              QMLPoly.mul_add_equiv _ _ _ m, QMLPoly.coeff_add,
              QMLPoly.mul_scale_equiv mc.2 y (QMLPoly.ofMono mc.1 1) m, QMLPoly.coeff_add]
          have hlin : evalLinearQ (fun m => E.eval (y.mul (QMLPoly.ofMono m 1)) / E.eval y)
              ⟨mc :: rest⟩ =
              mc.2 * (E.eval (y.mul (QMLPoly.ofMono mc.1 1)) / E.eval y) +
                evalLinearQ (fun m => E.eval (y.mul (QMLPoly.ofMono m 1)) / E.eval y) ⟨rest⟩ := by
            dsimp only [evalLinearQ]
            rw [PNP.SheraliAdamsCore.ratSum_cons]
          rw [hlin, ih, E.eval_eq_of_equiv h1]
          dsimp only [KnapsackSoSPseudoExp.eval]
          rw [evalLinearQ_add, evalLinearQ_scale]
          ring

private def knapsackPseudoCondition {n D : Nat} {b : ℚ}
    (E : KnapsackSoSPseudoExp n D b) (hD : 2 ≤ D)
    (y : QMLPoly n) (hy_deg : y.maxDeg ≤ 1) (hy_idem : (y.mul y).Equiv y)
    (hy_pos : 0 < E.eval y) : KnapsackSoSPseudoExp n (D - 2) b where
  mono m := E.eval (y.mul (QMLPoly.ofMono m 1)) / E.eval y
  norm_one := by
    have heq : evalLinearQ (fun m => E.eval (y.mul (QMLPoly.ofMono m 1)) / E.eval y)
        (QMLPoly.one n) = E.eval y / E.eval y := by
      rw [evalLinearQ_one]
      have h1 : (y.mul (QMLPoly.ofMono (Monomial.one n) 1)).Equiv y := by
        refine (QMLPoly.equiv_mul (QMLPoly.Equiv.refl y) ?_).trans (QMLPoly.mul_one_equiv y)
        intro m; simp [QMLPoly.ofMono, QMLPoly.one]
      rw [E.eval_eq_of_equiv h1]
    rw [heq, div_self (ne_of_gt hy_pos)]
  sq_nonneg q hq := by
    rw [knapsackPseudo_eval_mul_terms]
    have hyq_eq : (y.mul (q.mul q)).Equiv ((y.mul q).mul (y.mul q)) := by
      refine qmlPoly_equiv_of_evalQ_eq fun a => ?_
      have hya : (y.mul y).evalQ a = y.evalQ a := QMLPoly.evalQ_eq_of_equiv hy_idem a
      simp only [QMLPoly.evalQ_mul] at hya ⊢
      calc y.evalQ a * (q.evalQ a * q.evalQ a)
          = (y.evalQ a * y.evalQ a) * (q.evalQ a * q.evalQ a) := by rw [hya]
        _ = (y.evalQ a * q.evalQ a) * (y.evalQ a * q.evalQ a) := by ring
    rw [E.eval_eq_of_equiv hyq_eq]
    have hdeg : 2 * (y.mul q).maxDeg ≤ D := by
      have hm := QMLPoly.maxDeg_mul_le y q
      omega
    exact div_nonneg (E.sq_nonneg (y.mul q) hdeg) (le_of_lt hy_pos)
  ideal_zero r hr := by
    rw [knapsackPseudo_eval_mul_terms]
    have hassoc : (y.mul (r.mul (knapsackPoly n b))).Equiv ((y.mul r).mul (knapsackPoly n b)) :=
      (QMLPoly.mul_assoc_equiv y r (knapsackPoly n b)).symm
    have hm := QMLPoly.maxDeg_mul_le y r
    have hid_deg : (y.mul r).maxDeg + 1 ≤ D := by omega
    have hzero : E.eval (y.mul (r.mul (knapsackPoly n b))) = 0 := by
      rw [E.eval_eq_of_equiv hassoc]
      exact E.ideal_zero (y.mul r) hid_deg
    rw [hzero, zero_div]

private theorem knapsackPseudo_condition_eval {n D : Nat} {b : ℚ}
    (E : KnapsackSoSPseudoExp n D b) (hD : 2 ≤ D)
    (y : QMLPoly n) (hy_deg : y.maxDeg ≤ 1) (hy_idem : (y.mul y).Equiv y)
    (hy_pos : 0 < E.eval y) (p : QMLPoly n) :
    (knapsackPseudoCondition E hD y hy_deg hy_idem hy_pos).eval p = E.eval (y.mul p) / E.eval y :=
  knapsackPseudo_eval_mul_terms E y p

private theorem knapsackPseudo_eval_ofLit_nonneg {n D : Nat} {b : ℚ}
    (E : KnapsackSoSPseudoExp n D b) (hD : 2 ≤ D) (l : Lit n) :
    0 ≤ E.eval (QMLPoly.ofLit l) := by
  have heq : ((QMLPoly.ofLit l).mul (QMLPoly.ofLit l)).Equiv (QMLPoly.ofLit l) :=
    QMLPoly.ofLit_mul_self_equiv l
  rw [← E.eval_eq_of_equiv heq]
  exact E.sq_nonneg (QMLPoly.ofLit l) (by have := QMLPoly.maxDeg_ofLit_le l; omega)

private theorem knapsackPseudo_eval_restrictVar_eq {n D : Nat} {b : ℚ}
    (E : KnapsackSoSPseudoExp n D b) (v : Fin n) (val : Bool)
    (hzero : E.eval (QMLPoly.ofLit ⟨v, !val⟩) = 0)
    (p : QMLPoly n) (hp : p.maxDeg ≤ 2 * (D / 2)) :
    E.eval (qmlRestrictVar v val p) = E.eval p := by
  have hdec := qmlDerivVar_decomposition v p
  have hann : E.eval ((QMLPoly.ofLit ⟨v, !val⟩).mul (qmlDerivVar v p)) = 0 := by
    rcases qmlDerivVar_deg_or_zero v p with hdeg | hz
    · exact knapsackPseudo_zero_idem_annihilates E (QMLPoly.ofLit ⟨v, !val⟩)
        (QMLPoly.maxDeg_ofLit_le _) (QMLPoly.ofLit_mul_self_equiv _) hzero
        (qmlDerivVar v p) (Nat.le_trans hdeg hp)
    · have h0 : ((QMLPoly.ofLit ⟨v, !val⟩).mul (qmlDerivVar v p)).Equiv (QMLPoly.zero n) := by
        intro m
        rw [QMLPoly.equiv_mul (QMLPoly.Equiv.refl (QMLPoly.ofLit ⟨v, !val⟩)) hz m,
          QMLPoly.coeff_mul, QMLPoly.coeff_zero]
        exact ratSum_zero_of_all (fun _ _ => rfl)
      rw [E.eval_eq_of_equiv h0]
      rfl
  cases val
  · have h := E.eval_eq_of_equiv hdec.1
    rw [h]
    simp only [Bool.not_false] at hann
    dsimp only [KnapsackSoSPseudoExp.eval] at hann ⊢
    rw [evalLinearQ_add, hann, add_zero]
  · have h := E.eval_eq_of_equiv hdec.2
    rw [h]
    simp only [Bool.not_true] at hann
    dsimp only [KnapsackSoSPseudoExp.eval] at hann ⊢
    rw [evalLinearQ_sub, hann, sub_zero]

private def KnapsackRespectsPartial {n D : Nat} {b : ℚ}
    (E : KnapsackSoSPseudoExp n D b) (ρ : List (Fin n × Bool)) : Prop :=
  ∀ p ∈ ρ, E.eval (QMLPoly.ofLit ⟨p.1, !p.2⟩) = 0

private theorem knapsackRespectsPartial_condition {n D : Nat} {b : ℚ}
    (E : KnapsackSoSPseudoExp n D b) (hD : 2 ≤ D) (y : QMLPoly n)
    (hy_deg : y.maxDeg ≤ 1) (hy_idem : (y.mul y).Equiv y) (hy_pos : 0 < E.eval y)
    {ρ : List (Fin n × Bool)} (hρ : KnapsackRespectsPartial E ρ) :
    KnapsackRespectsPartial (knapsackPseudoCondition E hD y hy_deg hy_idem hy_pos) ρ := by
  intro vb hvb
  rw [knapsackPseudo_condition_eval]
  have h1 : E.eval ((QMLPoly.ofLit ⟨vb.1, !vb.2⟩).mul y) = 0 :=
    knapsackPseudo_zero_idem_annihilates E (QMLPoly.ofLit ⟨vb.1, !vb.2⟩)
      (QMLPoly.maxDeg_ofLit_le _) (QMLPoly.ofLit_mul_self_equiv _) (hρ vb hvb) y (by omega)
  have hcomm : (y.mul (QMLPoly.ofLit ⟨vb.1, !vb.2⟩)).Equiv ((QMLPoly.ofLit ⟨vb.1, !vb.2⟩).mul y) :=
    QMLPoly.mul_comm_equiv _ _
  rw [E.eval_eq_of_equiv hcomm, h1, zero_div]

private theorem knapsackRespectsPartial_restrictFalse {n D : Nat} {b : ℚ}
    (E : KnapsackSoSPseudoExp n D b) (hD : 2 ≤ D) (v : Fin n)
    (hpos : 0 < E.eval (QMLPoly.ofLit ⟨v, false⟩))
    {ρ : List (Fin n × Bool)} (hρ : KnapsackRespectsPartial E ρ) :
    KnapsackRespectsPartial (knapsackPseudoCondition E hD (QMLPoly.ofLit ⟨v, false⟩)
      (QMLPoly.maxDeg_ofLit_le _) (QMLPoly.ofLit_mul_self_equiv _) hpos) ((v, false) :: ρ) := by
  intro vb hvb
  rcases List.mem_cons.mp hvb with rfl | hmem
  · rw [knapsackPseudo_condition_eval]
    have hmul : ((QMLPoly.ofLit ⟨v, false⟩).mul (QMLPoly.ofLit ⟨v, true⟩)).Equiv
        (QMLPoly.zero n) := by
      refine (QMLPoly.ofMLPoly_mul_equiv _ _).symm.trans ?_
      refine (QMLPoly.ofMLPoly_equiv_of_equiv (litPoly_mul_negLit_equiv ⟨v, false⟩)).trans ?_
      intro m; simp [QMLPoly.coeff_ofMLPoly, MLPoly.coeff_zero, QMLPoly.coeff_zero]
    have hev0 : E.eval ((QMLPoly.ofLit ⟨v, false⟩).mul (QMLPoly.ofLit ⟨v, true⟩)) = 0 := by
      rw [E.eval_eq_of_equiv hmul]; rfl
    simp [hev0]
  · exact knapsackRespectsPartial_condition E hD (QMLPoly.ofLit ⟨v, false⟩)
      (QMLPoly.maxDeg_ofLit_le _) (QMLPoly.ofLit_mul_self_equiv _) hpos hρ vb hmem

private theorem knapsackRespectsPartial_cons_true {n D : Nat} {b : ℚ}
    (E : KnapsackSoSPseudoExp n D b) (v : Fin n)
    (hzero : E.eval (QMLPoly.ofLit ⟨v, false⟩) = 0)
    {ρ : List (Fin n × Bool)} (hρ : KnapsackRespectsPartial E ρ) :
    KnapsackRespectsPartial E ((v, true) :: ρ) := by
  intro vb hvb
  rcases List.mem_cons.mp hvb with rfl | hmem
  · simpa using hzero
  · exact hρ vb hmem

private theorem knapsack_eval_restrictQMLPoly_eq {n D : Nat} {b : ℚ}
    (E : KnapsackSoSPseudoExp n D b) (ρ : List (Fin n × Bool))
    (hρ : KnapsackRespectsPartial E ρ) (p : QMLPoly n) (hp : p.maxDeg ≤ 2 * (D / 2)) :
    E.eval (restrictQMLPoly ρ p) = E.eval p := by
  induction ρ generalizing p with
  | nil => rfl
  | cons vb rest ih =>
      simp only [restrictQMLPoly, List.foldr_cons]
      have hrest : KnapsackRespectsPartial E rest := fun x hx => hρ x (List.mem_cons_of_mem _ hx)
      have hdeg_rest : (restrictQMLPoly rest p).maxDeg ≤ 2 * (D / 2) :=
        Nat.le_trans (maxDeg_restrictQMLPoly_le rest p) hp
      have h1 := knapsackPseudo_eval_restrictVar_eq E vb.1 vb.2 (hρ vb List.mem_cons_self)
        (restrictQMLPoly rest p) hdeg_rest
      exact h1.trans (ih hrest p hp)

private theorem restricted_polySoS_knapsack_blocked {n k D t : Nat}
    (E : KnapsackSoSPseudoExp n D (knapsackHalfInt k))
    (ρ : List (Fin n × Bool)) (hρ : KnapsackRespectsPartial E ρ)
    (ht : 2 * t + 2 ≤ D) (π : PolySoSRefutation (knapsackPolySystem n k))
    (hsq : ∀ s ∈ π.sqTerms, (restrictQMLPoly ρ s.poly).compress.maxDeg ≤ t)
    (hax : ∀ s ∈ π.axTerms, (restrictQMLPoly ρ s.mult).compress.maxDeg ≤ t) : False := by
  have heq_comb :
      (restrictQMLPoly ρ (polySoSCombPoly π.sqTerms π.axTerms)).Equiv (QMLPoly.const n (-1)) :=
    (restrictQMLPoly_equiv_of_equiv ρ π.refutes).trans (restrictQMLPoly_const_equiv ρ (-1))
  have hval : E.eval (restrictQMLPoly ρ (polySoSCombPoly π.sqTerms π.axTerms)) = -1 := by
    rw [E.eval_eq_of_equiv heq_comb]
    simp [KnapsackSoSPseudoExp.eval, E.mono_one]
  have hsq_nn : ∀ ts : List (SoSSquareTerm n),
      (∀ s ∈ ts, (restrictQMLPoly ρ s.poly).compress.maxDeg ≤ t) →
      0 ≤ E.eval (restrictQMLPoly ρ
        (ts.foldr (fun s acc => ((s.poly.mul s.poly).scale s.coeff).add acc) (QMLPoly.zero n))) := by
    intro ts hts
    induction ts with
    | nil =>
        have hz : (restrictQMLPoly ρ (QMLPoly.zero n)).Equiv (QMLPoly.zero n) :=
          qmlPoly_equiv_of_evalQ_eq fun a => by simp
        simp only [List.foldr_nil]
        rw [E.eval_eq_of_equiv hz]
        rfl
    | cons s rest ih =>
        simp only [List.foldr_cons]
        rw [E.eval_eq_of_equiv (restrictQMLPoly_add_equiv ρ _ _)]
        simp only [KnapsackSoSPseudoExp.eval, evalLinearQ_add]
        apply add_nonneg
        · let q := (restrictQMLPoly ρ s.poly).compress
          have hq : 2 * q.maxDeg ≤ D := by
            have := hts s List.mem_cons_self
            dsimp only [q]
            omega
          have hd_eq : (restrictQMLPoly ρ ((s.poly.mul s.poly).scale s.coeff)).Equiv
              ((q.mul q).scale s.coeff) := by
            refine (restrictQMLPoly_scale_equiv ρ s.coeff _).trans ?_
            refine QMLPoly.equiv_scale s.coeff ((restrictQMLPoly_mul_equiv ρ s.poly s.poly).trans ?_)
            exact QMLPoly.equiv_mul
              (restrictQMLPoly ρ s.poly).compress_equiv.symm
              (restrictQMLPoly ρ s.poly).compress_equiv.symm
          rw [evalLinearQ_eq_of_equiv E.mono hd_eq]
          simp only [evalLinearQ_scale]
          exact mul_nonneg s.coeff_nonneg (E.sq_nonneg q hq)
        · exact ih (fun y hy => hts y (List.mem_cons_of_mem _ hy))
  have hax_0 : ∀ ts : List (PolySoSAxiomTerm n),
      (∀ s ∈ ts, s.ineq ∈ knapsackPolySystem n k) →
      (∀ s ∈ ts, (restrictQMLPoly ρ s.mult).compress.maxDeg ≤ t) →
      E.eval (restrictQMLPoly ρ (ts.foldr (fun s acc =>
        (((s.mult.mul s.mult).mul (cpLineqToQMLPoly s.ineq)).scale s.coeff).add acc)
        (QMLPoly.zero n))) = 0 := by
    intro ts hmem hts
    induction ts with
    | nil =>
        have hz : (restrictQMLPoly ρ (QMLPoly.zero n)).Equiv (QMLPoly.zero n) :=
          qmlPoly_equiv_of_evalQ_eq fun a => by simp
        simp only [List.foldr_nil]
        rw [E.eval_eq_of_equiv hz]
        rfl
    | cons s rest ih =>
        simp only [List.foldr_cons]
        rw [E.eval_eq_of_equiv (restrictQMLPoly_add_equiv ρ _ _)]
        simp only [KnapsackSoSPseudoExp.eval, evalLinearQ_add]
        have htail := ih (fun y hy => hmem y (List.mem_cons_of_mem _ hy))
          (fun y hy => hts y (List.mem_cons_of_mem _ hy))
        dsimp only [KnapsackSoSPseudoExp.eval] at htail
        rw [htail, add_zero]
        let r := (restrictQMLPoly ρ s.mult).compress
        let P := ((r.mul r).mul (cpLineqToQMLPoly s.ineq))
        have hPdeg : P.maxDeg ≤ 2 * (D / 2) := by
          have hrk : r.maxDeg ≤ t := hts s List.mem_cons_self
          have h1 := QMLPoly.maxDeg_mul_le (r.mul r) (cpLineqToQMLPoly s.ineq)
          have h2 := QMLPoly.maxDeg_mul_le r r
          have h3 := cpLineqToQMLPoly_maxDeg_le s.ineq
          dsimp only [P, r] at hrk h1 h2 ⊢
          omega
        have hidem_r : (restrictQMLPoly ρ r).Equiv r :=
          (restrictQMLPoly_equiv_of_equiv ρ (restrictQMLPoly ρ s.mult).compress_equiv).trans
            ((restrictQMLPoly_idem_equiv ρ _).trans (restrictQMLPoly ρ s.mult).compress_equiv.symm)
        have hP_eq :
            (restrictQMLPoly ρ (((s.mult.mul s.mult).mul (cpLineqToQMLPoly s.ineq)).scale
              s.coeff)).Equiv ((restrictQMLPoly ρ P).scale s.coeff) := by
          refine (restrictQMLPoly_scale_equiv ρ s.coeff _).trans ?_
          apply QMLPoly.equiv_scale s.coeff
          refine (restrictQMLPoly_mul_equiv ρ _ _).trans ?_
          have hmr : (restrictQMLPoly ρ (s.mult.mul s.mult)).Equiv (restrictQMLPoly ρ (r.mul r)) := by
            refine (restrictQMLPoly_mul_equiv ρ _ _).trans ?_
            refine (QMLPoly.equiv_mul (restrictQMLPoly ρ s.mult).compress_equiv.symm
              (restrictQMLPoly ρ s.mult).compress_equiv.symm).trans ?_
            exact (QMLPoly.equiv_mul hidem_r.symm hidem_r.symm).trans
              (restrictQMLPoly_mul_equiv ρ r r).symm
          exact (QMLPoly.equiv_mul hmr (QMLPoly.Equiv.refl _)).trans
            (restrictQMLPoly_mul_equiv ρ (r.mul r) (cpLineqToQMLPoly s.ineq)).symm
        rw [evalLinearQ_eq_of_equiv E.mono hP_eq]
        simp only [evalLinearQ_scale]
        have hP_inv := knapsack_eval_restrictQMLPoly_eq E ρ hρ P hPdeg
        change s.coeff * E.eval (restrictQMLPoly ρ P) = 0
        rw [hP_inv]
        have hrr_deg : (r.mul r).maxDeg + 1 ≤ D := by
          have hrk : r.maxDeg ≤ t := hts s List.mem_cons_self
          have h2 := QMLPoly.maxDeg_mul_le r r
          dsimp only [r] at hrk h2 ⊢
          omega
        have hsmem := hmem s List.mem_cons_self
        dsimp only [knapsackPolySystem] at hsmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hsmem
        have hzeroP : E.eval P = 0 := by
          rcases hsmem with heq | heq
          · have hev : P.Equiv (((r.mul r).mul (knapsackPoly n (knapsackHalfInt k))).scale 2) := by
              dsimp only [P]; rw [heq]
              exact (QMLPoly.equiv_mul (QMLPoly.Equiv.refl _)
                (cpLineqToQMLPoly_knapsackLower_equiv n k)).trans
                  (QMLPoly.mul_scale_equiv 2 _ _)
            rw [E.eval_eq_of_equiv hev]
            dsimp only [KnapsackSoSPseudoExp.eval]
            rw [evalLinearQ_scale, E.ideal_zero (r.mul r) hrr_deg, mul_zero]
          · have hev : P.Equiv (((r.mul r).mul (knapsackPoly n (knapsackHalfInt k))).scale (-2)) := by
              dsimp only [P]; rw [heq]
              exact (QMLPoly.equiv_mul (QMLPoly.Equiv.refl _)
                (cpLineqToQMLPoly_knapsackUpper_equiv n k)).trans
                  (QMLPoly.mul_scale_equiv (-2) _ _)
            rw [E.eval_eq_of_equiv hev]
            dsimp only [KnapsackSoSPseudoExp.eval]
            rw [evalLinearQ_scale, E.ideal_zero (r.mul r) hrr_deg, mul_zero]
        rw [hzeroP, mul_zero]
  have hcomb : 0 ≤ E.eval (restrictQMLPoly ρ (polySoSCombPoly π.sqTerms π.axTerms)) := by
    unfold polySoSCombPoly sqTermsPoly
    rw [E.eval_eq_of_equiv (restrictQMLPoly_add_equiv ρ _ _)]
    simp only [KnapsackSoSPseudoExp.eval, evalLinearQ_add]
    have h1 := hsq_nn π.sqTerms hsq
    have h2 := hax_0 π.axTerms π.ineqs_valid hax
    dsimp only [KnapsackSoSPseudoExp.eval] at h1 h2
    linarith
  linarith

private theorem kn_nodup_length_le_of_subset {α : Type} (xs ys : List α) (hnd : xs.Nodup)
    (hsub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  classical
  induction xs generalizing ys with
  | nil => simp
  | cons a rest ih =>
      obtain ⟨ha, hrest⟩ := List.nodup_cons.mp hnd
      have hay : a ∈ ys := hsub a List.mem_cons_self
      have her : (ys.erase a).length + 1 = ys.length := by
        have := List.length_erase_of_mem hay
        have hp := List.length_pos_of_mem hay
        omega
      have hsub' : ∀ x ∈ rest, x ∈ ys.erase a := fun x hx =>
        (List.mem_erase_of_ne (fun (h : x = a) => ha (h ▸ hx))).mpr (hsub x (List.mem_cons_of_mem _ hx))
      have hle := ih (ys.erase a) hrest hsub'
      have hlen : (a :: rest).length = rest.length + 1 := rfl
      omega

private theorem kn_nodup_length_le_of_injOn {α β : Type} (xs : List α) (ys : List β) (f : α → β)
    (hnd : xs.Nodup) (hsub : ∀ x ∈ xs, f x ∈ ys)
    (hinj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) : xs.length ≤ ys.length := by
  classical
  induction xs generalizing ys with
  | nil => simp
  | cons a rest ih =>
      obtain ⟨ha, hrest⟩ := List.nodup_cons.mp hnd
      have hfa : f a ∈ ys := hsub a List.mem_cons_self
      have hlen_ys : (ys.erase (f a)).length + 1 = ys.length := by
        have := List.length_erase_of_mem hfa
        have hp := List.length_pos_of_mem hfa
        omega
      have hsub' : ∀ x ∈ rest, f x ∈ ys.erase (f a) := fun x hx =>
        (List.mem_erase_of_ne (fun (hfx : f x = f a) => ha ((hinj x (List.mem_cons_of_mem _ hx) a
          List.mem_cons_self hfx) ▸ hx))).mpr (hsub x (List.mem_cons_of_mem _ hx))
      have hinj' : ∀ x ∈ rest, ∀ y ∈ rest, f x = f y → x = y := fun x hx y hy =>
        hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
      have hle := ih (ys.erase (f a)) hrest hsub' hinj'
      have hlen_a : (a :: rest).length = rest.length + 1 := rfl
      omega

private theorem kn_exists_mem_le_length_mul {α : Type} (xs : List α) (f : α → Nat) (B : Nat)
    (hne : xs ≠ []) (hB : B ≤ (xs.map f).sum) : ∃ x ∈ xs, B ≤ xs.length * f x := by
  induction xs generalizing B with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
      cases rest with
      | nil => simp_all
      | cons b rest' =>
          by_cases ha : B ≤ (a :: b :: rest').length * f a
          · exact ⟨a, List.mem_cons_self, ha⟩
          · have hrest : B - f a ≤ ((b :: rest').map f).sum := by
              simp only [List.map_cons, List.sum_cons] at hB ⊢
              omega
            obtain ⟨x, hx, hfx⟩ := ih (B - f a) (by simp) hrest
            have hle_ax : f a ≤ f x := by
              by_contra hlt
              have h1 : f x + 1 ≤ f a := Nat.lt_of_not_ge hlt
              have h2 : (b :: rest').length * f x + f a < (b :: rest').length * f a + f a :=
                Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left h1 (by simp)) _
              have hlen : (a :: b :: rest').length = (b :: rest').length + 1 := rfl
              rw [hlen, Nat.succ_mul] at ha
              omega
            refine ⟨x, List.mem_cons_of_mem _ hx, ?_⟩
            have hlen : (a :: b :: rest').length = (b :: rest').length + 1 := rfl
            rw [hlen, Nat.succ_mul]
            omega

private theorem kn_mem_erase_iff_of_nodup {α : Type} [DecidableEq α] {xs : List α} (hnd : xs.Nodup)
    (a x : α) : x ∈ xs.erase a ↔ x ∈ xs ∧ x ≠ a := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
      obtain ⟨hy, hys⟩ := List.nodup_cons.mp hnd
      dsimp only [List.erase]
      by_cases hya : y = a
      · subst hya
        simp only [beq_self_eq_true, ↓reduceIte, List.mem_cons]
        exact ⟨fun hx => ⟨Or.inr hx, fun hxy => hy (hxy ▸ hx)⟩,
          fun ⟨hor, hne⟩ => hor.elim (fun h => absurd h hne) id⟩
      · have hbeq : (y == a) = false := beq_eq_false_iff_ne.mpr hya
        simp only [hbeq, List.mem_cons, ih hys]
        exact ⟨fun h => h.elim (fun heq => by subst heq; exact ⟨Or.inl rfl, hya⟩)
          (fun ⟨hx, hne⟩ => ⟨Or.inr hx, hne⟩),
          fun ⟨h, hne⟩ => h.elim Or.inl (fun hx => Or.inr ⟨hx, hne⟩)⟩

private theorem kn_nodup_sum_indicator {n : Nat} :
    ∀ (u s : List (Fin n)), u.Nodup → s.Nodup → (∀ x ∈ s, x ∈ u) →
      (u.map (fun v => if v ∈ s then 1 else 0)).sum = s.length
  | [], s, _, _, hs => by
      cases s with
      | nil => simp
      | cons a _ => exact False.elim (by simpa using hs a List.mem_cons_self)
  | a :: tl, s, hund, hsnd, hsub => by
      obtain ⟨ha_nin, htl_nd⟩ := List.nodup_cons.mp hund
      simp only [List.map_cons, List.sum_cons]
      by_cases has : a ∈ s
      · have hle : (s.erase a).length + 1 = s.length := by
          have := List.length_erase_of_mem has
          have hp := List.length_pos_of_mem has
          omega
        have hcongr : tl.map (fun v => if v ∈ s then 1 else 0) =
            tl.map (fun v => if v ∈ s.erase a then 1 else 0) := by
          apply List.map_congr_left
          intro v hv
          have hvne : v ≠ a := fun e => ha_nin (e ▸ hv)
          simp [kn_mem_erase_iff_of_nodup hsnd a v, hvne]
        simp only [has, ↓reduceIte]
        rw [hcongr, kn_nodup_sum_indicator tl (s.erase a) htl_nd (hsnd.erase a)
          (fun x hx => by
            obtain ⟨hxs, hxa⟩ := (kn_mem_erase_iff_of_nodup hsnd a x).mp hx
            rcases List.mem_cons.mp (hsub x hxs) with rfl | hxtl
            · exact absurd rfl hxa
            · exact hxtl)]
        omega
      · have hsub' : ∀ x ∈ s, x ∈ tl := fun x hx => by
          rcases List.mem_cons.mp (hsub x hx) with rfl | hxtl
          · exact absurd hx has
          · exact hxtl
        simp only [has, ↓reduceIte, Nat.zero_add]
        exact kn_nodup_sum_indicator tl s htl_nd hsnd hsub'

private theorem kn_countMem_finRange_sum {n : Nat} (rem : List (List (Fin n)))
    (hnd : ∀ vs ∈ rem, vs.Nodup) :
    ((List.finRange n).map (fun v => (rem.filter (fun vs => decide (v ∈ vs))).length)).sum =
      (rem.map List.length).sum := by
  induction rem with
  | nil =>
      simp only [List.map_nil, List.sum_nil]
      have hz : ∀ xs : List (Fin n), (xs.map (fun _ => 0)).sum = 0 := by
        intro xs; induction xs <;> simp [*]
      simp [List.filter_nil, hz]
  | cons vs rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have hsplit :
          (List.finRange n).map (fun v => ((vs :: rest).filter (fun s => decide (v ∈ s))).length) =
          (List.finRange n).map (fun v =>
            (if v ∈ vs then 1 else 0) + (rest.filter (fun s => decide (v ∈ s))).length) := by
        apply List.map_congr_left
        intro v _
        rw [List.filter_cons]
        by_cases hv : v ∈ vs <;> simp [hv, Nat.add_comm]
      have hsum_add : ∀ {α : Type} (xs : List α) (f g : α → Nat),
          (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
        intro α xs f g
        induction xs with
        | nil => simp
        | cons x tl ihtl => simp only [List.map_cons, List.sum_cons, ihtl]; omega
      rw [hsplit, hsum_add, ih (fun s hs => hnd s (List.mem_cons_of_mem _ hs))]
      have hvs := kn_nodup_sum_indicator (List.finRange n) vs (List.nodup_finRange n)
        (hnd vs List.mem_cons_self) (fun x _ => List.mem_finRange x)
      omega

private theorem kn_heavy_var_exists {n t : Nat} (hn : 0 < n)
    (rem : List (List (Fin n))) (hne : rem ≠ [])
    (hnd : ∀ vs ∈ rem, vs.Nodup) (hlen : ∀ vs ∈ rem, t < vs.length) :
    ∃ v : Fin n, (t + 1) * rem.length ≤ n * (rem.filter (fun vs => decide (v ∈ vs))).length ∧
      1 ≤ (rem.filter (fun vs => decide (v ∈ vs))).length := by
  have hsum_rem : (t + 1) * rem.length ≤ (rem.map List.length).sum := by
    clear hne hnd
    induction rem with
    | nil => simp
    | cons vs rest ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
        have h1 : t + 1 ≤ vs.length := hlen vs List.mem_cons_self
        have h2 := ih (fun s hs => hlen s (List.mem_cons_of_mem _ hs))
        omega
  have hsum := kn_countMem_finRange_sum rem hnd
  have hne_fin : List.finRange n ≠ [] := by
    intro heq
    have := congrArg List.length heq
    simp at this
    omega
  obtain ⟨v, _, hv⟩ := kn_exists_mem_le_length_mul (List.finRange n)
    (fun v => (rem.filter (fun vs => decide (v ∈ vs))).length)
    ((t + 1) * rem.length) hne_fin (by rw [hsum]; exact hsum_rem)
  rw [List.length_finRange] at hv
  have hpos_rem : 1 ≤ rem.length := List.length_pos_of_ne_nil hne
  have hpos_lhs : 1 ≤ (t + 1) * rem.length := by
    have := Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le t)) hpos_rem
    simpa using this
  have hcnt_pos : 1 ≤ (rem.filter (fun vs => decide (v ∈ vs))).length := by
    by_contra h0
    have hz : (rem.filter (fun vs => decide (v ∈ vs))).length = 0 := by omega
    rw [hz, Nat.mul_zero] at hv
    omega
  exact ⟨v, hv, hcnt_pos⟩

private theorem kn_mem_heavyMonos_iff {n t : Nat} {p : QMLPoly n} {m : Monomial n} :
    m ∈ heavyMonos t p ↔ p.coeff m ≠ 0 ∧ t < m.deg := by
  simp [heavyMonos, List.mem_filter, QMLPoly.mem_distinctMonos_iff]

private theorem kn_heavyMonos_empty_iff {n : Nat} (t : Nat) (p : QMLPoly n) :
    heavyMonos t p = [] ↔ p.compress.maxDeg ≤ t := by
  constructor
  · intro hempty
    rw [QMLPoly.maxDeg_le_iff]
    intro mc hmem hnz
    by_contra hgt
    have ht : t < mc.1.deg := Nat.lt_of_not_ge hgt
    have hcm : p.coeff mc.1 ≠ 0 := by
      rcases List.mem_map.mp hmem with ⟨m, hm, rfl⟩
      exact (p.mem_distinctMonos_iff m).mp hm
    have hm : mc.1 ∈ heavyMonos t p := kn_mem_heavyMonos_iff.mpr ⟨hcm, ht⟩
    rw [hempty] at hm
    cases hm
  · intro hdeg
    by_contra hne
    obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil (heavyMonos t p) hne
    rw [kn_mem_heavyMonos_iff] at hm
    have hc : p.compress.coeff m ≠ 0 := by rw [p.compress_equiv m]; exact hm.1
    have hle := QMLPoly.deg_le_maxDeg_of_coeff_ne_zero hc
    omega

private theorem kn_coeff_restrictVar_false {n : Nat} (v : Fin n) (p : QMLPoly n) (m : Monomial n) :
    (qmlRestrictVar v false p).coeff m = if v ∈ m.vars then 0 else p.coeff m := by
  unfold QMLPoly.coeff qmlRestrictVar
  induction p.terms with
  | nil => simp [ratSum_nil]
  | cons mc rest ih =>
      rw [List.filterMap_cons, ratSum_cons]
      dsimp only at ih
      cases hrm : restrictMonoVar v false mc.1 with
      | none =>
          have hv : v ∈ mc.1.vars := by
            unfold restrictMonoVar at hrm
            by_cases h : v ∈ mc.1.vars
            · exact h
            · simp [h] at hrm
          rw [ih]
          by_cases hm : v ∈ m.vars
          · simp [hm]
          · have hne : mc.1 ≠ m := fun e => hm (e ▸ hv)
            simp [hm, hne]
      | some m' =>
          have hm'_eq : m' = mc.1 ∧ v ∉ mc.1.vars := by
            unfold restrictMonoVar at hrm
            by_cases h : v ∈ mc.1.vars
            · simp [h] at hrm
            · simp only [h, ↓reduceIte, Option.some.injEq] at hrm
              exact ⟨hrm.symm, h⟩
          rcases hm'_eq with ⟨rfl, hnin⟩
          rw [ratSum_cons, ih]
          by_cases hm : v ∈ m.vars
          · have hne : mc.1 ≠ m := fun e => hnin (e ▸ hm)
            simp [hm, hne]
          · simp only [hm, ↓reduceIte]

private theorem kn_monomial_eraseVar_not_mem {n : Nat} (v : Fin n) (m : Monomial n) :
    v ∉ (monoEraseVar v m).vars := by
  rw [mem_monoEraseVar]; intro ⟨_, hne⟩; exact hne rfl

private theorem kn_monomial_eraseVar_self {n : Nat} {v : Fin n} {m : Monomial n}
    (hv : v ∉ m.vars) : monoEraseVar v m = m := by
  apply Monomial.ext_mem; intro w; rw [mem_monoEraseVar]
  exact ⟨fun h => h.1, fun h => ⟨h, fun e => hv (e ▸ h)⟩⟩

private theorem kn_monomial_mul_var_mem {n : Nat} (v : Fin n) (m : Monomial n) :
    v ∈ (m.mul (Monomial.var v)).vars := by
  rw [Monomial.mem_mul]; right; simp [Monomial.var]

private theorem kn_monomial_mul_var_eraseVar {n : Nat} {v : Fin n} {m : Monomial n}
    (hv : v ∉ m.vars) : monoEraseVar v (m.mul (Monomial.var v)) = m := by
  apply Monomial.ext_mem; intro w; rw [mem_monoEraseVar, Monomial.mem_mul]
  by_cases hwv : w = v
  · subst hwv; simp [hv]
  · simp [Monomial.var, hwv]

private theorem kn_monomial_eq_mul_var_of_eraseVar {n : Nat} {v : Fin n} {m₀ m : Monomial n}
    (hv₀ : v ∈ m₀.vars) (hv : v ∉ m.vars) (heq : monoEraseVar v m₀ = m) :
    m₀ = m.mul (Monomial.var v) := by
  apply Monomial.ext_mem; intro w; rw [Monomial.mem_mul]
  by_cases hwv : w = v
  · subst hwv; simp [hv₀, Monomial.var]
  · have h1 : w ∈ m₀.vars ↔ w ∈ (monoEraseVar v m₀).vars := by
      rw [mem_monoEraseVar]; exact ⟨fun h => ⟨h, hwv⟩, fun h => h.1⟩
    rw [heq] at h1; simp [h1, Monomial.var, hwv]

private theorem kn_coeff_restrictVar_true {n : Nat} (v : Fin n) (p : QMLPoly n) (m : Monomial n) :
    (qmlRestrictVar v true p).coeff m =
      if v ∈ m.vars then 0 else p.coeff m + p.coeff (m.mul (Monomial.var v)) := by
  unfold QMLPoly.coeff qmlRestrictVar
  induction p.terms with
  | nil => simp [ratSum_nil]
  | cons mc rest ih =>
      rw [List.filterMap_cons, ratSum_cons, ratSum_cons]
      dsimp only at ih
      by_cases hvmc : v ∈ mc.1.vars
      · have hrm : restrictMonoVar v true mc.1 = some (monoEraseVar v mc.1) := by
          simp [restrictMonoVar, hvmc]
        rw [hrm, ratSum_cons, ih]
        by_cases hvm : v ∈ m.vars
        · have hne1 : monoEraseVar v mc.1 ≠ m := fun e => kn_monomial_eraseVar_not_mem v mc.1 (e ▸ hvm)
          simp [hvm, hne1]
        · have hne2 : mc.1 ≠ m := fun e => hvm (e ▸ hvmc)
          have hiff : monoEraseVar v mc.1 = m ↔ mc.1 = m.mul (Monomial.var v) :=
            ⟨fun e => kn_monomial_eq_mul_var_of_eraseVar hvmc hvm e,
             fun e => by rw [e]; exact kn_monomial_mul_var_eraseVar hvm⟩
          simp only [hvm, ↓reduceIte, hne2, hiff]
          split <;> ring
      · have hrm : restrictMonoVar v true mc.1 = some mc.1 := by simp [restrictMonoVar, hvmc]
        rw [hrm, ratSum_cons, ih]
        by_cases hvm : v ∈ m.vars
        · have hne1 : mc.1 ≠ m := fun e => hvmc (e ▸ hvm)
          simp [hvm, hne1]
        · have hne3 : mc.1 ≠ m.mul (Monomial.var v) := fun e =>
            hvmc (e ▸ kn_monomial_mul_var_mem v m)
          simp only [hvm, ↓reduceIte, hne3]
          split <;> ring

private theorem kn_heavyMonos_restrictVar_false_le {n : Nat} (t : Nat) (v : Fin n) (p : QMLPoly n) :
    (heavyMonos t (qmlRestrictVar v false p)).length +
      ((heavyMonos t p).filter (fun m => decide (v ∈ m.vars))).length ≤ (heavyMonos t p).length := by
  have hpart : ((heavyMonos t p).filter (fun m => decide (v ∉ m.vars))).length +
      ((heavyMonos t p).filter (fun m => decide (v ∈ m.vars))).length = (heavyMonos t p).length := by
    induction heavyMonos t p with
    | nil => simp
    | cons m rest ih =>
        rw [List.filter_cons, List.filter_cons]
        by_cases hv : v ∈ m.vars
        · have h1 : decide (v ∉ m.vars) = false := decide_eq_false (fun h => h hv)
          have h2 : decide (v ∈ m.vars) = true := decide_eq_true hv
          rw [h1, h2]; simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
        · have h1 : decide (v ∉ m.vars) = true := decide_eq_true hv
          have h2 : decide (v ∈ m.vars) = false := decide_eq_false hv
          rw [h1, h2]; simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
  have hsub : (heavyMonos t (qmlRestrictVar v false p)).length ≤
      ((heavyMonos t p).filter (fun m => decide (v ∉ m.vars))).length := by
    refine kn_nodup_length_le_of_subset _ _ (QMLPoly.nodup_distinctMonos _ |>.filter _) ?_
    intro m hm
    rw [kn_mem_heavyMonos_iff, kn_coeff_restrictVar_false] at hm
    rw [List.mem_filter, kn_mem_heavyMonos_iff]
    by_cases hv : v ∈ m.vars
    · simp [hv] at hm
    · simp only [hv, ↓reduceIte] at hm
      exact ⟨⟨hm.1, hm.2⟩, by simp [hv]⟩
  omega

private theorem kn_heavyMonos_restrictVar_true_le {n : Nat} (t : Nat) (v : Fin n) (p : QMLPoly n) :
    (heavyMonos t (qmlRestrictVar v true p)).length ≤ (heavyMonos t p).length := by
  let lift : Monomial n → Monomial n := fun m => if p.coeff m ≠ 0 then m else m.mul (Monomial.var v)
  refine kn_nodup_length_le_of_injOn (heavyMonos t (qmlRestrictVar v true p)) (heavyMonos t p) lift
    (QMLPoly.nodup_distinctMonos _ |>.filter _) ?_ ?_
  · intro m hm
    rw [kn_mem_heavyMonos_iff, kn_coeff_restrictVar_true] at hm
    by_cases hvm : v ∈ m.vars
    · simp [hvm] at hm
    · simp only [hvm, ↓reduceIte] at hm
      dsimp only [lift]
      by_cases hc : p.coeff m ≠ 0
      · split_ifs; rw [kn_mem_heavyMonos_iff]; exact ⟨hc, hm.2⟩
      · split_ifs; rw [kn_mem_heavyMonos_iff]
        have hc2 : p.coeff (m.mul (Monomial.var v)) ≠ 0 := by
          intro h0; apply hm.1
          have hc0 : p.coeff m = 0 := Classical.not_not.mp hc
          simp [hc0, h0]
        have hdeg : t < (m.mul (Monomial.var v)).deg := by
          have he := kn_monomial_mul_var_eraseVar hvm
          have h1 := (deg_monoEraseVar_le v (m.mul (Monomial.var v))).1
          rw [he] at h1; omega
        exact ⟨hc2, hdeg⟩
  · intro m₁ hm₁ m₂ hm₂ hlift
    rw [kn_mem_heavyMonos_iff, kn_coeff_restrictVar_true] at hm₁ hm₂
    have hv1 : v ∉ m₁.vars := fun h => by simp [h] at hm₁
    have hv2 : v ∉ m₂.vars := fun h => by simp [h] at hm₂
    have he := congrArg (fun m => monoEraseVar v m) hlift
    have h1 : monoEraseVar v (lift m₁) = m₁ := by
      dsimp only [lift]; split
      · exact kn_monomial_eraseVar_self hv1
      · exact kn_monomial_mul_var_eraseVar hv1
    have h2 : monoEraseVar v (lift m₂) = m₂ := by
      dsimp only [lift]; split
      · exact kn_monomial_eraseVar_self hv2
      · exact kn_monomial_mul_var_eraseVar hv2
    rw [h1, h2] at he; exact he

private def knHeavyCount {n : Nat} (t : Nat) (polys : List (QMLPoly n))
    (ρ : List (Fin n × Bool)) : Nat :=
  (polys.map (fun p => (heavyMonos t (restrictQMLPoly ρ p)).length)).sum

private def knHeavyVarLists {n : Nat} (t : Nat) (polys : List (QMLPoly n))
    (ρ : List (Fin n × Bool)) : List (List (Fin n)) :=
  polys.flatMap (fun p => (heavyMonos t (restrictQMLPoly ρ p)).map Monomial.vars)

private theorem knHeavyVarLists_length {n : Nat} (t : Nat) (polys : List (QMLPoly n))
    (ρ : List (Fin n × Bool)) :
    (knHeavyVarLists t polys ρ).length = knHeavyCount t polys ρ := by
  dsimp only [knHeavyVarLists, knHeavyCount]
  induction polys with
  | nil => simp
  | cons p ps ih => simp [List.flatMap_cons, ih]

private theorem knHeavyVarLists_filter_length {n : Nat} (t : Nat) (polys : List (QMLPoly n))
    (ρ : List (Fin n × Bool)) (v : Fin n) :
    ((knHeavyVarLists t polys ρ).filter (fun vs => decide (v ∈ vs))).length =
      (polys.map (fun p => ((heavyMonos t (restrictQMLPoly ρ p)).filter
        (fun m => decide (v ∈ m.vars))).length)).sum := by
  dsimp only [knHeavyVarLists]
  induction polys with
  | nil => simp
  | cons p ps ih =>
      simp only [List.flatMap_cons, List.filter_append, List.length_append,
        List.map_cons, List.sum_cons, ih]
      congr 1
      induction heavyMonos t (restrictQMLPoly ρ p) with
      | nil => simp
      | cons m ms ihms =>
          rw [List.map_cons, List.filter_cons, List.filter_cons]
          by_cases hv : v ∈ m.vars <;> simp [hv, ihms]

private theorem kn_not_mem_restrictVar {n : Nat} (v : Fin n) (b : Bool) (p : QMLPoly n)
    {m : Monomial n} (h : (qmlRestrictVar v b p).coeff m ≠ 0) : v ∉ m.vars := by
  cases b
  · rw [kn_coeff_restrictVar_false] at h; intro hv; simp [hv] at h
  · rw [kn_coeff_restrictVar_true] at h; intro hv; simp [hv] at h

private theorem kn_not_mem_restrictQMLPoly {n : Nat} (ρ : List (Fin n × Bool))
    (p : QMLPoly n) {vb : Fin n × Bool} (hvb : vb ∈ ρ) :
    ∀ {m : Monomial n}, m ∈ (restrictQMLPoly ρ p).distinctMonos → vb.1 ∉ m.vars := by
  induction ρ generalizing p with
  | nil => cases hvb
  | cons hd rest ih =>
      intro m hm
      rw [restrictQMLPoly, List.foldr_cons] at hm
      change m ∈ (qmlRestrictVar hd.1 hd.2 (restrictQMLPoly rest p)).distinctMonos at hm
      rcases List.mem_cons.mp hvb with rfl | hmem
      · exact kn_not_mem_restrictVar vb.1 vb.2 _ ((QMLPoly.mem_distinctMonos_iff _ _).mp hm)
      · intro hmv
        have hnz : (restrictQMLPoly rest p).coeff m ≠ 0 ∨
            (hd.2 = true ∧ (restrictQMLPoly rest p).coeff (m.mul (Monomial.var hd.1)) ≠ 0) := by
          have hc := (QMLPoly.mem_distinctMonos_iff _ _).mp hm
          cases hdb : hd.2
          · rw [hdb, kn_coeff_restrictVar_false] at hc
            split at hc <;> [exact absurd rfl hc; exact Or.inl hc]
          · rw [hdb, kn_coeff_restrictVar_true] at hc
            split at hc
            · exact absurd rfl hc
            · by_cases h1 : (restrictQMLPoly rest p).coeff m = 0
              · right; refine ⟨rfl, fun h2 => hc ?_⟩; rw [h1, h2, zero_add]
              · left; exact h1
        rcases hnz with hc | ⟨_, hc⟩
        · exact ih p hmem ((QMLPoly.mem_distinctMonos_iff _ _).mpr hc) hmv
        · have hv' : vb.1 ∈ (m.mul (Monomial.var hd.1)).vars := by
            rw [Monomial.mem_mul]; exact Or.inl hmv
          exact ih p hmem ((QMLPoly.mem_distinctMonos_iff _ (m.mul (Monomial.var hd.1))).mpr hc) hv'

private theorem kn_heavyCount_pos_of_blocked {n k D t : Nat}
    (E : KnapsackSoSPseudoExp n D (knapsackHalfInt k)) (ht : 2 * t + 2 ≤ D)
    (π : PolySoSRefutation (knapsackPolySystem n k))
    (ρ : List (Fin n × Bool)) (hρ : KnapsackRespectsPartial E ρ) :
    1 ≤ knHeavyCount t (π.sqTerms.map (·.poly) ++ π.axTerms.map (·.mult)) ρ := by
  let polys := π.sqTerms.map (·.poly) ++ π.axTerms.map (·.mult)
  by_contra h0
  change ¬ 1 ≤ knHeavyCount t polys ρ at h0
  have hz : knHeavyCount t polys ρ = 0 := by omega
  have hall : ∀ p ∈ polys, (restrictQMLPoly ρ p).compress.maxDeg ≤ t := by
    intro p hp
    rw [← kn_heavyMonos_empty_iff]
    have hle : (heavyMonos t (restrictQMLPoly ρ p)).length ≤ knHeavyCount t polys ρ := by
      clear hz
      dsimp only [knHeavyCount]
      have hmem : ∀ xs : List (QMLPoly n), p ∈ xs →
          (heavyMonos t (restrictQMLPoly ρ p)).length ≤
            (xs.map (fun q => (heavyMonos t (restrictQMLPoly ρ q)).length)).sum := by
        intro xs hpx
        induction xs with
        | nil => cases hpx
        | cons q rest ih =>
            simp only [List.map_cons, List.sum_cons]
            rcases List.mem_cons.mp hpx with rfl | hmem_r
            · omega
            · have := ih hmem_r; omega
      exact hmem polys hp
    exact List.eq_nil_of_length_eq_zero (by omega)
  exact restricted_polySoS_knapsack_blocked E ρ hρ ht π
    (fun s hs => hall s.poly (List.mem_append_left _ (List.mem_map_of_mem hs)))
    (fun s hs => hall s.mult (List.mem_append_right _ (List.mem_map_of_mem hs)))

private theorem kn_ratio_induction {n k t : Nat} (hn : 0 < n)
    (π : PolySoSRefutation (knapsackPolySystem n k)) :
    ∀ (D remSlots : Nat) (E : KnapsackSoSPseudoExp n D (knapsackHalfInt k))
      (ρ : List (Fin n × Bool)),
      n - (dedupLits (ρ.map Prod.fst)).length ≤ remSlots →
      KnapsackRespectsPartial E ρ → 2 * t + 2 ≤ D →
      2 ^ ((D - 2 * t - 2) / 2) ≤
        (knHeavyCount t (π.sqTerms.map (·.poly) ++ π.axTerms.map (·.mult)) ρ) ^
          ((n + t) / (t + 1)) := by
  let polys := π.sqTerms.map (·.poly) ++ π.axTerms.map (·.mult)
  let r := (n + t) / (t + 1)
  have hdedup_le : ∀ vs : List (Fin n), (dedupLits vs).length ≤ n := fun vs => by
    have hnd : (dedupLits vs).Nodup := nodup_dedupLits vs
    simpa using kn_nodup_length_le_of_subset (dedupLits vs) (List.finRange n) hnd
      (fun v _ => List.mem_finRange v)
  have hdedup_cons : ∀ (v : Fin n) (vs : List (Fin n)), v ∉ vs →
      (dedupLits (v :: vs)).length = (dedupLits vs).length + 1 := fun v vs hv => by
    have hnd1 : (v :: dedupLits vs).Nodup :=
      List.nodup_cons.mpr ⟨fun hm => hv (mem_dedupLits.mp hm), nodup_dedupLits vs⟩
    have hle1 : (v :: dedupLits vs).length ≤ (dedupLits (v :: vs)).length := by
      refine kn_nodup_length_le_of_subset _ _ hnd1 fun x hx => ?_
      rw [mem_dedupLits, List.mem_cons]
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Or.inl rfl
      · exact Or.inr (mem_dedupLits.mp hx')
    have hle2 : (dedupLits (v :: vs)).length ≤ (v :: dedupLits vs).length := by
      refine kn_nodup_length_le_of_subset _ _ (nodup_dedupLits _) fun x hx => ?_
      rw [mem_dedupLits, List.mem_cons] at hx
      rw [List.mem_cons]
      rcases hx with rfl | hx'
      · exact Or.inl rfl
      · exact Or.inr (mem_dedupLits.mpr hx')
    simp only [List.length_cons] at hle1 hle2; omega
  have hceil : n ≤ r * (t + 1) := by
    have hdiv := Nat.div_add_mod (n + t) (t + 1)
    have hmod : (n + t) % (t + 1) ≤ t := Nat.lt_succ_iff.mp (Nat.mod_lt (n + t) (Nat.succ_pos t))
    dsimp only [r]; rw [Nat.mul_comm] at hdiv; omega
  intro D
  induction D using Nat.strong_induction_on with
  | h D ihD =>
      intro remSlots
      induction remSlots with
      | zero =>
          intro E ρ hslots hρ hD
          by_cases hbase : D < 2 * t + 4
          · have hz : (D - 2 * t - 2) / 2 = 0 := by omega
            rw [hz, Nat.pow_zero]
            exact Nat.one_le_pow _ _ (kn_heavyCount_pos_of_blocked E hD π ρ hρ)
          · exfalso
            have hS := kn_heavyCount_pos_of_blocked E hD π ρ hρ
            change 1 ≤ knHeavyCount t polys ρ at hS
            have hne : knHeavyVarLists t polys ρ ≠ [] := by
              intro hemp; have h0 := knHeavyVarLists_length t polys ρ
              rw [hemp, List.length_nil] at h0; omega
            have hnd : ∀ vs ∈ knHeavyVarLists t polys ρ, vs.Nodup := by
              intro vs hvs
              rcases List.mem_flatMap.mp hvs with ⟨p, _, hmvs⟩
              rcases List.mem_map.mp hmvs with ⟨m, _, rfl⟩
              exact nodup_of_isMonoSorted m.sorted
            have hlen : ∀ vs ∈ knHeavyVarLists t polys ρ, t < vs.length := by
              intro vs hvs
              rcases List.mem_flatMap.mp hvs with ⟨p, _, hmvs⟩
              rcases List.mem_map.mp hmvs with ⟨m, hm, rfl⟩
              exact (kn_mem_heavyMonos_iff.mp hm).2
            obtain ⟨v, _, hcnt_pos⟩ := kn_heavy_var_exists hn (knHeavyVarLists t polys ρ) hne hnd hlen
            have hnin : ∀ b, (v, b) ∉ ρ := fun b hmem => by
              have hne_f : (knHeavyVarLists t polys ρ).filter (fun vs => decide (v ∈ vs)) ≠ [] := by
                intro he; rw [he, List.length_nil] at hcnt_pos; omega
              obtain ⟨vs, hvs⟩ := List.exists_mem_of_ne_nil _ hne_f
              rw [List.mem_filter, decide_eq_true_eq] at hvs
              rcases List.mem_flatMap.mp hvs.1 with ⟨p, _, hmvs⟩
              rcases List.mem_map.mp hmvs with ⟨m, hm, rfl⟩
              exact kn_not_mem_restrictQMLPoly ρ p hmem
                ((QMLPoly.mem_distinctMonos_iff _ _).mpr (kn_mem_heavyMonos_iff.mp hm).1) hvs.2
            have hnin_fst : v ∉ ρ.map Prod.fst := by
              intro hm; rcases List.mem_map.mp hm with ⟨⟨w, b⟩, hmem, rfl⟩; exact hnin b hmem
            have hlen_gt := hdedup_cons v (ρ.map Prod.fst) hnin_fst
            have hle_n := hdedup_le (v :: ρ.map Prod.fst)
            omega
      | succ remSlots' ihRem =>
          intro E ρ hslots hρ hD
          by_cases hbase : D < 2 * t + 4
          · have hz : (D - 2 * t - 2) / 2 = 0 := by omega
            rw [hz, Nat.pow_zero]
            exact Nat.one_le_pow _ _ (kn_heavyCount_pos_of_blocked E hD π ρ hρ)
          · have hD24 : 2 * t + 4 ≤ D := Nat.le_of_not_lt hbase
            have hS := kn_heavyCount_pos_of_blocked E hD π ρ hρ
            change 1 ≤ knHeavyCount t polys ρ at hS
            have hne : knHeavyVarLists t polys ρ ≠ [] := by
              intro hemp; have h0 := knHeavyVarLists_length t polys ρ
              rw [hemp, List.length_nil] at h0; omega
            have hnd : ∀ vs ∈ knHeavyVarLists t polys ρ, vs.Nodup := by
              intro vs hvs
              rcases List.mem_flatMap.mp hvs with ⟨p, _, hmvs⟩
              rcases List.mem_map.mp hmvs with ⟨m, _, rfl⟩
              exact nodup_of_isMonoSorted m.sorted
            have hlen : ∀ vs ∈ knHeavyVarLists t polys ρ, t < vs.length := by
              intro vs hvs
              rcases List.mem_flatMap.mp hvs with ⟨p, _, hmvs⟩
              rcases List.mem_map.mp hmvs with ⟨m, hm, rfl⟩
              exact (kn_mem_heavyMonos_iff.mp hm).2
            obtain ⟨v, hv_ratio, hcnt_pos⟩ :=
              kn_heavy_var_exists hn (knHeavyVarLists t polys ρ) hne hnd hlen
            have hnin : ∀ b, (v, b) ∉ ρ := fun b hmem => by
              have hne_f : (knHeavyVarLists t polys ρ).filter (fun vs => decide (v ∈ vs)) ≠ [] := by
                intro he; rw [he, List.length_nil] at hcnt_pos; omega
              obtain ⟨vs, hvs⟩ := List.exists_mem_of_ne_nil _ hne_f
              rw [List.mem_filter, decide_eq_true_eq] at hvs
              rcases List.mem_flatMap.mp hvs.1 with ⟨p, _, hmvs⟩
              rcases List.mem_map.mp hmvs with ⟨m, hm, rfl⟩
              exact kn_not_mem_restrictQMLPoly ρ p hmem
                ((QMLPoly.mem_distinctMonos_iff _ _).mpr (kn_mem_heavyMonos_iff.mp hm).1) hvs.2
            have hnin_fst : v ∉ ρ.map Prod.fst := by
              intro hm; rcases List.mem_map.mp hm with ⟨⟨w, b⟩, hmem, rfl⟩; exact hnin b hmem
            have hslots' : n - (dedupLits (((v, true) :: ρ).map Prod.fst)).length ≤ remSlots' := by
              simp only [List.map_cons]
              rw [hdedup_cons v (ρ.map Prod.fst) hnin_fst]
              omega
            have hnonneg_v : 0 ≤ E.eval (QMLPoly.ofLit ⟨v, false⟩) :=
              knapsackPseudo_eval_ofLit_nonneg E (by omega) ⟨v, false⟩
            rcases lt_or_eq_of_le hnonneg_v with hpos | hz
            · let E' := knapsackPseudoCondition E (by omega) (QMLPoly.ofLit ⟨v, false⟩)
                (QMLPoly.maxDeg_ofLit_le _) (QMLPoly.ofLit_mul_self_equiv _) hpos
              have hρ' := knapsackRespectsPartial_restrictFalse E (by omega) v hpos hρ
              have hD' : D - 2 < D := by omega
              have hD'_ge : 2 * t + 2 ≤ D - 2 := by omega
              have hih := ihD (D - 2) hD' (n - (dedupLits (((v, false) :: ρ).map Prod.fst)).length)
                E' ((v, false) :: ρ) (le_refl _) hρ' hD'_ge
              let c := ((knHeavyVarLists t polys ρ).filter (fun vs => decide (v ∈ vs))).length
              let S' := knHeavyCount t polys ((v, false) :: ρ)
              let S := knHeavyCount t polys ρ
              have hSc : S' + c ≤ S := by
                dsimp only [S', c, S]
                rw [knHeavyVarLists_filter_length]
                dsimp only [knHeavyCount]
                clear hih hρ' hnonneg_v hslots' hnin_fst hnin hv_ratio hcnt_pos
                induction polys with
                | nil => simp
                | cons p ps ihp =>
                    simp only [List.map_cons, List.sum_cons] at ihp ⊢
                    have hstep : restrictQMLPoly ((v, false) :: ρ) p =
                        qmlRestrictVar v false (restrictQMLPoly ρ p) := rfl
                    rw [hstep]
                    have h1 := kn_heavyMonos_restrictVar_false_le t v (restrictQMLPoly ρ p)
                    omega
              have hS_rc : S ≤ r * c := by
                have h1 : (t + 1) * S ≤ n * c := by
                  have hlen_eq := knHeavyVarLists_length t polys ρ
                  change (t + 1) * (knHeavyVarLists t polys ρ).length ≤ n * c at hv_ratio
                  simpa [hlen_eq] using hv_ratio
                have h2 : n * c ≤ r * (t + 1) * c := Nat.mul_le_mul_right c hceil
                have h3 : (t + 1) * S ≤ (t + 1) * (r * c) := by
                  calc (t + 1) * S ≤ n * c := h1
                    _ ≤ r * (t + 1) * c := h2
                    _ = (t + 1) * (r * c) := by ring
                exact Nat.le_of_mul_le_mul_left h3 (Nat.succ_pos t)
              have hS'_rc : S' ≤ r * c := Nat.le_trans (by omega) hS_rc
              have hdb := nat_binomial_doubling (Nat.div_pos (by omega) (Nat.succ_pos t)) hS'_rc
              have hpow_le : (S' + c) ^ r ≤ S ^ r := Nat.pow_le_pow_left hSc r
              have hexp : (D - 2 * t - 2) / 2 = (D - 2 - 2 * t - 2) / 2 + 1 := by omega
              rw [hexp, Nat.pow_succ']
              exact Nat.le_trans (Nat.mul_le_mul_left 2 hih) (Nat.le_trans hdb hpow_le)
            · have hρ' := knapsackRespectsPartial_cons_true E v hz.symm hρ
              have hih := ihRem E ((v, true) :: ρ) hslots' hρ' hD
              have hle : knHeavyCount t polys ((v, true) :: ρ) ≤ knHeavyCount t polys ρ := by
                dsimp only [knHeavyCount]
                clear hih hρ' hz hnonneg_v hslots' hnin_fst hnin hv_ratio hcnt_pos
                induction polys with
                | nil => simp
                | cons p ps ihp =>
                    simp only [List.map_cons, List.sum_cons] at ihp ⊢
                    have hstep : restrictQMLPoly ((v, true) :: ρ) p =
                        qmlRestrictVar v true (restrictQMLPoly ρ p) := rfl
                    rw [hstep]
                    have h1 := kn_heavyMonos_restrictVar_true_le t v (restrictQMLPoly ρ p)
                    omega
              exact Nat.le_trans hih (Nat.pow_le_pow_left hle r)

/-- **Atserias–Hakoniemi Degree-to-Size Transfer for Knapsack `SoS`
(`knapsack_sos_degree_to_monomial_size_lb`):**
if `KnapsackSoSPseudoExp n D (k + 1 / 2)` holds with `2 * t + 2 ≤ D`, every
`PolySoSRefutation (knapsackPolySystem n k)` satisfies
`2 ^ (((D - 2 * t - 2) / 2) / ((n + t) / (t + 1))) ≤ π.monomialSize`. -/
theorem knapsack_sos_degree_to_monomial_size_lb {n k D t : Nat} (hn : 0 < n)
    (E : KnapsackSoSPseudoExp n D (knapsackHalfInt k)) (ht : 2 * t + 2 ≤ D)
    (π : PolySoSRefutation (knapsackPolySystem n k)) :
    2 ^ (((D - 2 * t - 2) / 2) / ((n + t) / (t + 1))) ≤ π.monomialSize := by
  let r := (n + t) / (t + 1)
  have hr_pos : 0 < r := Nat.div_pos (by omega) (Nat.succ_pos t)
  have hρ0 : KnapsackRespectsPartial E [] := fun _ h => nomatch h
  have hind := kn_ratio_induction hn π D n E [] (by simp) hρ0 ht
  have hnil : knHeavyCount t (π.sqTerms.map (·.poly) ++ π.axTerms.map (·.mult)) [] ≤
      π.monomialSize := by
    dsimp only [knHeavyCount, restrictQMLPoly, List.foldr_nil, PolySoSRefutation.monomialSize]
    rw [List.map_append, List.sum_append]
    have hsum_foldl : ∀ {α : Type} (xs : List α) (f : α → Nat),
        (xs.map f).sum = xs.foldl (fun s x => s + f x) 0 := by
      intro α xs f
      induction xs with
      | nil => simp
      | cons x rest ih =>
          simp only [List.map_cons, List.sum_cons, List.foldl_cons, Nat.zero_add, ih]
          exact (foldl_add_shift rest f (f x)).symm
    rw [hsum_foldl (π.sqTerms.map (·.poly)), List.foldl_map]
    rw [hsum_foldl (π.axTerms.map (·.mult)), List.foldl_map]
    have hle_heavy : ∀ p : QMLPoly n, (heavyMonos t p).length ≤ p.distinctMonoCount :=
      fun p => List.length_filter_le _ _
    exact Nat.add_le_add
      (foldl_add_le_of_le π.sqTerms (fun s => (heavyMonos t s.poly).length)
        (fun s => s.poly.distinctMonoCount) (fun s _ => hle_heavy s.poly))
      (foldl_add_le_of_le π.axTerms (fun s => (heavyMonos t s.mult).length)
        (fun s => s.mult.distinctMonoCount) (fun s _ => hle_heavy s.mult))
  have hcomb : 2 ^ ((D - 2 * t - 2) / 2) ≤ π.monomialSize ^ r :=
    Nat.le_trans hind (Nat.pow_le_pow_left hnil r)
  let q := ((D - 2 * t - 2) / 2) / r
  have hq_mul : q * r ≤ (D - 2 * t - 2) / 2 := Nat.div_mul_le_self _ _
  have hpow : (2 ^ q) ^ r ≤ π.monomialSize ^ r := by
    rw [← Nat.pow_mul]
    exact Nat.le_trans (Nat.pow_le_pow_right (by omega) hq_mul) hcomb
  exact (Nat.pow_le_pow_iff_left (Nat.ne_of_gt hr_pos)).mp hpow

/-- Quadratic Atserias–Hakoniemi corollary for Knapsack `PolySoSRefutation` (`4 ≤ D`):
`2 ^ (((D - 2) / 4) ^ 2 / (2 * (n + D))) ≤ π.monomialSize`. -/
theorem knapsack_sos_degree_to_monomial_size_lb_quad {n k D : Nat} (hn : 0 < n) (hD : 4 ≤ D)
    (E : KnapsackSoSPseudoExp n D (knapsackHalfInt k))
    (π : PolySoSRefutation (knapsackPolySystem n k)) :
    2 ^ (((D - 2) / 4) ^ 2 / (2 * (n + D))) ≤ π.monomialSize := by
  let t := (D - 2) / 4
  have ht : 2 * t + 2 ≤ D := by dsimp only [t]; omega
  have hlb := knapsack_sos_degree_to_monomial_size_lb hn E ht π
  have hexp : ((D - 2) / 4) ^ 2 / (2 * (n + D)) ≤
      ((D - 2 * t - 2) / 2) / ((n + t) / (t + 1)) := by
    by_cases ht0 : t = 0
    · change t ^ 2 / (2 * (n + D)) ≤ ((D - 2 * t - 2) / 2) / ((n + t) / (t + 1))
      rw [ht0]; simp
    · have ht_pos : 0 < t := Nat.pos_of_ne_zero ht0
      have h1 : t ≤ (D - 2 * t - 2) / 2 := by dsimp only [t]; omega
      have hr_pos : 0 < (n + t) / (t + 1) := Nat.div_pos (by omega) (Nat.succ_pos t)
      have hdiv_ub : (n + t) / (t + 1) ≤ (n + D) / t := by
        calc (n + t) / (t + 1) ≤ (n + t) / t := Nat.div_le_div_left (Nat.le_succ t) ht_pos
          _ ≤ (n + D) / t := Nat.div_le_div_right (by omega)
      have hstep : t / ((n + D) / t) ≤ ((D - 2 * t - 2) / 2) / ((n + t) / (t + 1)) :=
        Nat.le_trans (Nat.div_le_div_left hdiv_ub hr_pos) (Nat.div_le_div_right h1)
      have hq_pos : 0 < (n + D) / t := Nat.div_pos (by dsimp only [t]; omega) ht_pos
      have htm : ((n + D) / t) * t ≤ n + D := Nat.div_mul_le_self _ _
      have hdiv_eq : (t * t) / (2 * (n + D)) ≤ t / ((n + D) / t) := by
        calc (t * t) / (2 * (n + D)) ≤ (t * t) / (n + D) := Nat.div_le_div_left (by omega) (by omega)
          _ ≤ (t * t) / (((n + D) / t) * t) :=
              Nat.div_le_div_left htm (Nat.mul_pos hq_pos ht_pos)
          _ = t / ((n + D) / t) := by
              rw [Nat.mul_comm ((n + D) / t) t, Nat.mul_div_mul_left _ _ ht_pos]
      change t ^ 2 / (2 * (n + D)) ≤ _
      rw [Nat.pow_two t]
      exact Nat.le_trans hdiv_eq hstep
  exact Nat.le_trans (Nat.pow_le_pow_right (by omega) hexp) hlb

/-- **Exponential `2 ^ Ω(n)` `SoS` Size Lower Bound on Knapsack (`grigoriev_knapsack_sos_exp_size_lb`):**
for all `n ≥ 256`, every `PolySoSRefutation (knapsackPolySystem n (n / 2))` requires degree at
least `n` and exponential monomial/proof size at least `2 ^ (n / 256)`. -/
theorem grigoriev_knapsack_sos_exp_size_lb {n : Nat} (hn : 256 ≤ n)
    (π : PolySoSRefutation (knapsackPolySystem n (n / 2))) :
    n ≤ π.degree ∧ 2 ^ (n / 256) ≤ π.monomialSize ∧ 2 ^ (n / 256) ≤ π.size := by
  have hk : n / 2 < n := Nat.div_lt_self (by omega) (by decide)
  have hdeg := (grigoriev_knapsack_half_linear_sos_degree_lb (by omega)).2 π
  let E := knapsackPE_is_pseudoExp n (n / 2) hk
  let D := 2 * min (n / 2 + 1) (min (n - n / 2) (n / 2))
  have hD_eq : D = 2 * (n / 2) := by dsimp only [D]; omega
  have hD_ge : n - 1 ≤ D := by omega
  have hD4 : 4 ≤ D := by omega
  have hquad := knapsack_sos_degree_to_monomial_size_lb_quad (by omega) hD4 E π
  have hD_le_n : D ≤ n := by omega
  have h1 : n / 6 ≤ (D - 2) / 4 := by omega
  have h2 : (n / 6) * (n / 6) ≤ ((D - 2) / 4) ^ 2 := by
    rw [Nat.pow_two]; exact Nat.mul_le_mul h1 h1
  have h3 : 2 * (n + D) ≤ 4 * n := by omega
  have h4 : (n / 6) * (n / 6) / (4 * n) ≤ ((D - 2) / 4) ^ 2 / (2 * (n + D)) :=
    Nat.le_trans (Nat.div_le_div_left h3 (by omega)) (Nat.div_le_div_right h2)
  have h5 : n / 256 ≤ (n / 6) * (n / 6) / (4 * n) := by
    have ha : 4 * n ≤ 25 * (n / 6) := by omega
    have hb : 25 * (n / 256) ≤ n / 6 := by omega
    have hmul : (n / 256) * (4 * n) ≤ (n / 6) * (n / 6) := by
      calc (n / 256) * (4 * n) ≤ (n / 256) * (25 * (n / 6)) := Nat.mul_le_mul_left _ ha
        _ = (25 * (n / 256)) * (n / 6) := by ring
        _ ≤ (n / 6) * (n / 6) := Nat.mul_le_mul_right _ hb
    exact (Nat.le_div_iff_mul_le (by omega)).mpr hmul
  have hmono : 2 ^ (n / 256) ≤ π.monomialSize :=
    le_trans (Nat.pow_le_pow_right (by omega) (le_trans h5 h4)) hquad
  exact ⟨hdeg, hmono, le_trans hmono π.monomialSize_le_size⟩

/-! ## Section 3: Polynomial-Size `SoS` Refutation of Weak `BPHP_n^M` -/

/-- Multilinear product of literal polynomials `∏_{l ∈ ls} litPoly l` in `QMLPoly V`. -/
def litProdPoly {V : Nat} : List (Lit V) → QMLPoly V
  | [] => QMLPoly.one V
  | l :: ls => (QMLPoly.ofLit l).mul (litProdPoly ls)

/-- Evaluating `litProdPoly ls` on `α` yields `1` iff all literals in `ls` are satisfied. -/
theorem litProdPoly_evalQ {V : Nat} (ls : List (Lit V)) (α : Assignment V) :
    (litProdPoly ls).evalQ α = if ls.all (fun l => l.eval α) then 1 else 0 := by
  induction ls with
  | nil => simp [litProdPoly]
  | cons l rest ih =>
      simp only [litProdPoly, QMLPoly.evalQ_mul, ih, List.all_cons]
      have hl : (QMLPoly.ofLit l).evalQ α = if l.eval α then 1 else 0 := by
        rw [QMLPoly.ofLit, QMLPoly.evalQ_ofMLPoly, litPoly_eval]
        cases l.eval α <;> simp
      rw [hl]
      by_cases h1 : l.eval α = true <;> by_cases h2 : rest.all (fun l => l.eval α) = true <;>
        simp [h1, h2]

private theorem qmlPoly_ofLit_terms_length_le {V : Nat} (l : Lit V) :
    (QMLPoly.ofLit l).terms.length ≤ 2 := by
  cases hs : l.sign <;>
    simp [QMLPoly.ofLit, QMLPoly.ofMLPoly, litPoly, MLPoly.var, hs]

private theorem qmlPoly_mul_terms_length_le {V : Nat} (p q : QMLPoly V) :
    (p.mul q).terms.length ≤ p.terms.length * q.terms.length := by
  dsimp only [QMLPoly.mul]
  have hgen : ∀ (xs : List (Monomial V × ℚ)) (ys : List (Monomial V × ℚ)),
      (xs.flatMap (fun mc₁ => ys.map (fun mc₂ => (mc₁.1.mul mc₂.1, mc₁.2 * mc₂.2)))).length =
        xs.length * ys.length := by
    intro xs ys
    induction xs with
    | nil => simp
    | cons x rest ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons]
        ring
  exact le_of_eq (hgen p.terms q.terms)

/-- `litProdPoly ls` contains at most `2 ^ ls.length` syntactic terms. -/
theorem litProdPoly_terms_length_le {V : Nat} (ls : List (Lit V)) :
    (litProdPoly ls).terms.length ≤ 2 ^ ls.length := by
  induction ls with
  | nil => simp [litProdPoly, QMLPoly.one]
  | cons l rest ih =>
      dsimp only [litProdPoly]
      calc ((QMLPoly.ofLit l).mul (litProdPoly rest)).terms.length
          ≤ (QMLPoly.ofLit l).terms.length * (litProdPoly rest).terms.length :=
            qmlPoly_mul_terms_length_le _ _
        _ ≤ 2 * 2 ^ rest.length := Nat.mul_le_mul (qmlPoly_ofLit_terms_length_le l) ih
        _ = 2 ^ (rest.length + 1) := by rw [Nat.pow_succ']

/-- `litProdPoly ls` has syntactic degree at most `ls.length`. -/
theorem litProdPoly_maxDeg_le {V : Nat} (ls : List (Lit V)) :
    (litProdPoly ls).maxDeg ≤ ls.length := by
  induction ls with
  | nil => simp [litProdPoly, QMLPoly.maxDeg, QMLPoly.one, Monomial.one, Monomial.deg]
  | cons l rest ih =>
      dsimp only [litProdPoly, List.length_cons]
      have hm := QMLPoly.maxDeg_mul_le (QMLPoly.ofLit l) (litProdPoly rest)
      have hl := QMLPoly.maxDeg_ofLit_le l
      omega

/-- Literal list for the `2n`-bit indicator of pigeon `i` mapping to hole `(a₀, a₁)`. -/
def bphpIndLits (n M : Nat) (i : Fin M) (a₀ a₁ : Fin (2 ^ n)) : List (Lit (M * n + M * n)) :=
  ((List.finRange n).map fun k => ⟨leftVar (pigeonVar0 n M i k), bitEncode n a₀ k⟩) ++
  ((List.finRange n).map fun k => ⟨rightVar (pigeonVar1 n M i k), bitEncode n a₁ k⟩)

/-- `bphpIndLits n M i a₀ a₁` has length `2 * n`. -/
theorem bphpIndLits_length (n M : Nat) (i : Fin M) (a₀ a₁ : Fin (2 ^ n)) :
    (bphpIndLits n M i a₀ a₁).length = 2 * n := by
  simp [bphpIndLits]; omega

/-- Polynomial indicator `I(i, a₀, a₁)` for pigeon `i` hitting `(a₀, a₁)` in `bphpCNF n n M`. -/
def bphpIndPoly (n M : Nat) (i : Fin M) (a₀ a₁ : Fin (2 ^ n)) : QMLPoly (M * n + M * n) :=
  litProdPoly (bphpIndLits n M i a₀ a₁)

private theorem lit_eval_eq_bit_left {n M : Nat} (i : Fin M) (a₀ : Fin (2 ^ n)) (k : Fin n)
    (α₀ : Assignment (M * n)) (α₁ : Assignment (M * n)) :
    (⟨leftVar (pigeonVar0 n M i k), bitEncode n a₀ k⟩ : Lit (M * n + M * n)).eval
      (joinAssign α₀ α₁) = true ↔ α₀ (pigeonVar0 n M i k) = bitEncode n a₀ k := by
  dsimp only [Lit.eval]
  rw [joinAssign_left]
  cases α₀ (pigeonVar0 n M i k) <;> cases bitEncode n a₀ k <;> decide

private theorem lit_eval_eq_bit_right {n M : Nat} (i : Fin M) (a₁ : Fin (2 ^ n)) (k : Fin n)
    (α₀ : Assignment (M * n)) (α₁ : Assignment (M * n)) :
    (⟨rightVar (pigeonVar1 n M i k), bitEncode n a₁ k⟩ : Lit (M * n + M * n)).eval
      (joinAssign α₀ α₁) = true ↔ α₁ (pigeonVar1 n M i k) = bitEncode n a₁ k := by
  dsimp only [Lit.eval]
  rw [joinAssign_right]
  cases α₁ (pigeonVar1 n M i k) <;> cases bitEncode n a₁ k <;> decide

private theorem bphpIndPoly_evalQ_iff {n M : Nat} (i : Fin M) (a₀ a₁ : Fin (2 ^ n))
    (α₀ : Assignment (M * n)) (α₁ : Assignment (M * n)) :
    (bphpIndPoly n M i a₀ a₁).evalQ (joinAssign α₀ α₁) =
      if decodePigeon0 n M α₀ i = a₀ ∧ decodePigeon1 n M α₁ i = a₁ then 1 else 0 := by
  dsimp only [bphpIndPoly]
  rw [litProdPoly_evalQ]
  have hall_iff : (bphpIndLits n M i a₀ a₁).all (fun l => l.eval (joinAssign α₀ α₁)) = true ↔
      decodePigeon0 n M α₀ i = a₀ ∧ decodePigeon1 n M α₁ i = a₁ := by
    rw [List.all_eq_true, decodePigeon0, decodePigeon1, bitDecode_eq_iff, bitDecode_eq_iff]
    dsimp only [bphpIndLits]
    constructor
    · intro h
      refine ⟨fun k => ?_, fun k => ?_⟩
      · exact (lit_eval_eq_bit_left i a₀ k α₀ α₁).mp
          (h _ (List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)))
      · exact (lit_eval_eq_bit_right i a₁ k α₀ α₁).mp
          (h _ (List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)))
    · rintro ⟨h0, h1⟩ l hl
      rcases List.mem_append.mp hl with hl0 | hl1
      · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hl0
        exact (lit_eval_eq_bit_left i a₀ k α₀ α₁).mpr (h0 k)
      · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hl1
        exact (lit_eval_eq_bit_right i a₁ k α₀ α₁).mpr (h1 k)
  by_cases hc : decodePigeon0 n M α₀ i = a₀ ∧ decodePigeon1 n M α₁ i = a₁
  · have ht : (bphpIndLits n M i a₀ a₁).all (fun l => l.eval (joinAssign α₀ α₁)) = true :=
      hall_iff.mpr hc
    simp [hc, ht]
  · have hf : (bphpIndLits n M i a₀ a₁).all (fun l => l.eval (joinAssign α₀ α₁)) = false := by
      cases hb : (bphpIndLits n M i a₀ a₁).all (fun l => l.eval (joinAssign α₀ α₁)) with
      | false => rfl
      | true => exact absurd (hall_iff.mp hb) hc
    simp [hc, hf]

private def joinAssignLeft {m₁ m₂ : Nat} (α : Assignment (m₁ + m₂)) : Assignment m₁ :=
  fun i => α (leftVar i)

private def joinAssignRight {m₁ m₂ : Nat} (α : Assignment (m₁ + m₂)) : Assignment m₂ :=
  fun j => α (rightVar j)

private theorem joinAssign_split {m₁ m₂ : Nat} (α : Assignment (m₁ + m₂)) :
    joinAssign (joinAssignLeft α) (joinAssignRight α) = α := by
  funext v
  by_cases hv : v.val < m₁
  · have heq : leftVar ⟨v.val, hv⟩ = v := Fin.ext rfl
    calc joinAssign (joinAssignLeft α) (joinAssignRight α) v
        = joinAssign (joinAssignLeft α) (joinAssignRight α) (leftVar ⟨v.val, hv⟩) := by rw [heq]
      _ = α (leftVar ⟨v.val, hv⟩) := joinAssign_left _ _ _
      _ = α v := by rw [heq]
  · have heq : rightVar ⟨v.val - m₁, by omega⟩ = v := Fin.ext (by dsimp [rightVar]; omega)
    calc joinAssign (joinAssignLeft α) (joinAssignRight α) v
        = joinAssign (joinAssignLeft α) (joinAssignRight α) (rightVar ⟨v.val - m₁, by omega⟩) := by
            rw [heq]
      _ = α (rightVar ⟨v.val - m₁, by omega⟩) := joinAssign_right _ _ _
      _ = α v := by rw [heq]

/-- All hole pairs `(a₀, a₁) : Fin (2 ^ n) × Fin (2 ^ n)`. -/
def allHoles (n : Nat) : List (Fin (2 ^ n) × Fin (2 ^ n)) :=
  (List.finRange (2 ^ n)).flatMap fun a₀ =>
    (List.finRange (2 ^ n)).map fun a₁ => (a₀, a₁)

/-- `allHoles n` has length `2 ^ (2 * n)` and no duplicates. -/
theorem allHoles_spec (n : Nat) :
    (allHoles n).length = 2 ^ (2 * n) ∧ (allHoles n).Nodup ∧
      ∀ a : Fin (2 ^ n) × Fin (2 ^ n), a ∈ allHoles n := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [allHoles]
    have h1 : ∀ a₀ : Fin (2 ^ n), ((List.finRange (2 ^ n)).map fun a₁ => (a₀, a₁)).length = 2 ^ n := by
      intro _; simp
    have hflat : ∀ (xs : List (Fin (2 ^ n))),
        (xs.flatMap (fun a₀ => (List.finRange (2 ^ n)).map fun a₁ => (a₀, a₁))).length =
          xs.length * 2 ^ n := by
      intro xs
      induction xs with
      | nil => simp
      | cons x rest ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_finRange,
            ih, List.length_cons]
          ring
    rw [hflat, List.length_finRange, ← Nat.pow_add, ← two_mul]
  · dsimp only [allHoles]
    have hnd : ∀ xs : List (Fin (2 ^ n)), xs.Nodup →
        (xs.flatMap (fun a₀ => (List.finRange (2 ^ n)).map fun a₁ => (a₀, a₁))).Nodup := by
      intro xs hxs
      induction xs with
      | nil => simp
      | cons x rest ih =>
          obtain ⟨hx, hrest⟩ := List.nodup_cons.mp hxs
          simp only [List.flatMap_cons, List.nodup_append]
          refine ⟨(List.nodup_finRange _).map (fun a b h => by cases h; rfl), ih hrest, ?_⟩
          intro ⟨u, v⟩ hm1 ⟨u₂, v₂⟩ hm2 heq
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          simp only [List.mem_map] at hm1
          obtain ⟨_, _, hm1'⟩ := hm1
          cases hm1'
          simp only [List.mem_flatMap, List.mem_map] at hm2
          obtain ⟨y, hy, _, _, heq2⟩ := hm2
          cases heq2
          exact hx hy
    exact hnd (List.finRange (2 ^ n)) (List.nodup_finRange _)
  · intro ⟨a₀, a₁⟩
    simp [allHoles]

/-- Sum of `I(i, a₀, a₁)` over all pigeons `i : Fin M` for hole `(a₀, a₁)`. -/
def bphpHoleSum (n M : Nat) (a₀ a₁ : Fin (2 ^ n)) : QMLPoly (M * n + M * n) :=
  (List.finRange M).foldr (fun i acc => (bphpIndPoly n M i a₀ a₁).add acc) (QMLPoly.zero _)

private theorem bphpHoleSum_terms_length_le (n M : Nat) (a₀ a₁ : Fin (2 ^ n)) :
    (bphpHoleSum n M a₀ a₁).terms.length ≤ M * 2 ^ (2 * n) := by
  dsimp only [bphpHoleSum]
  have hgen : ∀ xs : List (Fin M),
      (xs.foldr (fun i acc => (bphpIndPoly n M i a₀ a₁).add acc) (QMLPoly.zero _)).terms.length ≤
        xs.length * 2 ^ (2 * n) := by
    intro xs
    induction xs with
    | nil => simp [QMLPoly.zero]
    | cons x rest ih =>
        have hind : (bphpIndPoly n M x a₀ a₁).terms.length ≤ 2 ^ (2 * n) := by
          dsimp only [bphpIndPoly]
          have h := litProdPoly_terms_length_le (bphpIndLits n M x a₀ a₁)
          rwa [bphpIndLits_length] at h
        simp only [List.foldr_cons, QMLPoly.add, List.length_cons]
        calc ((bphpIndPoly n M x a₀ a₁).terms ++
              (rest.foldr (fun i acc => (bphpIndPoly n M i a₀ a₁).add acc)
                (QMLPoly.zero (M * n + M * n))).terms).length
            = (bphpIndPoly n M x a₀ a₁).terms.length +
                (rest.foldr (fun i acc => (bphpIndPoly n M i a₀ a₁).add acc)
                  (QMLPoly.zero (M * n + M * n))).terms.length := List.length_append
          _ ≤ 2 ^ (2 * n) + rest.length * 2 ^ (2 * n) := Nat.add_le_add hind ih
          _ = (rest.length + 1) * 2 ^ (2 * n) := by ring
  simpa [List.length_finRange] using hgen (List.finRange M)

private theorem kn_bphp_lit0_eval (n₀ n₁ M : Nat) (p : Fin M) (a₀ : Fin (2 ^ n₀))
    (k : Fin n₀) (α₀ : Assignment (M * n₀)) (α₁ : Assignment (M * n₁)) :
    (⟨leftVar (pigeonVar0 n₀ M p k), !(bitEncode n₀ a₀ k)⟩ :
      Lit (M * n₀ + M * n₁)).eval (joinAssign α₀ α₁) = true ↔
      α₀ (pigeonVar0 n₀ M p k) ≠ bitEncode n₀ a₀ k := by
  dsimp only [Lit.eval]
  rw [joinAssign_left]
  cases α₀ (pigeonVar0 n₀ M p k) <;> cases bitEncode n₀ a₀ k <;> decide

private theorem kn_bphp_lit1_eval (n₀ n₁ M : Nat) (p : Fin M) (a₁ : Fin (2 ^ n₁))
    (k : Fin n₁) (α₀ : Assignment (M * n₀)) (α₁ : Assignment (M * n₁)) :
    (⟨rightVar (pigeonVar1 n₁ M p k), !(bitEncode n₁ a₁ k)⟩ :
      Lit (M * n₀ + M * n₁)).eval (joinAssign α₀ α₁) = true ↔
      α₁ (pigeonVar1 n₁ M p k) ≠ bitEncode n₁ a₁ k := by
  dsimp only [Lit.eval]
  rw [joinAssign_right]
  cases α₁ (pigeonVar1 n₁ M p k) <;> cases bitEncode n₁ a₁ k <;> decide

private theorem ite_pos_val {c : Prop} [Decidable c] {α : Type} (x y : α) (h : c) :
    (if c then x else y) = x := by
  split_ifs; rfl

private theorem ite_neg_val {c : Prop} [Decidable c] {α : Type} (x y : α) (h : ¬ c) :
    (if c then x else y) = y := by
  split_ifs; rfl

/-- Explicit polynomial-size `SoSProof` of `bphpCNF n n (2 ^ (2 * n) + 1)` using `2n`-bit
hole indicators and the identity `(1 - S_a)^2 - (S_a^2 - S_a) = 1 - S_a`. -/
def bphpSoSProof (n : Nat) : SoSProof (bphpCNF n n (2 ^ (2 * n) + 1)) :=
  let M := 2 ^ (2 * n) + 1
  let V := M * n + M * n
  let sqTerms : List (SoSSquareTerm V) :=
    (allHoles n).map fun a =>
      ⟨1, zero_le_one, (QMLPoly.one V).sub (bphpHoleSum n M a.1 a.2)⟩
  let axTerms : List (SoSAxiomTerm V) :=
    (allEdgesList M).flatMap fun e =>
      (allHoles n).map fun a =>
        ⟨2, zero_le_two,
         (bphpIndPoly n M e.1.1 a.1 a.2).mul (bphpIndPoly n M e.1.2 a.1 a.2),
         bphpClause n n M e.1.1 e.1.2 a.1 a.2⟩
  { sqTerms := sqTerms
    axTerms := axTerms
    clauses_valid := by
      rw [List.all_eq_true]
      intro t ht
      rw [decide_eq_true_eq]
      dsimp only [axTerms] at ht
      rcases List.mem_flatMap.mp ht with ⟨e, he, hta⟩
      rcases List.mem_map.mp hta with ⟨a, _, rfl⟩
      dsimp only [bphpCNF, bphpClauseSpecs]
      refine List.mem_map.mpr ⟨(e, a.1, a.2), ?_, rfl⟩
      rw [List.mem_flatMap]
      refine ⟨e, mem_allEdgesList e, List.mem_flatMap.mpr
        ⟨a.1, List.mem_finRange a.1, List.mem_map.mpr ⟨a.2, List.mem_finRange a.2, rfl⟩⟩⟩
    refutes := by
      rw [QMLPoly.equivBool_eq_true_iff]
      refine qmlPoly_equiv_of_evalQ_eq fun α => ?_
      let α₀ := joinAssignLeft α
      let α₁ := joinAssignRight α
      have hα_eq : α = joinAssign α₀ α₁ := (joinAssign_split α).symm
      have hind_val : ∀ (i : Fin M) (a : Fin (2 ^ n) × Fin (2 ^ n)),
          (bphpIndPoly n M i a.1 a.2).evalQ α =
            if a = (decodePigeon0 n M α₀ i, decodePigeon1 n M α₁ i) then 1 else 0 := by
        intro i a
        rw [hα_eq, bphpIndPoly_evalQ_iff]
        by_cases ha : a = (decodePigeon0 n M α₀ i, decodePigeon1 n M α₁ i)
        · have h1 : decodePigeon0 n M α₀ i = a.1 ∧ decodePigeon1 n M α₁ i = a.2 := by
            rw [ha]; exact ⟨rfl, rfl⟩
          rw [ite_pos_val _ _ h1, ite_pos_val _ _ ha]
        · have h1 : ¬ (decodePigeon0 n M α₀ i = a.1 ∧ decodePigeon1 n M α₁ i = a.2) := by
            rintro ⟨h0, h1⟩; exact ha (Prod.ext h0.symm h1.symm)
          rw [ite_neg_val _ _ h1, ite_neg_val _ _ ha]
      have hS_val : ∀ (a : Fin (2 ^ n) × Fin (2 ^ n)),
          (bphpHoleSum n M a.1 a.2).evalQ α =
            (((List.finRange M).filter (fun i =>
              decide ((decodePigeon0 n M α₀ i, decodePigeon1 n M α₁ i) = a))).length : ℚ) := by
        intro a
        dsimp only [bphpHoleSum]
        have hfold : ∀ xs : List (Fin M),
            (xs.foldr (fun i acc => (bphpIndPoly n M i a.1 a.2).add acc)
              (QMLPoly.zero V)).evalQ α =
            ((xs.filter (fun i =>
              decide ((decodePigeon0 n M α₀ i, decodePigeon1 n M α₁ i) = a))).length : ℚ) := by
          intro xs
          induction xs with
          | nil =>
              simp [QMLPoly.evalQ, QMLPoly.zero, PNP.SheraliAdamsCore.ratSum]
          | cons i rest ih =>
              simp only [List.foldr_cons, QMLPoly.evalQ_add, ih, hind_val, List.filter_cons]
              by_cases he : (decodePigeon0 n M α₀ i, decodePigeon1 n M α₁ i) = a
              · have ha : a = (decodePigeon0 n M α₀ i, decodePigeon1 n M α₁ i) := he.symm
                have hdec : decide ((decodePigeon0 n M α₀ i, decodePigeon1 n M α₁ i) = a) = true :=
                  decide_eq_true he
                rw [ite_pos_val _ _ ha, ite_pos_val _ _ hdec, List.length_cons]
                push_cast; ring
              · have ha : a ≠ (decodePigeon0 n M α₀ i, decodePigeon1 n M α₁ i) := fun h => he h.symm
                have hdec : ¬ (decide ((decodePigeon0 n M α₀ i, decodePigeon1 n M α₁ i) = a) = true) :=
                  fun h => he (of_decide_eq_true h)
                rw [ite_neg_val _ _ ha, ite_neg_val _ _ hdec, zero_add]
        exact hfold (List.finRange M)
      have hsq_eval : (sqTerms.foldr
          (fun t acc => ((t.poly.mul t.poly).scale t.coeff).add acc) (QMLPoly.zero V)).evalQ α =
          ratSum (allHoles n) (fun a =>
            (1 - (bphpHoleSum n M a.1 a.2).evalQ α) * (1 - (bphpHoleSum n M a.1 a.2).evalQ α)) := by
        dsimp only [sqTerms]
        induction (allHoles n) with
        | nil => simp [PNP.SheraliAdamsCore.ratSum]
        | cons a rest ih =>
            simp only [List.map_cons, List.foldr_cons, QMLPoly.evalQ_add, QMLPoly.evalQ_scale,
              QMLPoly.evalQ_mul, qmlPoly_evalQ_sub, QMLPoly.evalQ_one,
              PNP.SheraliAdamsCore.ratSum_cons, ih]
            ring
      have hclause_eval : ∀ (e : EdgeIdx M) (a : Fin (2 ^ n) × Fin (2 ^ n)),
          2 * (((bphpIndPoly n M e.1.1 a.1 a.2).evalQ α *
              (bphpIndPoly n M e.1.2 a.1 a.2).evalQ α) *
              ((bphpIndPoly n M e.1.1 a.1 a.2).evalQ α *
              (bphpIndPoly n M e.1.2 a.1 a.2).evalQ α) *
              (QMLPoly.ofClause (bphpClause n n M e.1.1 e.1.2 a.1 a.2)).evalQ α) =
          -2 * ((bphpIndPoly n M e.1.1 a.1 a.2).evalQ α *
              (bphpIndPoly n M e.1.2 a.1 a.2).evalQ α) := by
        intro e a
        rw [hind_val e.1.1 a, hind_val e.1.2 a]
        by_cases h1 : a = (decodePigeon0 n M α₀ e.1.1, decodePigeon1 n M α₁ e.1.1)
        · by_cases h2 : a = (decodePigeon0 n M α₀ e.1.2, decodePigeon1 n M α₁ e.1.2)
          · have hceval : (bphpClause n n M e.1.1 e.1.2 a.1 a.2).eval α = false := by
              rw [hα_eq]
              cases hce : (bphpClause n n M e.1.1 e.1.2 a.1 a.2).eval (joinAssign α₀ α₁) with
              | false => rfl
              | true =>
                  exfalso
                  obtain ⟨l, hl, hlt⟩ := (Clause.eval_eq_true_iff _ _).mp hce
                  have h1_0 : decodePigeon0 n M α₀ e.1.1 = a.1 := (congrArg Prod.fst h1).symm
                  have h1_1 : decodePigeon1 n M α₁ e.1.1 = a.2 := (congrArg Prod.snd h1).symm
                  have h2_0 : decodePigeon0 n M α₀ e.1.2 = a.1 := (congrArg Prod.fst h2).symm
                  have h2_1 : decodePigeon1 n M α₁ e.1.2 = a.2 := (congrArg Prod.snd h2).symm
                  dsimp only [bphpClause] at hl
                  rcases List.mem_append.mp hl with h123 | h4
                  · rcases List.mem_append.mp h123 with h12 | h3
                    · rcases List.mem_append.mp h12 with hl1 | hl2
                      · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hl1
                        have hne := (kn_bphp_lit0_eval n n M e.1.1 a.1 k α₀ α₁).mp hlt
                        exact hne ((bitDecode_eq_iff n _ a.1).mp h1_0 k)
                      · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hl2
                        have hne := (kn_bphp_lit0_eval n n M e.1.2 a.1 k α₀ α₁).mp hlt
                        exact hne ((bitDecode_eq_iff n _ a.1).mp h2_0 k)
                    · obtain ⟨k, _, rfl⟩ := List.mem_map.mp h3
                      have hne := (kn_bphp_lit1_eval n n M e.1.1 a.2 k α₀ α₁).mp hlt
                      exact hne ((bitDecode_eq_iff n _ a.2).mp h1_1 k)
                  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp h4
                    have hne := (kn_bphp_lit1_eval n n M e.1.2 a.2 k α₀ α₁).mp hlt
                    exact hne ((bitDecode_eq_iff n _ a.2).mp h2_1 k)
            have hof : (QMLPoly.ofClause (bphpClause n n M e.1.1 e.1.2 a.1 a.2)).evalQ α = -1 := by
              rw [QMLPoly.ofClause, QMLPoly.evalQ_ofMLPoly, clausePoly_eval_eq]
              have hz : intSum (bphpClause n n M e.1.1 e.1.2 a.1 a.2)
                  (fun l => if l.eval α then 1 else 0) = 0 := by
                have hall_f : ∀ l ∈ bphpClause n n M e.1.1 e.1.2 a.1 a.2, l.eval α = false := by
                  intro l hl
                  cases hle : l.eval α with
                  | false => rfl
                  | true =>
                      have := (Clause.eval_eq_true_iff _ α).mpr ⟨l, hl, hle⟩
                      rw [hceval] at this; cases this
                clear hceval h1 h2
                have hz_list : ∀ xs : List (Lit V), (∀ l ∈ xs, l.eval α = false) →
                    intSum xs (fun l => if l.eval α then 1 else 0) = 0 := by
                  intro xs hxs
                  induction xs with
                  | nil => rfl
                  | cons l rest ihr =>
                      rw [intSum_cons, hxs l List.mem_cons_self]
                      simp [ihr (fun y hy => hxs y (List.mem_cons_of_mem _ hy))]
                exact hz_list _ hall_f
              rw [hz]; norm_num
            rw [ite_pos_val _ _ h1, ite_pos_val _ _ h2, hof]; ring
          · rw [ite_pos_val _ _ h1, ite_neg_val _ _ h2]; ring
        · rw [ite_neg_val _ _ h1]; ring
      have hax_eval : (axTerms.foldr
          (fun t acc => (((t.mult.mul t.mult).mul (QMLPoly.ofClause t.clause)).scale t.coeff).add acc)
          (QMLPoly.zero V)).evalQ α =
          ratSum (allHoles n) (fun a =>
            ratSum (allEdgesList M) (fun e =>
              -2 * ((bphpIndPoly n M e.1.1 a.1 a.2).evalQ α *
                (bphpIndPoly n M e.1.2 a.1 a.2).evalQ α))) := by
        dsimp only [axTerms]
        have hflat : ∀ es : List (EdgeIdx M),
            ((es.flatMap fun e => (allHoles n).map fun a =>
              (⟨2, zero_le_two, (bphpIndPoly n M e.1.1 a.1 a.2).mul (bphpIndPoly n M e.1.2 a.1 a.2),
                bphpClause n n M e.1.1 e.1.2 a.1 a.2⟩ : SoSAxiomTerm V)).foldr
              (fun t acc => (((t.mult.mul t.mult).mul (QMLPoly.ofClause t.clause)).scale t.coeff).add acc)
              (QMLPoly.zero V)).evalQ α =
            ratSum es (fun e => ratSum (allHoles n) (fun a =>
              -2 * ((bphpIndPoly n M e.1.1 a.1 a.2).evalQ α *
                (bphpIndPoly n M e.1.2 a.1 a.2).evalQ α))) := by
          intro es
          induction es with
          | nil => simp [ratSum]
          | cons e rest ih =>
              have hfoldr_app : ∀ (xs ys : List (SoSAxiomTerm V)),
                  ((xs ++ ys).foldr
                    (fun t acc => (((t.mult.mul t.mult).mul (QMLPoly.ofClause t.clause)).scale t.coeff).add acc)
                    (QMLPoly.zero V)).evalQ α =
                  (xs.foldr
                    (fun t acc => (((t.mult.mul t.mult).mul (QMLPoly.ofClause t.clause)).scale t.coeff).add acc)
                    (QMLPoly.zero V)).evalQ α +
                  (ys.foldr
                    (fun t acc => (((t.mult.mul t.mult).mul (QMLPoly.ofClause t.clause)).scale t.coeff).add acc)
                    (QMLPoly.zero V)).evalQ α := by
                intro xs ys
                induction xs with
                | nil => simp
                | cons t ts iht =>
                    simp only [List.cons_append, List.foldr_cons, QMLPoly.evalQ_add,
                      QMLPoly.evalQ_scale, QMLPoly.evalQ_mul, iht]; ring
              rw [List.flatMap_cons, hfoldr_app, ih, ratSum_cons]
              congr 1
              induction (allHoles n) with
              | nil => simp [ratSum]
              | cons a as iha =>
                  simp only [List.map_cons, List.foldr_cons, QMLPoly.evalQ_add, QMLPoly.evalQ_scale,
                    QMLPoly.evalQ_mul, ratSum_cons, iha]
                  congr 1
                  exact hclause_eval e a
        rw [hflat (allEdgesList M), ratSum_comm]
      have hpair_sum : ∀ (a : Fin (2 ^ n) × Fin (2 ^ n)),
          let k : ℚ := (bphpHoleSum n M a.1 a.2).evalQ α
          ratSum (allEdgesList M) (fun e =>
            -2 * ((bphpIndPoly n M e.1.1 a.1 a.2).evalQ α *
              (bphpIndPoly n M e.1.2 a.1 a.2).evalQ α)) = -(k * k - k) := by
        intro a
        let p : Fin M → Prop := fun i => (decodePigeon0 n M α₀ i, decodePigeon1 n M α₁ i) = a
        let c := ((List.finRange M).filter (fun i =>
          decide ((decodePigeon0 n M α₀ i, decodePigeon1 n M α₁ i) = a))).length
        have hS : (bphpHoleSum n M a.1 a.2).evalQ α = (c : ℚ) := hS_val a
        have he_count :
            ratSum (allEdgesList M) (fun e =>
              -2 * ((bphpIndPoly n M e.1.1 a.1 a.2).evalQ α *
                (bphpIndPoly n M e.1.2 a.1 a.2).evalQ α)) =
            -((2 : ℚ) * ((c * (c - 1) / 2 : Nat) : ℚ)) := by
          have hnd_e : (allEdgesList M).Nodup := by
            dsimp only [allEdgesList]
            have hgen : ∀ xs : List (Fin M), xs.Nodup →
                (xs.flatMap fun i => (List.finRange M).filterMap fun j =>
                  if h : i < j then some (⟨(i, j), h⟩ : EdgeIdx M) else none).Nodup := by
              intro xs hxs
              induction xs with
              | nil => simp
              | cons x rest ih =>
                  obtain ⟨hx, hrest⟩ := List.nodup_cons.mp hxs
                  simp only [List.flatMap_cons, List.nodup_append]
                  refine ⟨?_, ih hrest, ?_⟩
                  · have hfm : ∀ ys : List (Fin M), ys.Nodup →
                        (ys.filterMap fun j =>
                          if h : x < j then some (⟨(x, j), h⟩ : EdgeIdx M) else none).Nodup := by
                      intro ys hys
                      induction ys with
                      | nil => simp
                      | cons y ys ihy =>
                          obtain ⟨hy, hys'⟩ := List.nodup_cons.mp hys
                          rw [List.filterMap_cons]
                          by_cases hlt : x < y
                          · simp only [hlt, ↓reduceDIte, List.nodup_cons]
                            refine ⟨fun hm => ?_, ihy hys'⟩
                            rw [List.mem_filterMap] at hm
                            obtain ⟨z, hz, hz_eq⟩ := hm
                            by_cases hxz : x < z
                            · simp only [hxz, ↓reduceDIte, Option.some.injEq] at hz_eq
                              have hzy : z = y := Subtype.ext_iff.mp hz_eq |> congrArg Prod.snd
                              subst hzy; exact hy hz
                            · simp [hxz] at hz_eq
                          · simp only [hlt, ↓reduceDIte]; exact ihy hys'
                    exact hfm (List.finRange M) (List.nodup_finRange _)
                  · intro e he1 e₂ he2 heeq
                    rw [List.mem_filterMap] at he1
                    obtain ⟨j, _, hj⟩ := he1
                    by_cases hxj : x < j
                    · simp only [hxj, ↓reduceDIte, Option.some.injEq] at hj
                      rw [List.mem_flatMap] at he2
                      obtain ⟨i, hi, hi2⟩ := he2
                      rw [List.mem_filterMap] at hi2
                      obtain ⟨j', _, hj'⟩ := hi2
                      by_cases hij : i < j'
                      · simp only [hij, ↓reduceDIte, Option.some.injEq] at hj'
                        have hix : i = x := by
                          have he_eq : (⟨(x, j), hxj⟩ : EdgeIdx M) = ⟨(i, j'), hij⟩ :=
                            (hj.trans heeq).trans hj'.symm
                          exact (congrArg (fun z : EdgeIdx M => z.1.1) he_eq).symm
                        subst hix; exact hx hi
                      · simp [hij] at hj'
                    · simp [hxj] at hj
            exact hgen (List.finRange M) (List.nodup_finRange _)
          let F_hits : Finset (Fin M) :=
            Finset.univ.filter (fun i => (decodePigeon0 n M α₀ i, decodePigeon1 n M α₁ i) = a)
          have hc_eq : c = F_hits.card := by
            dsimp only [c, F_hits]
            rw [← List.toFinset_card_of_nodup ((List.nodup_finRange M).filter _)]
            congr 1; ext i
            simp [List.mem_filter, List.mem_finRange]
          let goodEdge : EdgeIdx M → Bool := fun e =>
            decide (a = (decodePigeon0 n M α₀ e.1.1, decodePigeon1 n M α₁ e.1.1) ∧
              a = (decodePigeon0 n M α₀ e.1.2, decodePigeon1 n M α₁ e.1.2))
          have hsum_filt : ratSum (allEdgesList M) (fun e =>
              -2 * ((bphpIndPoly n M e.1.1 a.1 a.2).evalQ α *
                (bphpIndPoly n M e.1.2 a.1 a.2).evalQ α)) =
              (-2 : ℚ) * (((allEdgesList M).filter goodEdge).length : ℚ) := by
            clear hnd_e hc_eq
            induction (allEdgesList M) with
            | nil => simp [ratSum]
            | cons e rest ih =>
                rw [ratSum_cons, List.filter_cons, ih, hind_val e.1.1 a, hind_val e.1.2 a]
                dsimp only [goodEdge]
                by_cases h1 : a = (decodePigeon0 n M α₀ e.1.1, decodePigeon1 n M α₁ e.1.1)
                · by_cases h2 : a = (decodePigeon0 n M α₀ e.1.2, decodePigeon1 n M α₁ e.1.2)
                  · have hg : decide (a = (decodePigeon0 n M α₀ e.1.1, decodePigeon1 n M α₁ e.1.1) ∧
                        a = (decodePigeon0 n M α₀ e.1.2, decodePigeon1 n M α₁ e.1.2)) = true :=
                      decide_eq_true ⟨h1, h2⟩
                    rw [ite_pos_val _ _ h1, ite_pos_val _ _ h2, ite_pos_val _ _ hg, List.length_cons]
                    push_cast; ring
                  · have hg : ¬ (decide (a = (decodePigeon0 n M α₀ e.1.1, decodePigeon1 n M α₁ e.1.1) ∧
                        a = (decodePigeon0 n M α₀ e.1.2, decodePigeon1 n M α₁ e.1.2)) = true) :=
                      fun h => h2 (of_decide_eq_true h).2
                    rw [ite_pos_val _ _ h1, ite_neg_val _ _ h2, ite_neg_val _ _ hg]; ring
                · have hg : ¬ (decide (a = (decodePigeon0 n M α₀ e.1.1, decodePigeon1 n M α₁ e.1.1) ∧
                      a = (decodePigeon0 n M α₀ e.1.2, decodePigeon1 n M α₁ e.1.2)) = true) :=
                    fun h => h1 (of_decide_eq_true h).1
                  rw [ite_neg_val _ _ h1, ite_neg_val _ _ hg]; ring
          rw [hsum_filt]
          have hcard_pairs : ((allEdgesList M).filter goodEdge).length = (F_hits.card).choose 2 := by
            rw [← List.toFinset_card_of_nodup (hnd_e.filter _), ← Finset.card_powersetCard 2 F_hits]
            refine Finset.card_bij (fun e _ => ({e.1.1, e.1.2} : Finset (Fin M))) ?_ ?_ ?_
            · intro e he
              simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, goodEdge] at he
              rw [Finset.mem_powersetCard]
              have hne : e.1.1 ≠ e.1.2 := Fin.ne_of_lt e.2
              refine ⟨?_, Finset.card_pair hne⟩
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx2
              · simp [F_hits, he.2.1.symm]
              · rw [Finset.mem_singleton.mp hx2]; simp [F_hits, he.2.2.symm]
            · intro e₁ he₁ e₂ he₂ heq
              have hlt1 : e₁.1.1 < e₁.1.2 := e₁.2
              have hlt2 : e₂.1.1 < e₂.1.2 := e₂.2
              have hm11 : e₁.1.1 ∈ ({e₂.1.1, e₂.1.2} : Finset (Fin M)) := by
                rw [← heq]; simp
              have hm12 : e₁.1.2 ∈ ({e₂.1.1, e₂.1.2} : Finset (Fin M)) := by
                rw [← heq]; simp
              have hm21 : e₂.1.1 ∈ ({e₁.1.1, e₁.1.2} : Finset (Fin M)) := by
                rw [heq]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm11 hm12 hm21
              rcases hm11 with h11 | h12
              · rcases hm12 with h21 | h22
                · exfalso; exact ne_of_lt hlt1 (h11.trans h21.symm)
                · exact Subtype.ext (Prod.ext h11 h22)
              · rcases hm21 with h21 | h22
                · exfalso; exact ne_of_lt hlt2 (h21.trans h12)
                · exfalso
                  have hlt' : e₁.1.2 < e₁.1.1 := by rw [← h22, h12]; exact hlt2
                  exact lt_asymm hlt1 hlt'
            · intro S hS
              rw [Finset.mem_powersetCard] at hS
              obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hS.2
              have hx_mem : x ∈ F_hits := hS.1 (Finset.mem_insert_self x {y})
              have hy_mem : y ∈ F_hits := hS.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
              simp only [F_hits, Finset.mem_filter, Finset.mem_univ, true_and] at hx_mem hy_mem
              rcases lt_or_gt_of_ne hxy with hlt | hlt
              · refine ⟨⟨(x, y), hlt⟩, ?_, rfl⟩
                simp [List.mem_toFinset, List.mem_filter, mem_allEdgesList, goodEdge,
                  hx_mem, hy_mem]
              · refine ⟨⟨(y, x), hlt⟩, ?_, Finset.pair_comm y x⟩
                simp [List.mem_toFinset, List.mem_filter, mem_allEdgesList, goodEdge,
                  hx_mem, hy_mem]
          rw [hcard_pairs, ← hc_eq, Nat.choose_two_right]
          ring
        rw [he_count, hS]
        have hcast_eq : (2 : ℚ) * ((c * (c - 1) / 2 : Nat) : ℚ) = (c : ℚ) * ((c : ℚ) - 1) := by
          cases c with
          | zero => simp
          | succ c' =>
              have h2d' : 2 * ((c' + 1) * c' / 2) = (c' + 1) * c' := by
                have heven : Even ((c' + 1) * c') := Nat.even_mul_pred_self (c' + 1)
                obtain ⟨q, hq⟩ := heven
                have : (c' + 1) * c' / 2 = q := by omega
                omega
              have hcc : c' + 1 - 1 = c' := rfl
              rw [hcc]
              have hq : ((2 * ((c' + 1) * c' / 2) : Nat) : ℚ) = (((c' + 1) * c' : Nat) : ℚ) := by
                rw [h2d']
              push_cast at hq ⊢
              rw [hq]
              ring
        rw [hcast_eq]
        ring
      have htot :
          (sosCombPoly sqTerms axTerms).evalQ α =
            ratSum (allHoles n) (fun a => 1 - (bphpHoleSum n M a.1 a.2).evalQ α) := by
        dsimp only [sosCombPoly]
        rw [QMLPoly.evalQ_add, hsq_eval, hax_eval]
        clear hsq_eval hax_eval hclause_eval
        have hsum_add : ∀ (xs : List (Fin (2 ^ n) × Fin (2 ^ n)))
            (f g : Fin (2 ^ n) × Fin (2 ^ n) → ℚ),
            ratSum xs f + ratSum xs g = ratSum xs (fun x => f x + g x) := by
          intro xs f g
          induction xs with
          | nil => simp [ratSum]
          | cons x rest ih => simp only [ratSum_cons, ← ih]; ring
        rw [hsum_add]
        refine ratSum_congr fun a _ => ?_
        rw [hpair_sum a]
        ring
      rw [htot, QMLPoly.evalQ_const]
      have hsub_split :
          ratSum (allHoles n) (fun a => 1 - (bphpHoleSum n M a.1 a.2).evalQ α) =
            ratSum (allHoles n) (fun _ => (1 : ℚ)) -
              ratSum (allHoles n) (fun a => (bphpHoleSum n M a.1 a.2).evalQ α) := by
        induction (allHoles n) with
        | nil => simp [ratSum]
        | cons a rest ih => simp only [ratSum_cons, ih]; ring
      rw [hsub_split]
      have hholes_one : ratSum (allHoles n) (fun _ => (1 : ℚ)) = (2 ^ (2 * n) : ℚ) := by
        have hlen := (allHoles_spec n).1
        have hconst : ∀ xs : List (Fin (2 ^ n) × Fin (2 ^ n)),
            ratSum xs (fun _ => (1 : ℚ)) = (xs.length : ℚ) := by
          intro xs; induction xs with
          | nil => simp [ratSum]
          | cons x rest ih => simp [ratSum_cons, ih]; ring
        rw [hconst, hlen]
        push_cast; rfl
      have hsum_holes_eq_M :
          ratSum (allHoles n) (fun a => (bphpHoleSum n M a.1 a.2).evalQ α) = (M : ℚ) := by
        have hsimp : ratSum (allHoles n) (fun a => (bphpHoleSum n M a.1 a.2).evalQ α) =
            ratSum (allHoles n) (fun a =>
              ratSum (List.finRange M) (fun i => (bphpIndPoly n M i a.1 a.2).evalQ α)) := by
          refine ratSum_congr fun a _ => ?_
          dsimp only [bphpHoleSum]
          induction (List.finRange M) with
          | nil => simp [ratSum]
          | cons i rest ih => simp [List.foldr_cons, QMLPoly.evalQ_add, ratSum_cons, ih]
        rw [hsimp, ratSum_comm]
        have hpi : ∀ i ∈ List.finRange M,
            ratSum (allHoles n) (fun a => (bphpIndPoly n M i a.1 a.2).evalQ α) = 1 := by
          intro i _
          let tgt := (decodePigeon0 n M α₀ i, decodePigeon1 n M α₁ i)
          have hmem_tgt : tgt ∈ allHoles n := (allHoles_spec n).2.2 tgt
          have hnd_h : (allHoles n).Nodup := (allHoles_spec n).2.1
          have hsingle := ratSum_single_nodup hnd_h hmem_tgt
            (f := fun a => (bphpIndPoly n M i a.1 a.2).evalQ α)
            (fun a _ hne => by rw [hind_val]; exact ite_neg_val _ _ hne)
          rw [hsingle, hind_val]
          exact ite_pos_val _ _ rfl
        have hconst1 : ratSum (List.finRange M)
            (fun i => ratSum (allHoles n) (fun a => (bphpIndPoly n M i a.1 a.2).evalQ α)) =
            ratSum (List.finRange M) (fun _ => (1 : ℚ)) :=
          ratSum_congr hpi
        rw [hconst1]
        have hlenM : ∀ xs : List (Fin M), ratSum xs (fun _ => (1 : ℚ)) = (xs.length : ℚ) := by
          intro xs; induction xs with
          | nil => simp [ratSum]
          | cons x rest ih => simp [ratSum_cons, ih]; ring
        rw [hlenM, List.length_finRange]
      rw [hholes_one, hsum_holes_eq_M]
      dsimp only [M]
      push_cast
      ring }

private theorem foldl_const_add_le {α : Type} (xs : List α) (f : α → Nat) (B : Nat)
    (hf : ∀ x ∈ xs, f x ≤ B) : xs.foldl (fun s x => s + f x) 0 ≤ xs.length * B := by
  have h1 := foldl_add_le_of_le xs f (fun _ => B) hf
  have h2 : ∀ (ys : List α) (init : Nat),
      ys.foldl (fun s _ => s + B) init = init + ys.length * B := by
    intro ys
    induction ys with
    | nil => intro init; simp
    | cons y rest ih =>
        intro init
        simp only [List.foldl_cons, ih, List.length_cons, Nat.succ_mul]
        omega
  have h2_zero := h2 xs 0
  rw [Nat.zero_add] at h2_zero
  exact le_trans h1 (le_of_eq h2_zero)

/-- **Polynomial-Size `SoS` Refutation of Weak `BPHP_n^M` (`bphp_sos_poly_refutation`):**
for every `n ≥ 1`, `bphpSoSProof n` refutes `bphpCNF n n (2 ^ (2 * n) + 1)` with total proof
size `≤ 2 ^ (13 * n)` (polynomial in `cnfSize (bphpCNF n n (2 ^ (2 * n) + 1)) = O(2 ^ (7 * n))`). -/
theorem bphp_sos_poly_refutation (n : Nat) (hn : 1 ≤ n) :
    (bphpSoSProof n).size ≤ 2 ^ (13 * n) := by
  let H := 2 ^ (2 * n)
  let M := H + 1
  let π := bphpSoSProof n
  have hH_pos : 1 ≤ H := Nat.one_le_pow _ _ (by omega)
  have hM_le : M ≤ 2 * H := by dsimp only [M]; omega
  have hM2_le : M * M ≤ 4 * H * H := by
    calc M * M ≤ (2 * H) * (2 * H) := Nat.mul_le_mul hM_le hM_le
      _ = 4 * H * H := by ring
  have hholes_len : (allHoles n).length = H := (allHoles_spec n).1
  have hedges_len : (allEdgesList M).length ≤ M * M := allEdgesList_length_le M
  have hsq_len : π.sqTerms.length = H := by
    dsimp only [π, bphpSoSProof]
    rw [List.length_map, hholes_len]
  have hax_len : π.axTerms.length ≤ M * M * H := by
    dsimp only [π, bphpSoSProof]
    have hflat : ∀ es : List (EdgeIdx M),
        (es.flatMap fun e => (allHoles n).map fun a =>
          (⟨2, zero_le_two, (bphpIndPoly n M e.1.1 a.1 a.2).mul (bphpIndPoly n M e.1.2 a.1 a.2),
            bphpClause n n M e.1.1 e.1.2 a.1 a.2⟩ : SoSAxiomTerm (M * n + M * n))).length =
          es.length * H := by
      intro es
      induction es with
      | nil => simp
      | cons e rest ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_map, hholes_len, ih,
            List.length_cons]
          ring
    rw [hflat]
    exact Nat.mul_le_mul_right H hedges_len
  have hsq_terms : π.sqTerms.foldl (fun s t => s + t.poly.terms.length) 0 ≤ H * (1 + M * H) := by
    refine le_trans (foldl_const_add_le π.sqTerms (fun t => t.poly.terms.length) (1 + M * H) ?_) ?_
    · intro t ht
      dsimp only [π, bphpSoSProof] at ht
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp ht
      have h1 : (bphpHoleSum n M a.1 a.2).terms.length ≤ M * H := bphpHoleSum_terms_length_le n M a.1 a.2
      change ((QMLPoly.one (M * n + M * n)).sub (bphpHoleSum n M a.1 a.2)).terms.length ≤ 1 + M * H
      dsimp only [QMLPoly.sub, QMLPoly.neg, QMLPoly.add, QMLPoly.scale, QMLPoly.one]
      have hneg1 : (-1 : ℚ) ≠ 0 := by norm_num
      rw [ite_neg_val _ _ hneg1]
      simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
      omega
    · rw [hsq_len]
  have hax_mult_terms : π.axTerms.foldl (fun s t => s + t.mult.terms.length) 0 ≤
      (M * M * H) * (H * H) := by
    have hb := foldl_const_add_le π.axTerms (fun t => t.mult.terms.length) (H * H) ?_
    · exact le_trans hb (Nat.mul_le_mul_right _ hax_len)
    · intro t ht
      dsimp only [π, bphpSoSProof] at ht
      rcases List.mem_flatMap.mp ht with ⟨e, _, hta⟩
      rcases List.mem_map.mp hta with ⟨a, _, rfl⟩
      have hi1 : (bphpIndPoly n M e.1.1 a.1 a.2).terms.length ≤ H := by
        dsimp only [bphpIndPoly]
        have h := litProdPoly_terms_length_le (bphpIndLits n M e.1.1 a.1 a.2)
        rwa [bphpIndLits_length] at h
      have hi2 : (bphpIndPoly n M e.1.2 a.1 a.2).terms.length ≤ H := by
        dsimp only [bphpIndPoly]
        have h := litProdPoly_terms_length_le (bphpIndLits n M e.1.2 a.1 a.2)
        rwa [bphpIndLits_length] at h
      exact le_trans (qmlPoly_mul_terms_length_le _ _) (Nat.mul_le_mul hi1 hi2)
  have hax_clause_len : π.axTerms.foldl (fun s t => s + t.clause.length) 0 ≤
      (M * M * H) * (4 * n) := by
    have hb := foldl_const_add_le π.axTerms (fun t => t.clause.length) (4 * n) ?_
    · exact le_trans hb (Nat.mul_le_mul_right _ hax_len)
    · intro t ht
      dsimp only [π, bphpSoSProof] at ht
      rcases List.mem_flatMap.mp ht with ⟨e, _, hta⟩
      rcases List.mem_map.mp hta with ⟨a, _, rfl⟩
      dsimp only
      rw [bphpClause_length]
      omega
  have hn_le_H : 4 * n ≤ 2 * H := by
    have : 2 * n ≤ 2 ^ (2 * n) := by
      calc 2 * n ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 Nat.lt_two_pow_self.le
        _ ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul_right _ (by
            have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega); omega)
        _ = 2 ^ (2 * n) := by rw [← Nat.pow_add, ← two_mul]
    omega
  have hH_ge4 : 4 ≤ H := by
    dsimp only [H]
    exact le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
  have hH5_pow : H ^ 5 = 2 ^ (10 * n) := by
    dsimp only [H]; rw [← Nat.pow_mul]; congr 1; omega
  have hsz_poly : π.size ≤ 8 * H ^ 5 := by
    dsimp only [SoSProof.size, SoSProof.termCount]
    have h1 : M * M * H ≤ 4 * H ^ 3 := by
      calc M * M * H ≤ (4 * H * H) * H := Nat.mul_le_mul_right H hM2_le
        _ = 4 * H ^ 3 := by ring
    have h2 : H * (1 + M * H) ≤ 3 * H ^ 3 := by
      have : 1 + M * H ≤ 1 + (2 * H) * H := by
        have := Nat.mul_le_mul_right H hM_le; omega
      have hH_ge1 : 1 ≤ H * H := Nat.mul_pos hH_pos hH_pos
      nlinarith
    have h3 : (M * M * H) * (H * H) ≤ 4 * H ^ 5 := by
      calc (M * M * H) * (H * H) ≤ (4 * H ^ 3) * (H * H) := Nat.mul_le_mul_right _ h1
        _ = 4 * H ^ 5 := by ring
    have h4 : (M * M * H) * (4 * n) ≤ 8 * H ^ 4 := by
      calc (M * M * H) * (4 * n) ≤ (4 * H ^ 3) * (2 * H) := Nat.mul_le_mul h1 hn_le_H
        _ = 8 * H ^ 4 := by ring
    have h4_le_2H5 : 8 * H ^ 4 ≤ 2 * H ^ 5 := by
      calc 8 * H ^ 4 ≤ (2 * H) * H ^ 4 := Nat.mul_le_mul_right _ (by omega)
        _ = 2 * H ^ 5 := by ring
    have hH_le_H5 : H ≤ H ^ 5 := by nlinarith [Nat.one_le_pow 4 H hH_pos]
    have hH3_le_H5 : 7 * H ^ 3 ≤ H ^ 5 := by
      have h7 : 7 ≤ 16 := by decide
      have h16 : 16 * H ^ 3 ≤ H * (H * H ^ 3) := by nlinarith
      calc 7 * H ^ 3 ≤ 16 * H ^ 3 := Nat.mul_le_mul_right _ h7
        _ ≤ H * (H * H ^ 3) := h16
        _ = H ^ 5 := by ring
    omega
  have h8_le : 8 ≤ 2 ^ (3 * n) :=
    le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
  calc π.size ≤ 8 * H ^ 5 := hsz_poly
    _ ≤ 2 ^ (3 * n) * 2 ^ (10 * n) := Nat.mul_le_mul h8_le (le_of_eq hH5_pow)
    _ = 2 ^ (13 * n) := by rw [← Nat.pow_add]; congr 1; omega

/-- Every `cpLineqToQMLPoly (clauseToCPLineq c)` is multilinearly equivalent to `QMLPoly.ofClause c`. -/
theorem cpLineqToQMLPoly_clauseToCPLineq_equiv {n : Nat} (c : Clause n) :
    (cpLineqToQMLPoly (clauseToCPLineq c)).Equiv (QMLPoly.ofClause c) := by
  refine qmlPoly_equiv_of_evalQ_eq fun a => ?_
  have hev1 : (cpLineqToQMLPoly (clauseToCPLineq c)).evalQ a =
      ((clauseToCPLineq c).lhs a : ℚ) - ((clauseToCPLineq c).rhs : ℚ) := by
    rw [← evalPointQ_assignToRat a (Nat.le_trans (qmlSemDeg_le_maxDeg _) (cpLineqToQMLPoly_maxDeg_le _))]
    rw [evalPointQ_cpLineqToQMLPoly]
    have hlhs : cpLhsQ (clauseToCPLineq c) (assignToRat a) = ((clauseToCPLineq c).lhs a : ℚ) := by
      dsimp only [cpLhsQ, CPLineq.lhs]
      have hgen : ∀ xs : List (Fin n),
          PNP.ChvatalGomoryRankCore.ratSum xs
            (fun i => ((clauseToCPLineq c).coeffs i : ℚ) * assignToRat a i) =
          (intSum xs
            (fun i => if a i then (clauseToCPLineq c).coeffs i else 0) : ℚ) := by
        intro xs
        induction xs with
        | nil => simp [PNP.ChvatalGomoryRankCore.ratSum, intSum]
        | cons x rest ih =>
            rw [PNP.ChvatalGomoryRankCore.ratSum_cons, intSum_cons, Int.cast_add, ih]
            congr 1
            cases hax : a x <;> simp [assignToRat, hax]
      exact hgen (List.finRange n)
    rw [hlhs]
  rw [hev1, QMLPoly.ofClause, QMLPoly.evalQ_ofMLPoly, clausePoly_eval_eq]
  have hrhs : (clauseToCPLineq c).rhs =
      1 - intSum c (fun l => if l.sign then 0 else 1) := rfl
  have hlhs_add : (clauseToCPLineq c).lhs a +
      intSum c (fun l => if l.sign then 0 else 1) =
      intSum c (fun l => if l.eval a then 1 else 0) := by
    have heq : (clauseToCPLineq c).lhs a =
        intSum c (fun l => if a l.var then (if l.sign then 1 else -1) else 0) := by
      dsimp only [CPLineq.lhs, clauseToCPLineq]
      have hsplit : intSum (List.finRange n)
          (fun i => if a i then intSum c
            (fun l => if l.var == i then (if l.sign then 1 else -1) else 0) else 0) =
          intSum (List.finRange n) (fun i =>
            intSum c
              (fun l => if a i then (if l.var == i then (if l.sign then 1 else -1) else 0) else 0)) := by
        refine intSum_congr fun i _ => ?_
        cases a i
        · simp only [Bool.false_eq_true, ↓reduceIte]
          clear hev1 hrhs
          have hz_c : ∀ xs : List (Lit n), (0 : Int) = intSum xs (fun _ => (0 : Int)) := by
            intro xs; induction xs with
            | nil => rfl
            | cons _ _ ih => rw [intSum_cons, ← ih]; rfl
          exact hz_c c
        · rfl
      rw [hsplit, intSum_comm]
      refine intSum_congr fun l _ => ?_
      have hsingle : ∀ xs : List (Fin n), xs.Nodup → l.var ∈ xs →
          intSum xs
            (fun i => if a i then (if l.var == i then (if l.sign then 1 else -1) else 0) else 0) =
          if a l.var then (if l.sign then 1 else -1) else 0 := by
        intro xs hnd hmem
        induction xs with
        | nil => cases hmem
        | cons x rest ih =>
            obtain ⟨hx, hrest⟩ := List.nodup_cons.mp hnd
            rw [intSum_cons]
            rcases List.mem_cons.mp hmem with rfl | hm
            · have hz : ∀ ys : List (Fin n), l.var ∉ ys →
                  intSum ys
                    (fun i => if a i then (if l.var == i then (if l.sign then 1 else -1) else 0) else 0) = 0 := by
                intro ys hny
                induction ys with
                | nil => rfl
                | cons w ws ihw =>
                    rw [intSum_cons]
                    have hw : w ≠ l.var := fun h => hny (h ▸ List.mem_cons_self)
                    have hbf : (l.var == w) = false := decide_eq_false (fun h => hw h.symm)
                    have hih := ihw (fun h => hny (List.mem_cons_of_mem _ h))
                    cases a w
                    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]; exact hih
                    · simp only [↓reduceIte, hbf, Bool.false_eq_true, zero_add]; exact hih
              have hzr := hz rest hx
              simp only [hzr, add_zero]
              cases a l.var <;> simp
            · have hne : l.var ≠ x := fun h => hx (h ▸ hm)
              have hbf : (l.var == x) = false := decide_eq_false hne
              have hih := ih hrest hm
              cases a x
              · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]; exact hih
              · simp only [↓reduceIte, hbf, Bool.false_eq_true, zero_add]; exact hih
      exact hsingle (List.finRange n) (List.nodup_finRange n) (List.mem_finRange l.var)
    rw [heq]
    clear hev1 hrhs heq
    induction c with
    | nil => simp [intSum]
    | cons l ls ih =>
        rw [intSum_cons, intSum_cons, intSum_cons]
        have hle : l.eval a = (a l.var == l.sign) := rfl
        cases ha : a l.var <;> cases hs : l.sign
        all_goals
          rw [hle]
          simp [ha, hs]
          omega
  rw [hrhs]
  have hsub : (clauseToCPLineq c).lhs a -
      (1 - intSum c (fun l => if l.sign then 0 else 1)) =
      intSum c (fun l => if l.eval a then 1 else 0) - 1 := by omega
  have hsub_q : ((clauseToCPLineq c).lhs a : ℚ) -
      ((1 - intSum c (fun l => if l.sign then 0 else 1) : Int) : ℚ) =
      (((intSum c (fun l => if l.eval a then (1 : Int) else 0) - 1 : Int)) : ℚ) := by
    exact_mod_cast hsub
  exact hsub_q

/-- Compile any static `SoSProof cnf` into a `PolySoSRefutation (cnfToPolySystem cnf)` with
bounded size (`≤ π.size`). -/
def sosProofToPolySoS {n : Nat} {cnf : CNF n} (π : SoSProof cnf) :
    PolySoSRefutation (cnfToPolySystem cnf) where
  sqTerms := π.sqTerms
  axTerms := π.axTerms.map fun t => ⟨t.coeff, t.coeff_nonneg, t.mult, clauseToCPLineq t.clause⟩
  ineqs_valid := fun t ht => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
    have hvalid := List.all_eq_true.mp π.clauses_valid x hx
    exact List.mem_map.mpr ⟨x.clause, of_decide_eq_true hvalid, rfl⟩
  refutes := by
    have href := (QMLPoly.equivBool_eq_true_iff _ _).mp π.refutes
    refine (qmlPoly_equiv_of_evalQ_eq fun a => ?_).trans href
    dsimp only [polySoSCombPoly, sosCombPoly]
    rw [QMLPoly.evalQ_add, QMLPoly.evalQ_add]
    congr 1
    induction π.axTerms with
    | nil => simp
    | cons t rest ih =>
        simp only [List.map_cons, List.foldr_cons, QMLPoly.evalQ_add, QMLPoly.evalQ_scale,
          QMLPoly.evalQ_mul, ih]
        rw [QMLPoly.evalQ_eq_of_equiv (cpLineqToQMLPoly_clauseToCPLineq_equiv t.clause) a]

/-- `sosProofToPolySoS π` has size at most `π.size`. -/
theorem sosProofToPolySoS_size_le {n : Nat} {cnf : CNF n} (π : SoSProof cnf) :
    (sosProofToPolySoS π).size ≤ π.size := by
  dsimp only [sosProofToPolySoS, PolySoSRefutation.size, PolySoSRefutation.termCount,
    SoSProof.size, SoSProof.termCount]
  rw [List.length_map]
  have hax : (π.axTerms.map fun t =>
      (⟨t.coeff, t.coeff_nonneg, t.mult, clauseToCPLineq t.clause⟩ : PolySoSAxiomTerm n)).foldl
        (fun s t => s + t.mult.terms.length) 0 =
      π.axTerms.foldl (fun s t => s + t.mult.terms.length) 0 := by
    rw [List.foldl_map]
  rw [hax]
  omega

/-! ## Section 4: Unconditional `CP ⋈_p SoS` Mutual Incomparability & `CP / CG ⋈ LS₊` -/

private theorem exists_n_poly_lt_bphp_cp (A K : Nat) :
    ∃ m : Nat, 10 ≤ m ∧ A * (2 ^ (13 * (7 * m))) ^ K < 2 ^ (2 ^ m - 1) := by
  let B := 91 * K + 1
  have hlog : ∃ t : Nat, ∀ s : Nat, t ≤ s → (A + 1) * 2 ^ (B * s) < 2 ^ (2 ^ s - 1) := by
    have hsq_all : ∀ s : Nat, 4 ≤ s → s * s ≤ 2 ^ s := by
      intro s hs
      induction s, hs using Nat.le_induction with
      | base => decide
      | succ s h4 ih =>
          rw [Nat.pow_succ']
          have : 2 * s + 1 ≤ s * s := by nlinarith
          nlinarith
    have hlin : ∃ m₀ : Nat, ∀ s : Nat, m₀ ≤ s → B * s + (Nat.log 2 (A + 1) + 2) < 2 ^ s := by
      have hrec : ∀ k : Nat, ∀ c : Nat, ∃ m₀ : Nat, ∀ s : Nat, m₀ ≤ s → c * s + k < 2 ^ s := by
        intro k c
        refine ⟨max (2 * (c + k) + 10) 10, fun s hs => ?_⟩
        have hs10 : 10 ≤ s := le_trans (le_max_right _ _) hs
        have hsck : 2 * (c + k) + 10 ≤ s := le_trans (le_max_left _ _) hs
        have hsq : s * s ≤ 2 ^ s := hsq_all s (by omega)
        have h1 : c * s + k < s * s := by nlinarith
        exact lt_of_lt_of_le h1 hsq
      exact hrec (Nat.log 2 (A + 1) + 2) B
    obtain ⟨m₀, hm₀⟩ := hlin
    refine ⟨m₀, fun s hs => ?_⟩
    have hlogA : A + 1 < 2 ^ (Nat.log 2 (A + 1) + 1) :=
      Nat.lt_pow_succ_log_self (by decide : 1 < 2) (A + 1)
    have hexp : B * s + (Nat.log 2 (A + 1) + 1) ≤ 2 ^ s - 1 := by
      have := hm₀ s hs; omega
    calc (A + 1) * 2 ^ (B * s)
        < 2 ^ (Nat.log 2 (A + 1) + 1) * 2 ^ (B * s) :=
          Nat.mul_lt_mul_of_pos_right hlogA (Nat.pow_pos (by omega))
      _ = 2 ^ (B * s + (Nat.log 2 (A + 1) + 1)) := by rw [← Nat.pow_add, Nat.add_comm]
      _ ≤ 2 ^ (2 ^ s - 1) := Nat.pow_le_pow_right (by omega) hexp
  obtain ⟨m₀, hm₀⟩ := hlog
  refine ⟨max m₀ 10, le_max_right _ _, ?_⟩
  let m := max m₀ 10
  have h1 : A ≤ A + 1 := Nat.le_succ A
  have h2 : (2 ^ (13 * (7 * m))) ^ K = 2 ^ (91 * K * m) := by
    rw [← Nat.pow_mul]; congr 1; ring
  have h3 : 91 * K * m ≤ B * m := by
    dsimp only [B]; exact Nat.mul_le_mul_right m (Nat.le_succ _)
  calc A * (2 ^ (13 * (7 * m))) ^ K
      ≤ (A + 1) * 2 ^ (B * m) := by
        rw [h2]; exact Nat.mul_le_mul h1 (Nat.pow_le_pow_right (by omega) h3)
    _ < 2 ^ (2 ^ m - 1) := hm₀ m (le_max_left _ _)

/-- **`CP` Cannot `p`-Simulate `SoS` on CNFs (`cp_cannot_p_simulate_sos`):**
`cuttingPlanesSystem` does not polynomially simulate `sosSystem` over `CNFProofSystem`, witnessed
by the weak bit pigeonhole formula `bphpCNF n n (2 ^ (2 * n) + 1)`. -/
theorem cp_cannot_p_simulate_sos : ¬ PSimulates cuttingPlanesSystem sosSystem := by
  rintro ⟨c, k, hsim⟩
  let A := c * 4 ^ k
  obtain ⟨m, hm10, hlt⟩ := exists_n_poly_lt_bphp_cp A k
  let n := 7 * m
  have hn70 : 70 ≤ n := by dsimp only [n]; omega
  let M := 2 ^ (2 * n) + 1
  let F := bphpCNF n n M
  let π_sos : SoSProof F := bphpSoSProof n
  obtain ⟨π_cp, hcp_le⟩ := hsim π_sos
  have hlb : 2 ^ (2 ^ m - 1) ≤ π_cp.size := by
    have hdiv : n / 7 = m := by dsimp only [n]; omega
    simpa [hdiv, F, M] using bphp_cp_exponential_lower_bound hn70 π_cp
  have hsos_ub : π_sos.size ≤ 2 ^ (13 * n) := bphp_sos_poly_refutation n (by omega)
  have hcnf_ub : cnfSize F ≤ 2 ^ (13 * n) := by
    have hlen := bphpCNF_length_le n n M
    have hw := bphpCNF_width_le n n M
    have hc_le : ∀ cl ∈ F, cl.length + 1 ≤ 4 * n + 1 := fun cl hcl => by
      have := hw cl hcl; omega
    have hcs := cnfSize_le (4 * n + 1) F hc_le
    have hM2 : M ≤ 2 ^ (2 * n + 1) := by
      dsimp only [M]; have : 1 ≤ 2 ^ (2 * n) := Nat.one_le_pow _ _ (by omega); rw [pow_succ']; omega
    have hFl : F.length ≤ 2 ^ (6 * n + 2) := by
      calc F.length ≤ M * M * 2 ^ (n + n) := hlen
        _ = M ^ 2 * 2 ^ (2 * n) := by rw [sq, ← two_mul]
        _ ≤ (2 ^ (2 * n + 1)) ^ 2 * 2 ^ (2 * n) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hM2 2)
        _ = 2 ^ (6 * n + 2) := by rw [← pow_mul, ← pow_add]; congr 1; omega
    have h4n : 4 * n + 1 ≤ 2 ^ (4 * n) := by
      have : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
      have : 2 ^ 3 ≤ 2 ^ (3 * n) := Nat.pow_le_pow_right (by omega) (by omega)
      have : 4 * n + 1 ≤ 4 * 2 ^ n + 1 := by omega
      have hpow : 2 ^ (4 * n) = 2 ^ n * 2 ^ (3 * n) := by rw [← Nat.pow_add]; congr 1; omega
      nlinarith
    calc cnfSize F ≤ F.length * (4 * n + 1) := hcs
      _ ≤ 2 ^ (6 * n + 2) * 2 ^ (4 * n) := Nat.mul_le_mul hFl h4n
      _ = 2 ^ (10 * n + 2) := by rw [← Nat.pow_add]; congr 1; omega
      _ ≤ 2 ^ (13 * n) := Nat.pow_le_pow_right (by omega) (by omega)
  have hvars_ub : M * n + M * n ≤ 2 ^ (13 * n) := by
    have hM2 : M ≤ 2 ^ (2 * n + 1) := by
      dsimp only [M]; have : 1 ≤ 2 ^ (2 * n) := Nat.one_le_pow _ _ (by omega); rw [pow_succ']; omega
    have hn_pow : 2 * n ≤ 2 ^ (2 * n) := by
      calc 2 * n ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 Nat.lt_two_pow_self.le
        _ ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul_right _ (by
            have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega); omega)
        _ = 2 ^ (2 * n) := by rw [← Nat.pow_add, ← two_mul]
    calc M * n + M * n = M * (2 * n) := by ring
      _ ≤ 2 ^ (2 * n + 1) * 2 ^ (2 * n) := Nat.mul_le_mul hM2 hn_pow
      _ = 2 ^ (4 * n + 1) := by rw [← Nat.pow_add]; congr 1; omega
      _ ≤ 2 ^ (13 * n) := Nat.pow_le_pow_right (by omega) (by omega)
  have hsum_ub : π_sos.size + cnfSize F + (M * n + M * n) + 2 ≤ 4 * 2 ^ (13 * n) := by
    have h2 : 2 ≤ 2 ^ (13 * n) :=
      le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by dsimp only [n]; omega))
    calc π_sos.size + cnfSize F + (M * n + M * n) + 2
        ≤ 2 ^ (13 * n) + 2 ^ (13 * n) + 2 ^ (13 * n) + 2 ^ (13 * n) :=
            Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hsos_ub hcnf_ub) hvars_ub) h2
      _ = 4 * 2 ^ (13 * n) := by ring
  have hcp_ub : π_cp.size ≤ A * (2 ^ (13 * n)) ^ k := by
    have h1 : cuttingPlanesSystem.size π_cp ≤
        c * (sosSystem.size π_sos + cnfSize F + (M * n + M * n) + 2) ^ k := hcp_le
    dsimp only [cuttingPlanesSystem, sosSystem] at h1
    calc π_cp.size ≤ c * (4 * 2 ^ (13 * n)) ^ k :=
          le_trans h1 (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hsum_ub k))
      _ = (c * 4 ^ k) * (2 ^ (13 * n)) ^ k := by rw [Nat.mul_pow, ← Nat.mul_assoc]
  have hcp_ub_m : π_cp.size ≤ A * (2 ^ (13 * (7 * m))) ^ k := hcp_ub
  exact absurd (le_trans hlb hcp_ub_m) (not_le_of_gt hlt)

/-- Unsatisfiability predicate for linear inequality systems `P : PolySystem n`. -/
def PolySystem.Unsatisfiable {n : Nat} (P : PolySystem n) : Prop :=
  ∀ a : Assignment n, ¬ IntSol P a

/-- Abstract proof system over `0/1` linear inequality systems `PolySystem n`. -/
structure PolyProofSystem where
  -- Proof type for inequality system `P : PolySystem n`.
  Proof : ∀ {n : Nat}, PolySystem n → Type
  -- Proof size measure.
  size : ∀ {n : Nat} {P : PolySystem n}, Proof P → Nat
  -- Soundness: refutability implies unsatisfiability over `{0, 1}^n`.
  sound : ∀ {n : Nat} {P : PolySystem n}, Proof P → PolySystem.Unsatisfiable P

/-- Bit-aware size bound for `P : PolySystem n` summing variable count, line count, and
RHS bit-lengths. -/
def polySystemSize {n : Nat} (P : PolySystem n) : Nat :=
  P.length + P.foldl (fun s l => s + n + Nat.log2 (l.rhs.natAbs + 1) + 1) 0

/-- Polynomial simulation between `PolyProofSystem`s. -/
def PolyPSimulates (S T : PolyProofSystem) : Prop :=
  ∃ c k : Nat, ∀ {n : Nat} {P : PolySystem n} (π : T.Proof P),
    ∃ π' : S.Proof P, S.size π' ≤ c * (T.size π + polySystemSize P + n + 2) ^ k

/-- Mutual polynomial incomparability `S ⋈_p T` between two `PolyProofSystem`s. -/
def PolyPIncomparable (S T : PolyProofSystem) : Prop :=
  ¬ PolyPSimulates S T ∧ ¬ PolyPSimulates T S

/-- Syntactic Cutting Planes packaged as a `PolyProofSystem`. -/
def polyCPSystem : PolyProofSystem where
  Proof := SyntacticCPLineqProof
  size := SyntacticCPLineqProof.size
  sound π a ha := by
    obtain ⟨l, hl, hfalse⟩ := syntacticCPLineq_sound π a
    have htrue := ha l hl
    rw [htrue] at hfalse
    cases hfalse

/-- Static Sum-of-Squares packaged as a `PolyProofSystem`. -/
def polySoSSystem : PolyProofSystem where
  Proof := PolySoSRefutation
  size := PolySoSRefutation.size
  sound π := π.sound

private theorem exists_n_poly_lt_knapsack_sos (A K : Nat) :
    ∃ n : Nat, 256 ≤ n ∧ A * (n + 2) ^ K < 2 ^ (n / 256) := by
  let B := max 2 (A * 258 ^ K)
  let E := K + 1
  let e := max 4 (max B (E + 1))
  let m := 2 ^ e
  have he4 : 4 ≤ e := le_max_left _ _
  have heB : B ≤ e := le_trans (le_max_left _ _) (le_max_right _ _)
  have heE : E + 1 ≤ e := le_trans (le_max_right _ _) (le_max_right _ _)
  have hem : e < m := Nat.lt_two_pow_self
  have hBm : B ≤ m := le_of_lt (lt_of_le_of_lt heB hem)
  have hm4 : 4 ≤ m := le_of_lt (lt_of_le_of_lt he4 hem)
  have hsq : ∀ {s : Nat}, 4 ≤ s → s * s ≤ 2 ^ s := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => decide
    | succ s h4 ih =>
        rw [Nat.pow_succ']
        have : 2 * s + 1 ≤ s * s := by nlinarith
        nlinarith
  have heE_lt : e * E < 2 ^ e :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (by omega) (by omega)) (hsq he4)
  have hmE_lt : m ^ E < 2 ^ m := by
    dsimp only [m]
    rw [← Nat.pow_mul]
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) heE_lt
  refine ⟨256 * m, by omega, ?_⟩
  have hdiv : (256 * m) / 256 = m := Nat.mul_div_right m (by decide)
  rw [hdiv]
  have h258 : 256 * m + 2 ≤ 258 * m := by omega
  calc A * (256 * m + 2) ^ K
      ≤ A * (258 * m) ^ K := Nat.mul_le_mul_left A (Nat.pow_le_pow_left h258 K)
    _ = (A * 258 ^ K) * m ^ K := by rw [Nat.mul_pow, ← Nat.mul_assoc]
    _ ≤ B * m ^ K := Nat.mul_le_mul_right _ (le_max_right _ _)
    _ ≤ m * m ^ K := Nat.mul_le_mul_right _ hBm
    _ = m ^ E := by dsimp only [E]; rw [Nat.pow_succ, Nat.mul_comm]
    _ < 2 ^ m := hmE_lt

private theorem polySystemSize_knapsack (n k : Nat) (hk : k ≤ n) :
    polySystemSize (knapsackPolySystem n k) ≤ 5 * (n + 2) := by
  dsimp only [polySystemSize, knapsackPolySystem]
  have hlog : Nat.log2 ((2 * (k : Int) + 1).natAbs + 1) ≤ n + 2 := by
    have hpow : (2 * (k : Int) + 1).natAbs + 1 < 2 ^ (n + 2) := by
      have hn2 : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
      have hmul : 2 ^ (n + 2) = 4 * 2 ^ n := by rw [Nat.pow_add]; ring
      omega
    by_cases hz : Nat.log2 ((2 * (k : Int) + 1).natAbs + 1) = 0
    · omega
    · have h2 : 2 ^ Nat.log2 ((2 * (k : Int) + 1).natAbs + 1) ≤ (2 * (k : Int) + 1).natAbs + 1 :=
        Nat.log2_self_le (by omega)
      have hlt : 2 ^ Nat.log2 ((2 * (k : Int) + 1).natAbs + 1) < 2 ^ (n + 2) := lt_of_le_of_lt h2 hpow
      have hlt_exp := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
      omega
  have hlog2 : Nat.log2 ((-(2 * (k : Int) + 1)).natAbs + 1) ≤ n + 2 := by
    have : (-(2 * (k : Int) + 1)).natAbs = (2 * (k : Int) + 1).natAbs := Int.natAbs_neg _
    rw [this]; exact hlog
  simp only [List.length_cons, List.length_nil, List.foldl_cons, List.foldl_nil,
    knapsackLowerIneq, knapsackUpperIneq]
  omega

/-- **`SoS` Cannot `p`-Simulate `CP` on `PolySystem` (`polySoS_cannot_p_simulate_polyCP`):**
`polySoSSystem` does not polynomially simulate `polyCPSystem`, witnessed by Knapsack
`knapsackPolySystem n (n / 2)`. -/
theorem polySoS_cannot_p_simulate_polyCP : ¬ PolyPSimulates polySoSSystem polyCPSystem := by
  rintro ⟨c, K, hsim⟩
  let A := c * 10 ^ K
  obtain ⟨n, hn256, hlt⟩ := exists_n_poly_lt_knapsack_sos A K
  let P := knapsackPolySystem n (n / 2)
  let π_cp : SyntacticCPLineqProof P := knapsackCPProof n (n / 2)
  obtain ⟨π_sos, hsos_le⟩ := hsim π_cp
  have hlb := (grigoriev_knapsack_sos_exp_size_lb hn256 π_sos).2.2
  have hP_sz : polySystemSize P ≤ 5 * (n + 2) := polySystemSize_knapsack n (n / 2) (Nat.div_le_self n 2)
  have hcp_sz : π_cp.size = 5 := rfl
  have hsum_le : π_cp.size + polySystemSize P + n + 2 ≤ 10 * (n + 2) := by omega
  have hub : π_sos.size ≤ A * (n + 2) ^ K := by
    have h1 : polySoSSystem.size π_sos ≤ c * (polyCPSystem.size π_cp + polySystemSize P + n + 2) ^ K :=
      hsos_le
    dsimp only [polySoSSystem, polyCPSystem] at h1
    calc π_sos.size ≤ c * (10 * (n + 2)) ^ K :=
          le_trans h1 (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hsum_le K))
      _ = (c * 10 ^ K) * (n + 2) ^ K := by rw [Nat.mul_pow, ← Nat.mul_assoc]
  exact absurd (le_trans hlb hub) (not_le_of_gt hlt)

/-- **`CP` Cannot `p`-Simulate `SoS` on `PolySystem` (`polyCP_cannot_p_simulate_polySoS`):**
`polyCPSystem` does not polynomially simulate `polySoSSystem`, witnessed by
`cnfToPolySystem (bphpCNF n n (2 ^ (2 * n) + 1))`. -/
theorem polyCP_cannot_p_simulate_polySoS : ¬ PolyPSimulates polyCPSystem polySoSSystem := by
  rintro ⟨c, K, hsim⟩
  let A := c * 4 ^ K
  obtain ⟨m, hm10, hlt⟩ := exists_n_poly_lt_bphp_cp A K
  let n := 7 * m
  have hn70 : 70 ≤ n := by dsimp only [n]; omega
  let M := 2 ^ (2 * n) + 1
  let F := bphpCNF n n M
  let P := cnfToPolySystem F
  let π_sos : PolySoSRefutation P := sosProofToPolySoS (bphpSoSProof n)
  obtain ⟨π_cp_lineq, hcp_le⟩ := hsim π_sos
  let π_cp : CPProof F := lineqProofToCPProof π_cp_lineq
  have hcp_size_eq : π_cp.size = π_cp_lineq.size := by
    dsimp only [π_cp, lineqProofToCPProof, CPProof.size, SyntacticCPLineqProof.size]
    rw [List.length_map]
  have hlb : 2 ^ (2 ^ m - 1) ≤ π_cp_lineq.size := by
    rw [← hcp_size_eq]
    have hdiv : n / 7 = m := by dsimp only [n]; omega
    simpa [hdiv, F, M] using bphp_cp_exponential_lower_bound hn70 π_cp
  have hsos_ub : π_sos.size ≤ 2 ^ (13 * n) :=
    le_trans (sosProofToPolySoS_size_le (bphpSoSProof n)) (bphp_sos_poly_refutation n (by omega))
  have hvars_ub : M * n + M * n ≤ 2 ^ (13 * n) := by
    have hM2 : M ≤ 2 ^ (2 * n + 1) := by
      dsimp only [M]; have : 1 ≤ 2 ^ (2 * n) := Nat.one_le_pow _ _ (by omega); rw [pow_succ']; omega
    have hn_pow : 2 * n ≤ 2 ^ (2 * n) := by
      calc 2 * n ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 Nat.lt_two_pow_self.le
        _ ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul_right _ (by
            have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega); omega)
        _ = 2 ^ (2 * n) := by rw [← Nat.pow_add, ← two_mul]
    calc M * n + M * n = M * (2 * n) := by ring
      _ ≤ 2 ^ (2 * n + 1) * 2 ^ (2 * n) := Nat.mul_le_mul hM2 hn_pow
      _ = 2 ^ (4 * n + 1) := by rw [← Nat.pow_add]; congr 1; omega
      _ ≤ 2 ^ (13 * n) := Nat.pow_le_pow_right (by omega) (by omega)
  have hP_ub : polySystemSize P ≤ 2 ^ (13 * n) := by
    dsimp only [polySystemSize, P, cnfToPolySystem]
    rw [List.length_map]
    have hrhs_le : ∀ cl ∈ F, Nat.log2 ((clauseToCPLineq cl).rhs.natAbs + 1) ≤ 4 * n + 1 := by
      intro cl hcl
      have hw := bphpCNF_width_le n n M cl hcl
      have hrhs_abs : (clauseToCPLineq cl).rhs.natAbs ≤ 4 * n + 1 := by
        dsimp only [clauseToCPLineq]
        have hsum_b : ∀ (xs : List (Lit (M * n + M * n))),
            (intSum xs (fun l => if l.sign then (0 : Int) else 1)).natAbs ≤
              xs.length := by
          intro xs; induction xs with
          | nil => simp [intSum]
          | cons l rest ih =>
              rw [intSum_cons, List.length_cons]
              cases l.sign <;> simp <;> omega
        have hb := hsum_b cl
        omega
      have hlog_le : ∀ x : Nat, Nat.log2 (x + 1) ≤ x := by
        intro x; by_cases hx : x = 0
        · subst hx; decide
        · have h2 : 2 ^ Nat.log2 (x + 1) ≤ x + 1 := Nat.log2_self_le (by omega)
          have hlt := Nat.lt_two_pow_self (n := Nat.log2 (x + 1))
          omega
      exact le_trans (hlog_le _) hrhs_abs
    have hfold_le :
        (F.map clauseToCPLineq).foldl
          (fun s l => s + (M * n + M * n) + Nat.log2 (l.rhs.natAbs + 1) + 1) 0 ≤
          F.length * (M * n + M * n + (4 * n + 2)) := by
      rw [List.foldl_map]
      have hsub := foldl_const_add_le F
        (fun cl => (M * n + M * n) + Nat.log2 ((clauseToCPLineq cl).rhs.natAbs + 1) + 1)
        (M * n + M * n + (4 * n + 2)) (fun cl hcl => by have := hrhs_le cl hcl; omega)
      have hfeq : (fun (s : Nat) (cl : Clause (M * n + M * n)) =>
            s + (M * n + M * n) + Nat.log2 ((clauseToCPLineq cl).rhs.natAbs + 1) + 1) =
          (fun s cl => s + ((M * n + M * n) + Nat.log2 ((clauseToCPLineq cl).rhs.natAbs + 1) + 1)) := by
        funext s cl; omega
      rw [hfeq]
      exact hsub
    have hM2 : M ≤ 2 ^ (2 * n + 1) := by
      dsimp only [M]; have : 1 ≤ 2 ^ (2 * n) := Nat.one_le_pow _ _ (by omega); rw [pow_succ']; omega
    have hFl : F.length ≤ 2 ^ (6 * n + 2) := by
      calc F.length ≤ M * M * 2 ^ (n + n) := bphpCNF_length_le n n M
        _ = M ^ 2 * 2 ^ (2 * n) := by rw [sq, ← two_mul]
        _ ≤ (2 ^ (2 * n + 1)) ^ 2 * 2 ^ (2 * n) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hM2 2)
        _ = 2 ^ (6 * n + 2) := by rw [← pow_mul, ← pow_add]; congr 1; omega
    have hinner : M * n + M * n + (4 * n + 2) ≤ 2 ^ (5 * n) := by
      have h4n : 4 * n + 2 ≤ 2 ^ (4 * n) := by
        have : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
        have : 2 ^ 3 ≤ 2 ^ (3 * n) := Nat.pow_le_pow_right (by omega) (by omega)
        have hpow : 2 ^ (4 * n) = 2 ^ n * 2 ^ (3 * n) := by rw [← Nat.pow_add]; congr 1; omega
        nlinarith
      have h1 : M * n + M * n ≤ 2 ^ (4 * n + 1) := by
        have hn_pow : 2 * n ≤ 2 ^ (2 * n) := by
          calc 2 * n ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 Nat.lt_two_pow_self.le
            _ ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul_right _ (by
                have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega); omega)
            _ = 2 ^ (2 * n) := by rw [← Nat.pow_add, ← two_mul]
        calc M * n + M * n = M * (2 * n) := by ring
          _ ≤ 2 ^ (2 * n + 1) * 2 ^ (2 * n) := Nat.mul_le_mul hM2 hn_pow
          _ = 2 ^ (4 * n + 1) := by rw [← Nat.pow_add]; congr 1; omega
      have h5 : 2 ^ (4 * n + 1) + 2 ^ (4 * n) ≤ 2 ^ (5 * n) := by
        have h1' : 2 ^ (4 * n + 1) ≤ 2 ^ (4 * n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
        have h2' : 2 ^ (4 * n) ≤ 2 ^ (4 * n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
        have h3' : 2 ^ (4 * n + 2) + 2 ^ (4 * n + 2) = 2 ^ (4 * n + 3) := by
          rw [Nat.pow_succ']; ring
        have h4' : 2 ^ (4 * n + 3) ≤ 2 ^ (5 * n) := Nat.pow_le_pow_right (by omega) (by omega)
        calc 2 ^ (4 * n + 1) + 2 ^ (4 * n)
            ≤ 2 ^ (4 * n + 2) + 2 ^ (4 * n + 2) := Nat.add_le_add h1' h2'
          _ = 2 ^ (4 * n + 3) := h3'
          _ ≤ 2 ^ (5 * n) := h4'
      omega
    calc F.length + (F.map clauseToCPLineq).foldl _ 0
        ≤ F.length + F.length * (M * n + M * n + (4 * n + 2)) :=
          Nat.add_le_add_left hfold_le F.length
      _ ≤ 2 ^ (6 * n + 2) + 2 ^ (6 * n + 2) * 2 ^ (5 * n) :=
          Nat.add_le_add hFl (Nat.mul_le_mul hFl hinner)
      _ ≤ 2 ^ (11 * n + 3) := by
          have hprod : 2 ^ (6 * n + 2) * 2 ^ (5 * n) = 2 ^ (11 * n + 2) := by
            rw [← Nat.pow_add]; congr 1; omega
          have hle1 : 2 ^ (6 * n + 2) ≤ 2 ^ (11 * n + 2) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          calc 2 ^ (6 * n + 2) + 2 ^ (6 * n + 2) * 2 ^ (5 * n)
              ≤ 2 ^ (11 * n + 2) + 2 ^ (11 * n + 2) := by rw [hprod]; exact Nat.add_le_add hle1 le_rfl
            _ = 2 ^ (11 * n + 3) := by rw [Nat.pow_succ']; ring
      _ ≤ 2 ^ (13 * n) := Nat.pow_le_pow_right (by omega) (by omega)
  have hsum_ub : π_sos.size + polySystemSize P + (M * n + M * n) + 2 ≤ 4 * 2 ^ (13 * n) := by
    have h2 : 2 ≤ 2 ^ (13 * n) :=
      le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by dsimp only [n]; omega))
    calc π_sos.size + polySystemSize P + (M * n + M * n) + 2
        ≤ 2 ^ (13 * n) + 2 ^ (13 * n) + 2 ^ (13 * n) + 2 ^ (13 * n) := by
            exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hsos_ub hP_ub) hvars_ub) h2
      _ = 4 * 2 ^ (13 * n) := by ring
  have hcp_ub : π_cp_lineq.size ≤ A * (2 ^ (13 * n)) ^ K := by
    have h1 : polyCPSystem.size π_cp_lineq ≤
        c * (polySoSSystem.size π_sos + polySystemSize P + (M * n + M * n) + 2) ^ K := hcp_le
    dsimp only [polyCPSystem, polySoSSystem] at h1
    calc π_cp_lineq.size ≤ c * (4 * 2 ^ (13 * n)) ^ K :=
          le_trans h1 (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hsum_ub K))
      _ = (c * 4 ^ K) * (2 ^ (13 * n)) ^ K := by rw [Nat.mul_pow, ← Nat.mul_assoc]
  have hcp_ub_m : π_cp_lineq.size ≤ A * (2 ^ (13 * (7 * m))) ^ K := hcp_ub
  exact absurd (le_trans hlb hcp_ub_m) (not_le_of_gt hlt)

/-- **Unconditional Mutual Incomparability `CP ⋈_p SoS` (`polyCP_incomparable_polySoS`):**
Neither Cutting Planes nor static Sum-of-Squares polynomially simulates the other over
`0/1` integer linear inequality systems `PolySystem`. -/
theorem polyCP_incomparable_polySoS : PolyPIncomparable polyCPSystem polySoSSystem :=
  ⟨polyCP_cannot_p_simulate_polySoS, polySoS_cannot_p_simulate_polyCP⟩

/-- **Mutual Round Incomparability `CP / CG ⋈ LS₊` (`cp_lsPlus_round_incomparable`):**
1. On Knapsack `knapsackPolySystem n (n / 2)` (`1 ≤ n`), Cutting Planes finishes in `1`
   Chvátal–Gomory division round (`5` lines), whereas `LS₊` requires linear `n / 2 - 1` rounds.
2. On `cliquePolytope n`, `LS₊` derives `cliqueIneqQ n` in `1` round (`≤ 4n² + 8` steps) and
   refutes `clique2ClausalCNF n` (`2 ≤ n`) in `1` round (`≤ 5n² + 12` steps), whereas
   Chvátal–Gomory / `CP` division rank requires `Θ(log n)` rounds (`2 ^ (r + 1) < n →
   ¬ CGClosure r (cliquePolytope n) (cliqueIneq n)`). -/
theorem cp_lsPlus_round_incomparable :
    (∀ n : Nat, 1 ≤ n →
      HasCGRefutation 1 (knapsackPolySystem n (n / 2)) ∧
      (knapsackCPProof n (n / 2)).size = 5 ∧
      ∀ π : LSPlusProof (polySystemToQMLAxioms (knapsackPolySystem n (n / 2))),
        n ≤ 2 * π.rounds + 2) ∧
    (∀ n r : Nat,
      (∃ D : LSPlusRoundDeriv (polySystemToQMLAxioms (cliquePolytope n)) 1 (cliqueIneqQ n),
        D.steps.length ≤ 4 * n * n + 8) ∧
      (2 ≤ n → ∃ π : LSPlusCNFProof (clique2ClausalCNF n),
        π.rounds ≤ 1 ∧ π.size ≤ 5 * n * n + 12) ∧
      (2 ^ (r + 1) < n → ¬ CGClosure r (cliquePolytope n) (cliqueIneq n))) := by
  refine ⟨fun n hn => ?_, fun n r => ?_⟩
  · have h := cp_knapsack_one_division_linear_refutation n (n / 2)
    exact ⟨h.1.2, h.1.1, h.2 hn⟩
  · exact ⟨cliquePolytope_lsPlus_cliqueIneq_round1 n,
      fun hn2 => clique2ClausalCNF_lsPlus_round1_refutation n hn2,
      fun hlt => clique_inequality_cgRank_log_lower_bound hlt⟩

/-! ## Section 5: Master Module-3 Synthesis -/

/-- **Knapsack Cutting Planes vs. Sum-of-Squares Incomparability Synthesis
(`knapsack_cp_vs_sos_incomparability_synthesis`):**
Combines all four results of this module:
1. Constant `5`-line, `1`-division `CP` refutation of `knapsackPolySystem n k` vs. linear `Ω(n)`
   `LS₊` round lower bound (`cp_knapsack_one_division_linear_refutation`);
2. Exponential `2 ^ Ω(n)` `SoS` size lower bound on `knapsackPolySystem n (n / 2)`
   (`grigoriev_knapsack_sos_exp_size_lb`);
3. Polynomial-size `SoS` refutation of weak `BPHP_n^M` (`bphp_sos_poly_refutation`) and
   `¬ PSimulates cuttingPlanesSystem sosSystem` on `CNFProofSystem` (`cp_cannot_p_simulate_sos`);
4. Unconditional `CP ⋈_p SoS` mutual incomparability (`polyCP_incomparable_polySoS`) and
   `CP / CG ⋈ LS₊` round incomparability (`cp_lsPlus_round_incomparable`). -/
theorem knapsack_cp_vs_sos_incomparability_synthesis :
    (∀ n k : Nat, (knapsackCPProof n k).size = 5 ∧ HasCGRefutation 1 (knapsackPolySystem n k)) ∧
    (∀ {n : Nat}, 256 ≤ n → ∀ π : PolySoSRefutation (knapsackPolySystem n (n / 2)),
      n ≤ π.degree ∧ 2 ^ (n / 256) ≤ π.monomialSize ∧ 2 ^ (n / 256) ≤ π.size) ∧
    (∀ {n : Nat}, 1 ≤ n → (bphpSoSProof n).size ≤ 2 ^ (13 * n)) ∧
    ¬ PSimulates cuttingPlanesSystem sosSystem ∧
    PolyPIncomparable polyCPSystem polySoSSystem ∧
    ((∀ n : Nat, 1 ≤ n →
        HasCGRefutation 1 (knapsackPolySystem n (n / 2)) ∧
        ∀ π : LSPlusProof (polySystemToQMLAxioms (knapsackPolySystem n (n / 2))),
          n ≤ 2 * π.rounds + 2) ∧
      (∀ n r : Nat,
        (∃ D : LSPlusRoundDeriv (polySystemToQMLAxioms (cliquePolytope n)) 1 (cliqueIneqQ n),
          D.steps.length ≤ 4 * n * n + 8) ∧
        (2 ^ (r + 1) < n → ¬ CGClosure r (cliquePolytope n) (cliqueIneq n)))) :=
  ⟨fun n k => ⟨rfl, knapsack_cg_rank_one_refutation n k⟩,
   fun hn π => grigoriev_knapsack_sos_exp_size_lb hn π,
   fun hn => bphp_sos_poly_refutation _ hn,
   cp_cannot_p_simulate_sos,
   polyCP_incomparable_polySoS,
   ⟨fun n hn => ⟨(cp_lsPlus_round_incomparable.1 n hn).1, (cp_lsPlus_round_incomparable.1 n hn).2.2⟩,
    fun n r => ⟨(cp_lsPlus_round_incomparable.2 n r).1, (cp_lsPlus_round_incomparable.2 n r).2.2⟩⟩⟩

end PNP.KnapsackCPVsSoSIncomparability

