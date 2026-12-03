/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic
import PNP.AGHTIPSAndTauConjectureCore
import PNP.RazPermanentDeterminantMultilinearLB
import PNP.ConstDepthMultilinearAtlas
import PNP.SoSAndSheraliAdamsAtlas
import PNP.NonnegativeJuntasGLMWZAtlas
import PNP.SemiAlgebraicIncomparabilityAtlas

/-!
# AGHT Semialgebraic, Multilinear-IPS, and Nonnegative-Rank Lower Bounds

This module proves Alekseev–Grigoriev–Hirsch–Tzameret's (AGHT) (*STOC 2020*, pp. 54–67, `doi:10.1145/3357713.3384245`;
*SIAM J. Comput.* 53(3):648–700, 2024, `doi:10.1137/20m1374523`) unconditional lower bounds and
reductions linking static Positivstellensatz (`StaticPosProof`, `Pos_C`), Sum-of-Squares (`SoS`),
Cutting Planes (`CP`), restricted Linear-IPS (`IPS_LIN`), and matrix rank / nonnegative-rank lifts:

1. **Exact `StaticPosProof → SoS` Compilation & Knapsack `Pos` vs. `CP` Contrast (`Section 1`):**
   - Defines `algCircuitToQMLPoly : AlgCircuit ℚ n → QMLPoly n` faithfully preserving Boolean
     evaluations (`algCircuitToQMLPoly_evalQ`) and formal degree (`algCircuitToQMLPoly_maxDeg_le`).
   - Constructs the Knapsack circuit `knapsackCircuit n k` computing `∑_{i < n} x_i - (k + 1 / 2)`
     and compiles any `StaticPosProof ℚ [knapsackCircuit n k] []` directly into both a
     `KnapsackSoSRefutation n (k + 1 / 2)` of degree `≤ π.formalDegree` (`staticPosKnapsackToSoS`)
     and a `PolySoSRefutation (knapsackPolySystem n k)` via quadratic polarization
     `r * f = (1 / 8) * (r + 1)^2 * (2 * f) + (1 / 8) * (r - 1)^2 * (-2 * f)`
     (`staticPosKnapsackToPolySoS`).
   - Proves `aght_knapsack_sos_degree_lb` (`2 * min (k + 1) (n - k) ≤ π.formalDegree`),
     `aght_knapsack_gadget_pos_degree_lb` (lifting to arbitrary block gadgets
     `liftCircuitByGadgets`), and `aght_knapsack_pos_exp_sparsity_lb` (unconditional exponential
     `2 ^ (n / 256)` multilinear-sparsity lower bound for unbounded-degree `StaticPosProof`),
     packaged with Cutting Planes' `5`-line `1`-division refutation in
     `aght_pos_vs_cp_knapsack_contrast`.

2. **Unconditional `IPS_LIN` Lower Bounds for `ROABP`, Multilinear Formulas, Constant-Depth
   Multilinear Circuits, and `k`-Sparse Polynomials (`Section 2`):**
   - Proves `evalMatrix_rank_le_support_card` (`(evalMatrix σ (t := t) P).rank ≤ P.support.card`)
     and `binarySubsetSum_anyOrder_evalMatrix_rank_eq` (full Cauchy rank `2 ^ m` under every
     variable ordering `σ : VarOrder (2 * m)`).
   - Derives `aght_sparse_binary_subset_sum_ips_lb` (`2 ^ m ≤ g.toMvPoly.support.card` without
     multilinearity assumptions), `aght_multilinear_formula_ips_n_pow_log_n` and
     `aght_multilinear_formula_ips_superpoly_lb` (`(2 * m) ^ Ω(log (2 * m))`),
     `aght_constDepth_multilin_ips_lb` (`2 ^ r ≤ C.size + 1` via Raz–Yehudayoff), and
     `aght_gadget_lifted_binary_subset_sum_roabp_ips_lb` (`2 ^ m ≤ π.size` for any block gadget
     family `G`), united in `aght_multilinear_and_roabp_ips_exp_lb`.

3. **AGHT's `Pos_C` Low-Rank, Nonnegative-Rank, and `SoS` Lift (`Section 3`):**
   - Defines the strictly positive numerator matrix `posPositiveNumeratorMat π σ t` (`≥ 1`
     entrywise) and negated multiplier matrix `posNegMultMat π σ t` of any
     `StaticPosProof ℚ [f] []` with `f > 0` on `{0, 1}^n`, proving the Hadamard relation
     `posPositiveNumeratorMat = posNegMultMat *ₕ evalMatrix f`.
   - Proves `aght_pos_rank_and_nonnegRank_lift` and `aght_pos_to_low_rank_and_sos_lift`:
     rank transfer `M_pos.rank ≤ r_f * r_g` (with `r_f = 2` on `binarySubsetSumAxiom`), square-term
     rank upper bound `1 + (#sq) * r_sq^2`, reciprocal-rank lower bound `2 ^ m ≤ r_g * r_inv`,
     Yannakakis LP extension complexity bridge (`yannakakis_nonnegRank_le_extComplexity`), and
     Kaibel–Weltge's exponential `nonnegRank` vs. `rank` separation on `udisjSqMat` / `corrPolytope`.

## References

- AGHT, *Semialgebraic Proofs, IPS Lower Bounds, and the `τ`-Conjecture: Can a Natural
  Number Be Negative?*, *STOC 2020*, pp. 54–67 (`doi:10.1145/3357713.3384245`);
  *SIAM J. Comput.* 53(3):648–700, 2024 (`doi:10.1137/20m1374523`).
- Dima Grigoriev, *Complexity of Positivstellensatz proofs for the knapsack*,
  *Comput. Complex.* 10(2):139–154, 2001.
- Ran Raz, *Multi-linear formulas for permanent and determinant are of super-polynomial size*,
  *J. ACM* 56(2):8:1–8:17, 2009.
- Ran Raz and Amir Yehudayoff, *Lower bounds and separations for constant depth multilinear
  circuits*, *Comput. Complex.* 18(2):171–207, 2009.
- Michael A. Forbes, Amir Shpilka, Iddo Tzameret, and Avi Wigderson, *Proof complexity lower bounds
  from algebraic circuit complexity*, *Theory of Computing* 17(10):1–88, 2021.
- Mika Göös, Shachar Lovett, Raghu Meka, Thomas Watson, and David Zuckerman,
  *Rectangles are nonnegative juntas*, *SIAM J. Comput.* 45(5):1835–1869, 2016.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.AGHTSemiAlgebraicLowerBounds

open scoped BigOperators
open Matrix
open PNP.FiniteSearch (Assignment)
open PNP.IdealProofSystem
open PNP.AlgebraicProofCore
open PNP.IPSSymmetricPolynomialReductionCore
open PNP.IPSKnapsackPCDegreeLowerBound
open PNP.ROABPAndEvalDimension
open PNP.AlgebraicNaturalProofsCore
open PNP.FunctionalLowerBoundMethodIPS
open PNP.SubsetSumROABPIPSLowerBound
open PNP.PartialDerivMatrixRankBounds
open PNP.MultilinearFormulaAndLogProdCore
open PNP.RazPermanentDeterminantMultilinearLB
open PNP.ConstDepthMultilinearCircuitCore
open PNP.RazYehudayoffProductDecompositionCore
open PNP.RazYehudayoffExpLBAndHierarchy
open PNP.ChvatalGomoryRankCore hiding ratSum ratSum_nil ratSum_cons ratSum_append ratSum_map
  ratSum_congr ratSum_add ratSum_mul_left ratSum_mul_right ratSum_const ratSum_zero ratSum_comm
  ratSum_nonneg_of_forall
open PNP.SheraliAdamsCore
open PNP.SumOfSquaresCoreAndDuality
open PNP.AtseriasHakoniemiSizeDegree
open PNP.SoSAndSheraliAdamsAtlas
open PNP.LovaszSchrijverPSDCore
open PNP.KnapsackSymmetricPseudoExpCore
open PNP.GrigorievKnapsackSoSLowerBound
open PNP.KnapsackCPVsSoSIncomparability
open PNP.SemiAlgebraicIncomparabilityAtlas
open PNP.ConicalJuntaAndNonnegRankCore
open PNP.GLMWZExtensionComplexityAndLogRankSep
open PNP.NonnegativeJuntasGLMWZAtlas
open PNP.AGHTPositivstellensatzResLinCore
open PNP.AGHTIPSAndTauConjectureCore

/-! ## Section 1: Exact `StaticPosProof → SoS` Compilation & Knapsack `Pos` vs. `CP` Contrast -/

/-- Evaluate a single `AlgGate ℚ n` inside the multilinear Boolean polynomial ring `QMLPoly n`. -/
def evalAlgGateQML {n : Nat} (vals : List (QMLPoly n)) : AlgGate ℚ n → QMLPoly n
  | .const c => QMLPoly.const n c
  | .var v => QMLPoly.var v
  | .add i j => (vals.getD i (QMLPoly.zero n)).add (vals.getD j (QMLPoly.zero n))
  | .mul i j => (vals.getD i (QMLPoly.zero n)).mul (vals.getD j (QMLPoly.zero n))

/-- Sequentially evaluate a gate list into `QMLPoly n`. -/
def evalAlgGatesQML {n : Nat} (vals : List (QMLPoly n)) :
    List (AlgGate ℚ n) → List (QMLPoly n)
  | [] => vals
  | g :: gs => evalAlgGatesQML (vals ++ [evalAlgGateQML vals g]) gs

/-- Compile an algebraic circuit `C : AlgCircuit ℚ n` into a multilinear polynomial `QMLPoly n`
preserving Boolean evaluations (`{0, 1}^n`) and formal degree. -/
def algCircuitToQMLPoly {n : Nat} (C : AlgCircuit ℚ n) : QMLPoly n :=
  (evalAlgGatesQML [] C.gates).getD C.out (QMLPoly.zero n)

private theorem list_getD_map_evalQ {n : Nat} (vals : List (QMLPoly n)) (a : Assignment n)
    (i : Nat) :
    (vals.getD i (QMLPoly.zero n)).evalQ a = (vals.map fun p => p.evalQ a).getD i 0 := by
  by_cases hi : i < vals.length
  · rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hi),
      List.getElem_map]
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi),
      List.getD_eq_default _ _ (by rw [List.length_map]; exact Nat.le_of_not_lt hi)]
    simp [QMLPoly.evalQ, QMLPoly.zero, ratSum]

private theorem evalAlgGatesQML_map_evalQ {n : Nat} (a : Assignment n) :
    ∀ (gs : List (AlgGate ℚ n)) (vals : List (QMLPoly n)),
      (evalAlgGatesQML vals gs).map (fun p => p.evalQ a) =
        evalAlgGates (RingHom.id ℚ) (boolVec a) (vals.map fun p => p.evalQ a) gs
  | [], vals => rfl
  | g :: gs, vals => by
      simp only [evalAlgGatesQML, evalAlgGates]
      have hgate : (evalAlgGateQML vals g).evalQ a =
          evalAlgGate (RingHom.id ℚ) (boolVec a) (vals.map fun p => p.evalQ a) g := by
        cases g with
        | const c => simp [evalAlgGateQML, evalAlgGate, QMLPoly.evalQ_const]
        | var v =>
            simp only [evalAlgGateQML, evalAlgGate, qmlPoly_evalQ_var_eq, boolVec]
        | add i j =>
            simp only [evalAlgGateQML, evalAlgGate, QMLPoly.evalQ_add, list_getD_map_evalQ]
        | mul i j =>
            simp only [evalAlgGateQML, evalAlgGate, QMLPoly.evalQ_mul, list_getD_map_evalQ]
      have hstep := evalAlgGatesQML_map_evalQ a gs (vals ++ [evalAlgGateQML vals g])
      simpa only [List.map_append, List.map_singleton, hgate] using hstep

/-- `algCircuitToQMLPoly C` agrees with `C.eval (boolVec a)` on every Boolean assignment `a`. -/
theorem algCircuitToQMLPoly_evalQ {n : Nat} (C : AlgCircuit ℚ n) (a : Assignment n) :
    (algCircuitToQMLPoly C).evalQ a = C.eval (boolVec a) := by
  dsimp only [algCircuitToQMLPoly, AlgCircuit.eval, AlgCircuit.evalHom]
  rw [list_getD_map_evalQ, evalAlgGatesQML_map_evalQ]
  rfl

private theorem evalAlgGatesQML_maxDeg_inv {n : Nat} :
    ∀ (gs : List (AlgGate ℚ n)) (vals : List (QMLPoly n)) (degs : List Nat),
      vals.length = degs.length →
      (∀ k : Nat, (vals.getD k (QMLPoly.zero n)).maxDeg ≤ degs.getD k 0) →
      (evalAlgGatesQML vals gs).length = (evalGateDegs degs gs).length ∧
      ∀ k : Nat, ((evalAlgGatesQML vals gs).getD k (QMLPoly.zero n)).maxDeg ≤
        (evalGateDegs degs gs).getD k 0
  | [], vals, degs, hlen, hdeg => ⟨hlen, hdeg⟩
  | g :: gs, vals, degs, hlen, hdeg => by
      have hgate : (evalAlgGateQML vals g).maxDeg ≤ evalGateDeg degs g := by
        cases g with
        | const c =>
            simp [evalAlgGateQML, evalGateDeg, QMLPoly.const, QMLPoly.maxDeg]
            split_ifs <;> simp [Monomial.one, Monomial.deg]
        | var v => exact qmlPoly_maxDeg_var_le v
        | add i j =>
            exact le_trans (QMLPoly.maxDeg_add_le _ _) (max_le_max (hdeg i) (hdeg j))
        | mul i j =>
            exact le_trans (QMLPoly.maxDeg_mul_le _ _) (Nat.add_le_add (hdeg i) (hdeg j))
      refine evalAlgGatesQML_maxDeg_inv gs (vals ++ [evalAlgGateQML vals g])
        (degs ++ [evalGateDeg degs g]) ?_ ?_
      · simp [hlen]
      · intro k
        by_cases hk : k < vals.length
        · have hk' : k < degs.length := by omega
          rw [List.getD_eq_getElem _ _ (by simp; omega),
            List.getD_eq_getElem _ _ (by simp; omega),
            List.getElem_append_left hk, List.getElem_append_left hk']
          have hdk := hdeg k
          rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hk'] at hdk
          exact hdk
        · by_cases hkeq : k = vals.length
          · subst hkeq
            rw [List.getD_eq_getElem _ _ (by simp),
              List.getD_eq_getElem _ _ (by simp [hlen]),
              List.getElem_append_right le_rfl,
              List.getElem_append_right (by omega)]
            simp only [Nat.sub_self, hlen, List.getElem_singleton]
            exact hgate
          · have hge1 : (vals ++ [evalAlgGateQML vals g]).length ≤ k := by simp; omega
            have hge2 : (degs ++ [evalGateDeg degs g]).length ≤ k := by simp; omega
            rw [List.getD_eq_default _ _ hge1, List.getD_eq_default _ _ hge2]
            simp [QMLPoly.maxDeg, QMLPoly.zero]

/-- `algCircuitToQMLPoly C` has multilinear degree at most `C.formalDegree`. -/
theorem algCircuitToQMLPoly_maxDeg_le {n : Nat} (C : AlgCircuit ℚ n) :
    (algCircuitToQMLPoly C).maxDeg ≤ C.formalDegree :=
  (evalAlgGatesQML_maxDeg_inv C.gates [] [] rfl fun _ => by
    simp [QMLPoly.maxDeg, QMLPoly.zero]).2 C.out

/-- Explicit algebraic circuit computing the Knapsack polynomial `∑_{i < n} x_i - (k + 1 / 2)`
over `ℚ`. -/
def knapsackCircuit (n k : Nat) : AlgCircuit ℚ n :=
  let b0 := AlgBuilder.init ℚ n
  let rC := b0.emitConst (-(knapsackHalfInt k))
  let rSum := (List.finRange n).foldl
    (fun (acc : AlgBuilder ℚ n × Nat) (i : Fin n) =>
      let rv := acc.1.emitVar i
      rv.1.emitAdd acc.2 rv.2)
    rC
  rSum.1.toCircuit rSum.2

private theorem knapsack_fold_spec {n : Nat} (xs : List (Fin n)) (b : AlgBuilder ℚ n) (w : Nat)
    (hw : w < b.gates.length) (x : Fin n → ℚ) :
    let res := xs.foldl
      (fun (acc : AlgBuilder ℚ n × Nat) (i : Fin n) =>
        let rv := acc.1.emitVar i
        rv.1.emitAdd acc.2 rv.2)
      (b, w)
    b.IsPrefix res.1 ∧ res.2 < res.1.gates.length ∧
    res.1.evalWire (RingHom.id ℚ) x res.2 =
      b.evalWire (RingHom.id ℚ) x w + (xs.map x).sum ∧
    (xs ≠ [] → 1 ≤ res.1.wireDeg res.2) := by
  induction xs generalizing b w with
  | nil =>
      exact ⟨AlgBuilder.IsPrefix.refl b, hw, by simp, fun h => absurd rfl h⟩
  | cons i rest ih =>
      simp only [List.foldl_cons]
      let rv := b.emitVar i
      let ra := rv.1.emitAdd w rv.2
      have hrv := b.emitVar_spec i (RingHom.id ℚ) x
      have hra := rv.1.emitAdd_spec w rv.2 (RingHom.id ℚ) x
      have hpre1 : b.IsPrefix ra.1 := hrv.1.trans hra.1
      have hih := ih ra.1 ra.2 hra.2.2.1
      refine ⟨hpre1.trans hih.1, hih.2.1, ?_, fun _ => ?_⟩
      · rw [hih.2.2.1, hra.2.2.2.1, hrv.1.evalWire_eq hw, hrv.2.2.2.1]
        simp only [List.map_cons, List.sum_cons]
        ring
      · by_cases hrest : rest = []
        · subst hrest
          simp only [List.foldl_nil]
          rw [hra.2.2.2.2, hrv.2.2.2.2]
          exact le_max_right _ _
        · exact hih.2.2.2 hrest

/-- On every Boolean assignment `a`, `knapsackCircuit n k` evaluates to
`(knapsackPoly n (knapsackHalfInt k)).evalQ a`. -/
theorem knapsackCircuit_eval_bool (n k : Nat) (a : Assignment n) :
    (knapsackCircuit n k).eval (boolVec a) = (knapsackPoly n (knapsackHalfInt k)).evalQ a := by
  dsimp only [knapsackCircuit, AlgCircuit.eval]
  let b0 := AlgBuilder.init ℚ n
  let rC := b0.emitConst (-(knapsackHalfInt k))
  have hrC := b0.emitConst_spec (-(knapsackHalfInt k)) (RingHom.id ℚ) (boolVec a)
  have hfold := knapsack_fold_spec (List.finRange n) rC.1 rC.2 hrC.2.2.1 (boolVec a)
  rw [AlgBuilder.evalHom_toCircuit, hfold.2.2.1, hrC.2.2.2.1, knapsackPoly_evalQ]
  have hsum : ((List.finRange n).map (boolVec (F := ℚ) a)).sum = (assignWeight a : ℚ) := by
    dsimp only [assignWeight]
    have hgen : ∀ xs : List (Fin n),
        (xs.map (boolVec (F := ℚ) a)).sum = ((xs.filter fun i => a i).length : ℚ) := by
      intro xs
      induction xs with
      | nil => simp
      | cons i rest ih =>
          simp only [List.map_cons, List.sum_cons, List.filter_cons, ih, boolVec]
          cases a i <;> simp [add_comm]
    exact hgen (List.finRange n)
  rw [hsum]
  simp only [RingHom.id_apply]
  ring

/-- `knapsackCircuit n k` never vanishes on `{0, 1}^n`. -/
theorem knapsackCircuit_nonvan (n k : Nat) (a : Assignment n) :
    (knapsackCircuit n k).eval (boolVec a) ≠ 0 := by
  rw [knapsackCircuit_eval_bool]
  exact knapsackHalfInt_unsat n k a

/-- For `1 ≤ n`, `knapsackCircuit n k` has formal syntactic degree at least `1`. -/
theorem knapsackCircuit_formalDegree_ge_one {n k : Nat} (hn : 1 ≤ n) :
    1 ≤ (knapsackCircuit n k).formalDegree := by
  dsimp only [knapsackCircuit, AlgCircuit.formalDegree, AlgBuilder.toCircuit]
  let b0 := AlgBuilder.init ℚ n
  let rC := b0.emitConst (-(knapsackHalfInt k))
  have hrC := b0.emitConst_spec (-(knapsackHalfInt k)) (RingHom.id ℚ) (fun _ => 0)
  have hfold := knapsack_fold_spec (List.finRange n) rC.1 rC.2 hrC.2.2.1 (fun _ => 0)
  have hne : List.finRange n ≠ [] := by
    intro h
    have := congrArg List.length h
    simp at this
    omega
  exact hfold.2.2.2 hne

private theorem foldl_max_ge_of_mem {α : Type} (xs : List α) (f : α → Nat) :
    ∀ (init : Nat) (x : α), x ∈ xs → f x ≤ (xs.map f).foldl max init := by
  induction xs with
  | nil => intro _ _ h; cases h
  | cons a rest ih =>
      intro init x hx
      simp only [List.map_cons, List.foldl_cons]
      rcases List.mem_cons.mp hx with rfl | hmem
      · have hmono : ∀ (ys : List Nat) (z : Nat), z ≤ ys.foldl max z := by
          intro ys
          induction ys with
          | nil => intro _; exact le_rfl
          | cons y ys ihy =>
              intro z
              simp only [List.foldl_cons]
              exact le_trans (le_max_left z y) (ihy _)
        exact le_trans (le_max_right init (f x)) (hmono (rest.map f) _)
      · exact ih (max init (f a)) x hmem

private theorem sqTermsPoly_append_evalQ {n : Nat} (s₁ s₂ : List (SoSSquareTerm n))
    (a : Assignment n) :
    (sqTermsPoly (s₁ ++ s₂)).evalQ a = (sqTermsPoly s₁).evalQ a + (sqTermsPoly s₂).evalQ a := by
  dsimp only [sqTermsPoly]
  induction s₁ with
  | nil => simp [QMLPoly.evalQ, QMLPoly.zero, ratSum]
  | cons t rest ih =>
      simp only [List.cons_append, List.foldr_cons, QMLPoly.evalQ_add, QMLPoly.evalQ_scale,
        QMLPoly.evalQ_mul, ih]
      ring

private theorem sqTermsPoly_attach_map_evalQ {n : Nat} {α : Type}
    (xs : List α) (c : α → ℚ) (hc : ∀ x ∈ xs, 0 ≤ c x) (p : α → AlgCircuit ℚ n)
    (a : Assignment n) :
    (sqTermsPoly (xs.attach.map fun t =>
      ⟨c t.1, hc t.1 t.2, algCircuitToQMLPoly (p t.1)⟩)).evalQ a =
      (xs.map fun x => c x * ((p x).eval (boolVec a)) ^ 2).sum := by
  induction xs with
  | nil => simp [sqTermsPoly, QMLPoly.evalQ, QMLPoly.zero, ratSum]
  | cons x rest ih =>
      rw [List.attach_cons, List.map_cons, List.map_map]
      simp only [sqTermsPoly, List.foldr_cons, QMLPoly.evalQ_add, QMLPoly.evalQ_scale,
        QMLPoly.evalQ_mul, algCircuitToQMLPoly_evalQ, List.map_cons, List.sum_cons]
      have htail := ih (fun y hy => hc y (List.mem_cons_of_mem x hy))
      change c x * ((p x).eval (boolVec a) * (p x).eval (boolVec a)) +
        (sqTermsPoly (rest.attach.map fun t =>
          ⟨c t.1, hc t.1 (List.mem_cons_of_mem x t.2), algCircuitToQMLPoly (p t.1)⟩)).evalQ a = _
      rw [htail, sq]

/-- **Exact Compilation of `StaticPosProof` into `KnapsackSoSRefutation` (`staticPosKnapsackToSoS`):**
Compiles any `StaticPosProof ℚ [knapsackCircuit n k] []` into an exact multilinear
`KnapsackSoSRefutation n (k + 1 / 2)` by multilinearizing the multiplier and all square circuits
via `algCircuitToQMLPoly`. -/
def staticPosKnapsackToSoS {n k : Nat}
    (π : StaticPosProof ℚ [knapsackCircuit n k] []) :
    KnapsackSoSRefutation n (knapsackHalfInt k) :=
  let g0 := π.axMults[0]'(by rw [π.axLen]; simp)
  let sq1 : List (SoSSquareTerm n) :=
    π.sqTerms.attach.map fun t => ⟨t.1.1, π.sqNonneg t.1 t.2, algCircuitToQMLPoly t.1.2⟩
  let sq2 : List (SoSSquareTerm n) :=
    π.ineqSqTerms.attach.map fun u => ⟨u.1.1, π.ineqSqNonneg u.1 u.2, algCircuitToQMLPoly u.1.2.2⟩
  { sqTerms := sq1 ++ sq2
    idealMult := algCircuitToQMLPoly g0
    refutes := by
      refine qmlPoly_equiv_of_forall_eval fun a => ?_
      rw [QMLPoly.evalQ_add, sqTermsPoly_append_evalQ, QMLPoly.evalQ_mul,
        algCircuitToQMLPoly_evalQ, ← knapsackCircuit_eval_bool, QMLPoly.evalQ_const]
      have hsq1 : (sqTermsPoly sq1).evalQ a =
          (π.sqTerms.map fun t => t.1 * (t.2.eval (boolVec a)) ^ 2).sum :=
        sqTermsPoly_attach_map_evalQ π.sqTerms Prod.fst π.sqNonneg Prod.snd a
      have hsq2 : (sqTermsPoly sq2).evalQ a =
          (π.ineqSqTerms.map fun u => u.1 * (u.2.2.eval (boolVec a)) ^ 2).sum :=
        sqTermsPoly_attach_map_evalQ π.ineqSqTerms Prod.fst π.ineqSqNonneg (fun u => u.2.2) a
      rw [hsq1, hsq2]
      have hid := π.identity (RingHom.id ℚ) (boolVec a)
      have hbool : ((List.finRange n).map fun i =>
          (π.boolMults i).evalHom (RingHom.id ℚ) (boolVec a) *
            (boolVec (F := ℚ) a i ^ 2 - boolVec a i)).sum = 0 := by
        apply List.sum_eq_zero
        intro s hs
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hs
        cases a i <;> simp [boolVec]
      have hfin1 : List.finRange ([knapsackCircuit n k] : List (AlgCircuit ℚ n)).length =
          [⟨0, by simp⟩] := by simp [List.finRange_succ]
      let emptyIneqs : List (AlgCircuit ℚ n) := []
      have hineq_eq : (π.ineqSqTerms.map fun u =>
          (RingHom.id ℚ) u.1 *
            (u.2.1.map fun l => (emptyIneqs[l.val]'l.isLt).evalHom
              (RingHom.id ℚ) (boolVec a)).prod *
            (u.2.2.evalHom (RingHom.id ℚ) (boolVec a)) ^ 2).sum =
          (π.ineqSqTerms.map fun u => u.1 * (u.2.2.eval (boolVec a)) ^ 2).sum := by
        congr 1
        apply List.map_congr_left
        intro u _
        have hu0 : u.2.1 = [] := by
          cases h : u.2.1 with
          | nil => rfl
          | cons l _ => exact Fin.elim0 l
        simp [hu0, AlgCircuit.eval]
      change _ + _ + _ + (π.ineqSqTerms.map fun u =>
          (RingHom.id ℚ) u.1 *
            (u.2.1.map fun l => (emptyIneqs[l.val]'l.isLt).evalHom
              (RingHom.id ℚ) (boolVec a)).prod *
            (u.2.2.evalHom (RingHom.id ℚ) (boolVec a)) ^ 2).sum = -1 at hid
      rw [hfin1, hbool, hineq_eq] at hid
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        List.getElem_cons_zero] at hid
      change g0.eval (boolVec a) * (knapsackCircuit n k).eval (boolVec a) +
        (π.sqTerms.map fun t => t.1 * (t.2.eval (boolVec a)) ^ 2).sum +
        (π.ineqSqTerms.map fun u => u.1 * (u.2.2.eval (boolVec a)) ^ 2).sum = -1 at hid
      linarith }

/-- Degree preservation: for `1 ≤ n`, `(staticPosKnapsackToSoS π).degree ≤ π.formalDegree`. -/
theorem staticPosKnapsackToSoS_degree_le {n k : Nat} (hn : 1 ≤ n)
    (π : StaticPosProof ℚ [knapsackCircuit n k] []) :
    (staticPosKnapsackToSoS π).degree ≤ π.formalDegree := by
  let emptyIneqs : List (AlgCircuit ℚ n) := []
  let axDeg := ((List.finRange [knapsackCircuit n k].length).map fun j =>
    (π.axMults[j.val]'(by rw [π.axLen]; exact j.isLt)).formalDegree +
      ([knapsackCircuit n k][j.val]'j.isLt).formalDegree).foldl max 0
  let boolDeg := ((List.finRange n).map fun i => (π.boolMults i).formalDegree + 2).foldl max 0
  let sqDeg := (π.sqTerms.map fun x => 2 * x.2.formalDegree).foldl max 0
  let ineqDeg := (π.ineqSqTerms.map fun x =>
    (x.2.1.map fun l => (emptyIneqs[l.val]'l.isLt).formalDegree).sum +
      2 * x.2.2.formalDegree).foldl max 0
  have hfd : π.formalDegree = max axDeg (max boolDeg (max sqDeg ineqDeg)) := rfl
  rw [hfd]
  dsimp only [staticPosKnapsackToSoS, KnapsackSoSRefutation.degree]
  refine max_le ?_ ?_
  · rw [sqTermsDegree_le_iff]
    intro t ht
    rcases List.mem_append.mp ht with ht1 | ht2
    · obtain ⟨s, _, rfl⟩ := List.mem_map.mp ht1
      have hdeg := algCircuitToQMLPoly_maxDeg_le s.1.2
      have hle : 2 * s.1.2.formalDegree ≤ sqDeg :=
        foldl_max_ge_of_mem π.sqTerms (fun x => 2 * x.2.formalDegree) 0 s.1 s.2
      dsimp only
      omega
    · obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht2
      have hdeg := algCircuitToQMLPoly_maxDeg_le u.1.2.2
      have hle : (u.1.2.1.map fun l => (emptyIneqs[l.val]'l.isLt).formalDegree).sum +
          2 * u.1.2.2.formalDegree ≤ ineqDeg :=
        foldl_max_ge_of_mem π.ineqSqTerms
          (fun x => (x.2.1.map fun l => (emptyIneqs[l.val]'l.isLt).formalDegree).sum +
            2 * x.2.2.formalDegree) 0 u.1 u.2
      dsimp only
      omega
  · split_ifs
    · exact Nat.zero_le _
    · have hg := algCircuitToQMLPoly_maxDeg_le (π.axMults[0]'(by rw [π.axLen]; simp))
      have hkn := knapsackCircuit_formalDegree_ge_one (k := k) hn
      have hax : (π.axMults[0]'(by rw [π.axLen]; simp)).formalDegree +
          (knapsackCircuit n k).formalDegree ≤ axDeg :=
        foldl_max_ge_of_mem (List.finRange [knapsackCircuit n k].length)
          (fun j => (π.axMults[j.val]'(by rw [π.axLen]; exact j.isLt)).formalDegree +
            ([knapsackCircuit n k][j.val]'j.isLt).formalDegree)
          0 ⟨0, by simp⟩ (List.mem_finRange _)
      omega

/-- **Grigoriev–AGHT Unconditional Linear `Pos_C` / `SoS` Degree Lower Bound on Knapsack
(`aght_knapsack_sos_degree_lb`):**
For every `0 ≤ k < n`, every `StaticPosProof ℚ [knapsackCircuit n k] []` requires formal degree
at least `2 * min (k + 1) (n - k)` (and at least `n` at `k = n / 2` for `1 ≤ n`). -/
theorem aght_knapsack_sos_degree_lb {n k : Nat} (hk : k < n)
    (π : StaticPosProof ℚ [knapsackCircuit n k] []) :
    2 * min (k + 1) (n - k) ≤ π.formalDegree :=
  le_trans (grigoriev_knapsack_sos_degree_lb hk (staticPosKnapsackToSoS π))
    (staticPosKnapsackToSoS_degree_le (by omega) π)

private theorem restrictCircuitByGadgets_formalDegree_le {F : Type} [CommRing F] {n B : Nat}
    (G : Fin n → BlockGadget F B) (C : AlgCircuit F (n * B)) :
    (restrictCircuitByGadgets G C).formalDegree ≤ C.formalDegree := by
  have h1 : (restrictCircuitByGadgets G C).formalDegree ≤ C.formalDegree * 1 := by
    unfold restrictCircuitByGadgets
    refine AlgCircuit.formalDegree_subst_le C _ 1 fun v => ?_
    cases (List.finRange n).find? (fun i => decide (gadgetActiveMap G i = v)) with
    | some i => exact Nat.le_refl _
    | none =>
        have h0 : (AlgCircuit.const n (if gadgetFixBool G v then (1 : F) else 0)).formalDegree = 0 :=
          rfl
        change (AlgCircuit.const n _).formalDegree ≤ 1
        omega
  simpa only [Nat.mul_one] using h1

/-- **Gadget-Lifted Linear `Pos_C` Degree Lower Bound on Knapsack
(`aght_knapsack_gadget_pos_degree_lb`):**
For every `0 ≤ k < n` and every projective block gadget family `G : Fin n → BlockGadget ℚ B`,
every `StaticPosProof ℚ [liftCircuitByGadgets (knapsackCircuit n k) G] []` satisfies
`2 * min (k + 1) (n - k) ≤ π.formalDegree + 1`. -/
theorem aght_knapsack_gadget_pos_degree_lb {n k B : Nat} (hk : k < n)
    (G : Fin n → BlockGadget ℚ B)
    (π : StaticPosProof ℚ [liftCircuitByGadgets (knapsackCircuit n k) G] []) :
    2 * min (k + 1) (n - k) ≤ π.formalDegree + 1 := by
  let g0 := π.axMults[0]'(by rw [π.axLen]; simp)
  let g0' := restrictCircuitByGadgets G g0
  let sq1 : List (SoSSquareTerm n) :=
    π.sqTerms.attach.map fun t =>
      ⟨t.1.1, π.sqNonneg t.1 t.2, algCircuitToQMLPoly (restrictCircuitByGadgets G t.1.2)⟩
  let sq2 : List (SoSSquareTerm n) :=
    π.ineqSqTerms.attach.map fun u =>
      ⟨u.1.1, π.ineqSqNonneg u.1 u.2, algCircuitToQMLPoly (restrictCircuitByGadgets G u.1.2.2)⟩
  let ρ : KnapsackSoSRefutation n (knapsackHalfInt k) :=
    { sqTerms := sq1 ++ sq2
      idealMult := algCircuitToQMLPoly g0'
      refutes := by
        refine qmlPoly_equiv_of_forall_eval fun a => ?_
        rw [QMLPoly.evalQ_add, sqTermsPoly_append_evalQ, QMLPoly.evalQ_mul,
          algCircuitToQMLPoly_evalQ, ← knapsackCircuit_eval_bool, QMLPoly.evalQ_const]
        have hsq1 : (sqTermsPoly sq1).evalQ a =
            (π.sqTerms.map fun t =>
              t.1 * ((restrictCircuitByGadgets G t.2).eval (boolVec a)) ^ 2).sum :=
          sqTermsPoly_attach_map_evalQ π.sqTerms Prod.fst π.sqNonneg
            (fun t => restrictCircuitByGadgets G t.2) a
        have hsq2 : (sqTermsPoly sq2).evalQ a =
            (π.ineqSqTerms.map fun u =>
              u.1 * ((restrictCircuitByGadgets G u.2.2).eval (boolVec a)) ^ 2).sum :=
          sqTermsPoly_attach_map_evalQ π.ineqSqTerms Prod.fst π.ineqSqNonneg
            (fun u => restrictCircuitByGadgets G u.2.2) a
        rw [hsq1, hsq2]
        let subX : Fin (n * B) → ℚ := fun v =>
          match (List.finRange n).find? (fun i => decide (gadgetActiveMap G i = v)) with
          | some i => boolVec a i
          | none => if gadgetFixBool G v then 1 else 0
        have hev : ∀ C : AlgCircuit ℚ (n * B),
            (restrictCircuitByGadgets G C).eval (boolVec a) = C.eval subX := by
          intro C
          unfold restrictCircuitByGadgets AlgCircuit.eval
          rw [AlgCircuit.evalHom_subst]
          congr 1; funext v; dsimp only [subX]
          cases (List.finRange n).find? (fun i => decide (gadgetActiveMap G i = v)) <;>
            simp [AlgCircuit.evalHom_var, AlgCircuit.evalHom_const]
        have hf_eq : (liftCircuitByGadgets (knapsackCircuit n k) G).eval subX =
            (knapsackCircuit n k).eval (boolVec a) := by
          rw [← hev (liftCircuitByGadgets (knapsackCircuit n k) G)]
          exact restrictCircuitByGadgets_lift_polyEq (knapsackCircuit n k) G (RingHom.id ℚ)
            (boolVec a)
        have hbool : ∀ v : Fin (n * B), subX v ^ 2 - subX v = 0 := by
          intro v; dsimp only [subX]
          cases (List.finRange n).find? (fun i => decide (gadgetActiveMap G i = v)) with
          | some i => cases a i <;> simp [boolVec]
          | none => cases gadgetFixBool G v <;> simp
        have hid := π.identity (RingHom.id ℚ) subX
        have hfin1 : List.finRange
            ([liftCircuitByGadgets (knapsackCircuit n k) G] : List (AlgCircuit ℚ (n * B))).length =
            [⟨0, by simp⟩] := by simp [List.finRange_succ]
        have hbool_sum : ((List.finRange (n * B)).map fun v =>
            (π.boolMults v).evalHom (RingHom.id ℚ) subX * (subX v ^ 2 - subX v)).sum = 0 := by
          apply List.sum_eq_zero; intro s hs
          obtain ⟨v, _, rfl⟩ := List.mem_map.mp hs
          rw [hbool v, mul_zero]
        let emptyIneqs : List (AlgCircuit ℚ (n * B)) := []
        have hineq_sum : (π.ineqSqTerms.map fun u =>
            (RingHom.id ℚ) u.1 *
              (u.2.1.map fun l => (emptyIneqs[l.val]'l.isLt).evalHom
                (RingHom.id ℚ) subX).prod *
              (u.2.2.evalHom (RingHom.id ℚ) subX) ^ 2).sum =
            (π.ineqSqTerms.map fun u => u.1 * (u.2.2.eval subX) ^ 2).sum := by
          congr 1; apply List.map_congr_left; intro u _
          have hu0 : u.2.1 = [] := by
            cases h : u.2.1 with
            | nil => rfl
            | cons l _ => exact Fin.elim0 l
          simp [hu0, AlgCircuit.eval]
        change _ + _ + _ + (π.ineqSqTerms.map fun u =>
            (RingHom.id ℚ) u.1 *
              (u.2.1.map fun l => (emptyIneqs[l.val]'l.isLt).evalHom
                (RingHom.id ℚ) subX).prod *
              (u.2.2.evalHom (RingHom.id ℚ) subX) ^ 2).sum = -1 at hid
        rw [hfin1, hbool_sum, hineq_sum] at hid
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          List.getElem_cons_zero] at hid
        change g0.eval subX * (liftCircuitByGadgets (knapsackCircuit n k) G).eval subX +
          (π.sqTerms.map fun t => t.1 * (t.2.eval subX) ^ 2).sum +
          (π.ineqSqTerms.map fun u => u.1 * (u.2.2.eval subX) ^ 2).sum = -1 at hid
        have hsq1_eq : (π.sqTerms.map fun t =>
            t.1 * ((restrictCircuitByGadgets G t.2).eval (boolVec a)) ^ 2).sum =
            (π.sqTerms.map fun t => t.1 * (t.2.eval subX) ^ 2).sum := by
          congr 1; apply List.map_congr_left; intro t _; rw [hev t.2]
        have hsq2_eq : (π.ineqSqTerms.map fun u =>
            u.1 * ((restrictCircuitByGadgets G u.2.2).eval (boolVec a)) ^ 2).sum =
            (π.ineqSqTerms.map fun u => u.1 * (u.2.2.eval subX) ^ 2).sum := by
          congr 1; apply List.map_congr_left; intro u _; rw [hev u.2.2]
        rw [hsq1_eq, hsq2_eq, hev g0, ← hf_eq]
        linarith }
  have hlb := grigoriev_knapsack_sos_degree_lb hk ρ
  have hdeg_le : ρ.degree ≤ π.formalDegree + 1 := by
    let emptyIneqs : List (AlgCircuit ℚ (n * B)) := []
    let axDeg := ((List.finRange [liftCircuitByGadgets (knapsackCircuit n k) G].length).map fun j =>
      (π.axMults[j.val]'(by rw [π.axLen]; exact j.isLt)).formalDegree +
        ([liftCircuitByGadgets (knapsackCircuit n k) G][j.val]'j.isLt).formalDegree).foldl max 0
    let boolDeg := ((List.finRange (n * B)).map fun i => (π.boolMults i).formalDegree + 2).foldl
      max 0
    let sqDeg := (π.sqTerms.map fun x => 2 * x.2.formalDegree).foldl max 0
    let ineqDeg := (π.ineqSqTerms.map fun x =>
      (x.2.1.map fun l => (emptyIneqs[l.val]'l.isLt).formalDegree).sum +
        2 * x.2.2.formalDegree).foldl max 0
    have hfd : π.formalDegree = max axDeg (max boolDeg (max sqDeg ineqDeg)) := rfl
    rw [hfd]
    dsimp only [ρ, KnapsackSoSRefutation.degree]
    refine max_le ?_ ?_
    · rw [sqTermsDegree_le_iff]
      intro t ht
      rcases List.mem_append.mp ht with ht1 | ht2
      · obtain ⟨s, _, rfl⟩ := List.mem_map.mp ht1
        have hdeg := le_trans (algCircuitToQMLPoly_maxDeg_le _)
          (restrictCircuitByGadgets_formalDegree_le G s.1.2)
        have hle : 2 * s.1.2.formalDegree ≤ sqDeg :=
          foldl_max_ge_of_mem π.sqTerms (fun x => 2 * x.2.formalDegree) 0 s.1 s.2
        dsimp only; omega
      · obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht2
        have hdeg := le_trans (algCircuitToQMLPoly_maxDeg_le _)
          (restrictCircuitByGadgets_formalDegree_le G u.1.2.2)
        have hle : (u.1.2.1.map fun l => (emptyIneqs[l.val]'l.isLt).formalDegree).sum +
            2 * u.1.2.2.formalDegree ≤ ineqDeg :=
          foldl_max_ge_of_mem π.ineqSqTerms
            (fun x => (x.2.1.map fun l => (emptyIneqs[l.val]'l.isLt).formalDegree).sum +
              2 * x.2.2.formalDegree) 0 u.1 u.2
        dsimp only; omega
    · split_ifs
      · exact Nat.zero_le _
      · have hg := le_trans (algCircuitToQMLPoly_maxDeg_le g0')
          (restrictCircuitByGadgets_formalDegree_le G g0)
        have hax : g0.formalDegree +
            (liftCircuitByGadgets (knapsackCircuit n k) G).formalDegree ≤ axDeg :=
          foldl_max_ge_of_mem
            (List.finRange [liftCircuitByGadgets (knapsackCircuit n k) G].length)
            (fun j => (π.axMults[j.val]'(by rw [π.axLen]; exact j.isLt)).formalDegree +
              ([liftCircuitByGadgets (knapsackCircuit n k) G][j.val]'j.isLt).formalDegree)
            0 ⟨0, by simp⟩ (List.mem_finRange _)
        omega
  exact le_trans hlb hdeg_le

/-- **Quadratic Polarization Compilation (`staticPosKnapsackToPolySoS`):**
Compiles any `StaticPosProof ℚ [knapsackCircuit n k] []` directly into a
`PolySoSRefutation (knapsackPolySystem n k)` using the identity
`r * f = (1 / 8) * (r + 1)^2 * (2 * f) + (1 / 8) * (r - 1)^2 * (-2 * f)`. -/
def staticPosKnapsackToPolySoS {n k : Nat}
    (π : StaticPosProof ℚ [knapsackCircuit n k] []) :
    PolySoSRefutation (knapsackPolySystem n k) :=
  let ρ := staticPosKnapsackToSoS π
  let r := ρ.idealMult
  let c8 : ℚ := 1 / 8
  have hc8 : 0 ≤ c8 := by norm_num
  { sqTerms := ρ.sqTerms
    axTerms :=
      [ ⟨c8, hc8, r.add (QMLPoly.one n), knapsackLowerIneq n k⟩
      , ⟨c8, hc8, r.sub (QMLPoly.one n), knapsackUpperIneq n k⟩ ]
    ineqs_valid := fun t ht => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> simp [knapsackPolySystem]
    refutes := by
      refine qmlPoly_equiv_of_forall_eval fun a => ?_
      have href := QMLPoly.evalQ_eq_of_equiv ρ.refutes a
      rw [QMLPoly.evalQ_add, QMLPoly.evalQ_mul, QMLPoly.evalQ_const] at href
      dsimp only [polySoSCombPoly]
      simp only [List.foldr_cons, List.foldr_nil, QMLPoly.evalQ_add, QMLPoly.evalQ_scale,
        QMLPoly.evalQ_mul, qmlPoly_evalQ_sub, QMLPoly.evalQ_one, QMLPoly.evalQ_const]
      rw [QMLPoly.evalQ_eq_of_equiv (cpLineqToQMLPoly_knapsackLower_equiv n k),
        QMLPoly.evalQ_eq_of_equiv (cpLineqToQMLPoly_knapsackUpper_equiv n k),
        QMLPoly.evalQ_scale, QMLPoly.evalQ_scale]
      have hz : (QMLPoly.zero n).evalQ a = 0 := by simp [QMLPoly.evalQ, QMLPoly.zero, ratSum]
      rw [hz, add_zero]
      dsimp only [c8, r]
      linarith }

/-- Total multilinear monomial sparsity of a `StaticPosProof ℚ [f] []` across its primary
equality multiplier and all pure/inequality square circuits after multilinearization. -/
def posMultilinearSparsity {n : Nat} {f : AlgCircuit ℚ n}
    (π : StaticPosProof ℚ [f] []) : Nat :=
  let g0 := π.axMults[0]'(by rw [π.axLen]; simp)
  (algCircuitToQMLPoly g0).distinctMonoCount +
    (π.sqTerms.map fun t => (algCircuitToQMLPoly t.2).distinctMonoCount).sum +
    (π.ineqSqTerms.map fun u => (algCircuitToQMLPoly u.2.2).distinctMonoCount).sum

private theorem distinctMonoCount_add_const_le {n : Nat} (p : QMLPoly n) (c : ℚ) :
    (p.add (QMLPoly.const n c)).distinctMonoCount ≤ p.distinctMonoCount + 1 := by
  classical
  dsimp only [QMLPoly.distinctMonoCount]
  rw [← List.toFinset_card_of_nodup (QMLPoly.nodup_distinctMonos _),
    ← List.toFinset_card_of_nodup (QMLPoly.nodup_distinctMonos _)]
  have hsub : (p.add (QMLPoly.const n c)).distinctMonos.toFinset ⊆
      insert (Monomial.one n) p.distinctMonos.toFinset := by
    intro m hm
    rw [List.mem_toFinset, QMLPoly.mem_distinctMonos_iff, QMLPoly.coeff_add,
      QMLPoly.coeff_const] at hm
    rw [Finset.mem_insert, List.mem_toFinset, QMLPoly.mem_distinctMonos_iff]
    by_cases h1 : m = Monomial.one n
    · exact Or.inl h1
    · right
      intro hp0
      have hne : Monomial.one n ≠ m := fun e => h1 e.symm
      simp [hp0, h1, hne] at hm
  exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)

private theorem distinctMonoCount_sub_one_le {n : Nat} (p : QMLPoly n) :
    (p.sub (QMLPoly.one n)).distinctMonoCount ≤ p.distinctMonoCount + 1 := by
  have heq : (p.sub (QMLPoly.one n)).Equiv (p.add (QMLPoly.const n (-1))) := by
    refine qmlPoly_equiv_of_forall_eval fun a => ?_
    rw [qmlPoly_evalQ_sub, QMLPoly.evalQ_one, QMLPoly.evalQ_add, QMLPoly.evalQ_const]
    ring
  have hsame : (p.sub (QMLPoly.one n)).distinctMonoCount =
      (p.add (QMLPoly.const n (-1))).distinctMonoCount := by
    classical
    dsimp only [QMLPoly.distinctMonoCount]
    rw [← List.toFinset_card_of_nodup (QMLPoly.nodup_distinctMonos _),
      ← List.toFinset_card_of_nodup (QMLPoly.nodup_distinctMonos _)]
    congr 1
    ext m
    simp only [List.mem_toFinset, QMLPoly.mem_distinctMonos_iff, heq m]
  rw [hsame]
  exact distinctMonoCount_add_const_le p (-1)

private theorem foldl_add_eq_map_sum {α : Type} (xs : List α) (f : α → Nat) :
    xs.foldl (fun s x => s + f x) 0 = (xs.map f).sum := by
  have hgen : ∀ (ys : List α) (init : Nat),
      ys.foldl (fun s x => s + f x) init = init + (ys.map f).sum := by
    intro ys
    induction ys with
    | nil => intro init; simp
    | cons y rest ih =>
        intro init
        simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
        omega
  simpa using hgen xs 0

private theorem list_map_attach_fst {α β : Type} (xs : List α) (f : α → β) :
    xs.attach.map (fun t => f t.1) = xs.map f := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      rw [List.attach_cons, List.map_cons, List.map_map, List.map_cons]
      exact congrArg (f x :: ·) ih

/-- **Unconditional Exponential `2 ^ Ω(n)` Monomial-Sparsity Lower Bound for Unbounded-Degree
`StaticPosProof` on Knapsack (`aght_knapsack_pos_exp_sparsity_lb`):**
For every `n ≥ 256` and every `π : StaticPosProof ℚ [knapsackCircuit n (n / 2)] []` (with
arbitrary unbounded degree and arbitrary number of squares), the compiled `PolySoSRefutation`
requires `2 ^ (n / 256)` distinct monomials and `2 ^ (n / 256) ≤ 2 * posMultilinearSparsity π + 2`. -/
theorem aght_knapsack_pos_exp_sparsity_lb {n : Nat} (hn : 256 ≤ n)
    (π : StaticPosProof ℚ [knapsackCircuit n (n / 2)] []) :
    2 ^ (n / 256) ≤ (staticPosKnapsackToPolySoS π).monomialSize ∧
    2 ^ (n / 256) ≤ 2 * posMultilinearSparsity π + 2 := by
  have hlb := (grigoriev_knapsack_sos_exp_size_lb hn (staticPosKnapsackToPolySoS π)).2.1
  refine ⟨hlb, le_trans hlb ?_⟩
  dsimp only [staticPosKnapsackToPolySoS, staticPosKnapsackToSoS, PolySoSRefutation.monomialSize,
    posMultilinearSparsity]
  rw [foldl_add_eq_map_sum, foldl_add_eq_map_sum, List.map_append, List.sum_append]
  have hmap1 : ((π.sqTerms.attach.map fun t =>
      (⟨t.1.1, π.sqNonneg t.1 t.2, algCircuitToQMLPoly t.1.2⟩ : SoSSquareTerm n)).map
      fun t => t.poly.distinctMonoCount) =
      π.sqTerms.map fun t => (algCircuitToQMLPoly t.2).distinctMonoCount := by
    rw [List.map_map]
    exact list_map_attach_fst π.sqTerms (fun t => (algCircuitToQMLPoly t.2).distinctMonoCount)
  have hmap2 : ((π.ineqSqTerms.attach.map fun u =>
      (⟨u.1.1, π.ineqSqNonneg u.1 u.2, algCircuitToQMLPoly u.1.2.2⟩ : SoSSquareTerm n)).map
      fun t => t.poly.distinctMonoCount) =
      π.ineqSqTerms.map fun u => (algCircuitToQMLPoly u.2.2).distinctMonoCount := by
    rw [List.map_map]
    exact list_map_attach_fst π.ineqSqTerms (fun u => (algCircuitToQMLPoly u.2.2).distinctMonoCount)
  rw [hmap1, hmap2]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  have h1 : ((algCircuitToQMLPoly (π.axMults[0]'(by rw [π.axLen]; simp))).add
      (QMLPoly.one n)).distinctMonoCount ≤
      (algCircuitToQMLPoly (π.axMults[0]'(by rw [π.axLen]; simp))).distinctMonoCount + 1 := by
    have hone : QMLPoly.one n = QMLPoly.const n 1 := by simp [QMLPoly.const, QMLPoly.one]
    rw [hone]
    exact distinctMonoCount_add_const_le _ 1
  have h2 : ((algCircuitToQMLPoly (π.axMults[0]'(by rw [π.axLen]; simp))).sub
      (QMLPoly.one n)).distinctMonoCount ≤
      (algCircuitToQMLPoly (π.axMults[0]'(by rw [π.axLen]; simp))).distinctMonoCount + 1 :=
    distinctMonoCount_sub_one_le _
  omega

/-- **AGHT `Pos_C` / `SoS` vs. Cutting Planes Knapsack & Natural-Number Contrast
(`aght_pos_vs_cp_knapsack_contrast`):**
Unites the sharp separation between Cutting Planes (`CP`), Positivstellensatz (`Pos_C` / `SoS`),
`LS₊`, and algebraic proof systems (`PC`, `NS`, `ROABP-IPS_LIN`):
1. On Knapsack `knapsackPolySystem n k`, Cutting Planes finishes in `5` lines and `1` division
   round (`HasCGRefutation 1`), whereas every `StaticPosProof ℚ [knapsackCircuit n k] []` requires
   linear formal degree `2 * min (k + 1) (n - k)` (`n` at `k = n / 2`), unbounded-degree
   `StaticPosProof` requires `2 ^ (n / 256)` multilinear sparsity (`n ≥ 256`), and `LS₊` requires
   `n / 2 - 1` rounds;
2. `PolyPIncomparable polyCPSystem polySoSSystem` (`CP ⋈_p SoS`);
3. On natural-number non-negativity `∑ w_i x_i + c = 0`, `Pos_1` / `Pos_C` finish in degree `≤ 2`
   while `PC`/`NS` on unary `∑ x_i + 1 = 0` require degree `Ω(n)` and `ROABP-IPS_LIN` on binary
   `∑ 2^i x_i + 1 = 0` requires size `2 ^ (n / 2)`. -/
theorem aght_pos_vs_cp_knapsack_contrast :
    (∀ n k : Nat, (knapsackCPProof n k).size = 5 ∧ HasCGRefutation 1 (knapsackPolySystem n k)) ∧
    (∀ {n k : Nat}, k < n → ∀ π : StaticPosProof ℚ [knapsackCircuit n k] [],
      2 * min (k + 1) (n - k) ≤ π.formalDegree) ∧
    (∀ {n : Nat}, 256 ≤ n → ∀ π : StaticPosProof ℚ [knapsackCircuit n (n / 2)] [],
      2 ^ (n / 256) ≤ (staticPosKnapsackToPolySoS π).monomialSize ∧
      2 ^ (n / 256) ≤ 2 * posMultilinearSparsity π + 2) ∧
    (∀ {n : Nat}, 1 ≤ n →
      ∀ π : LSPlusProof (polySystemToQMLAxioms (knapsackPolySystem n (n / 2))),
        n ≤ 2 * π.rounds + 2) ∧
    PolyPIncomparable polyCPSystem polySoSSystem ∧
    ((∀ {n : Nat} (w : Fin n → ℚ) (c : ℚ), (∀ i, 0 ≤ w i) → 0 < c →
        Nonempty (DegreeOnePosProof ℚ [natNonnegLinearCircuit ℚ w c] []) ∧
        ∃ π : StaticPosProof ℚ [natNonnegLinearCircuit ℚ w c] [], π.formalDegree ≤ 2) ∧
      (∀ {n : Nat}, 1 ≤ n →
        (∀ π_pc : PCProof ℚ (knapsackPolySys ℚ n (-1 : ℚ)), (n + 1) / 2 + 1 ≤ π_pc.deg) ∧
        (∀ π_ns : AlgNSRefutation ℚ (knapsackPolySys ℚ n (-1 : ℚ)), n + 1 ≤ π_ns.deg)) ∧
      (∀ (n : Nat) (π_r : ROABPIPSProof ℚ [binarySubsetSumAxiom ℚ n]),
        2 ^ (n / 2) ≤ π_r.size)) := by
  refine ⟨fun n k => ⟨rfl, knapsack_cg_rank_one_refutation n k⟩,
    fun hk π => aght_knapsack_sos_degree_lb hk π,
    fun hn π => aght_knapsack_pos_exp_sparsity_lb hn π,
    fun {n} hn π => (cp_knapsack_one_division_linear_refutation n (n / 2)).2 hn π,
    polyCP_incomparable_polySoS,
    ⟨fun w c hw hc => ⟨(aght_nat_nonneg_encoding.1 w c hw hc).2.1,
        (aght_nat_nonneg_encoding.1 w c hw hc).2.2⟩,
      fun hn => aght_nat_nonneg_encoding.2.2.1 hn,
      aght_nat_nonneg_encoding.2.2.2⟩⟩

/-! ## Section 2: Unconditional `IPS_LIN` Lower Bounds (`ROABP`, Multilinear, Depth-`d`, Sparse) -/

/-- **Monomial-Sparsity Rank Ceiling (`evalMatrix_rank_le_support_card`):**
Over every field `F`, variable ordering `σ : VarOrder n`, and cut `t : Nat`, every polynomial
`P : MvPolynomial (Fin n) F` has evaluation-matrix factor rank (and matrix rank) at most its
monomial support cardinality `P.support.card`. -/
theorem evalMatrix_hasFactorRank_support_card {F : Type} [Field F] {n : Nat}
    (σ : VarOrder n) (t : Nat) (P : MvPolynomial (Fin n) F) :
    HasFactorRank (evalMatrix σ (t := t) P) P.support.card := by
  classical
  let e : Fin P.support.card ≃ ↥P.support :=
    (finCongr (Fintype.card_coe P.support)).symm.trans (Fintype.equivFin ↥P.support).symm
  let prefProd : (Fin n →₀ Nat) → Fin (2 ^ t) → F := fun ν u =>
    ∏ i ∈ Finset.univ.filter (fun v : Fin n => (σ.varToPos v).val < t),
      (if (u.val / 2 ^ (σ.varToPos i).val) % 2 = 1 then (1 : F) else 0) ^ ν i
  let suffProd : (Fin n →₀ Nat) → Fin (2 ^ (n - t)) → F := fun ν v =>
    ∏ i ∈ Finset.univ.filter (fun v : Fin n => ¬ (σ.varToPos v).val < t),
      (if (v.val / 2 ^ ((σ.varToPos i).val - t)) % 2 = 1 then (1 : F) else 0) ^ ν i
  refine ⟨fun k u => P.coeff (e k).1 * prefProd (e k).1 u, fun k v => suffProd (e k).1 v, ?_⟩
  ext u v
  simp only [evalMatrix, Matrix.of_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]
  rw [MvPolynomial.eval_eq']
  have hsum : (∑ d ∈ P.support, P.coeff d * ∏ i : Fin n, combineSplitAssign σ u v i ^ d i) =
      ∑ k : Fin P.support.card,
        P.coeff (e k).1 * ∏ i : Fin n, combineSplitAssign σ u v i ^ (e k).1 i := by
    rw [← Finset.sum_coe_sort P.support]
    exact (Equiv.sum_comp e fun x : ↥P.support =>
      P.coeff x.1 * ∏ i : Fin n, combineSplitAssign σ u v i ^ x.1 i).symm
  rw [hsum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hprod : (∏ i : Fin n, combineSplitAssign (F := F) σ u v i ^ (e k).1 i) =
      prefProd (e k).1 u * suffProd (e k).1 v := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun i : Fin n => (σ.varToPos i).val < t)]
    congr 1
    · refine Finset.prod_congr rfl fun i hi => ?_
      have hlt : (σ.varToPos i).val < t := (Finset.mem_filter.mp hi).2
      dsimp only [combineSplitAssign]
      simp only [hlt, ↓reduceIte]
    · refine Finset.prod_congr rfl fun i hi => ?_
      have hnot : ¬ (σ.varToPos i).val < t := (Finset.mem_filter.mp hi).2
      dsimp only [combineSplitAssign]
      simp only [hnot, ↓reduceIte]
  rw [hprod, mul_assoc]

/-- Evaluation-matrix rank is bounded by monomial support cardinality:
`(evalMatrix σ (t := t) P).rank ≤ P.support.card`. -/
theorem evalMatrix_rank_le_support_card {F : Type} [Field F] {n : Nat}
    (σ : VarOrder n) (t : Nat) (P : MvPolynomial (Fin n) F) :
    (evalMatrix σ (t := t) P).rank ≤ P.support.card :=
  Matrix.rank_le_of_hasFactorRank (evalMatrix_hasFactorRank_support_card σ t P)

private theorem invBoolPoly_eval_combine {F : Type} [Field F] {n t : Nat}
    (f : AlgCircuit F n) (σ : VarOrder n) (u : Fin (2 ^ t)) (v : Fin (2 ^ (n - t))) :
    MvPolynomial.eval (combineSplitAssign σ u v) (invBoolPoly f) =
      (f.eval (combineSplitAssign σ u v))⁻¹ := by
  let b : Fin n → Bool := fun i =>
    if (σ.varToPos i).val < t then decide ((u.val / 2 ^ (σ.varToPos i).val) % 2 = 1)
    else decide ((v.val / 2 ^ ((σ.varToPos i).val - t)) % 2 = 1)
  have hcomb : combineSplitAssign (F := F) σ u v = boolVec b := by
    funext i; dsimp only [combineSplitAssign, boolVec, b]; split_ifs <;> simp_all
  rw [hcomb, invBoolPoly_eval_boolVec]

private theorem local_finPow2_bitMem_injective :
    ∀ (m : Nat) {a b : Fin (2 ^ m)}, (∀ j : Fin m, bitMem m j a = bitMem m j b) → a = b
  | 0, a, b, _ => Fin.ext (by have := a.isLt; have := b.isLt; omega)
  | m + 1, a, b, h => by
      have h0 : a.val % 2 = b.val % 2 := by
        have hbit := h ⟨0, Nat.zero_lt_succ m⟩
        simp only [bitMem, Nat.pow_zero, Nat.div_one] at hbit
        have hiff : a.val % 2 = 1 ↔ b.val % 2 = 1 := by simpa [decide_eq_decide] using hbit
        omega
      let a' : Fin (2 ^ m) := ⟨a.val / 2, Nat.div_lt_of_lt_mul
        (Nat.lt_of_lt_of_eq a.isLt (by rw [Nat.pow_succ']))⟩
      let b' : Fin (2 ^ m) := ⟨b.val / 2, Nat.div_lt_of_lt_mul
        (Nat.lt_of_lt_of_eq b.isLt (by rw [Nat.pow_succ']))⟩
      have htail : a' = b' := local_finPow2_bitMem_injective m fun j => by
        have hbit := h j.succ
        simp only [bitMem, Fin.val_succ, Nat.pow_succ', ← Nat.div_div_eq_div_mul] at hbit
        exact hbit
      have hdiv : a.val / 2 = b.val / 2 := congrArg Fin.val htail
      exact Fin.ext (by omega)

private theorem local_pow2_nat_inj :
    ∀ {k : Nat} (f g : Fin k → Bool),
      (∑ i : Fin k, if f i then 2 ^ i.val else 0) =
        (∑ i : Fin k, if g i then 2 ^ i.val else 0) → f = g
  | 0, _, _, _ => funext fun i => Fin.elim0 i
  | k + 1, f, g, h => by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h
      have htail : ∀ h0 : Fin (k + 1) → Bool,
          (∑ i : Fin k, if h0 i.succ then 2 ^ i.succ.val else 0) =
            2 * ∑ i : Fin k, if h0 i.succ then 2 ^ i.val else 0 := fun h0 => by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        cases h0 i.succ <;> simp [Nat.pow_succ']
      simp only [Fin.val_zero, Nat.pow_zero, htail] at h
      have h0 : f 0 = g 0 := by
        have hmod := congrArg (· % 2) h
        cases hf : f 0 <;> cases hg : g 0 <;> simp [hf, hg, Nat.add_mul_mod_self_left] at hmod ⊢
      have htl : (∑ i : Fin k, if f i.succ then 2 ^ i.val else 0) =
          ∑ i : Fin k, if g i.succ then 2 ^ i.val else 0 := by rw [h0] at h; omega
      have ih := local_pow2_nat_inj (fun i => f i.succ) (fun i => g i.succ) htl
      exact funext fun i => Fin.cases h0 (fun j => congrFun ih j) i

private theorem local_subset_pow2_rat_inj {n k : Nat} (pos : Fin k → Fin n)
    (hpos : Function.Injective pos) (f g : Fin k → Bool)
    (h : (∑ i : Fin k, (2 : ℚ) ^ (pos i).val * (if f i then 1 else 0)) =
      ∑ i : Fin k, (2 : ℚ) ^ (pos i).val * (if g i then 1 else 0)) : f = g := by
  classical
  have hnat : (∑ i : Fin k, if f i then 2 ^ (pos i).val else 0) =
      ∑ i : Fin k, if g i then 2 ^ (pos i).val else 0 := by
    have hq : ((∑ i : Fin k, if f i then 2 ^ (pos i).val else 0 : Nat) : ℚ) =
        ((∑ i : Fin k, if g i then 2 ^ (pos i).val else 0 : Nat) : ℚ) := by
      push_cast; simpa [mul_ite, mul_one, mul_zero] using h
    exact Nat.cast_injective hq
  let lift : (Fin k → Bool) → Fin n → Bool := fun b v =>
    if hv : ∃ i : Fin k, pos i = v then b (Classical.choose hv) else false
  have hlift_act : ∀ b i, lift b (pos i) = b i := fun b i => by
    have hv : ∃ i' : Fin k, pos i' = pos i := ⟨i, rfl⟩
    dsimp only [lift]; simp only [hv, ↓reduceDIte]
    rw [hpos (Classical.choose_spec hv)]
  have hlift_sum : ∀ b : Fin k → Bool,
      (∑ i : Fin k, if b i then 2 ^ (pos i).val else 0) =
        ∑ v : Fin n, if lift b v then 2 ^ v.val else 0 := fun b => by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : Fin n => ∃ i : Fin k, pos i = v)]
    have hz : (∑ v ∈ Finset.univ.filter (fun v : Fin n => ¬ ∃ i : Fin k, pos i = v),
        if lift b v then 2 ^ v.val else 0) = 0 := by
      apply Finset.sum_eq_zero; intro v hv
      have hnot := (Finset.mem_filter.mp hv).2
      dsimp only [lift]; simp [hnot]
    have himg : Finset.univ.image pos = Finset.univ.filter (fun v : Fin n => ∃ i : Fin k, pos i = v) := by
      ext v; simp
    rw [hz, add_zero, ← himg, Finset.sum_image (fun a _ b' _ hab => hpos hab)]
    exact Finset.sum_congr rfl fun i _ => by rw [hlift_act b i]
  have heq := local_pow2_nat_inj (lift f) (lift g) (by rw [← hlift_sum f, ← hlift_sum g, hnat])
  funext i
  have hi := congrFun heq (pos i)
  rwa [hlift_act f i, hlift_act g i] at hi

/-- **Full Any-Order Cauchy Evaluation Rank (`binarySubsetSum_anyOrder_evalMatrix_rank_eq`):**
For every `m : Nat` and **every** variable ordering `σ : VarOrder (2 * m)`, the balanced
`2^m × 2^m` evaluation matrix of `invBoolPoly (binarySubsetSumAxiom ℚ (2 * m))` has exact full
rank `2 ^ m`. -/
theorem binarySubsetSum_anyOrder_evalMatrix_rank_eq (m : Nat) (σ : VarOrder (2 * m)) :
    (evalMatrix σ (t := m) (invBoolPoly (binarySubsetSumAxiom ℚ (2 * m)))).rank = 2 ^ m := by
  have hsub : 2 * m - m = m := by omega
  let hcast : 2 ^ (2 * m - m) = 2 ^ m := congrArg (2 ^ ·) hsub
  let eSuffix : Fin (2 ^ (2 * m - m)) ≃ Fin (2 ^ m) := finCongr hcast
  let E : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℚ :=
    (evalMatrix σ (t := m) (invBoolPoly (binarySubsetSumAxiom ℚ (2 * m)))).submatrix
      (Equiv.refl (Fin (2 ^ m))) eSuffix.symm
  let posL : Fin m → Fin (2 * m) := fun k => σ.posToVar ⟨k.val, by omega⟩
  let posR : Fin m → Fin (2 * m) := fun k => σ.posToVar ⟨m + k.val, by omega⟩
  let a : Fin (2 ^ m) → ℚ := fun u =>
    (1 / 2 : ℚ) + ∑ k : Fin m, (2 : ℚ) ^ (posL k).val * (if bitMem m k u then 1 else 0)
  let b : Fin (2 ^ m) → ℚ := fun v =>
    (1 / 2 : ℚ) + ∑ k : Fin m, (2 : ℚ) ^ (posR k).val * (if bitMem m k v then 1 else 0)
  have hE_cauchy : E = cauchyMatrix a b := by
    ext u v
    dsimp only [E, cauchyMatrix, Matrix.submatrix_apply, Equiv.refl_apply, evalMatrix,
      Matrix.of_apply]
    rw [invBoolPoly_eval_combine]
    change ((binarySubsetSumAxiom ℚ (2 * m)).evalHom (RingHom.id ℚ)
      (combineSplitAssign σ u (eSuffix.symm v)))⁻¹ = (a u + b v)⁻¹
    rw [binarySubsetSumAxiom_evalHom]
    congr 1
    let eOrd : Fin (2 * m) ≃ Fin (2 * m) :=
      { toFun := σ.posToVar, invFun := σ.varToPos,
        left_inv := σ.left_inv, right_inv := σ.right_inv }
    have h1 : (∑ var : Fin (2 * m), (2 : ℚ) ^ var.val *
        combineSplitAssign σ u (eSuffix.symm v) var) =
        ∑ k : Fin (2 * m), (2 : ℚ) ^ (σ.posToVar k).val *
          combineSplitAssign σ u (eSuffix.symm v) (σ.posToVar k) :=
      (Equiv.sum_comp eOrd _).symm
    rw [h1, ← Equiv.sum_comp (finCongr (by omega : m + m = 2 * m)), Fin.sum_univ_add]
    have hL : (∑ k : Fin m, (2 : ℚ) ^ (σ.posToVar (finCongr (by omega : m + m = 2 * m)
          (Fin.castAdd m k))).val *
        combineSplitAssign (F := ℚ) σ u (eSuffix.symm v)
          (σ.posToVar (finCongr (by omega : m + m = 2 * m) (Fin.castAdd m k)))) =
        ∑ k : Fin m, (2 : ℚ) ^ (posL k).val * (if bitMem m k u then 1 else 0) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hidx : finCongr (by omega : m + m = 2 * m) (Fin.castAdd m k) = ⟨k.val, by omega⟩ := rfl
      rw [hidx, combineSplitAssign_prefix (F := ℚ) σ u (eSuffix.symm v) _ k.isLt]
      dsimp only [posL, bitMem]
      simp only [decide_eq_true_eq]
    have hR : (∑ k : Fin m, (2 : ℚ) ^ (σ.posToVar (finCongr (by omega : m + m = 2 * m)
          (Fin.natAdd m k))).val *
        combineSplitAssign (F := ℚ) σ u (eSuffix.symm v)
          (σ.posToVar (finCongr (by omega : m + m = 2 * m) (Fin.natAdd m k)))) =
        ∑ k : Fin m, (2 : ℚ) ^ (posR k).val * (if bitMem m k v then 1 else 0) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hidx : finCongr (by omega : m + m = 2 * m) (Fin.natAdd m k) = ⟨m + k.val, by omega⟩ := rfl
      rw [hidx, combineSplitAssign_suffix (F := ℚ) σ u (eSuffix.symm v) _ (by simp)]
      have hval : (eSuffix.symm v).val = v.val := rfl
      have hsubk : m + k.val - m = k.val := by omega
      dsimp only [posR, bitMem]
      simp only [hval, hsubk, decide_eq_true_eq]
    rw [hL, hR]
    dsimp only [a, b]
    ring
  have hposL_inj : Function.Injective posL := fun k₁ k₂ hk => by
    have := congrArg Fin.val (σ.posToVar_injective hk)
    exact Fin.ext (by simpa using this)
  have hposR_inj : Function.Injective posR := fun k₁ k₂ hk => by
    have := congrArg Fin.val (σ.posToVar_injective hk)
    exact Fin.ext (by simp at this; omega)
  have ha_inj : Function.Injective a := fun u₁ u₂ hu => by
    have hsum : (∑ k : Fin m, (2 : ℚ) ^ (posL k).val * (if bitMem m k u₁ then 1 else 0)) =
        ∑ k : Fin m, (2 : ℚ) ^ (posL k).val * (if bitMem m k u₂ then 1 else 0) := by
      dsimp only [a] at hu; linarith
    exact local_finPow2_bitMem_injective m
      (congrFun (local_subset_pow2_rat_inj posL hposL_inj _ _ hsum))
  have hb_inj : Function.Injective b := fun v₁ v₂ hv => by
    have hsum : (∑ k : Fin m, (2 : ℚ) ^ (posR k).val * (if bitMem m k v₁ then 1 else 0)) =
        ∑ k : Fin m, (2 : ℚ) ^ (posR k).val * (if bitMem m k v₂ then 1 else 0) := by
      dsimp only [b] at hv; linarith
    exact local_finPow2_bitMem_injective m
      (congrFun (local_subset_pow2_rat_inj posR hposR_inj _ _ hsum))
  have hab_ne : ∀ u v : Fin (2 ^ m), a u + b v ≠ 0 := fun u v => by
    have ha_nn : (1 / 2 : ℚ) ≤ a u := by
      have hs : 0 ≤ ∑ k : Fin m, (2 : ℚ) ^ (posL k).val * (if bitMem m k u then 1 else 0) :=
        Finset.sum_nonneg fun k _ => by split_ifs <;> positivity
      dsimp only [a]; linarith
    have hb_nn : (1 / 2 : ℚ) ≤ b v := by
      have hs : 0 ≤ ∑ k : Fin m, (2 : ℚ) ^ (posR k).val * (if bitMem m k v then 1 else 0) :=
        Finset.sum_nonneg fun k _ => by split_ifs <;> positivity
      dsimp only [b]; linarith
    linarith
  have hE_rank : E.rank = 2 ^ m := by
    rw [hE_cauchy]
    exact cauchyMatrix_rank_eq a b ha_inj hb_inj hab_ne
  rw [← matrix_rank_submatrix_equiv (evalMatrix σ (t := m)
    (invBoolPoly (binarySubsetSumAxiom ℚ (2 * m)))) (Equiv.refl (Fin (2 ^ m))) eSuffix.symm]
  exact hE_rank

/-- **Unconditional Exponential `2 ^ m` Support Lower Bound for Arbitrary `LinearIPSProof`
(`aght_sparse_binary_subset_sum_ips_lb`):**
For every `m : Nat` and every `π : LinearIPSProof ℚ [binarySubsetSumAxiom ℚ (2 * m)]` (with no
multilinearity or depth restriction), the primary multiplier polynomial has at least `2 ^ m`
nonzero monomials. -/
theorem aght_sparse_binary_subset_sum_ips_lb (m : Nat)
    (π : LinearIPSProof ℚ [binarySubsetSumAxiom ℚ (2 * m)]) :
    2 ^ m ≤ (π.axMults[0]'(by rw [π.axLen]; simp)).toMvPoly.support.card := by
  have hfunc := aght_functional_lb_ips_lin (binarySubsetSumAxiom_nonvan_rat (2 * m)) π
  have heq := hfunc.2 (VarOrder.id (2 * m)) m
  have hrank := binarySubsetSum_anyOrder_evalMatrix_rank_eq m (VarOrder.id (2 * m))
  rw [← hrank, ← heq]
  exact evalMatrix_rank_le_support_card (VarOrder.id (2 * m)) m _

/-- **Explicit Multilinear-Formula `IPS_LIN` Lower Bound (`aght_multilinear_formula_ips_lb_explicit`):**
Whenever `4 ≤ qParam m`, any `LinearIPSProof ℚ [binarySubsetSumAxiom ℚ (2 * m)]` whose primary
multiplier agrees on `{0, 1}^{2 * m}` with a syntactic multilinear formula
`Φ : MultilinearFormula ℚ (2 * m)` satisfies
`(qParam m) ^ (rParam m) ≤ Φ.size * 4 ^ (rParam m) * (2 * m + 1)`. -/
theorem aght_multilinear_formula_ips_lb_explicit {m : Nat} (hq : 4 ≤ qParam m)
    (π : LinearIPSProof ℚ [binarySubsetSumAxiom ℚ (2 * m)])
    (Φ : MultilinearFormula ℚ (2 * m))
    (hΦ : ∀ a : Fin (2 * m) → Bool,
      MvPolynomial.eval (boolVec a) Φ.toMvPoly =
        (π.axMults[0]'(by rw [π.axLen]; simp)).eval (boolVec a)) :
    (qParam m) ^ (rParam m) ≤ Φ.size * 4 ^ (rParam m) * (2 * m + 1) := by
  have hfunc := (aght_functional_lb_ips_lin (binarySubsetSumAxiom_nonvan_rat (2 * m)) π).1
  have hpoly_eq : Φ.toMvPoly = invBoolPoly (binarySubsetSumAxiom ℚ (2 * m)) := by
    refine multilinear_eq_of_eq_on_bool (multilinearFormula_toMvPoly_isMultilinear Φ)
      (invBoolPoly_isMultilinear _) fun a => ?_
    rw [hΦ a, hfunc a, invBoolPoly_eval_boolVec]
  by_contra hlt
  have hsmall : Φ.size * 4 ^ (rParam m) * (2 * m + 1) < (qParam m) ^ (rParam m) :=
    Nat.lt_of_not_ge hlt
  obtain ⟨Y, Z, hdisj, hcov, hY, hZ, hrank_lt⟩ :=
    exists_unbalanced_balanced_partition hq Φ hsmall
  have hlt_q := hrank_lt ℚ (RingHom.id ℚ)
  rw [MvPolynomial.map_id, hpoly_eq] at hlt_q
  have hfull := ((binary_subset_sum_inv_full_eval_rank m).1 Y Z hdisj hcov hY hZ).2
  omega

private theorem four_le_qParam_of_ge_razThreshold {m : Nat} (hm : razThreshold ≤ 2 * m) :
    4 ≤ qParam m := by
  by_contra hlt
  have h1 : qParam m + 1 ≤ 4 := Nat.succ_le_of_lt (Nat.lt_of_not_ge hlt)
  have h2 : m < (qParam m + 1) ^ 8 := lt_qParam_succ_pow_eight m
  have h3 : (qParam m + 1) ^ 8 ≤ 4 ^ 8 := Nat.pow_le_pow_left h1 8
  have h4 : 2 * 4 ^ 8 < razThreshold :=
    (by decide : 2 * 4 ^ 8 < 2 ^ 18).trans_le
      ((Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 18 ≤ 256)).trans
        (Nat.le_self_pow (by decide : 8 ≠ 0) (2 ^ 256)))
  have h2m_lt : 2 * m < razThreshold :=
    lt_trans (Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le h2 h3) (by decide : 0 < 2)) h4
  exact Nat.not_le_of_lt h2m_lt hm

/-- **Quantitative `n^{Ω(log n)}` Multilinear-Formula `IPS_LIN` Lower Bound
(`aght_multilinear_formula_ips_n_pow_log_n`):**
For every `m` with `razThreshold ≤ 2 * m`, any `LinearIPSProof ℚ [binarySubsetSumAxiom ℚ (2 * m)]`
whose primary multiplier agrees on `{0, 1}^{2 * m}` with `Φ : MultilinearFormula ℚ (2 * m)` has
size at least `(2 * m) ^ (Nat.log 2 (2 * m) / 256)`. -/
theorem aght_multilinear_formula_ips_n_pow_log_n {m : Nat} (hm : razThreshold ≤ 2 * m)
    (π : LinearIPSProof ℚ [binarySubsetSumAxiom ℚ (2 * m)])
    (Φ : MultilinearFormula ℚ (2 * m))
    (hΦ : ∀ a : Fin (2 * m) → Bool,
      MvPolynomial.eval (boolVec a) Φ.toMvPoly =
        (π.axMults[0]'(by rw [π.axLen]; simp)).eval (boolVec a)) :
    (2 * m) ^ (Nat.log 2 (2 * m) / 256) ≤ Φ.size := by
  have hexp := aght_multilinear_formula_ips_lb_explicit
    (four_le_qParam_of_ge_razThreshold hm) π Φ hΦ
  have hdiv : (2 * m) / 2 = m := by omega
  refine n_pow_log_n_of_explicit_raz_lb hm ?_
  simpa only [hdiv] using hexp

/-- **Asymptotic Super-Polynomial Multilinear-Formula `IPS_LIN` Lower Bound
(`aght_multilinear_formula_ips_superpoly_lb`):**
For every polynomial ceiling `c * (2 * m + 2) ^ k`, there exists `m₀` such that for all `m ≥ m₀`,
no syntactic multilinear formula of size `≤ c * (2 * m + 2) ^ k` realizes the primary multiplier
of a `LinearIPSProof ℚ [binarySubsetSumAxiom ℚ (2 * m)]`. -/
theorem aght_multilinear_formula_ips_superpoly_lb (c k : Nat) :
    ∃ m₀ : Nat, ∀ m : Nat, m₀ ≤ m →
      ∀ (π : LinearIPSProof ℚ [binarySubsetSumAxiom ℚ (2 * m)])
        (Φ : MultilinearFormula ℚ (2 * m)),
        (∀ a : Fin (2 * m) → Bool,
          MvPolynomial.eval (boolVec a) Φ.toMvPoly =
            (π.axMults[0]'(by rw [π.axLen]; simp)).eval (boolVec a)) →
        c * (2 * m + 2) ^ k < Φ.size := by
  obtain ⟨n₀, hn₀_thr, hn₀_lt⟩ := superpoly_of_n_pow_log_n c k
  refine ⟨n₀, fun m hm π Φ hΦ => ?_⟩
  have h2m : n₀ ≤ 2 * m := by omega
  have hthr : razThreshold ≤ 2 * m := le_trans hn₀_thr h2m
  exact lt_of_lt_of_le (hn₀_lt (2 * m) h2m) (aght_multilinear_formula_ips_n_pow_log_n hthr π Φ hΦ)

/-- **Exponential Constant-Depth Multilinear-Circuit `IPS_LIN` Lower Bound
(`aght_constDepth_multilin_ips_lb`):**
For every product depth `d + 1` and parameter `r` satisfying `ryA m d ≤ r` and
`3 * (11 * r) ^ (d + 1) ≤ m`, any `LinearIPSProof ℚ [binarySubsetSumAxiom ℚ (2 * m)]` whose
primary multiplier agrees on `{0, 1}^{2 * m}` with `C : MultilinAC0Circuit ℚ (2 * m)` of product
depth `≤ d + 1` requires `2 ^ r ≤ C.size + 1`. -/
theorem aght_constDepth_multilin_ips_lb {m d r : Nat}
    (hAr : ryA m d ≤ r) (hroot : 3 * (11 * r) ^ (d + 1) ≤ m)
    (π : LinearIPSProof ℚ [binarySubsetSumAxiom ℚ (2 * m)])
    (C : MultilinAC0Circuit ℚ (2 * m)) (hpd : C.prodDepth C.output ≤ d + 1)
    (hC : ∀ a : Fin (2 * m) → Bool,
      MvPolynomial.eval (boolVec a) C.eval =
        (π.axMults[0]'(by rw [π.axLen]; simp)).eval (boolVec a)) :
    2 ^ r ≤ C.size + 1 := by
  have hfunc := (aght_functional_lb_ips_lin (binarySubsetSumAxiom_nonvan_rat (2 * m)) π).1
  have hpoly_eq : C.eval = invBoolPoly (binarySubsetSumAxiom ℚ (2 * m)) := by
    refine multilinear_eq_of_eq_on_bool (multilinAC0Circuit_eval_isMultilinear C)
      (invBoolPoly_isMultilinear _) fun a => ?_
    rw [hC a, hfunc a, invBoolPoly_eval_boolVec]
  exact ry_constDepth_multilin_exp_lb (binary_subset_sum_inv_full_eval_rank m).2 hAr hroot C hpd
    hpoly_eq

/-- **Gadget-Lifted Any-Order `ROABP-IPS_LIN` Exponential Lower Bound
(`aght_gadget_lifted_binary_subset_sum_roabp_ips_lb`):**
For every `m : Nat` and every projective block gadget family `G : Fin (2 * m) → BlockGadget ℚ B`,
every `ROABPIPSProof ℚ [liftCircuitByGadgets (binarySubsetSumAxiom ℚ (2 * m)) G]` under **any**
variable ordering has size at least `2 ^ m`. -/
theorem aght_gadget_lifted_binary_subset_sum_roabp_ips_lb (m B : Nat)
    (G : Fin (2 * m) → BlockGadget ℚ B)
    (π : ROABPIPSProof ℚ [liftCircuitByGadgets (binarySubsetSumAxiom ℚ (2 * m)) G]) :
    2 ^ m ≤ π.size := by
  classical
  let ρ : VarOrder (2 * m * B) := (π.axMults ⟨0, by simp⟩).order
  let actPos : Fin (2 * m) → Fin (2 * m * B) := fun i => ρ.varToPos (gadgetActiveMap G i)
  have hact_inj : Function.Injective actPos := fun i₁ i₂ h =>
    gadgetActiveMap_injective G (ρ.varToPos_injective h)
  let S : Finset (Fin (2 * m * B)) := Finset.univ.image actPos
  have hS_card : S.card = 2 * m := by
    rw [Finset.card_image_of_injective _ hact_inj, Finset.card_univ, Fintype.card_fin]
  let ePos : Fin (2 * m) ≃o ↥S := S.orderIsoOfFin hS_card
  let pos : Fin (2 * m) → Fin (2 * m * B) := fun j => (ePos j).1
  have hmono : ∀ j₁ j₂ : Fin (2 * m), j₁.val < j₂.val → (pos j₁).val < (pos j₂).val := by
    intro j₁ j₂ hlt
    exact ePos.strictMono (Fin.mk_lt_mk.mpr hlt)
  let invAct : ↥S → Fin (2 * m) := fun p =>
    Classical.choose (Finset.mem_image.mp p.2)
  have hinvAct_spec : ∀ p : ↥S, actPos (invAct p) = p.1 := fun p =>
    (Classical.choose_spec (Finset.mem_image.mp p.2)).2
  let subOrder : VarOrder (2 * m) :=
    { posToVar := fun j => invAct (ePos j)
      varToPos := fun i => ePos.symm ⟨actPos i, Finset.mem_image_of_mem actPos (Finset.mem_univ i)⟩
      left_inv := fun j => by
        have h1 : actPos (invAct (ePos j)) = (ePos j).1 := hinvAct_spec (ePos j)
        have hsub : (⟨actPos (invAct (ePos j)),
            Finset.mem_image_of_mem actPos (Finset.mem_univ _)⟩ : ↥S) = ePos j :=
          Subtype.ext h1
        rw [hsub]
        exact ePos.symm_apply_apply j
      right_inv := fun i => by
        apply hact_inj
        rw [hinvAct_spec, ePos.apply_symm_apply] }
  have hext_eq : ∀ b : Fin (2 * m) → Bool,
      extendBoolFromPos ρ subOrder pos (gadgetFixBool G) b =
        extendBoolFromMap (gadgetActiveMap G) (gadgetFixBool G) b := by
    intro b
    funext v
    dsimp only [extendBoolFromPos, extendBoolFromMap]
    by_cases hv : ∃ i : Fin (2 * m), gadgetActiveMap G i = v
    · obtain ⟨i, rfl⟩ := hv
      have hfind2 : (List.finRange (2 * m)).find?
          (fun i' => decide (gadgetActiveMap G i' = gadgetActiveMap G i)) = some i := by
        cases hf : (List.finRange (2 * m)).find?
            (fun i' => decide (gadgetActiveMap G i' = gadgetActiveMap G i)) with
        | some i' =>
            have hi' := gadgetActiveMap_injective G
              (of_decide_eq_true (List.find?_some (p := fun i' =>
                decide (gadgetActiveMap G i' = gadgetActiveMap G i)) hf))
            rw [hi']
        | none =>
            have hn := List.find?_eq_none.mp hf i (List.mem_finRange i)
            simp at hn
      let j := subOrder.varToPos i
      have hpos_j : pos j = ρ.varToPos (gadgetActiveMap G i) := by
        dsimp only [pos, j, subOrder]
        exact congrArg Subtype.val (ePos.apply_symm_apply _)
      have hfind1 : (List.finRange (2 * m)).find?
          (fun j' => decide (pos j' = ρ.varToPos (gadgetActiveMap G i))) = some j := by
        cases hf : (List.finRange (2 * m)).find?
            (fun j' => decide (pos j' = ρ.varToPos (gadgetActiveMap G i))) with
        | some j' =>
            have hj' : pos j' = pos j :=
              (of_decide_eq_true (List.find?_some (p := fun j' =>
                decide (pos j' = ρ.varToPos (gadgetActiveMap G i))) hf)).trans hpos_j.symm
            have hjeq : j' = j := ePos.injective (Subtype.ext hj')
            rw [hjeq]
        | none =>
            have hn := List.find?_eq_none.mp hf j (List.mem_finRange j)
            simp [hpos_j] at hn
      rw [hfind1, hfind2]
      dsimp only [j]
      rw [subOrder.right_inv i]
    · push Not at hv
      have hnone2 : (List.finRange (2 * m)).find?
          (fun i => decide (gadgetActiveMap G i = v)) = none := by
        rw [List.find?_eq_none]; intro i _; simp [hv i]
      have hnone1 : (List.finRange (2 * m)).find?
          (fun j => decide (pos j = ρ.varToPos v)) = none := by
        rw [List.find?_eq_none]; intro j _
        simp only [decide_eq_true_eq]
        intro hpeq
        have hmem : ρ.varToPos v ∈ S := hpeq ▸ (ePos j).2
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
        exact hv i (ρ.varToPos_injective hi)
      rw [hnone1, hnone2]
  have hlift := (aght_gadget_lift (binarySubsetSumAxiom ℚ (2 * m)) G
    (binarySubsetSumAxiom_nonvan_rat (2 * m))).2.1 π subOrder pos hmono (gadgetFixBool G)
    (fun b => by
      rw [hext_eq b, liftCircuitByGadgets_eval_bool]
      congr 1; funext i
      have hB : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le _) (G i).activeIdx.isLt
      have hslice : blockSlice (extendBoolFromMap (gadgetActiveMap G) (gadgetFixBool G) b) i =
          fun j => if j = (G i).activeIdx then b i else (G i).fixBool j := by
        funext j
        have hlt : i.val * B + j.val < 2 * m * B := by
          have hi := i.isLt; have hj' := j.isLt
          calc i.val * B + j.val < i.val * B + B := Nat.add_lt_add_left hj' _
            _ = (i.val + 1) * B := by ring
            _ ≤ 2 * m * B := Nat.mul_le_mul_right B hi
        let v : Fin (2 * m * B) := ⟨i.val * B + j.val, hlt⟩
        dsimp only [blockSlice, extendBoolFromMap]
        by_cases hj : j = (G i).activeIdx
        · have hv : gadgetActiveMap G i = v := Fin.ext (by simp [gadgetActiveMap, v, hj])
          cases hf : (List.finRange (2 * m)).find?
              (fun i' => decide (gadgetActiveMap G i' = v)) with
          | some i' =>
              have hi' := gadgetActiveMap_injective G
                ((of_decide_eq_true (List.find?_some (p := fun i' =>
                  decide (gadgetActiveMap G i' = v)) hf)).trans hv.symm)
              subst hi'; simp [hj]
          | none =>
              have hn := List.find?_eq_none.mp hf i (List.mem_finRange i)
              simp [hv] at hn
        · have hne : ∀ i' : Fin (2 * m), gadgetActiveMap G i' ≠ v := by
            intro i' heq
            have hval := congrArg Fin.val heq
            dsimp only [gadgetActiveMap, v] at hval
            have d1 : (i'.val * B + (G i').activeIdx.val) / B = i'.val := by
              rw [Nat.mul_comm i'.val B, Nat.mul_add_div hB,
                Nat.div_eq_of_lt (G i').activeIdx.isLt, Nat.add_zero]
            have d2 : (i.val * B + j.val) / B = i.val := by
              rw [Nat.mul_comm i.val B, Nat.mul_add_div hB,
                Nat.div_eq_of_lt j.isLt, Nat.add_zero]
            rw [hval] at d1
            have hi' : i' = i := Fin.ext (d1.symm.trans d2)
            subst hi'
            exact hj (Fin.ext (by omega))
          have hnone : (List.finRange (2 * m)).find?
              (fun i' => decide (gadgetActiveMap G i' = v)) = none := by
            rw [List.find?_eq_none]; intro i' _; simp [hne i']
          rw [hnone]
          dsimp only [gadgetFixBool]
          simp only [hB, ↓reduceDIte, hj, ↓reduceIte]
          have hi_eq : (⟨v.val / B, Nat.div_lt_of_lt_mul (by
              rw [Nat.mul_comm B (2 * m)]; exact hlt)⟩ : Fin (2 * m)) = i :=
            Fin.ext (by
              dsimp only [v]
              rw [Nat.mul_comm i.val B, Nat.mul_add_div hB,
                Nat.div_eq_of_lt j.isLt, Nat.add_zero])
          have hj_eq : (⟨v.val % B, Nat.mod_lt v.val hB⟩ : Fin B) = j :=
            Fin.ext (by dsimp only [v]; rw [Nat.mul_comm i.val B, Nat.mul_add_mod,
              Nat.mod_eq_of_lt j.isLt])
          rw [hi_eq, hj_eq]
      have hev := (G i).eval_boolVec (RingHom.id ℚ)
        (blockSlice (extendBoolFromMap (gadgetActiveMap G) (gadgetFixBool G) b) i)
      rw [hslice] at hev
      have hvec : boolVec (F := ℚ) (fun j => if j = (G i).activeIdx then b i else (G i).fixBool j) =
          fun j => if j = (G i).activeIdx then (if b i then (1 : ℚ) else 0)
            else if (G i).fixBool j then 1 else 0 := by
        funext j; dsimp only [boolVec]; split_ifs <;> rfl
      rw [hvec, (G i).proj_identity] at hev
      have hgb : b i = (G i).evalBool
          (blockSlice (extendBoolFromMap (gadgetActiveMap G) (gadgetFixBool G) b) i) := by
        rw [hslice]
        generalize (G i).evalBool (fun j => if j = (G i).activeIdx then b i else (G i).fixBool j) =
          gval at hev ⊢
        cases hbi : b i <;> cases gval
        · rfl
        · rw [hbi] at hev; norm_num at hev
        · rw [hbi] at hev; norm_num at hev
        · rfl
      simp [boolVec, hgb]) m
  rw [binarySubsetSum_anyOrder_evalMatrix_rank_eq m subOrder] at hlift
  exact le_trans hlift.1 hlift.2

/-- **AGHT Unified Restricted-`IPS_LIN` Lower Bounds (`aght_multilinear_and_roabp_ips_exp_lb`):**
Bundles all five unconditional `IPS_LIN` lower bounds on `binarySubsetSumAxiom ℚ` (`∑ 2^i x_i + 1`):
1. Any-order `ROABP-IPS_LIN`: `2 ^ (n / 2) ≤ π.size`;
2. Gadget-lifted any-order `ROABP-IPS_LIN` for arbitrary block gadgets `G`: `2 ^ m ≤ π.size`;
3. Multilinear-formula `IPS_LIN`: `(2 * m) ^ (Nat.log 2 (2 * m) / 256) ≤ Φ.size` for
   `razThreshold ≤ 2 * m` (and super-polynomial growth);
4. Constant-depth multilinear `MultilinAC0Circuit`-`IPS_LIN`: `2 ^ r ≤ C.size + 1`;
5. Unrestricted `k`-sparse `IPS_LIN`: `2 ^ m ≤ g.toMvPoly.support.card`. -/
theorem aght_multilinear_and_roabp_ips_exp_lb :
    (∀ (n : Nat) (π : ROABPIPSProof ℚ [binarySubsetSumAxiom ℚ n]), 2 ^ (n / 2) ≤ π.size) ∧
    (∀ (m B : Nat) (G : Fin (2 * m) → BlockGadget ℚ B)
      (π : ROABPIPSProof ℚ [liftCircuitByGadgets (binarySubsetSumAxiom ℚ (2 * m)) G]),
      2 ^ m ≤ π.size) ∧
    (∀ {m : Nat}, razThreshold ≤ 2 * m →
      ∀ (π : LinearIPSProof ℚ [binarySubsetSumAxiom ℚ (2 * m)])
        (Φ : MultilinearFormula ℚ (2 * m)),
        (∀ a : Fin (2 * m) → Bool,
          MvPolynomial.eval (boolVec a) Φ.toMvPoly =
            (π.axMults[0]'(by rw [π.axLen]; simp)).eval (boolVec a)) →
        (2 * m) ^ (Nat.log 2 (2 * m) / 256) ≤ Φ.size) ∧
    (∀ {m d r : Nat}, ryA m d ≤ r → 3 * (11 * r) ^ (d + 1) ≤ m →
      ∀ (π : LinearIPSProof ℚ [binarySubsetSumAxiom ℚ (2 * m)])
        (C : MultilinAC0Circuit ℚ (2 * m)), C.prodDepth C.output ≤ d + 1 →
        (∀ a : Fin (2 * m) → Bool,
          MvPolynomial.eval (boolVec a) C.eval =
            (π.axMults[0]'(by rw [π.axLen]; simp)).eval (boolVec a)) →
        2 ^ r ≤ C.size + 1) ∧
    (∀ (m : Nat) (π : LinearIPSProof ℚ [binarySubsetSumAxiom ℚ (2 * m)]),
      2 ^ m ≤ (π.axMults[0]'(by rw [π.axLen]; simp)).toMvPoly.support.card) :=
  ⟨binarySubsetSum_roabp_ips_exp_lb,
   aght_gadget_lifted_binary_subset_sum_roabp_ips_lb,
   fun hm π Φ hΦ => aght_multilinear_formula_ips_n_pow_log_n hm π Φ hΦ,
   fun hAr hroot π C hpd hC => aght_constDepth_multilin_ips_lb hAr hroot π C hpd hC,
   aght_sparse_binary_subset_sum_ips_lb⟩

/-! ## Section 3: AGHT's `Pos_C` Low-Rank, Nonnegative-Rank, and `SoS` Lift -/

/-- Hadamard (entrywise) product of matrices with factor ranks `r₁, r₂` has factor rank
`r₁ * r₂`. -/
theorem hasFactorRank_hadamard {α β R : Type} [CommRing R] {r₁ r₂ : Nat}
    {A B : Matrix α β R} (hA : HasFactorRank A r₁) (hB : HasFactorRank B r₂) :
    HasFactorRank (Matrix.of fun x y => A x y * B x y) (r₁ * r₂) := by
  obtain ⟨u₁, v₁, hM₁⟩ := hA
  obtain ⟨u₂, v₂, hM₂⟩ := hB
  let e : Fin r₁ × Fin r₂ ≃ Fin (r₁ * r₂) := finProdFinEquiv
  refine ⟨fun k x => u₁ (e.symm k).1 x * u₂ (e.symm k).2 x,
    fun k y => v₁ (e.symm k).1 y * v₂ (e.symm k).2 y, ?_⟩
  ext x y
  simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]
  have h1 := congrFun (congrFun hM₁ x) y
  have h2 := congrFun (congrFun hM₂ x) y
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply] at h1 h2
  rw [h1, h2, Finset.sum_mul_sum]
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Equiv.symm_apply_apply]
  ring

/-- Sum of matrices with factor ranks `r₁, r₂` has factor rank `r₁ + r₂`. -/
theorem hasFactorRank_add {α β R : Type} [CommRing R] {r₁ r₂ : Nat}
    {A B : Matrix α β R} (hA : HasFactorRank A r₁) (hB : HasFactorRank B r₂) :
    HasFactorRank (A + B) (r₁ + r₂) := by
  obtain ⟨u₁, v₁, hM₁⟩ := hA
  obtain ⟨u₂, v₂, hM₂⟩ := hB
  refine ⟨fun k x => Fin.addCases (fun i => u₁ i x) (fun j => u₂ j x) k,
    fun k y => Fin.addCases (fun i => v₁ i y) (fun j => v₂ j y) k, ?_⟩
  ext x y
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, Fin.sum_univ_add,
    Fin.addCases_left, Fin.addCases_right]
  have h1 := congrFun (congrFun hM₁ x) y
  have h2 := congrFun (congrFun hM₂ x) y
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply] at h1 h2
  rw [h1, h2]

/-- Scalar multiplication preserves `HasFactorRank`. -/
theorem hasFactorRank_smul {α β R : Type} [CommRing R] {r : Nat}
    (c : R) {A : Matrix α β R} (hA : HasFactorRank A r) :
    HasFactorRank (Matrix.of fun x y => c * A x y) r := by
  obtain ⟨u, v, hM⟩ := hA
  refine ⟨fun k x => c * u k x, v, ?_⟩
  ext x y
  simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]
  have h1 := congrFun (congrFun hM x) y
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply] at h1
  rw [h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- Constant entry matrix has factor rank `1`. -/
theorem hasFactorRank_const {α β R : Type} [CommRing R] (c : R) :
    HasFactorRank (Matrix.of fun (_ : α) (_ : β) => c) 1 := by
  refine ⟨fun _ _ => c, fun _ _ => 1, ?_⟩
  ext x y
  simp [Matrix.vecMulVec_apply]

/-- Negating a matrix preserves `HasFactorRank`. -/
theorem hasFactorRank_neg {α β R : Type} [CommRing R] {r : Nat}
    {A : Matrix α β R} (hA : HasFactorRank A r) :
    HasFactorRank (-A) r := by
  have h := hasFactorRank_smul (-1 : R) hA
  convert h using 1
  ext x y
  simp

/-- Strictly positive (`≥ 1`) numerator matrix `1 + ∑ c_k s_k² + ∑ d_u q_u²` extracted from a
`StaticPosProof ℚ [f] []` under variable ordering `σ` and cut `t`. -/
def posPositiveNumeratorMat {n : Nat} {f : AlgCircuit ℚ n}
    (π : StaticPosProof ℚ [f] []) (σ : VarOrder n) (t : Nat) :
    Matrix (Fin (2 ^ t)) (Fin (2 ^ (n - t))) ℚ :=
  Matrix.of fun u v =>
    1 +
    (π.sqTerms.map fun s => s.1 * (s.2.eval (combineSplitAssign σ u v)) ^ 2).sum +
    (π.ineqSqTerms.map fun q => q.1 * (q.2.2.eval (combineSplitAssign σ u v)) ^ 2).sum

/-- Negated equality-multiplier evaluation matrix `-g(u, v)` extracted from
`π : StaticPosProof ℚ [f] []` under variable ordering `σ` and cut `t`. -/
noncomputable def posNegMultMat {n : Nat} {f : AlgCircuit ℚ n}
    (π : StaticPosProof ℚ [f] []) (σ : VarOrder n) (t : Nat) :
    Matrix (Fin (2 ^ t)) (Fin (2 ^ (n - t))) ℚ :=
  -(evalMatrix σ (t := t) (π.axMults[0]'(by rw [π.axLen]; simp)).toMvPoly)

/-- Every entry of `posPositiveNumeratorMat π σ t` is at least `1` (hence strictly positive and
nonnegative). -/
theorem posPositiveNumeratorMat_ge_one {n : Nat} {f : AlgCircuit ℚ n}
    (π : StaticPosProof ℚ [f] []) (σ : VarOrder n) (t : Nat)
    (u : Fin (2 ^ t)) (v : Fin (2 ^ (n - t))) :
    1 ≤ posPositiveNumeratorMat π σ t u v := by
  dsimp only [posPositiveNumeratorMat, Matrix.of_apply]
  have h1 : 0 ≤ (π.sqTerms.map fun s =>
      s.1 * (s.2.eval (combineSplitAssign σ u v)) ^ 2).sum := by
    apply List.sum_nonneg
    intro x hx
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
    exact mul_nonneg (π.sqNonneg s hs) (sq_nonneg _)
  have h2 : 0 ≤ (π.ineqSqTerms.map fun q =>
      q.1 * (q.2.2.eval (combineSplitAssign σ u v)) ^ 2).sum := by
    apply List.sum_nonneg
    intro x hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    exact mul_nonneg (π.ineqSqNonneg q hq) (sq_nonneg _)
  linarith

/-- Exact Hadamard identity `posPositiveNumeratorMat π σ t u v = posNegMultMat π σ t u v *
evalMatrix σ t f.toMvPoly u v` for every `StaticPosProof ℚ [f] []`. -/
theorem posPositiveNumeratorMat_eq_hadamard {n : Nat} {f : AlgCircuit ℚ n}
    (π : StaticPosProof ℚ [f] []) (σ : VarOrder n) (t : Nat)
    (u : Fin (2 ^ t)) (v : Fin (2 ^ (n - t))) :
    posPositiveNumeratorMat π σ t u v =
      posNegMultMat π σ t u v * evalMatrix σ (t := t) f.toMvPoly u v := by
  let x := combineSplitAssign (F := ℚ) σ u v
  have hbool : ∀ i : Fin n, x i ^ 2 - x i = 0 := by
    intro i; dsimp only [x, combineSplitAssign]
    split_ifs <;> norm_num
  have hid := π.identity (RingHom.id ℚ) x
  have hfin1 : List.finRange ([f] : List (AlgCircuit ℚ n)).length = [⟨0, by simp⟩] := by
    simp [List.finRange_succ]
  have hbool_sum : ((List.finRange n).map fun i =>
      (π.boolMults i).evalHom (RingHom.id ℚ) x * (x i ^ 2 - x i)).sum = 0 := by
    apply List.sum_eq_zero; intro s hs
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hs
    rw [hbool i, mul_zero]
  let emptyIneqs : List (AlgCircuit ℚ n) := []
  have hineq_sum : (π.ineqSqTerms.map fun q =>
      (RingHom.id ℚ) q.1 *
        (q.2.1.map fun l => (emptyIneqs[l.val]'l.isLt).evalHom
          (RingHom.id ℚ) x).prod *
        (q.2.2.evalHom (RingHom.id ℚ) x) ^ 2).sum =
      (π.ineqSqTerms.map fun q => q.1 * (q.2.2.eval x) ^ 2).sum := by
    congr 1; apply List.map_congr_left; intro q _
    have hq0 : q.2.1 = [] := by
      cases h : q.2.1 with
      | nil => rfl
      | cons l _ => exact Fin.elim0 l
    simp [hq0, AlgCircuit.eval]
  change _ + _ + _ + (π.ineqSqTerms.map fun q =>
      (RingHom.id ℚ) q.1 *
        (q.2.1.map fun l => (emptyIneqs[l.val]'l.isLt).evalHom
          (RingHom.id ℚ) x).prod *
        (q.2.2.evalHom (RingHom.id ℚ) x) ^ 2).sum = -1 at hid
  rw [hfin1, hbool_sum, hineq_sum] at hid
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    List.getElem_cons_zero] at hid
  dsimp only [posPositiveNumeratorMat, posNegMultMat, evalMatrix, Matrix.neg_apply,
    Matrix.of_apply]
  rw [algCircuit_eval_toMvPoly, algCircuit_eval_toMvPoly]
  change 1 + (π.sqTerms.map fun s => s.1 * (s.2.eval x) ^ 2).sum +
    (π.ineqSqTerms.map fun q => q.1 * (q.2.2.eval x) ^ 2).sum =
    -((π.axMults[0]'(by rw [π.axLen]; simp)).eval x) * f.eval x
  change (π.axMults[0]'(by rw [π.axLen]; simp)).eval x * f.eval x +
    (π.sqTerms.map fun s => s.1 * (s.2.eval x) ^ 2).sum +
    (π.ineqSqTerms.map fun q => q.1 * (q.2.2.eval x) ^ 2).sum = -1 at hid
  rw [neg_mul]
  refine eq_neg_of_add_eq_zero_left ?_
  calc 1 + (π.sqTerms.map fun s => s.1 * (s.2.eval x) ^ 2).sum +
        (π.ineqSqTerms.map fun q => q.1 * (q.2.2.eval x) ^ 2).sum +
        (π.axMults[0]'(by rw [π.axLen]; simp)).eval x * f.eval x
      = ((π.axMults[0]'(by rw [π.axLen]; simp)).eval x * f.eval x +
          (π.sqTerms.map fun s => s.1 * (s.2.eval x) ^ 2).sum +
          (π.ineqSqTerms.map fun q => q.1 * (q.2.2.eval x) ^ 2).sum) + 1 := by ring
    _ = -1 + 1 := by rw [hid]
    _ = 0 := by ring

/-- Whenever `f` is strictly positive on `{0, 1}^n`, `posNegMultMat π σ t` is strictly positive
(hence entrywise nonnegative). -/
theorem posNegMultMat_pos_of_pos {n : Nat} {f : AlgCircuit ℚ n}
    (hpos : ∀ a : Fin n → Bool, 0 < f.eval (boolVec a))
    (π : StaticPosProof ℚ [f] []) (σ : VarOrder n) (t : Nat)
    (u : Fin (2 ^ t)) (v : Fin (2 ^ (n - t))) :
    0 < posNegMultMat π σ t u v := by
  have h1 := posPositiveNumeratorMat_ge_one π σ t u v
  rw [posPositiveNumeratorMat_eq_hadamard] at h1
  let b : Fin n → Bool := fun i =>
    if (σ.varToPos i).val < t then decide ((u.val / 2 ^ (σ.varToPos i).val) % 2 = 1)
    else decide ((v.val / 2 ^ ((σ.varToPos i).val - t)) % 2 = 1)
  have hcomb : combineSplitAssign (F := ℚ) σ u v = boolVec b := by
    funext i; dsimp only [combineSplitAssign, boolVec, b]
    split_ifs <;> simp_all
  have hf_pos : 0 < evalMatrix σ (t := t) f.toMvPoly u v := by
    dsimp only [evalMatrix, Matrix.of_apply]
    rw [algCircuit_eval_toMvPoly, hcomb]
    exact hpos b
  nlinarith

/-- Over `ℚ`, `binarySubsetSumAxiom ℚ n` is strictly positive (`≥ 1`) everywhere on `{0, 1}^n`. -/
theorem binarySubsetSumAxiom_pos_rat (n : Nat) (a : Fin n → Bool) :
    0 < (binarySubsetSumAxiom ℚ n).eval (boolVec a) := by
  change 0 < (binarySubsetSumAxiom ℚ n).evalHom (RingHom.id ℚ) (boolVec a)
  rw [binarySubsetSumAxiom_evalHom]
  have hnn : 0 ≤ ∑ i : Fin n, (2 : ℚ) ^ i.val * boolVec (F := ℚ) a i :=
    Finset.sum_nonneg fun i _ => by dsimp only [boolVec]; split_ifs <;> positivity
  linarith

/-- The linear binary subset-sum axiom `∑ 2^i x_i + 1` has evaluation-matrix factor rank `2`
under every variable ordering `σ` and cut `t`. -/
theorem binarySubsetSum_evalMatrix_hasFactorRank_two (n : Nat) (σ : VarOrder n) (t : Nat) :
    HasFactorRank (evalMatrix σ (t := t) (binarySubsetSumAxiom ℚ n).toMvPoly) 2 := by
  let a : Fin (2 ^ t) → ℚ := fun u =>
    1 + ∑ i ∈ Finset.univ.filter (fun i : Fin n => (σ.varToPos i).val < t),
      (2 : ℚ) ^ i.val * (if (u.val / 2 ^ (σ.varToPos i).val) % 2 = 1 then 1 else 0)
  let b : Fin (2 ^ (n - t)) → ℚ := fun v =>
    ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ (σ.varToPos i).val < t),
      (2 : ℚ) ^ i.val * (if (v.val / 2 ^ ((σ.varToPos i).val - t)) % 2 = 1 then 1 else 0)
  refine ⟨fun k u => if k.val = 0 then a u else 1, fun k v => if k.val = 0 then 1 else b v, ?_⟩
  ext u v
  simp only [evalMatrix, Matrix.of_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
    Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
  rw [algCircuit_eval_toMvPoly]
  change (binarySubsetSumAxiom ℚ n).evalHom (RingHom.id ℚ) (combineSplitAssign σ u v) =
    (if 0 = 0 then a u else 1) * (if 0 = 0 then 1 else b v) +
      (if 1 = 0 then a u else 1) * (if 1 = 0 then 1 else b v)
  simp only [↓reduceIte, one_ne_zero, mul_one, one_mul]
  rw [binarySubsetSumAxiom_evalHom,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => (σ.varToPos i).val < t)]
  have h1 : (∑ i ∈ Finset.univ.filter (fun i : Fin n => (σ.varToPos i).val < t),
      (2 : ℚ) ^ i.val * combineSplitAssign (F := ℚ) σ u v i) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => (σ.varToPos i).val < t),
        (2 : ℚ) ^ i.val * (if (u.val / 2 ^ (σ.varToPos i).val) % 2 = 1 then 1 else 0) :=
    Finset.sum_congr rfl fun i hi => by
      dsimp only [combineSplitAssign]
      simp [(Finset.mem_filter.mp hi).2]
  have h2 : (∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ (σ.varToPos i).val < t),
      (2 : ℚ) ^ i.val * combineSplitAssign (F := ℚ) σ u v i) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ (σ.varToPos i).val < t),
        (2 : ℚ) ^ i.val * (if (v.val / 2 ^ ((σ.varToPos i).val - t)) % 2 = 1 then 1 else 0) :=
    Finset.sum_congr rfl fun i hi => by
      dsimp only [combineSplitAssign]
      simp [(Finset.mem_filter.mp hi).2]
  rw [h1, h2]
  dsimp only [a, b]
  ring

private theorem hasFactorRank_list_sq_sum {n : Nat} (σ : VarOrder n) (t r_sq : Nat) :
    ∀ (xs : List (ℚ × AlgCircuit ℚ n)),
      (∀ s ∈ xs, HasFactorRank (evalMatrix σ (t := t) s.2.toMvPoly) r_sq) →
      HasFactorRank (Matrix.of fun (u : Fin (2 ^ t)) (v : Fin (2 ^ (n - t))) =>
        (xs.map fun s => s.1 * (s.2.eval (combineSplitAssign (t := t) σ u v)) ^ 2).sum)
        (xs.length * (r_sq * r_sq))
  | [], _ => by
      refine ⟨fun k => Fin.elim0 (finCongr (by simp) k),
        fun k => Fin.elim0 (finCongr (by simp) k), ?_⟩
      ext u v; simp
  | s :: rest, hs => by
      have h1 := hasFactorRank_smul s.1
        (hasFactorRank_hadamard (hs s List.mem_cons_self) (hs s List.mem_cons_self))
      have h2 := hasFactorRank_list_sq_sum σ t r_sq rest
        (fun y hy => hs y (List.mem_cons_of_mem _ hy))
      have hsum := hasFactorRank_add h1 h2
      have hcast : r_sq * r_sq + rest.length * (r_sq * r_sq) =
          (s :: rest).length * (r_sq * r_sq) := by
        simp only [List.length_cons]; ring
      rw [hcast] at hsum
      convert hsum using 1
      ext u v
      simp only [Matrix.of_apply, Matrix.add_apply, List.map_cons, List.sum_cons, evalMatrix,
        algCircuit_eval_toMvPoly, sq]

/-- **AGHT `Pos_C` Matrix-Rank, Square-Term Rank, Reciprocal-Rank, and Yannakakis
Nonnegative-Rank Lift (`aght_pos_rank_and_nonnegRank_lift`):**
For any `f : AlgCircuit ℚ n` strictly positive on `{0, 1}^n`, any `π : StaticPosProof ℚ [f] []`,
any variable ordering `σ : VarOrder n`, and any cut `t : Nat`:
1. Both `M_pos := posPositiveNumeratorMat π σ t` and `M_negG := posNegMultMat π σ t` are
   entrywise nonnegative (`M_pos ≥ 1`, `M_negG > 0`), hence `rank ≤ nonnegRank`;
2. `HasFactorRank (evalMatrix σ t f.toMvPoly) r_f` and
   `HasFactorRank (evalMatrix σ t g0.toMvPoly) r_g` imply `HasFactorRank M_pos (r_f * r_g)` and
   `M_pos.rank ≤ r_f * r_g`;
3. If every square circuit in `π` has evaluation-matrix factor rank `r_sq`, then
   `HasFactorRank M_pos (1 + (π.sqTerms.length + π.ineqSqTerms.length) * (r_sq * r_sq))`;
4. Any LP extended formulation `LPExtension P s` of a polytope `P` whose slack matrix equals
   `M_pos` yields `HasNonnegRank M_pos (s + 1)` and `M_pos.rank ≤ s + 1` (via Yannakakis);
5. On `f = binarySubsetSumAxiom ℚ (2 * m)`, if `g0` has factor rank `r_g` and the entrywise
   reciprocal matrix `(M_pos u v)⁻¹` has factor rank `r_inv`, then `2 ^ m ≤ r_g * r_inv`. -/
theorem aght_pos_rank_and_nonnegRank_lift :
    (∀ {n : Nat} {f : AlgCircuit ℚ n}, (∀ a, 0 < f.eval (boolVec a)) →
      ∀ (π : StaticPosProof ℚ [f] []) (σ : VarOrder n) (t : Nat),
        (∀ u v, 1 ≤ posPositiveNumeratorMat π σ t u v) ∧
        (∀ u v, 0 < posNegMultMat π σ t u v) ∧
        (posPositiveNumeratorMat π σ t).rank ≤ nonnegRank (posPositiveNumeratorMat π σ t) ∧
        (posNegMultMat π σ t).rank ≤ nonnegRank (posNegMultMat π σ t)) ∧
    (∀ {n r_f r_g : Nat} {f : AlgCircuit ℚ n} (π : StaticPosProof ℚ [f] [])
      (σ : VarOrder n) (t : Nat),
      HasFactorRank (evalMatrix σ (t := t) f.toMvPoly) r_f →
      HasFactorRank (evalMatrix σ (t := t) (π.axMults[0]'(by rw [π.axLen]; simp)).toMvPoly) r_g →
      HasFactorRank (posPositiveNumeratorMat π σ t) (r_f * r_g) ∧
      (posPositiveNumeratorMat π σ t).rank ≤ r_f * r_g) ∧
    (∀ {n r_sq : Nat} {f : AlgCircuit ℚ n} (π : StaticPosProof ℚ [f] [])
      (σ : VarOrder n) (t : Nat),
      (∀ s ∈ π.sqTerms, HasFactorRank (evalMatrix σ (t := t) s.2.toMvPoly) r_sq) →
      (∀ q ∈ π.ineqSqTerms, HasFactorRank (evalMatrix σ (t := t) q.2.2.toMvPoly) r_sq) →
      HasFactorRank (posPositiveNumeratorMat π σ t)
        (1 + (π.sqTerms.length + π.ineqSqTerms.length) * (r_sq * r_sq))) ∧
    (∀ {n d s : Nat} {f : AlgCircuit ℚ n} (π : StaticPosProof ℚ [f] [])
      (σ : VarOrder n) (t : Nat)
      (P : PolytopeRep (Fin (2 ^ t)) (Fin (2 ^ (n - t))) d ℚ),
      slackMatrix P = posPositiveNumeratorMat π σ t →
      LPExtension P s →
      HasNonnegRank (posPositiveNumeratorMat π σ t) (s + 1) ∧
      (posPositiveNumeratorMat π σ t).rank ≤ s + 1) ∧
    (∀ {m r_g r_inv : Nat} (π : StaticPosProof ℚ [binarySubsetSumAxiom ℚ (2 * m)] [])
      (σ : VarOrder (2 * m)),
      HasFactorRank (evalMatrix σ (t := m) (π.axMults[0]'(by rw [π.axLen]; simp)).toMvPoly) r_g →
      HasFactorRank (Matrix.of fun u v => (posPositiveNumeratorMat π σ m u v)⁻¹) r_inv →
      2 ^ m ≤ r_g * r_inv) := by
  refine ⟨fun {n} {f} hpos π σ t => ?_, fun {n r_f r_g} {f} π σ t hrf hrg => ?_,
    fun {n r_sq} {f} π σ t hsq1 hsq2 => ?_, fun {n d s} {f} π σ t P hslack E => ?_,
    fun {m r_g r_inv} π σ hrg hrinv => ?_⟩
  · have hge1 := posPositiveNumeratorMat_ge_one π σ t
    have hgnn : ∀ u v, 0 < posNegMultMat π σ t u v := posNegMultMat_pos_of_pos hpos π σ t
    refine ⟨hge1, hgnn, ?_, ?_⟩
    · exact matrix_rank_le_nonnegRank (posPositiveNumeratorMat π σ t) fun u v =>
        le_trans zero_le_one (hge1 u v)
    · exact matrix_rank_le_nonnegRank (posNegMultMat π σ t) fun u v => le_of_lt (hgnn u v)
  · have hhad := hasFactorRank_hadamard hrf (hasFactorRank_neg hrg)
    have hmat : posPositiveNumeratorMat π σ t =
        Matrix.of fun u v =>
          evalMatrix σ (t := t) f.toMvPoly u v * posNegMultMat π σ t u v := by
      ext u v
      rw [posPositiveNumeratorMat_eq_hadamard, Matrix.of_apply, mul_comm]
    have hrk : HasFactorRank (posPositiveNumeratorMat π σ t) (r_f * r_g) := by
      rw [hmat]; exact hhad
    exact ⟨hrk, Matrix.rank_le_of_hasFactorRank hrk⟩
  · have h1 := hasFactorRank_const (α := Fin (2 ^ t)) (β := Fin (2 ^ (n - t))) (1 : ℚ)
    have h2 := hasFactorRank_list_sq_sum σ t r_sq π.sqTerms hsq1
    have h3 := hasFactorRank_list_sq_sum σ t r_sq
      (π.ineqSqTerms.map fun q => (q.1, q.2.2))
      (fun x hx => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
        exact hsq2 q hq)
    have hsum := hasFactorRank_add (hasFactorRank_add h1 h2) h3
    have hcast : 1 + π.sqTerms.length * (r_sq * r_sq) +
        (π.ineqSqTerms.map fun q => (q.1, q.2.2)).length * (r_sq * r_sq) =
        1 + (π.sqTerms.length + π.ineqSqTerms.length) * (r_sq * r_sq) := by
      rw [List.length_map]; ring
    rw [hcast] at hsum
    convert hsum using 1
    ext u v
    simp only [posPositiveNumeratorMat, Matrix.of_apply, Matrix.add_apply, List.map_map]
    rfl
  · have hnn := yannakakis_nonnegRank_le_extComplexity P E
    rw [hslack] at hnn
    have hge1 := posPositiveNumeratorMat_ge_one π σ t
    have hle1 := matrix_rank_le_nonnegRank (posPositiveNumeratorMat π σ t) fun u v =>
      le_trans zero_le_one (hge1 u v)
    have hle2 := nonnegRank_le_of_hasNonnegRank hnn
    exact ⟨hnn, le_trans hle1 hle2⟩
  · have hhad := hasFactorRank_hadamard (hasFactorRank_neg hrg) hrinv
    have hinv_eq : evalMatrix σ (t := m) (invBoolPoly (binarySubsetSumAxiom ℚ (2 * m))) =
        Matrix.of fun u v =>
          posNegMultMat π σ m u v * (posPositiveNumeratorMat π σ m u v)⁻¹ := by
      ext u v
      have hpos_m : 0 < posPositiveNumeratorMat π σ m u v :=
        lt_of_lt_of_le zero_lt_one (posPositiveNumeratorMat_ge_one π σ m u v)
      have hpos_ne : posPositiveNumeratorMat π σ m u v ≠ 0 := ne_of_gt hpos_m
      have hf_eq := posPositiveNumeratorMat_eq_hadamard π σ m u v
      have hf_pos : 0 < evalMatrix σ (t := m) (binarySubsetSumAxiom ℚ (2 * m)).toMvPoly u v := by
        let b : Fin (2 * m) → Bool := fun i =>
          if (σ.varToPos i).val < m then decide ((u.val / 2 ^ (σ.varToPos i).val) % 2 = 1)
          else decide ((v.val / 2 ^ ((σ.varToPos i).val - m)) % 2 = 1)
        have hcomb : combineSplitAssign (F := ℚ) σ u v = boolVec b := by
          funext i; dsimp only [combineSplitAssign, boolVec, b]; split_ifs <;> simp_all
        dsimp only [evalMatrix, Matrix.of_apply]
        rw [algCircuit_eval_toMvPoly, hcomb]
        exact binarySubsetSumAxiom_pos_rat (2 * m) b
      have hf_ne : evalMatrix σ (t := m) (binarySubsetSumAxiom ℚ (2 * m)).toMvPoly u v ≠ 0 :=
        ne_of_gt hf_pos
      have hlhs : evalMatrix σ (t := m) (invBoolPoly (binarySubsetSumAxiom ℚ (2 * m))) u v =
          (evalMatrix σ (t := m) (binarySubsetSumAxiom ℚ (2 * m)).toMvPoly u v)⁻¹ := by
        dsimp only [evalMatrix, Matrix.of_apply]
        rw [invBoolPoly_eval_combine, algCircuit_eval_toMvPoly]
      have hg_ne : posNegMultMat π σ m u v ≠ 0 :=
        ne_of_gt (posNegMultMat_pos_of_pos (binarySubsetSumAxiom_pos_rat (2 * m)) π σ m u v)
      rw [hlhs, Matrix.of_apply, hf_eq]
      field_simp [hpos_ne, hf_ne, hg_ne]
    have hrank_le : (evalMatrix σ (t := m)
        (invBoolPoly (binarySubsetSumAxiom ℚ (2 * m)))).rank ≤ r_g * r_inv := by
      rw [hinv_eq]
      exact Matrix.rank_le_of_hasFactorRank hhad
    rw [binarySubsetSum_anyOrder_evalMatrix_rank_eq m σ] at hrank_le
    exact hrank_le

/-- **Master `Pos_C` Low-Rank, Nonnegative-Rank, and `SoS` Lift
(`aght_pos_to_low_rank_and_sos_lift`):**
Unites AGHT's four structural reductions from `StaticPosProof` (`Pos_C`) to `SoS` and matrix
factorizations:
1. Degree-preserving & gadget-lifted `Pos_C → SoS` reductions on Knapsack (`2 * min (k + 1) (n - k)`);
2. Exponential `2 ^ (n / 256)` multilinear-sparsity lower bound for unbounded-degree `Pos_C` on
   Knapsack via polarization into `PolySoSRefutation`;
3. Hadamard rank (`M_pos.rank ≤ 2 * r_g` on `binarySubsetSumAxiom`), square-term rank,
   reciprocal-rank lower bound (`2 ^ m ≤ r_g * r_inv`), and Yannakakis LP extension complexity lift;
4. Kaibel–Weltge exponential `nonnegRank` vs. `rank` separation (`udisjSqMat` & `corrPolytope`),
   certifying that small ordinary rank of a nonnegative matrix does not bound its nonnegative rank. -/
theorem aght_pos_to_low_rank_and_sos_lift :
    (∀ {n k : Nat}, k < n →
      (∀ π : StaticPosProof ℚ [knapsackCircuit n k] [],
        2 * min (k + 1) (n - k) ≤ π.formalDegree) ∧
      (∀ {B : Nat} (G : Fin n → BlockGadget ℚ B)
        (π : StaticPosProof ℚ [liftCircuitByGadgets (knapsackCircuit n k) G] []),
        2 * min (k + 1) (n - k) ≤ π.formalDegree + 1)) ∧
    (∀ {n : Nat}, 256 ≤ n → ∀ π : StaticPosProof ℚ [knapsackCircuit n (n / 2)] [],
      2 ^ (n / 256) ≤ (staticPosKnapsackToPolySoS π).monomialSize ∧
      2 ^ (n / 256) ≤ 2 * posMultilinearSparsity π + 2) ∧
    (∀ {m r_g : Nat} (π : StaticPosProof ℚ [binarySubsetSumAxiom ℚ (2 * m)] [])
      (σ : VarOrder (2 * m)),
      HasFactorRank (evalMatrix σ (t := m) (π.axMults[0]'(by rw [π.axLen]; simp)).toMvPoly) r_g →
      (posPositiveNumeratorMat π σ m).rank ≤ 2 * r_g ∧
      ∀ {r_inv : Nat},
        HasFactorRank (Matrix.of fun u v => (posPositiveNumeratorMat π σ m u v)⁻¹) r_inv →
        2 ^ m ≤ r_g * r_inv) ∧
    (∀ {n d s : Nat} {f : AlgCircuit ℚ n} (π : StaticPosProof ℚ [f] [])
      (σ : VarOrder n) (t : Nat)
      (P : PolytopeRep (Fin (2 ^ t)) (Fin (2 ^ (n - t))) d ℚ),
      slackMatrix P = posPositiveNumeratorMat π σ t →
      LPExtension P s →
      HasNonnegRank (posPositiveNumeratorMat π σ t) (s + 1) ∧
      (posPositiveNumeratorMat π σ t).rank ≤ s + 1) ∧
    (∀ n : Nat,
      (udisjSqMat n ℚ).rank ≤ n ^ 2 + 1 ∧
      (∀ r : Nat, HasNonnegRank (udisjSqMat n ℚ) r → 3 ^ n ≤ r * 2 ^ n) ∧
      (∀ s : Nat, LPExtension (corrPolytope n ℚ) s → 3 ^ n ≤ (s + 1) * 2 ^ n)) :=
  ⟨fun hk => ⟨aght_knapsack_sos_degree_lb hk,
      fun G π => aght_knapsack_gadget_pos_degree_lb hk G π⟩,
   fun hn π => aght_knapsack_pos_exp_sparsity_lb hn π,
   fun {m _} π σ hrg =>
     ⟨(aght_pos_rank_and_nonnegRank_lift.2.1 π σ m
        (binarySubsetSum_evalMatrix_hasFactorRank_two (2 * m) σ m) hrg).2,
      fun hrinv => aght_pos_rank_and_nonnegRank_lift.2.2.2.2 π σ hrg hrinv⟩,
   aght_pos_rank_and_nonnegRank_lift.2.2.2.1,
   fun n => ⟨(nonnegRank_exp_vs_rank n ℚ).2.1,
     (nonnegRank_exp_vs_rank n ℚ).2.2,
     fun _ E => corrPolytope_extComplexity_lb E⟩⟩

end PNP.AGHTSemiAlgebraicLowerBounds
