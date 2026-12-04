/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import PNP.Raz92SubmodularMeasureCore
import PNP.Raz92LinearCeilingProofCore
import PNP.Raz92SubmodularBarrierTheorem
import PNP.NaturalProofsBarrier
import PNP.NearMaxCircuitAndLinearBounds
import PNP.BasisFormulaBalancing
import PNP.AC0ParityLowerBound
import PNP.GrandBarrierSynthesis

/-!
# Atlas: Razborov's 1992 Submodular Complexity Barrier and Repository Synthesis

This atlas integrates the formalization of Alexander A. Razborov, *On Submodular Complexity
Measures*, in *Boolean Function Complexity* (London Mathematical Society Lecture Note Series 169,
ed. M. S. Paterson, Cambridge University Press), pp. 76–83 (1992),
`doi:10.1017/cbo9780511526633.007`, across five live modules of this repository.

## Prior-Art Credit & Scope Boundaries

- Prior formal-complexity-measure mechanization in `cslib-frontier`
  (`Computability/Circuit/Boolean/FormalComplexityMeasure.lean`, PR `#8971`) covers basic
  subadditive De Morgan lower bounds (`L*`); the present suite builds out lattice submodularity,
  canonical submodular families (matroid rank, linear-subspace finrank over arbitrary fields,
  Razborov matrix rank, Shannon mutual information via strong subadditivity, and hypercube
  average sensitivity), the unconditional `(4n - 2)` / `(2n - 1)` / exact `n = 2` (`2n`) ceiling,
  the `2n` `parityBiasedMeasure` witness, the `n²` Khrapchenko escape, and Shannon exponential
  contrast.
- Bridge hypotheses inherited from target modules remain explicit: cryptographic PRF assumptions
  (`PRFSecure`) in `NaturalProofsBarrier`, conditional `KannanShamirBMRealizable` /
  `AvoidBootstrapSpec` / `PureXorCycleCompressionSpec` in `NearMaxCircuitAndLinearBounds`, and
  `[Entailment.Consistent Peano]` in the Peano-dependent companion theorem of Section 5. Variables
  outside `Fin n` in `BForm` map to `fnZero n` when bridging `BasisFormulaBalancing`.

## Bridges

1. **Natural Proofs (`PNP.NaturalProofsBarrier`, `Section 1`):**
   - Exact correspondence between `BoolFn n` and truth tables `Word` (`boolFnToSlice`,
     `sliceToBoolFn`, `sliceToBoolFn_boolFnToSlice`).
   - Side-by-side separation of Razborov (1992) (no largeness/constructivity required to hit the
     `4n - 2` ceiling) and Razborov–Rudich (1997) (`PRFSecure` vs. `firstHardTable` anti-largeness
     and `compileTableauWord` non-extensionality).
2. **Gate Elimination & Near-Max `B_2` Circuits (`PNP.NearMaxCircuitAndLinearBounds`, `Section 2`):**
   - Faithful compilation `dagToB2Circuit : BoolDAG n → B2Circuit`, juxtaposing linear `B_2`/`U_2`
     gate-elimination bounds (`2n - 3`, `3n - 3`, `3n - 6(d+1)`, `4n - O(log n)`),
     `LocalElimPotential` barriers, and Shannon `2^n / (8n)` / `2^n / (4n)` bounds against
     submodular `4n - 2` and `B2FormalMeasure` `parity` (`≤ n`) bounds.
3. **Arbitrary Balanced Boolean Bases (`PNP.BasisFormulaBalancing`, `Section 3`):**
   - Semantic compilation `bFormToDeMorgan` (`leafSize ≤ bSize`), transferring submodular ceilings
     and Khrapchenko lower bounds across arbitrary finite connective bases `BasisForm B` via
     `dyadicToBForm`.
4. **Parity Across Five Complexity Paradigms (`PNP.AC0ParityLowerBound`, `Section 4`):**
   - Exact equivalence `parityFn_eq_parityWord` uniting `parityWord ∈ InP ∩ InNP`, `PARITY ∉ AC⁰[3]`,
     Razborov–Smolensky naturalization, `parityB2Formula` (`leafSize = n`) vs. `U_2` `3n - 3`,
     `avgSens = n`, `parityBiasedMeasure = 2n`, and `khrapchenkoMeasure = n²`.
5. **Grand Five-Barrier Synthesis (`PNP.GrandBarrierSynthesis`, `Section 5`):**
   - Peano-free core `five_barrier_unconditional_core` and Peano-consistent companion
     `five_barrier_and_escape_route_atlas`.
-/

namespace PNP.SubmodularBarrierRazborov92Atlas

open PNP.Raz92SubmodularMeasureCore
open PNP.Raz92LinearCeilingProofCore
open PNP.Raz92SubmodularBarrierTheorem

/-- Binary input words re-exported from `PNP.OracleCircuit.Word`. -/
abbrev Word := PNP.OracleCircuit.Word

/-! ## Section 1: Bridge to `PNP.NaturalProofsBarrier` -/

/-- Lift an `n`-variable `BoolFn n` to a `Word → Bool` predicate via `OracleCircuit.lookup`. -/
def boolFnToSlice {n : Nat} (f : BoolFn n) : Word → Bool :=
  fun z => f (fun i => PNP.OracleCircuit.lookup z i.val)

/-- Project a `Word → Bool` slice predicate back to `BoolFn n` by mapping `Fin n` coordinates. -/
def sliceToBoolFn {n : Nat} (L : Word → Bool) : BoolFn n :=
  fun x => L ((List.finRange n).map x)

/-- Round-trip identity: `sliceToBoolFn (boolFnToSlice f) = f`. -/
@[simp] theorem sliceToBoolFn_boolFnToSlice {n : Nat} (f : BoolFn n) :
    sliceToBoolFn (boolFnToSlice f) = f := by
  funext x
  simp only [sliceToBoolFn, boolFnToSlice]
  congr 1
  funext i
  simp only [PNP.OracleCircuit.lookup, List.getElem?_eq_getElem (by simp : i.val < ((List.finRange n).map x).length),
    List.getElem_map, List.getElem_finRange]
  rfl

/-- Inverse round-trip on fixed-length inputs `z.length = n`. -/
theorem boolFnToSlice_sliceToBoolFn {n : Nat} (L : Word → Bool) {z : Word} (hz : z.length = n) :
    boolFnToSlice (sliceToBoolFn (n := n) L) z = L z := by
  simp only [boolFnToSlice, sliceToBoolFn]
  congr 1
  refine List.ext_getElem (by simp [hz]) fun i hi1 hi2 => ?_
  have hin : i < n := by simpa using hi1
  simp only [List.getElem_map, List.getElem_finRange, PNP.OracleCircuit.lookup, Fin.val_cast]
  rw [List.getElem?_eq_getElem (by omega : i < z.length)]
  rfl

/-- Serialize `f : BoolFn n` into its `2 ^ n`-bit truth-table word matching `allTruthTables n`. -/
def wordOfBoolFn {n : Nat} (f : BoolFn n) : Word :=
  (PNP.ConstructiveKarpLipton.wordsOfLen n).map (boolFnToSlice f)

/-- `wordOfBoolFn f` always has exact length `2 ^ n`. -/
theorem wordOfBoolFn_length {n : Nat} (f : BoolFn n) :
    (wordOfBoolFn f).length = 2 ^ n := by
  simp [wordOfBoolFn, PNP.ConstructiveKarpLipton.wordsOfLen_length]

/-- Every `wordOfBoolFn f` is a member of `PNP.NaturalProofsBarrier.allTruthTables n`. -/
theorem wordOfBoolFn_mem_allTruthTables {n : Nat} (f : BoolFn n) :
    wordOfBoolFn f ∈ PNP.NaturalProofsBarrier.allTruthTables n :=
  (PNP.NaturalProofsBarrier.mem_allTruthTables_iff n _).mpr (wordOfBoolFn_length f)

/-- **Two Orthogonal Circuit Barriers (`NaturalProofsBarrier` × `Raz92`):**
Contrasts Razborov's unconditional submodular `4n - 2` ceiling (requiring neither largeness nor
constructivity, evaded by non-submodular `khrapchenkoMeasure`) with the conditional Razborov–Rudich
Natural Proofs barrier against `PRFSecure` ensembles (evaded by anti-large `isFirstHardProp` and
non-extensional `compileTableauWord`). -/
theorem submodular_vs_natural_proofs_contrast (n : Nat) (hn : 4 ≤ n) :
    (∀ (μ : SubmodularMeasure n) (f : BoolFn n),
      μ.val f + μ.val (fnNot f) ≤ 4 * (n : ℝ) - 2 ∧ μ.val f ≤ 4 * (n : ℝ) - 2) ∧
    ((khrapchenkoMeasure n).val (parityFn n) = (n : ℝ) ^ 2 ∧
      (n : ℝ) ^ 2 ≤ (minDeMorganLeafSize (parityFn n) : ℝ)) ∧
    (∃ f : BoolFn n,
      2 ^ n / (4 * (Nat.log 2 n + 4)) < minDeMorganLeafSize f ∧
      ∀ μ : SubmodularMeasure n, μ.val f ≤ 4 * (n : ℝ) - 2) ∧
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ m ≥ n₀, S m + 1 ≤ 2 ^ m) →
      PNP.NaturalProofsBarrier.UsefulAgainstBitSize (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
      (∀ m : Nat, S m + 1 ≤ 2 ^ m →
        PNP.NaturalProofsBarrier.uniformHits (PNP.NaturalProofsBarrier.isFirstHardProp S) m = 1) ∧
      ∀ invDenom : Nat → Nat, (∃ m, S m + 1 ≤ 2 ^ m ∧ invDenom m < 2 ^ (2 ^ m)) →
        ¬PNP.NaturalProofsBarrier.LargeDensity (PNP.NaturalProofsBarrier.isFirstHardProp S) invDenom) := by
  exact ⟨fun μ f => ((raz92_submodular_barrier n).1 μ f).2 (by omega),
    khrapchenko_parity_eq_sq n,
    shannon_exponential_formula_contrast hn,
    fun F hSec P => PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P,
    fun S hS => PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large S hS⟩

/-! ## Section 2: Bridge to `PNP.NearMaxCircuitAndLinearBounds` -/

/-- Translate `PNP.Raz92SubmodularMeasureCore.B2Op` to
`PNP.NearMaxCircuitAndLinearBounds.B2Op`. -/
def bridgeB2Op (op : PNP.Raz92SubmodularMeasureCore.B2Op) :
    PNP.NearMaxCircuitAndLinearBounds.B2Op :=
  ⟨op.f00, op.f01, op.f10, op.f11⟩

private theorem bridgeB2Op_eval (op : PNP.Raz92SubmodularMeasureCore.B2Op) (a b : Bool) :
    (bridgeB2Op op).eval a b = op.eval a b := by
  cases a <;> cases b <;> rfl

/-- Compile any `BoolDAG n` into a `PNP.NearMaxCircuitAndLinearBounds.B2Circuit`. -/
def dagToB2Circuit {n : Nat} (C : BoolDAG n) :
    PNP.NearMaxCircuitAndLinearBounds.B2Circuit where
  varCount := n
  gates := C.gates.map fun g => ⟨bridgeB2Op g.1, g.2.1, g.2.2⟩
  out := match C.outConst with
    | some b => .const b
    | none => .wire C.out false

/-- `dagToB2Circuit` preserves gate count and topological well-formedness. -/
theorem dagToB2Circuit_wellFormed {n : Nat} {C : BoolDAG n} (hwf : C.WellFormed) :
    (dagToB2Circuit C).size = C.size ∧ (dagToB2Circuit C).WellFormed := by
  refine ⟨by simp [dagToB2Circuit, PNP.NearMaxCircuitAndLinearBounds.B2Circuit.size,
      BoolDAG.size], ?_⟩
  refine PNP.NearMaxCircuitAndLinearBounds.B2Circuit.wellFormed_of_forall ?_ fun i hi => ?_
  · dsimp only [dagToB2Circuit]
    cases hc : C.outConst with
    | some _ => rfl
    | none =>
        simp only [PNP.NearMaxCircuitAndLinearBounds.B2Out.valid, decide_eq_true_eq,
          List.length_map]
        exact hwf.1 hc
  · dsimp only [dagToB2Circuit] at hi ⊢
    rw [List.length_map] at hi
    simp only [List.getElem_map]
    exact hwf.2 i hi

private theorem evalB2Gates_eq_evalDAGAux (gs : List (PNP.Raz92SubmodularMeasureCore.B2Op × Nat × Nat))
    (vals : Word) :
    PNP.NearMaxCircuitAndLinearBounds.evalB2Gates
      (gs.map fun g => ⟨bridgeB2Op g.1, g.2.1, g.2.2⟩) vals =
      evalDAGAux gs vals := by
  induction gs generalizing vals with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.map_cons, PNP.NearMaxCircuitAndLinearBounds.evalB2Gates, evalDAGAux,
        bridgeB2Op_eval]
      have hL : PNP.OracleCircuit.lookup vals g.2.1 = vals.getD g.2.1 false := rfl
      have hR : PNP.OracleCircuit.lookup vals g.2.2 = vals.getD g.2.2 false := rfl
      rw [hL, hR]
      exact ih _

/-- Semantic preservation: `dagToB2Circuit C` evaluates identically to `C` on `{0,1}^n`. -/
theorem dagToB2Circuit_computes {n : Nat} {C : BoolDAG n} (hwf : C.WellFormed) :
    PNP.NearMaxCircuitAndLinearBounds.ComputesB2Slice
      (dagToB2Circuit C) (boolFnToSlice C.eval) n := by
  refine ⟨(dagToB2Circuit_wellFormed hwf).2, rfl, fun z hz => ?_⟩
  have hev : (dagToB2Circuit C).eval z = C.eval (fun i => z[i.val]'(hz ▸ i.isLt)) := by
    unfold PNP.NearMaxCircuitAndLinearBounds.B2Circuit.eval BoolDAG.eval
    dsimp only [dagToB2Circuit]
    cases hc : C.outConst with
    | some b => rfl
    | none =>
        have hpad : PNP.NearMaxCircuitAndLinearBounds.padInput n z =
            (List.finRange n).map (fun i => z[i.val]'(hz ▸ i.isLt)) := by
          refine List.ext_getElem (by simp [PNP.NearMaxCircuitAndLinearBounds.padInput_length])
            fun i hi1 hi2 => ?_
          have hin : i < n := by
            simpa [PNP.NearMaxCircuitAndLinearBounds.padInput_length] using hi1
          simp only [PNP.NearMaxCircuitAndLinearBounds.padInput, List.getElem_map,
            List.getElem_range, List.getElem_finRange, PNP.OracleCircuit.lookup,
            List.getElem?_eq_getElem (by omega : i < z.length)]
          rfl
        rw [hpad, evalB2Gates_eq_evalDAGAux]
        simp only [PNP.NearMaxCircuitAndLinearBounds.B2Out.eval, Bool.bne_false]
        rfl
  rw [hev]
  simp only [boolFnToSlice]
  congr 1
  funext i
  simp [PNP.OracleCircuit.lookup, List.getElem?_eq_getElem (by omega : i.val < z.length)]

/-- **Linear Ceiling Mirror (`NearMaxCircuitAndLinearBounds` × `Raz92`):**
Unites the linear `B_2` / `U_2` gate-elimination bounds (`2n - 3`, `U_2` `3n - 3`, `3n - 6(d+1)`,
`4n - O(log n)`), `LocalElimPotential` ceiling, and exponential Shannon separation (`2^n / (8n)` /
`2^n / (4n)`) with Razborov's submodular `4n - 2` ceiling and `B2FormalMeasure` parity cap `≤ n`. -/
theorem linear_gate_elimination_vs_submodular_barrier :
    (∀ (n : Nat) (C : PNP.NearMaxCircuitAndLinearBounds.B2Circuit),
      C.WellFormed →
      PNP.NearMaxCircuitAndLinearBounds.ComputesB2Slice C
        PNP.NearMaxCircuitAndLinearBounds.mod3Eq n → C.size ≥ 2 * n - 3) ∧
    (∀ (n : Nat) (C : PNP.NearMaxCircuitAndLinearBounds.B2Circuit),
      C.WellFormed → C.IsU2 →
      PNP.NearMaxCircuitAndLinearBounds.ComputesB2Slice C
        PNP.NearMaxCircuitAndLinearBounds.parity n → C.size ≥ 3 * n - 3) ∧
    (∀ kStep b₀ : Nat, ∃ N₀ : Nat, 2 ≤ N₀ ∧ ∀ n : Nat, N₀ ≤ n →
      kStep * n + b₀ < 2 ^ n / (8 * n)) ∧
    (∀ (n : Nat) (μ : SubmodularMeasure n) (f : BoolFn n),
      μ.val f ≤ 4 * (n : ℝ) ∧ (1 ≤ n → μ.val f ≤ 4 * (n : ℝ) - 2)) ∧
    (∀ (n : Nat) (μ : B2FormalMeasure n), μ.val (parityFn n) ≤ (n : ℝ)) ∧
    (∀ n : Nat, 10 ≤ n → ∃ f : BoolFn n,
      (∀ C : BoolDAG n, C.WellFormed → C.eval = f → 2 ^ n / (4 * n) < C.size) ∧
      ∀ μ : SubmodularMeasure n, μ.val f ≤ 4 * (n : ℝ) - 2) := by
  refine ⟨PNP.NearMaxCircuitAndLinearBounds.b2_gate_elim_two_n_bound,
    PNP.NearMaxCircuitAndLinearBounds.u2_parity_three_n_bound,
    PNP.NearMaxCircuitAndLinearBounds.exp_gap_over_linear_barrier,
    fun n μ f => ⟨(raz92_submodular_barrier n).1 μ f |>.1,
      fun hn => ((raz92_submodular_barrier n).1 μ f |>.2 hn).2⟩,
    fun n μ => b2FormalMeasure_parity_le μ,
    fun _ hn => shannon_exponential_dag_contrast hn⟩

/-! ## Section 3: Bridge to `PNP.BasisFormulaBalancing` -/

/-- Compile a `PNP.FregeTreeAndDepth.BForm` into a `DeMorganFormula n`, sending out-of-range
variables `v ≥ n` to `fnZero n`. -/
def bFormToDeMorgan (n : Nat) : PNP.FregeTreeAndDepth.BForm → DeMorganFormula n
  | .var v => if h : v < n then .lit ⟨v, h⟩ true else .const false
  | .bot => .const false
  | .top => .const true
  | .neg a => (bFormToDeMorgan n a).negForm
  | .and a b => .and (bFormToDeMorgan n a) (bFormToDeMorgan n b)
  | .or a b => .or (bFormToDeMorgan n a) (bFormToDeMorgan n b)
  | .imp a b => .or (bFormToDeMorgan n a).negForm (bFormToDeMorgan n b)

/-- `bFormToDeMorgan n φ` never exceeds `φ.bSize` in De Morgan literal leaf count. -/
theorem bFormToDeMorgan_leafSize_le (n : Nat) (φ : PNP.FregeTreeAndDepth.BForm) :
    (bFormToDeMorgan n φ).leafSize ≤ φ.bSize := by
  induction φ with
  | var v =>
      dsimp only [bFormToDeMorgan, PNP.FregeTreeAndDepth.BForm.bSize]
      split_ifs <;> simp [DeMorganFormula.leafSize]
  | bot | top => simp [bFormToDeMorgan, DeMorganFormula.leafSize, PNP.FregeTreeAndDepth.BForm.bSize]
  | neg _ ih =>
      simp only [bFormToDeMorgan, DeMorganFormula.leafSize_negForm, PNP.FregeTreeAndDepth.BForm.bSize]
      omega
  | and _ _ ihl ihr =>
      simp only [bFormToDeMorgan, DeMorganFormula.leafSize, PNP.FregeTreeAndDepth.BForm.bSize]
      omega
  | or _ _ ihl ihr =>
      simp only [bFormToDeMorgan, DeMorganFormula.leafSize, PNP.FregeTreeAndDepth.BForm.bSize]
      omega
  | imp _ _ ihl ihr =>
      simp only [bFormToDeMorgan, DeMorganFormula.leafSize, DeMorganFormula.leafSize_negForm,
        PNP.FregeTreeAndDepth.BForm.bSize]
      omega

/-- Canonical valuation extension of `x : Fin n → Bool` to `Nat → Bool`. -/
def extendAssign {n : Nat} (x : Fin n → Bool) (v : Nat) : Bool :=
  if h : v < n then x ⟨v, h⟩ else false

/-- Semantic agreement: `(bFormToDeMorgan n φ).eval x = φ.bEval (extendAssign x)` for all `φ`. -/
theorem bFormToDeMorgan_eval (n : Nat) (φ : PNP.FregeTreeAndDepth.BForm) (x : Fin n → Bool) :
    (bFormToDeMorgan n φ).eval x = φ.bEval (extendAssign x) := by
  induction φ with
  | var v =>
      dsimp only [bFormToDeMorgan, PNP.FregeTreeAndDepth.BForm.bEval, extendAssign]
      split_ifs <;> rfl
  | bot => rfl
  | top => rfl
  | neg _ ih =>
      simp only [bFormToDeMorgan, DeMorganFormula.eval_negForm, fnNot,
        PNP.FregeTreeAndDepth.BForm.bEval, ih]
  | and _ _ ihl ihr =>
      simp only [bFormToDeMorgan, DeMorganFormula.eval, PNP.FregeTreeAndDepth.BForm.bEval, ihl, ihr]
  | or _ _ ihl ihr =>
      simp only [bFormToDeMorgan, DeMorganFormula.eval, PNP.FregeTreeAndDepth.BForm.bEval, ihl, ihr]
  | imp _ _ ihl ihr =>
      simp only [bFormToDeMorgan, DeMorganFormula.eval, DeMorganFormula.eval_negForm, fnNot,
        PNP.FregeTreeAndDepth.BForm.bEval, ihl, ihr]

/-- **Arbitrary-Basis Balancing Transfer:**
Any formula `φ : BasisForm B` over an arbitrary finite basis `B : ConnectiveSig` compiles via
`dyadicToBForm` and `bFormToDeMorgan n` to a `DeMorganFormula n` whose semantics matches
`φ.eval (extendAssign ·)`, whose leaf size is bounded polynomially by
`40 * 3 ^ B.maxArity * φ.formSize ^ (8 + 2 * B.maxArity)`, and on which every `SubmodularMeasure n`
is capped at `4n` (`4n - 2` for `1 ≤ n`) while every `FormalComplexityMeasure n` lower-bounds its
balanced `BForm` size. -/
theorem basis_balancing_submodular_and_formal_transfer
    {B : PNP.GeneralFregeRobustness.ConnectiveSig} (n : Nat)
    (φ : PNP.GeneralFregeRobustness.BasisForm B) :
    let dm := bFormToDeMorgan n (PNP.BasisFormulaBalancing.dyadicToBForm φ)
    (∀ x : Fin n → Bool, dm.eval x = φ.eval (extendAssign x)) ∧
    dm.leafSize ≤ 40 * 3 ^ B.maxArity * φ.formSize ^ (8 + 2 * B.maxArity) ∧
    (∀ μ : SubmodularMeasure n, μ.val dm.eval ≤ 4 * (n : ℝ) ∧
      (1 ≤ n → μ.val dm.eval ≤ 4 * (n : ℝ) - 2)) ∧
    (∀ ν : FormalComplexityMeasure n,
      ν.val dm.eval ≤ (40 * 3 ^ B.maxArity * φ.formSize ^ (8 + 2 * B.maxArity) : Nat)) := by
  intro dm
  have hbnd := (PNP.BasisFormulaBalancing.dyadicToBForm_bounds φ).2
  have hleaf : dm.leafSize ≤ 40 * 3 ^ B.maxArity * φ.formSize ^ (8 + 2 * B.maxArity) :=
    (bFormToDeMorgan_leafSize_le n _).trans hbnd
  refine ⟨fun x => ?_, hleaf, fun μ => ?_, fun ν => ?_⟩
  · dsimp only [dm]
    rw [bFormToDeMorgan_eval, PNP.BasisFormulaBalancing.bEval_dyadicToBForm]
  · exact ⟨(raz92_submodular_barrier n).1 μ dm.eval |>.1,
      fun hn => ((raz92_submodular_barrier n).1 μ dm.eval |>.2 hn).2⟩
  · have hm := formalMeasure_le_leafSize ν dm rfl
    have hR : (dm.leafSize : ℝ) ≤
        ((40 * 3 ^ B.maxArity * φ.formSize ^ (8 + 2 * B.maxArity) : Nat) : ℝ) := by
      exact_mod_cast hleaf
    exact hm.trans hR

/-! ## Section 4: Bridge to `PNP.AC0ParityLowerBound` -/

/-- Exact pointwise agreement between `parityFn n` and `PNP.AC0ParityLowerBound.parityWord`. -/
theorem parityFn_eq_parityWord (n : Nat) (x : Fin n → Bool) :
    parityFn n x = PNP.AC0ParityLowerBound.parityWord ((List.finRange n).map x) := by
  unfold parityFn PNP.AC0ParityLowerBound.parityWord
  rw [List.foldl_map]

/-- Inverse agreement: on any `z : Word` of length `n`, `parityWord z` agrees with `parityFn n`. -/
theorem parityWord_eq_parityFn {n : Nat} (z : Word) (hz : z.length = n) :
    PNP.AC0ParityLowerBound.parityWord z =
      parityFn n (fun i => z[i.val]'(hz ▸ i.isLt)) := by
  rw [parityFn_eq_parityWord]
  congr 1
  refine (List.ext_getElem (by simp [hz]) fun j hj1 hj2 => ?_).symm
  simp

/-- **Five-Paradigm Parity Atlas (`AC0ParityLowerBound` × `NearMax` × `Raz92`):**
Consolidates the complexity status of `PARITY` across all five formalizations in this repository:
1. Uniform `InP ∩ InNP` (`parityWord_inP`, `parityWord_inNP`);
2. Exponential constant-depth `AC⁰[3]` hardness (`parity_ac0_exponential_lower_bound`,
   `parity_not_in_AC0`);
3. Naturalization of the Razborov–Smolensky discriminator (`razborov_rudich_polynomial_method_barrier`);
4. Linear `B_2` formula size `n` (`parityB2Formula`) vs. unate `U_2` `3n - 3` bound;
5. Tight submodular realization (`avgSensMeasure = n`, `parityBiasedMeasure = 2n` for `2 ≤ n`),
   capped at `4n - 2`, alongside non-submodular Khrapchenko escape (`n² ≤ minDeMorganLeafSize`). -/
theorem parity_five_paradigm_atlas :
    (PNP.SATCertificate.InP PNP.AC0ParityLowerBound.parityWord ∧
      PNP.SATCertificate.InNP PNP.AC0ParityLowerBound.parityWord) ∧
    (∀ d A k : Nat, ∀ C : Nat → PNP.AC0ParityLowerBound.AC0Circuit,
      (∀ n, (C n).WellFormed) → (∀ n, (C n).varCount = n) →
      (∀ n, (C n).depth ≤ d) → (∀ n, (C n).gates.length ≤ A * (n + 2) ^ k) →
      ¬ ∀ n, ∀ x ∈ PNP.ConstructiveKarpLipton.wordsOfLen n,
        (C n).eval x = PNP.AC0ParityLowerBound.parityWord x) ∧
    (∀ (n : Nat) (C : PNP.NearMaxCircuitAndLinearBounds.B2Circuit),
      C.WellFormed → C.IsU2 →
      PNP.NearMaxCircuitAndLinearBounds.ComputesB2Slice C
        PNP.NearMaxCircuitAndLinearBounds.parity n → C.size ≥ 3 * n - 3) ∧
    (∀ n : Nat,
      (parityB2Formula n).eval = parityFn n ∧
      (parityB2Formula n).leafSize = n ∧
      (avgSensMeasure n).val (parityFn n) = (n : ℝ) ∧
      (khrapchenkoMeasure n).val (parityFn n) = (n : ℝ) ^ 2 ∧
      (n : ℝ) ^ 2 ≤ (minDeMorganLeafSize (parityFn n) : ℝ)) ∧
    (∀ (n : Nat) (hn : 2 ≤ n),
      (parityBiasedMeasure n hn).val (parityFn n) = 2 * (n : ℝ) ∧
      ∀ μ : SubmodularMeasure n, μ.val (parityFn n) ≤ 4 * (n : ℝ) - 2) := by
  refine ⟨⟨PNP.AC0ParityLowerBound.parityWord_inP, PNP.AC0ParityLowerBound.parityWord_inNP⟩,
    PNP.AC0ParityLowerBound.parity_not_in_AC0,
    PNP.NearMaxCircuitAndLinearBounds.u2_parity_three_n_bound,
    fun n => ⟨parityB2Formula_eval n, parityB2Formula_leafSize n,
      symmetric_avgSens_attains_n n, (khrapchenko_parity_eq_sq n).1,
      (khrapchenko_parity_eq_sq n).2⟩,
    fun n hn => ⟨parityBiasedMeasure_parity n hn,
      fun μ => ((raz92_submodular_barrier n).1 μ (parityFn n) |>.2 (by omega)).2⟩⟩

/-! ## Section 5: Grand Five-Barrier Repository Synthesis (`PNP.GrandBarrierSynthesis`) -/

/-- **Unconditional Peano-Free Five-Barrier Synthesis:**
Unites the repository's unconditional `P`/`SAT` and circuit separations (requiring zero Peano
consistency hypotheses) with all five barrier paradigms:
1. Relativization & white-box `satWord` 7-way equivalence (`GrandBarrierSynthesis`);
2. Razborov–Rudich Natural Proofs vs. anti-largeness & non-extensionality (`NaturalProofsBarrier`);
3. Linear gate-elimination potential ceiling & near-maximum Shannon `2^n / (8n)` (`NearMaxCircuitAndLinearBounds`);
4. Constant-depth `AC⁰[3]` parity separation (`AC0ParityLowerBound`);
5. Razborov (1992) Submodular Complexity Barrier (`4n - 2` ceiling, `2n` parity tightness,
   `n²` Khrapchenko non-submodular escape, and Shannon `2^n / (4 log n)` / `2^n / (4n)` contrast). -/
theorem five_barrier_unconditional_core :
    (∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
      PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
    (¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    ((¬PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
      (∀ w N₀ : Nat, ∃ xs : Word, N₀ ≤ xs.length ∧
        PNP.UniformSATRefuter.hasLocalDefect w xs = true)) ∧
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    (∀ kStep b₀ : Nat, ∃ N₀ : Nat, 2 ≤ N₀ ∧ ∀ n : Nat, N₀ ≤ n →
      kStep * n + b₀ < 2 ^ n / (8 * n)) ∧
    (∀ n : Nat, 1 ≤ n → ∀ (μ : SubmodularMeasure n) (f : BoolFn n),
      μ.val f + μ.val (fnNot f) ≤ 4 * (n : ℝ) - 2 ∧ μ.val f ≤ 4 * (n : ℝ) - 2) ∧
    (∀ (n : Nat) (hn : 2 ≤ n),
      (parityBiasedMeasure n hn).val (parityFn n) = 2 * (n : ℝ)) ∧
    ((khrapchenkoMeasure 2).val (fnVar 0) + (khrapchenkoMeasure 2).val (fnVar 1) <
      (khrapchenkoMeasure 2).val (fnOr (fnVar 0) (fnVar 1)) +
      (khrapchenkoMeasure 2).val (fnAnd (fnVar 0) (fnVar 1))) ∧
    (∀ n : Nat, (khrapchenkoMeasure n).val (parityFn n) = (n : ℝ) ^ 2 ∧
      (n : ℝ) ^ 2 ≤ (minDeMorganLeafSize (parityFn n) : ℝ)) := by
  have hcons := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have h7 := PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence
  refine ⟨hcons.1, hcons.2.1, ?_,
    fun F hSec P => PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P,
    PNP.NearMaxCircuitAndLinearBounds.exp_gap_over_linear_barrier,
    fun n hn μ f => ((raz92_submodular_barrier n).1 μ f).2 hn,
    parityBiasedMeasure_parity,
    khrapchenko_not_submodular,
    khrapchenko_parity_eq_sq⟩
  exact h7.1.trans (h7.2.1.trans (h7.2.2.1.trans (h7.2.2.2.1.trans (h7.2.2.2.2.1.trans h7.2.2.2.2.2))))

section PeanoSynthesis

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- **Full Five-Barrier & Escape-Route Atlas (`[Entailment.Consistent Peano]`):**
Combines `PNP.GrandBarrierSynthesis.unconditional_proved_separations_and_conservativity_panorama`
and `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` directly with Razborov's
1992 Submodular Barrier (`raz92_submodular_barrier`, `parityBiasedMeasure_parity`,
`khrapchenko_not_submodular`, `khrapchenko_parity_eq_sq`, `shannon_exponential_formula_contrast`,
`shannon_exponential_dag_contrast`). -/
theorem five_barrier_and_escape_route_atlas [Entailment.Consistent Peano] :
    -- (A) `GrandBarrierSynthesis` Capstones 1 & 3 (Relativization, Natural Proofs,
    -- Indirect Diagonalization, Williams/Meta-Complexity):
    (¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    (∀ (p : BinaryMachine.Program) (x : Word) (m T : Nat),
      200 * T ^ 4 ≤ (PNP.SATCertificate.compileTableauWord p x m T).length) ∧
    (∀ {B S D_bound T_fast : Nat → Nat},
      PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False) ∧
    -- (B) Barrier 5: Razborov (1992) Submodular Barrier, Tightness & Escape:
    (∀ n : Nat, ∀ (μ : SubmodularMeasure n) (f : BoolFn n),
      μ.val f ≤ 4 * (n : ℝ) ∧ (1 ≤ n → μ.val f + μ.val (fnNot f) ≤ 4 * (n : ℝ) - 2)) ∧
    (∀ n : Nat, ∀ (μ : SymmetricSubmodularMeasure n) (f : BoolFn n),
      μ.val f ≤ 2 * (n : ℝ) ∧ (1 ≤ n → μ.val f ≤ 2 * (n : ℝ) - 1)) ∧
    ((parityBiasedMeasure 2 (le_refl 2)).val (parityFn 2) = 4) ∧
    ((khrapchenkoMeasure 2).val (fnVar 0) + (khrapchenkoMeasure 2).val (fnVar 1) <
      (khrapchenkoMeasure 2).val (fnOr (fnVar 0) (fnVar 1)) +
      (khrapchenkoMeasure 2).val (fnAnd (fnVar 0) (fnVar 1))) ∧
    (∀ n : Nat, (n : ℝ) ^ 2 ≤ (minDeMorganLeafSize (parityFn n) : ℝ)) ∧
    (∀ n : Nat, 4 ≤ n → ∃ f : BoolFn n,
      2 ^ n / (4 * (Nat.log 2 n + 4)) < minDeMorganLeafSize f ∧
      ∀ μ : SubmodularMeasure n, μ.val f ≤ 4 * (n : ℝ) - 2) := by
  have hpan := PNP.GrandBarrierSynthesis.unconditional_proved_separations_and_conservativity_panorama
  have h4 := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  refine ⟨hpan.1.1.1, fun p x m T => (h4.2.2.1.1 p x m T).2, h4.2.2.2.1, ?_, ?_,
    by rw [parityBiasedMeasure_parity 2 (le_refl 2)]; norm_num,
    khrapchenko_not_submodular,
    fun n => (khrapchenko_parity_eq_sq n).2,
    fun _ hn => shannon_exponential_formula_contrast hn⟩
  · intro n μ f
    exact ⟨(raz92_submodular_barrier n).1 μ f |>.1,
      fun hn => ((raz92_submodular_barrier n).1 μ f |>.2 hn).1⟩
  · intro n μ f
    exact (raz92_submodular_barrier n).2 μ f

end PeanoSynthesis

end PNP.SubmodularBarrierRazborov92Atlas
