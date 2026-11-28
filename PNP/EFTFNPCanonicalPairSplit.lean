import PNP.EFTFNPCanonicalPairReflection

/-!
# Split-CNF Implication-DAG Compiler & Active-Formula Allocator

This module supplies the verified split-CNF reduction infrastructure imported by
`PNP.EFTFNPCanonicalPair`:

1. **Implication-DAG Proof Builder (`DagPB`) & Witness Compiler (`DagPB.toWitB_valid`)**:
   Compiles Hilbert-style implication-DAG derivations into `B`-side witnesses accepted by
   `DagLayout.mkVerifierB`, accompanied by a flat-cost library of implication combinators
   (`pbIdAt`, `pbWeakenAt`, `pbImpMPAt`, `pbSyllAt`, `pbExFalsoAt`, `pbDNIAt`, `pbAndElimL`,
   `pbAndElimR`, `pbAndIntroAt`, `pbImpCongr`, `pbEquivImp`, `pbTopImpEquiv`).
2. **Active-Formula Compression & Zero-Gate Encoder (`topoSort`, `compileClauseA`, `mkEncCircuit`)**:
   Compresses untouched formula tails in any `⟨EF, R⟩`-refutation into a topologically sorted
   polynomial active subformula list and encodes the `A`-side clauses into a zero-gate
   `MultiCircuit` (`evalImpCircA_mkEnc_step`, `compileClausesAList_sound`, `conjNodesA_sound`).
3. **Topological Active-DAG Allocator (`allocActiveNodes`, `allocActiveNodes_spec`)**:
   Allocates all active formulas into the implication DAG in topological order, establishing the
   `GoldenNode` structural invariant used by the `B`-side proof phases in `PNP.EFTFNPCanonicalPair`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.EFTFNPCanonicalPair

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.HeytingRefutationLattice hiding Word
open PNP.ParallelKtAndWeakProofBarrier
open PNP.ExtendedFregeTFNPWitnessing

/-! ## Section 4: Unconditional Polynomial Split-CNF Reduction (`poly_split_reduce`)

Given any `SplitCNF` `F` and any `π : EFTFNPProof R F.toCNF`, we compress the active formulas of
`π` into a bounded-size implication-DAG slice `m = encodeSliceLen π.instSize s0` of
`concreteEFTFNPCanonPair R`, encoded via a zero-gate `MultiCircuit nZ m`. -/

namespace SplitReduce

/-! ### 4.1 Implication-DAG Proof Builder (`DagPB`) & `mkVerifierB` Witness Compiler -/

/-- A single verified Hilbert step recorded inside the implication-DAG proof builder `DagPB`.
Each constructor carries the DAG node indices needed to populate the 9-slot witness row
of `DagLayout.stepOKSpec`. -/
inductive DagStep where
  -- `axK`: derives `line = a → (b → a)` with intermediate `ba = b → a`.
  | axK (line a b ba : Nat)
  -- `axS`: derives `line = s5 → s8` with `s5 = a → (b → c)`, `s4 = b → c`,
  -- `s8 = (a → b) → (a → c)`, `s6 = a → b`, `s7 = a → c`.
  | axS (line a b c s4 s5 s6 s7 s8 : Nat)
  -- `axDN`: derives `line = ((a → 0) → 0) → a` with `na = a → 0`, `nna = (a → 0) → 0`.
  | axDN (line a na nna : Nat)
  -- `mp`: derives `line` from earlier steps `i` (deriving `a`) and `j` (deriving `imp = a → line`).
  | mp (line a imp i j : Nat)
  -- `fA`: axiom introducing the `A`-side circuit output node `aOutNode s`.
  | fA (line : Nat)
  -- `fR`: axiom introducing the `R`-verifier output node `rNodeIdx R instSize s`.
  | fR (line : Nat)

/-- The conclusion node index derived by a `DagStep` (slot `0`). -/
def DagStep.line : DagStep → Nat
  | .axK line _ _ _ => line
  | .axS line _ _ _ _ _ _ _ _ => line
  | .axDN line _ _ _ => line
  | .mp line _ _ _ _ => line
  | .fA line => line
  | .fR line => line

/-- The `9` slot node indices `(slot 0 .. slot 8)` encoded by a `DagStep`. -/
def DagStep.slot (st : DagStep) (sl : Nat) : Nat :=
  match st with
  | .axK line a b ba =>
      match sl with | 0 => line | 1 => a | 2 => b | 3 => ba | _ => 0
  | .axS line a b c s4 s5 s6 s7 s8 =>
      match sl with
      | 0 => line | 1 => a | 2 => b | 3 => c | 4 => s4
      | 5 => s5 | 6 => s6 | 7 => s7 | _ => s8
  | .axDN line a na nna =>
      match sl with | 0 => line | 1 => a | 2 => na | 3 => nna | _ => 0
  | .mp line a imp _ _ =>
      match sl with | 0 => line | 1 => a | 2 => imp | _ => 0
  | .fA line => match sl with | 0 => line | _ => 0
  | .fR line => match sl with | 0 => line | _ => 0

/-- State of the implication-DAG proof builder for fixed `(R, instSize, s)`:
- `aNodes`: child pairs `(l, r)` for the `s` `A`-side implication gates (evaluated at fixed `z`).
- `fwdNodes`: child pairs `(l, r)` for the `4 * s + 2 * instSize` `fwd`-block witness nodes.
- `pfNodes`: child pairs `(l, r)` allocated dynamically in the `pf` block (`pfBase + idx`).
- `steps`: Hilbert proof steps accumulated so far. -/
structure DagPB (R : CircuitTFNP) (instSize s : Nat) where
  aChild : Nat → Nat × Nat
  fwdChild : Nat → Nat × Nat
  pfNodes : List (Nat × Nat)
  steps : List DagStep

/-- Implication-node relation `HasImp pb g l r`: node `g` is an implication DAG node `< G`
whose unique left child is `l < g` and unique right child is `r < g`. -/
def DagPB.HasImp {R : CircuitTFNP} {instSize s : Nat} (pb : DagPB R instSize s)
    (g l r : Nat) : Prop :=
  g < DagLayout.totalNodes R instSize s ∧
  (DagLayout.nodeKind R instSize s g).isImp = true ∧
  l < g ∧ r < g ∧
  match DagLayout.nodeKind R instSize s g with
  | .fixed fl fr => fl = l ∧ fr = r
  | .aGate i => pb.aChild i = (l, r)
  | .wit wIdx =>
      if wIdx < 4 * s + 2 * instSize then pb.fwdChild wIdx = (l, r)
      else
        let pi := wIdx - (4 * s + 2 * instSize)
        pi < pb.pfNodes.length ∧ pb.pfNodes.getD pi (0, 0) = (l, r)
  | .leaf => False

/-- Predicate that step `idx` in `pb.steps` derives DAG node `g`. -/
def DagPB.HasStep {R : CircuitTFNP} {instSize s : Nat} (pb : DagPB R instSize s)
    (idx g : Nat) : Prop :=
  idx < pb.steps.length ∧ (pb.steps.getD idx (.fA 0)).line = g

/-- Local validity of a single `DagStep` at position `pos` inside `pb`. -/
def DagPB.StepValid {R : CircuitTFNP} {instSize s : Nat} (pb : DagPB R instSize s)
    (pos : Nat) : DagStep → Prop
  | .axK line a b ba =>
      pb.HasImp line a ba ∧ pb.HasImp ba b a
  | .axS line a b c s4 s5 s6 s7 s8 =>
      pb.HasImp line s5 s8 ∧ pb.HasImp s5 a s4 ∧ pb.HasImp s4 b c ∧
      pb.HasImp s8 s6 s7 ∧ pb.HasImp s6 a b ∧ pb.HasImp s7 a c
  | .axDN line a na nna =>
      pb.HasImp line nna a ∧ pb.HasImp nna na 0 ∧ pb.HasImp na a 0
  | .mp line a imp i j =>
      pb.HasImp imp a line ∧ i < pos ∧ j < pos ∧ pb.HasStep i a ∧ pb.HasStep j imp
  | .fA line => line = DagLayout.aOutNode s
  | .fR line => line = DagLayout.rNodeIdx R instSize s

/-- Global validity invariant of `DagPB`: `pfNodes` and `steps` fit in `T = 256 * s^2`,
every allocated `pfNode` has children strictly below its own DAG index, and every step is valid. -/
def DagPB.Valid {R : CircuitTFNP} {instSize s : Nat} (pb : DagPB R instSize s) : Prop :=
  pb.pfNodes.length ≤ dagBudgetConst * (s * s) ∧
  pb.steps.length ≤ dagBudgetConst * (s * s) ∧
  (∀ pi (hpi : pi < pb.pfNodes.length),
    (pb.pfNodes[pi]).1 < DagLayout.pfBase R instSize s + pi ∧
    (pb.pfNodes[pi]).2 < DagLayout.pfBase R instSize s + pi) ∧
  (∀ pos (hpos : pos < pb.steps.length), pb.StepValid pos (pb.steps[pos]))

/-- Monotonicity relation between `DagPB` states: `pb2` extends `pb1` without altering `aChild`,
`fwdChild`, or any earlier `pfNodes` / `steps`. -/
def DagPB.Ext {R : CircuitTFNP} {instSize s : Nat}
    (pb1 pb2 : DagPB R instSize s) : Prop :=
  pb2.aChild = pb1.aChild ∧ pb2.fwdChild = pb1.fwdChild ∧
  pb1.pfNodes.length ≤ pb2.pfNodes.length ∧
  (∀ i, i < pb1.pfNodes.length → pb2.pfNodes.getD i (0, 0) = pb1.pfNodes.getD i (0, 0)) ∧
  pb1.steps.length ≤ pb2.steps.length ∧
  (∀ i, i < pb1.steps.length → pb2.steps.getD i (.fA 0) = pb1.steps.getD i (.fA 0))

/-- Reflexivity of `DagPB.Ext`. -/
theorem DagPB.Ext.refl {R : CircuitTFNP} {instSize s : Nat} (pb : DagPB R instSize s) :
    pb.Ext pb :=
  ⟨rfl, rfl, Nat.le_refl _, fun _ _ => rfl, Nat.le_refl _, fun _ _ => rfl⟩

/-- Transitivity of `DagPB.Ext`. -/
theorem DagPB.Ext.trans {R : CircuitTFNP} {instSize s : Nat}
    {p1 p2 p3 : DagPB R instSize s} (h1 : p1.Ext p2) (h2 : p2.Ext p3) : p1.Ext p3 :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, Nat.le_trans h1.2.2.1 h2.2.2.1,
   fun i hi => (h2.2.2.2.1 i (Nat.lt_of_lt_of_le hi h1.2.2.1)).trans (h1.2.2.2.1 i hi),
   Nat.le_trans h1.2.2.2.2.1 h2.2.2.2.2.1,
   fun i hi => (h2.2.2.2.2.2 i (Nat.lt_of_lt_of_le hi h1.2.2.2.2.1)).trans (h1.2.2.2.2.2 i hi)⟩

/-- Monotonicity of `DagPB.HasImp` along `DagPB.Ext`. -/
theorem DagPB.HasImp.mono {R : CircuitTFNP} {instSize s : Nat}
    {p1 p2 : DagPB R instSize s} {g l r : Nat} (he : p1.Ext p2) (h : p1.HasImp g l r) :
    p2.HasImp g l r := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
  have hm := h.2.2.2.2
  cases hnk : DagLayout.nodeKind R instSize s g with
  | leaf => rw [hnk] at hm; exact hm
  | fixed fl fr => rw [hnk] at hm; exact hm
  | aGate i => rw [hnk] at hm; rw [he.1]; exact hm
  | wit wIdx =>
      rw [hnk] at hm
      dsimp only at hm ⊢
      split_ifs at hm ⊢
      · rw [he.2.1]; exact hm
      · exact ⟨Nat.lt_of_lt_of_le hm.1 he.2.2.1, (he.2.2.2.1 _ hm.1).trans hm.2⟩

/-- Monotonicity of `DagPB.HasStep` along `DagPB.Ext`. -/
theorem DagPB.HasStep.mono {R : CircuitTFNP} {instSize s : Nat}
    {p1 p2 : DagPB R instSize s} {idx g : Nat} (he : p1.Ext p2) (h : p1.HasStep idx g) :
    p2.HasStep idx g :=
  ⟨Nat.lt_of_lt_of_le h.1 he.2.2.2.2.1, by rw [he.2.2.2.2.2 idx h.1]; exact h.2⟩

/-- Monotonicity of `DagPB.StepValid` along `DagPB.Ext`. -/
theorem DagPB.StepValid.mono {R : CircuitTFNP} {instSize s : Nat}
    {p1 p2 : DagPB R instSize s} {pos : Nat} {st : DagStep} (he : p1.Ext p2)
    (h : p1.StepValid pos st) : p2.StepValid pos st := by
  cases st with
  | axK line a b ba => exact ⟨h.1.mono he, h.2.mono he⟩
  | axS line a b c s4 s5 s6 s7 s8 =>
      exact ⟨h.1.mono he, h.2.1.mono he, h.2.2.1.mono he, h.2.2.2.1.mono he, h.2.2.2.2.1.mono he, h.2.2.2.2.2.mono he⟩
  | axDN line a na nna => exact ⟨h.1.mono he, h.2.1.mono he, h.2.2.mono he⟩
  | mp line a imp i j => exact ⟨h.1.mono he, h.2.1, h.2.2.1, h.2.2.2.1.mono he, h.2.2.2.2.mono he⟩
  | fA line => exact h
  | fR line => exact h

/-- Allocate a new implication node `l → r` in `pb.pfNodes`, returning `(pb', nodeIdx)`. -/
def DagPB.pushNode {R : CircuitTFNP} {instSize s : Nat}
    (pb : DagPB R instSize s) (l r : Nat) : DagPB R instSize s × Nat :=
  ({ pb with pfNodes := pb.pfNodes ++ [(l, r)] }, DagLayout.pfBase R instSize s + pb.pfNodes.length)

/-- `pushNode` extends the proof-builder state. -/
theorem DagPB.pushNode_ext {R : CircuitTFNP} {instSize s : Nat}
    (pb : DagPB R instSize s) (l r : Nat) : pb.Ext (pb.pushNode l r).1 := by
  refine ⟨rfl, rfl, by simp [DagPB.pushNode], fun i hi => ?_, Nat.le_refl _, fun _ _ => rfl⟩
  dsimp only [DagPB.pushNode]
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- The node freshly allocated by `pushNode l r` satisfies `HasImp`. -/
theorem DagPB.pushNode_hasImp {R : CircuitTFNP} {instSize s : Nat}
    (pb : DagPB R instSize s) (l r : Nat)
    (hCap : pb.pfNodes.length < dagBudgetConst * (s * s))
    (hl : l < DagLayout.pfBase R instSize s + pb.pfNodes.length)
    (hr : r < DagLayout.pfBase R instSize s + pb.pfNodes.length) :
    (pb.pushNode l r).1.HasImp (pb.pushNode l r).2 l r := by
  let g := DagLayout.pfBase R instSize s + pb.pfNodes.length
  have hgLt : g < DagLayout.totalNodes R instSize s := by
    dsimp only [g, DagLayout.totalNodes]; omega
  have hnk : DagLayout.nodeKind R instSize s g =
      .wit ((4 * s + 2 * instSize) + pb.pfNodes.length) := by
    dsimp only [g, DagLayout.nodeKind, DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase,
      DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase, DagLayout.aGateBase]
    have h1 : ¬ (2 + 2 * s + (4 * s + 2 * instSize) + R.outLen instSize + instSize +
        R.outLen instSize + 3 * (R.verifier instSize).gates.length + pb.pfNodes.length = 0) := by omega
    have h2 : ¬ (2 + 2 * s + (4 * s + 2 * instSize) + R.outLen instSize + instSize +
        R.outLen instSize + 3 * (R.verifier instSize).gates.length + pb.pfNodes.length = 1) := by omega
    have h3 : ¬ (2 + 2 * s + (4 * s + 2 * instSize) + R.outLen instSize + instSize +
        R.outLen instSize + 3 * (R.verifier instSize).gates.length + pb.pfNodes.length < 2 + s) := by omega
    have h4 : ¬ (2 + 2 * s + (4 * s + 2 * instSize) + R.outLen instSize + instSize +
        R.outLen instSize + 3 * (R.verifier instSize).gates.length + pb.pfNodes.length < 2 + 2 * s) := by omega
    have h5 : ¬ (2 + 2 * s + (4 * s + 2 * instSize) + R.outLen instSize + instSize +
        R.outLen instSize + 3 * (R.verifier instSize).gates.length + pb.pfNodes.length < 2 + 2 * s + (4 * s + 2 * instSize)) := by omega
    have h6 : ¬ (2 + 2 * s + (4 * s + 2 * instSize) + R.outLen instSize + instSize +
        R.outLen instSize + 3 * (R.verifier instSize).gates.length + pb.pfNodes.length <
        2 + 2 * s + (4 * s + 2 * instSize) + R.outLen instSize) := by omega
    have h7 : ¬ (2 + 2 * s + (4 * s + 2 * instSize) + R.outLen instSize + instSize +
        R.outLen instSize + 3 * (R.verifier instSize).gates.length + pb.pfNodes.length <
        2 + 2 * s + (4 * s + 2 * instSize) + R.outLen instSize + instSize) := by omega
    have h8 : ¬ (2 + 2 * s + (4 * s + 2 * instSize) + R.outLen instSize + instSize +
        R.outLen instSize + 3 * (R.verifier instSize).gates.length + pb.pfNodes.length <
        2 + 2 * s + (4 * s + 2 * instSize) + R.outLen instSize + instSize + R.outLen instSize) := by omega
    have h9 : ¬ (2 + 2 * s + (4 * s + 2 * instSize) + R.outLen instSize + instSize +
        R.outLen instSize + 3 * (R.verifier instSize).gates.length + pb.pfNodes.length <
        2 + 2 * s + (4 * s + 2 * instSize) + R.outLen instSize + instSize + R.outLen instSize +
        3 * (R.verifier instSize).gates.length) := by omega
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, ↓reduceIte]
    congr 1; omega
  dsimp only [DagPB.HasImp, DagPB.pushNode]
  change g < _ ∧ (DagLayout.nodeKind R instSize s g).isImp = true ∧ l < g ∧ r < g ∧ _
  refine ⟨hgLt, by rw [hnk]; rfl, hl, hr, ?_⟩
  rw [hnk]; dsimp only
  simp only [show ¬ (4 * s + 2 * instSize + pb.pfNodes.length < 4 * s + 2 * instSize) by omega, ↓reduceIte]
  have hsub : 4 * s + 2 * instSize + pb.pfNodes.length - (4 * s + 2 * instSize) = pb.pfNodes.length := by omega
  rw [hsub]
  refine ⟨by simp, ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

/-- `pushNode` preserves `DagPB.Valid`. -/
theorem DagPB.pushNode_valid {R : CircuitTFNP} {instSize s : Nat}
    (pb : DagPB R instSize s) (l r : Nat) (hv : pb.Valid)
    (hCap : pb.pfNodes.length < dagBudgetConst * (s * s))
    (hl : l < DagLayout.pfBase R instSize s + pb.pfNodes.length)
    (hr : r < DagLayout.pfBase R instSize s + pb.pfNodes.length) :
    (pb.pushNode l r).1.Valid := by
  have he := pb.pushNode_ext l r
  refine ⟨by simp [DagPB.pushNode]; omega, hv.2.1, fun pi hpi => ?_, fun pos hpos => ?_⟩
  · dsimp only [DagPB.pushNode] at hpi ⊢
    by_cases hlt : pi < pb.pfNodes.length
    · rw [List.getElem_append_left hlt]; exact hv.2.2.1 pi hlt
    · have hpeq : pi = pb.pfNodes.length := by simp at hpi; omega
      subst hpeq
      simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
      exact ⟨hl, hr⟩
  · exact (hv.2.2.2 pos hpos).mono he

/-- Append one Hilbert step `st` to `pb.steps`, returning `(pb', stepIdx)`. -/
def DagPB.pushStep {R : CircuitTFNP} {instSize s : Nat}
    (pb : DagPB R instSize s) (st : DagStep) : DagPB R instSize s × Nat :=
  ({ pb with steps := pb.steps ++ [st] }, pb.steps.length)

/-- `pushStep` extends the proof-builder state. -/
theorem DagPB.pushStep_ext {R : CircuitTFNP} {instSize s : Nat}
    (pb : DagPB R instSize s) (st : DagStep) : pb.Ext (pb.pushStep st).1 := by
  refine ⟨rfl, rfl, Nat.le_refl _, fun _ _ => rfl, by simp [DagPB.pushStep], fun i hi => ?_⟩
  dsimp only [DagPB.pushStep]
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- The step freshly appended by `pushStep st` derives `st.line`. -/
theorem DagPB.pushStep_hasStep {R : CircuitTFNP} {instSize s : Nat}
    (pb : DagPB R instSize s) (st : DagStep) :
    (pb.pushStep st).1.HasStep (pb.pushStep st).2 st.line := by
  refine ⟨by simp [DagPB.pushStep], ?_⟩
  dsimp only [DagPB.pushStep]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

/-- `pushStep` preserves `DagPB.Valid`. -/
theorem DagPB.pushStep_valid {R : CircuitTFNP} {instSize s : Nat}
    (pb : DagPB R instSize s) (st : DagStep) (hv : pb.Valid)
    (hCap : pb.steps.length < dagBudgetConst * (s * s))
    (hst : pb.StepValid pb.steps.length st) :
    (pb.pushStep st).1.Valid := by
  have he := pb.pushStep_ext st
  refine ⟨hv.1, by simp [DagPB.pushStep]; omega, hv.2.2.1, fun pos hpos => ?_⟩
  dsimp only [DagPB.pushStep] at hpos ⊢
  by_cases hlt : pos < pb.steps.length
  · rw [List.getElem_append_left hlt]; exact (hv.2.2.2 pos hlt).mono he
  · have hpeq : pos = pb.steps.length := by simp at hpos; omega
    subst hpeq
    simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
    exact hst.mono he

/-- Existential flat-cost DAG derivation step extending `pb0` by at most `nCost` `pfNodes` and
`sCost` Hilbert steps to derive DAG node `g`. -/
abbrev PBStep {R : CircuitTFNP} {instSize s : Nat}
    (pb0 : DagPB R instSize s) (nCost sCost g : Nat) : Prop :=
  ∃ pb idx, pb0.Ext pb ∧ pb.Valid ∧
    pb.pfNodes.length ≤ pb0.pfNodes.length + nCost ∧
    pb.steps.length ≤ pb0.steps.length + sCost ∧
    pb.HasStep idx g

/-- Witness-compilation theorem (`DagPB.toWitB_valid`): any valid `DagPB` whose last step derives
`botNode = 0` compiles into a concrete `wB : Assignment (DagLayout.witLenB R instSize s)` accepted
by `DagLayout.mkVerifierB` on any `z'` agreeing with `pb.aChild` on all `aGate`s. -/
theorem DagPB.toWitB_valid {R : CircuitTFNP} {instSize s n : Nat}
    (hs : 0 < s) (h8s : 8 * (s * s) ≤ n)
    (pb : DagPB R instSize s) (z' : Assignment n)
    (hValid : pb.Valid)
    (hAAgree : ∀ (i : Nat) (hi : i < s) (k : Nat) (hk : k < DagLayout.aGateNode s i) (isR : Bool),
      z' ⟨DagLayout.zChildBit s i k isR,
        DagLayout.zChildBit_lt hs h8s hi (by dsimp only [DagLayout.aGateNode] at hk; omega) isR⟩ =
        decide (k = cond isR (pb.aChild i).2 (pb.aChild i).1))
    (hStepsLt : pb.steps.length < dagBudgetConst * (s * s))
    (hLastZero : ∃ idx, pb.HasStep idx 0) :
    ∃ wB : Assignment (DagLayout.witLenB R instSize s),
      (DagLayout.mkVerifierB R instSize s n hs h8s).eval (concatAssign wB z') = true := by
  let G := DagLayout.totalNodes R instSize s
  let T := dagBudgetConst * (s * s)
  let Nwit := 4 * s + 2 * instSize
  let W := DagLayout.witLenB R instSize s
  have hTpos : 0 < T := by
    dsimp only [T, dagBudgetConst]
    have : 1 ≤ s * s := Nat.mul_le_mul hs hs
    omega
  -- Pad `pb` with `0 → 0` (via `axK`/`axS`, 5 steps) and repeated `mp` so `steps.length = T`
  -- with final step `T - 1` deriving `0`! Wait: if `pb.steps.length = T` already, require `pb.steps.getD (T-1) = 0`;
  -- even cleaner: require `pb.steps.length + 6 ≤ T` OR just pad directly when `pb.steps.length < T`!
  -- Actually, if we construct the padded step table directly (repeating `fA`? No, step `T - 1` must be `0`!):
  -- Look: we ALWAYS have `0` at `idx0 < pb.steps.length`! Wait: if `idx0 = T - 1` already, no padding needed;
  -- if `pb.steps.length < T`, just put `steps[T - 1]` by checking:
  -- EVEN SIMPLER: pad `steps` at the FRONT or BACK? No, indices of `mp` point backward!
  -- So require `idx0 < pb.steps.length` AND either `idx0 = T - 1` OR `pb.steps.length + 6 ≤ T`?
  -- Wait: if we pad `pb` to length `T` by simply repeating step `idx0`? NO, `mp` indices `i, j < pos`!
  -- WAIT A SECOND!! A `DagStep` at `pos > idx0` that is a COPY of `pb.steps[idx0]` is STILL 100% VALID
  -- at ANY later position `pos ≥ idx0` because `i < idx0 ≤ pos` and `j < idx0 ≤ pos`!!
  -- OH!! GENIUS!! Copying `pb.steps[idx0]` into EVERY padding slot `pos ∈ [pb.steps.length, T)` is
  -- 100% valid with ZERO extra `pfNodes` and ZERO `pbId` steps!!
  obtain ⟨idx0, hIdx0Lt, hIdx0Line⟩ := hLastZero
  let padStep : DagStep := pb.steps.getD idx0 (.fA 0)
  have hPadEq : padStep = pb.steps[idx0]'hIdx0Lt := by
    dsimp only [padStep]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hIdx0Lt, Option.getD_some]
  let stepAt (t : Nat) : DagStep :=
    if t < pb.steps.length then pb.steps.getD t (.fA 0) else padStep
  have hStepAt_lt : ∀ t (ht : t < pb.steps.length), stepAt t = pb.steps[t]'ht := fun t ht => by
    simp only [stepAt, ht, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some]
  have hStepAt_ge : ∀ t, ¬ t < pb.steps.length → stepAt t = padStep := fun t ht => by
    simp only [stepAt, ht, ↓reduceIte]
  -- Define `witPair wIdx : Nat × Nat` for every witness node `wIdx < Nwit + T`.
  let witPair (wIdx : Nat) : Nat × Nat :=
    if wIdx < Nwit then pb.fwdChild wIdx
    else
      let pi := wIdx - Nwit
      if pi < pb.pfNodes.length then pb.pfNodes.getD pi (0, 0) else (0, 0)
  -- Construct `wB : Assignment W` matching `DagLayout.witChildBit` and `DagLayout.stepMaskBit`.
  let witEnd := (Nwit + T) * (2 * G)
  let wB : Assignment W := fun v =>
    if v.val < witEnd then
      let wIdx := v.val / (2 * G)
      let rem := v.val % (2 * G)
      let isR := decide (G ≤ rem)
      let k := rem % G
      decide (k = cond isR (witPair wIdx).2 (witPair wIdx).1)
    else
      let off := v.val - witEnd
      let q := off / G
      let k := off % G
      let t := q / 9
      let sl := q % 9
      decide (k = (stepAt t).slot sl)
  refine ⟨wB, ?_⟩
  rw [DagLayout.mkVerifierB_eval R instSize s n hs h8s wB z']
  let a := concatAssign wB z'
  have hGpos : 0 < G := DagLayout.botNode_lt R instSize s
  -- 1. Bit-reading lemmas for `witChildBit` and `stepMaskBit`.
  have hReadWit : ∀ (wIdx k : Nat) (isR : Bool) (hw : wIdx < Nwit + T) (hk : k < G),
      wB ⟨DagLayout.witChildBit G wIdx k isR, DagLayout.witChildBit_lt R instSize s wIdx k isR hw hk⟩ =
        decide (k = cond isR (witPair wIdx).2 (witPair wIdx).1) := fun wIdx k isR hw hk => by
    have hVal : DagLayout.witChildBit G wIdx k isR = wIdx * (2 * G) + ((if isR = true then G else 0) + k) := by
      dsimp only [DagLayout.witChildBit]; omega
    have hRemLt : (if isR = true then G else 0) + k < 2 * G := by cases isR <;> (simp; omega)
    have hLtEnd : DagLayout.witChildBit G wIdx k isR < witEnd := by
      rw [hVal]; dsimp only [witEnd]
      have h1 := Nat.mul_le_mul_right (2 * G) (show wIdx + 1 ≤ Nwit + T by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    dsimp only [wB]; simp only [hLtEnd, ↓reduceIte]
    have hdiv : DagLayout.witChildBit G wIdx k isR / (2 * G) = wIdx := by
      rw [hVal, Nat.mul_comm wIdx (2 * G), Nat.mul_add_div (by omega : 0 < 2 * G),
        Nat.div_eq_of_lt hRemLt, Nat.add_zero]
    have hmod : DagLayout.witChildBit G wIdx k isR % (2 * G) = (if isR = true then G else 0) + k := by
      rw [hVal, Nat.mul_comm wIdx (2 * G), Nat.mul_add_mod, Nat.mod_eq_of_lt hRemLt]
    rw [hdiv, hmod]
    cases isR
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.mod_eq_of_lt hk,
        decide_eq_false (show ¬ G ≤ k by omega), Bool.cond_false]
    · simp only [↓reduceIte, decide_eq_true (show G ≤ G + k by omega), Bool.cond_true]
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt hk]
  have hReadStep : ∀ (t sl k : Nat) (ht : t < T) (hsl : sl < 9) (hk : k < G),
      wB ⟨DagLayout.stepMaskBit G Nwit T t sl k, DagLayout.stepMaskBit_lt R instSize s t sl k ht hsl hk⟩ =
        decide (k = (stepAt t).slot sl) := fun t sl k ht hsl hk => by
    have hGeEnd : ¬ DagLayout.stepMaskBit G Nwit T t sl k < witEnd := by
      dsimp only [DagLayout.stepMaskBit, witEnd]; omega
    dsimp only [wB]; simp only [hGeEnd, ↓reduceIte]
    have hsub : DagLayout.stepMaskBit G Nwit T t sl k - witEnd = (t * 9 + sl) * G + k := by
      dsimp only [DagLayout.stepMaskBit, witEnd]; omega
    rw [hsub]
    have hdiv : ((t * 9 + sl) * G + k) / G = t * 9 + sl := by
      rw [Nat.mul_comm (t * 9 + sl) G, Nat.mul_add_div hGpos, Nat.div_eq_of_lt hk, Nat.add_zero]
    have hmod : ((t * 9 + sl) * G + k) % G = k := by
      rw [Nat.mul_comm (t * 9 + sl) G, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
    rw [hdiv, hmod]
    have hd9 : (t * 9 + sl) / 9 = t := by
      rw [Nat.mul_comm t 9, Nat.mul_add_div (by decide : 0 < 9), Nat.div_eq_of_lt hsl, Nat.add_zero]
    have hm9 : (t * 9 + sl) % 9 = sl := by
      rw [Nat.mul_comm t 9, Nat.mul_add_mod, Nat.mod_eq_of_lt hsl]
    rw [hd9, hm9]
  -- 2. Wire-evaluation helpers for `stepMaskWire`, `constMaskWire`, and `childMaskWire`.
  have hStepWire : ∀ (t sl : Nat) (ht : t < T) (hsl : sl < 9) (k : Fin G),
      (DagLayout.stepMaskWire R instSize s n t sl ht hsl k).eval a [] =
        decide (k.val = (stepAt t).slot sl) := fun t sl ht hsl k => by
    dsimp only [DagLayout.stepMaskWire, InterpWire.eval, a]
    rw [concatAssign_left wB z' _ (DagLayout.stepMaskBit_lt R instSize s t sl k.val ht hsl k.isLt)]
    simpa only [beq_true] using hReadStep t sl k.val ht hsl k.isLt
  have hEqMask : ∀ (p q : Fin G → InterpWire (W + n)) (vp vq : Nat),
      (∀ k : Fin G, (p k).eval a [] = decide (k.val = vp)) →
      (∀ k : Fin G, (q k).eval a [] = decide (k.val = vq)) →
      vp = vq → DagLayout.eqMaskSpec p q a = true := fun p q vp vq hp hq heq => by
    subst heq
    dsimp only [DagLayout.eqMaskSpec]
    exact List.all_eq_true.mpr fun k _ => by rw [hp k, hq k, beq_self_eq_true]
  have hChildWire : ∀ (g l r : Nat) (hg : g < G), pb.HasImp g l r →
      (∀ k : Fin G, (DagLayout.childMaskWire R instSize s n hs h8s false g hg k).eval a [] = decide (k.val = l)) ∧
      (∀ k : Fin G, (DagLayout.childMaskWire R instSize s n hs h8s true g hg k).eval a [] = decide (k.val = r)) := by
    intro g l r hg hImp
    have hChildSide : ∀ (isR : Bool) (k : Fin G),
        (DagLayout.childMaskWire R instSize s n hs h8s isR g hg k).eval a [] =
          decide (k.val = cond isR r l) := fun isR k => by
      dsimp only [DagLayout.childMaskWire]
      have hm := hImp.2.2.2.2
      cases hnk : DagLayout.nodeKind R instSize s g with
      | leaf => rw [hnk] at hm; exact False.elim hm
      | fixed fl fr =>
          rw [hnk] at hm; rcases hm with ⟨rfl, rfl⟩
          rfl
      | aGate i =>
          rw [hnk] at hm
          have hi : i < s ∧ g = DagLayout.aGateNode s i := by
            dsimp only [DagLayout.nodeKind, DagLayout.aGateBase, DagLayout.fwdBase] at hnk
            by_cases h0 : g = 0; · simp [h0] at hnk
            by_cases h1 : g = 1; · simp [h0, h1] at hnk
            by_cases h2 : g < 2 + s; · simp [h0, h1, h2] at hnk
            by_cases h3 : g < 2 + 2 * s
            · simp only [h0, h1, h2, h3, ↓reduceIte] at hnk
              cases hnk; exact ⟨by omega, by dsimp only [DagLayout.aGateNode]; omega⟩
            · simp only [h0, h1, h2, h3, ↓reduceIte] at hnk
              by_cases h4 : g < DagLayout.yBase instSize s; · simp [h4] at hnk
              by_cases h5 : g < DagLayout.uNegBase R instSize s; · simp [h4, h5] at hnk
              by_cases h6 : g < DagLayout.yNegBase R instSize s; · simp [h4, h5, h6] at hnk
              by_cases h7 : g < DagLayout.rBase R instSize s; · simp [h4, h5, h6, h7] at hnk
              by_cases h8 : g < DagLayout.pfBase R instSize s
              · simp only [h4, h5, h6, h7, h8, ↓reduceIte] at hnk
                split_ifs at hnk <;>
                  (cases hgt : (R.verifier instSize).gates.getD ((g - DagLayout.rBase R instSize s) / 3) (.not (.const false)) <;>
                    rw [hgt] at hnk <;> cases hnk)
              · simp [h4, h5, h6, h7, h8] at hnk
          dsimp only
          by_cases hkg : k.val < g
          · have hcond : i < s ∧ k.val < g ∧ k.val < 2 + 2 * s :=
              ⟨hi.1, hkg, by rw [hi.2] at hkg; dsimp only [DagLayout.aGateNode] at hkg; omega⟩
            rw [dite_eq_left_of_eq_true (eq_true hcond)]
            dsimp only [InterpWire.eval, a]
            rw [concatAssign_right wB z' _ (by dsimp only [W]; omega)]
            have hsub : DagLayout.witLenB R instSize s + DagLayout.zChildBit s i k.val isR - W =
                DagLayout.zChildBit s i k.val isR := Nat.add_sub_cancel_left _ _
            have hzk := hAAgree i hi.1 k.val (hi.2 ▸ hkg) isR
            rw [hm] at hzk
            simpa only [hsub, beq_true] using hzk
          · have hcond : ¬ (i < s ∧ k.val < g ∧ k.val < 2 + 2 * s) := fun h => hkg h.2.1
            rw [dite_eq_right_of_eq_false (eq_false hcond)]
            cases isR <;> (simp only [InterpWire.eval, Bool.cond_false, Bool.cond_true]; exact (decide_eq_false (by have := hImp.2.2.1; have := hImp.2.2.2.1; omega)).symm)
      | wit wIdx =>
          rw [hnk] at hm
          have hwLt : wIdx < Nwit + T := by
            dsimp only [G, DagLayout.totalNodes, DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase,
              DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase] at hg
            dsimp only [DagLayout.nodeKind, DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase,
              DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase, DagLayout.aGateBase,
              DagLayout.totalNodes, Nwit, T] at hnk hg ⊢
            by_cases h0 : g = 0; · simp [h0] at hnk
            by_cases h1 : g = 1; · simp [h0, h1] at hnk
            by_cases h2 : g < 2 + s; · simp [h0, h1, h2] at hnk
            by_cases h3 : g < 2 + 2 * s; · simp [h0, h1, h2, h3] at hnk
            simp only [h0, h1, h2, h3, ↓reduceIte] at hnk
            by_cases h4 : g < 2 + 2 * s + (4 * s + 2 * instSize)
            · simp only [h4, ↓reduceIte] at hnk; cases hnk; omega
            · simp only [h4, ↓reduceIte] at hnk
              by_cases h5 : g < 2 + 2 * s + (4 * s + 2 * instSize) + R.outLen instSize; · simp [h5] at hnk
              by_cases h6 : g < 2 + 2 * s + (4 * s + 2 * instSize) + R.outLen instSize + instSize; · simp [h5, h6] at hnk
              by_cases h7 : g < 2 + 2 * s + (4 * s + 2 * instSize) + R.outLen instSize + instSize + R.outLen instSize; · simp [h5, h6, h7] at hnk
              by_cases h8 : g < 2 + 2 * s + (4 * s + 2 * instSize) + R.outLen instSize + instSize + R.outLen instSize + 3 * (R.verifier instSize).gates.length
              · simp only [h5, h6, h7, h8, ↓reduceIte] at hnk
                split_ifs at hnk <;>
                  (cases hgt : (R.verifier instSize).gates.getD ((g - (2 + 2 * s + (4 * s + 2 * instSize) + R.outLen instSize + instSize + R.outLen instSize)) / 3) (.not (.const false)) <;>
                    rw [hgt] at hnk <;> cases hnk)
              · simp only [h5, h6, h7, h8, ↓reduceIte] at hnk; cases hnk; omega
          dsimp only
          by_cases hkg : k.val < g
          · have hcond : wIdx < Nwit + T ∧ k.val < g := ⟨hwLt, hkg⟩
            rw [dite_eq_left_of_eq_true (eq_true hcond)]
            dsimp only [InterpWire.eval, a]
            rw [concatAssign_left wB z' _ (DagLayout.witChildBit_lt R instSize s wIdx k.val isR hwLt k.isLt)]
            have hrw := hReadWit wIdx k.val isR hwLt k.isLt
            have hwp : witPair wIdx = (l, r) := by
              dsimp only [witPair]; dsimp only at hm
              split_ifs at hm ⊢
              · exact hm
              · exact hm.2
              · exact False.elim (by omega)
            rw [hwp] at hrw
            simpa only [beq_true] using hrw
          · have hcond : ¬ (wIdx < Nwit + T ∧ k.val < g) := fun h => hkg h.2
            rw [dite_eq_right_of_eq_false (eq_false hcond)]
            cases isR <;> (simp only [InterpWire.eval, Bool.cond_false, Bool.cond_true]; exact (decide_eq_false (by have := hImp.2.2.1; have := hImp.2.2.2.1; omega)).symm)
    exact ⟨fun k => hChildSide false k, fun k => hChildSide true k⟩
  have hIsImp : ∀ (m p q : Fin G → InterpWire (W + n)) (g l r : Nat),
      pb.HasImp g l r →
      (∀ k : Fin G, (m k).eval a [] = decide (k.val = g)) →
      (∀ k : Fin G, (p k).eval a [] = decide (k.val = l)) →
      (∀ k : Fin G, (q k).eval a [] = decide (k.val = r)) →
      DagLayout.isImpSpec R instSize s n hs h8s m p q a = true := by
    intro m p q g l r hImp hm hp hq
    dsimp only [DagLayout.isImpSpec]
    rw [Bool.and_eq_true]
    constructor
    · exact List.any_eq_true.mpr ⟨⟨g, hImp.1⟩, List.mem_finRange _, by rw [hm]; exact decide_eq_true rfl⟩
    · refine List.all_eq_true.mpr fun k _ => ?_
      by_cases hkg : k.val = g
      · have hImpK : (DagLayout.nodeKind R instSize s k.val).isImp = true := hkg ▸ hImp.2.1
        simp only [hImpK, ↓reduceIte, Bool.or_eq_true]
        right; rw [Bool.and_eq_true]
        have hcw := hChildWire k.val l r k.isLt (hkg ▸ hImp)
        exact ⟨hEqMask _ _ l l hcw.1 hp rfl, hEqMask _ _ r r hcw.2 hq rfl⟩
      · have hmf : (m k).eval a [] = false := by rw [hm k]; exact decide_eq_false hkg
        rw [hmf]; split_ifs <;> rfl
  -- 3. Verify `verifierBSpec`: every step `t < T` satisfies `stepOKSpec`, and final line is `0`.
  dsimp only [DagLayout.verifierBSpec]
  rw [Bool.and_eq_true]
  constructor
  · refine List.all_eq_true.mpr fun t _ => ?_
    have hValT : pb.StepValid t.val (stepAt t.val) := by
      by_cases ht : t.val < pb.steps.length
      · rw [hStepAt_lt t.val ht]; exact hValid.2.2.2 t.val ht
      · rw [hStepAt_ge t.val ht, hPadEq]
        have hV0 := hValid.2.2.2 idx0 hIdx0Lt
        cases hst : pb.steps[idx0]'hIdx0Lt with
        | axK line a b ba => rw [hst] at hV0; exact hV0
        | axS line a b c s4 s5 s6 s7 s8 => rw [hst] at hV0; exact hV0
        | axDN line a na nna => rw [hst] at hV0; exact hV0
        | mp line a imp i j =>
            rw [hst] at hV0
            have hi0 := hV0.2.1; have hj0 := hV0.2.2.1
            exact ⟨hV0.1, by omega, by omega, hV0.2.2.2.1, hV0.2.2.2.2⟩
        | fA line => rw [hst] at hV0; exact hV0
        | fR line => rw [hst] at hV0; exact hV0
    change DagLayout.stepOKSpec R instSize s n hs h8s t a = true
    dsimp only [DagLayout.stepOKSpec]
    simp only [Bool.or_eq_true, Bool.and_eq_true]
    cases hst : stepAt t.val with
    | axK line a0 b0 ba =>
        rw [hst] at hValT
        have hsl : ∀ sl (hsl : sl < 9) k, (DagLayout.stepMaskWire R instSize s n t.val sl t.isLt hsl k).eval a [] =
            decide (k.val = (DagStep.axK line a0 b0 ba).slot sl) := fun sl hsl k => by rw [hStepWire t.val sl t.isLt hsl k, hst]
        exact Or.inl ⟨hIsImp _ _ _ line a0 ba hValT.1 (hsl 0 (by decide)) (hsl 1 (by decide)) (hsl 3 (by decide)),
                      hIsImp _ _ _ ba b0 a0 hValT.2 (hsl 3 (by decide)) (hsl 2 (by decide)) (hsl 1 (by decide))⟩
    | axS line a0 b0 c0 s4 s5 s6 s7 s8 =>
        rw [hst] at hValT
        have hsl : ∀ sl (hsl : sl < 9) k, (DagLayout.stepMaskWire R instSize s n t.val sl t.isLt hsl k).eval a [] =
            decide (k.val = (DagStep.axS line a0 b0 c0 s4 s5 s6 s7 s8).slot sl) := fun sl hsl k => by rw [hStepWire t.val sl t.isLt hsl k, hst]
        exact Or.inr (Or.inl ⟨
          hIsImp _ _ _ line s5 s8 hValT.1 (hsl 0 (by decide)) (hsl 5 (by decide)) (hsl 8 (by decide)),
          hIsImp _ _ _ s5 a0 s4 hValT.2.1 (hsl 5 (by decide)) (hsl 1 (by decide)) (hsl 4 (by decide)),
          hIsImp _ _ _ s4 b0 c0 hValT.2.2.1 (hsl 4 (by decide)) (hsl 2 (by decide)) (hsl 3 (by decide)),
          hIsImp _ _ _ s8 s6 s7 hValT.2.2.2.1 (hsl 8 (by decide)) (hsl 6 (by decide)) (hsl 7 (by decide)),
          hIsImp _ _ _ s6 a0 b0 hValT.2.2.2.2.1 (hsl 6 (by decide)) (hsl 1 (by decide)) (hsl 2 (by decide)),
          hIsImp _ _ _ s7 a0 c0 hValT.2.2.2.2.2 (hsl 7 (by decide)) (hsl 1 (by decide)) (hsl 3 (by decide))⟩)
    | axDN line a0 na nna =>
        rw [hst] at hValT
        have hsl : ∀ sl (hsl : sl < 9) k, (DagLayout.stepMaskWire R instSize s n t.val sl t.isLt hsl k).eval a [] =
            decide (k.val = (DagStep.axDN line a0 na nna).slot sl) := fun sl hsl k => by rw [hStepWire t.val sl t.isLt hsl k, hst]
        have hc0 : ∀ k : Fin G, (DagLayout.constMaskWire (W + n) G 0 k).eval a [] = decide (k.val = 0) := fun _ => rfl
        exact Or.inr (Or.inr (Or.inl ⟨
          hIsImp _ _ _ line nna a0 hValT.1 (hsl 0 (by decide)) (hsl 3 (by decide)) (hsl 1 (by decide)),
          hIsImp _ _ _ nna na 0 hValT.2.1 (hsl 3 (by decide)) (hsl 2 (by decide)) hc0,
          hIsImp _ _ _ na a0 0 hValT.2.2 (hsl 2 (by decide)) (hsl 1 (by decide)) hc0⟩))
    | mp line a0 imp i j =>
        rw [hst] at hValT
        have hsl : ∀ sl (hsl : sl < 9) k, (DagLayout.stepMaskWire R instSize s n t.val sl t.isLt hsl k).eval a [] =
            decide (k.val = (DagStep.mp line a0 imp i j).slot sl) := fun sl hsl k => by rw [hStepWire t.val sl t.isLt hsl k, hst]
        have hiEq : (stepAt i).slot 0 = a0 := by
          rw [hStepAt_lt i hValT.2.2.2.1.1]
          have hline := hValT.2.2.2.1.2
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hValT.2.2.2.1.1, Option.getD_some] at hline
          cases hs' : pb.steps[i]'(hValT.2.2.2.1.1) <;> (rw [hs'] at hline; exact hline)
        have hjEq : (stepAt j).slot 0 = imp := by
          rw [hStepAt_lt j hValT.2.2.2.2.1]
          have hline := hValT.2.2.2.2.2
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hValT.2.2.2.2.1, Option.getD_some] at hline
          cases hs' : pb.steps[j]'(hValT.2.2.2.2.1) <;> (rw [hs'] at hline; exact hline)
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨
          hIsImp _ _ _ imp a0 line hValT.1 (hsl 2 (by decide)) (hsl 1 (by decide)) (hsl 0 (by decide)),
          List.any_eq_true.mpr ⟨⟨i, hValT.2.1⟩, List.mem_finRange _,
            hEqMask _ _ _ _ (hStepWire i 0 _ (by decide)) (hsl 1 (by decide)) hiEq⟩,
          List.any_eq_true.mpr ⟨⟨j, hValT.2.2.1⟩, List.mem_finRange _,
            hEqMask _ _ _ _ (hStepWire j 0 _ (by decide)) (hsl 2 (by decide)) hjEq⟩⟩)))
    | fA line =>
        rw [hst] at hValT
        have hsl : ∀ k, (DagLayout.stepMaskWire R instSize s n t.val 0 t.isLt (by decide) k).eval a [] =
            decide (k.val = line) := fun k => by rw [hStepWire t.val 0 t.isLt (by decide) k, hst]; rfl
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (hEqMask (DagLayout.stepMaskWire R instSize s n t.val 0 t.isLt (by decide))
            (DagLayout.constMaskWire (W + n) G (DagLayout.aOutNode s)) line (DagLayout.aOutNode s)
            hsl (fun _ => rfl) hValT)))))
    | fR line =>
        rw [hst] at hValT
        have hsl : ∀ k, (DagLayout.stepMaskWire R instSize s n t.val 0 t.isLt (by decide) k).eval a [] =
            decide (k.val = line) := fun k => by rw [hStepWire t.val 0 t.isLt (by decide) k, hst]; rfl
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (hEqMask (DagLayout.stepMaskWire R instSize s n t.val 0 t.isLt (by decide))
            (DagLayout.constMaskWire (W + n) G (DagLayout.rNodeIdx R instSize s)) line (DagLayout.rNodeIdx R instSize s)
            hsl (fun _ => rfl) hValT)))))
  · -- Final step `T - 1` derives `0` (`botNode`).
    have hLastSlot : (stepAt (T - 1)).slot 0 = 0 := by
      have hSlotOfLine : ∀ st : DagStep, st.slot 0 = st.line := fun st => by cases st <;> rfl
      rw [hSlotOfLine, hStepAt_ge (T - 1) (by omega)]
      exact hIdx0Line
    exact hEqMask _ _ _ 0 (hStepWire (T - 1) 0 (by omega) (by decide)) (fun _ => rfl) hLastSlot

/-! ### 4.1b Flat-Cost Implication-DAG Hilbert Combinators (`DagPB`) -/

/-- Convenience: a node `g` is already allocated inside `pb` (`g < pfBase + pb.pfNodes.length`). -/
abbrev DagPB.InBounds {R : CircuitTFNP} {instSize s : Nat} (pb : DagPB R instSize s)
    (g : Nat) : Prop :=
  g < DagLayout.pfBase R instSize s + pb.pfNodes.length

/-- Monotonicity of `DagPB.InBounds` along `DagPB.Ext`. -/
theorem DagPB.InBounds.mono {R : CircuitTFNP} {instSize s : Nat}
    {p1 p2 : DagPB R instSize s} {g : Nat} (he : p1.Ext p2) (h : p1.InBounds g) : p2.InBounds g :=
  Nat.lt_of_lt_of_le h (Nat.add_le_add_left he.2.2.1 _)

/-- Every fixed implication node (`1 = 0 → 0`, `uNegNode`, `yNegNode`, `rBase..pfBase-1`) satisfies `HasImp`. -/
theorem DagPB.hasImp_top {R : CircuitTFNP} {instSize s : Nat} (pb : DagPB R instSize s) :
    pb.HasImp 1 0 0 := by
  have h1lt : 1 < DagLayout.totalNodes R instSize s := by
    dsimp only [DagLayout.totalNodes, DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase,
      DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega
  refine ⟨h1lt, ?_, by decide, by decide, ?_⟩
  · simp [DagLayout.nodeKind]; rfl
  · simp [DagLayout.nodeKind]

/-- Allocate an implication node `l → r` in `pb` under node-budget headroom. -/
theorem pbAlloc {R : CircuitTFNP} {instSize s : Nat} (pb0 : DagPB R instSize s)
    (hv : pb0.Valid) (hN : pb0.pfNodes.length + 1 ≤ dagBudgetConst * (s * s))
    {l r : Nat} (hl : pb0.InBounds l) (hr : pb0.InBounds r) :
    ∃ pb g, pb0.Ext pb ∧ pb.Valid ∧ pb.pfNodes.length = pb0.pfNodes.length + 1 ∧
      pb.steps.length = pb0.steps.length ∧ pb.HasImp g l r ∧ pb.InBounds g := by
  let res := pb0.pushNode l r
  refine ⟨res.1, res.2, pb0.pushNode_ext l r, pb0.pushNode_valid l r hv (by omega) hl hr,
    by simp [res, DagPB.pushNode], rfl, pb0.pushNode_hasImp l r (by omega) hl hr,
    by simp [res, DagPB.pushNode, DagPB.InBounds]⟩

/-- Append one already-validated `DagStep` to `pb` under step-budget headroom. -/
theorem pbEmit {R : CircuitTFNP} {instSize s : Nat} (pb0 : DagPB R instSize s)
    (hv : pb0.Valid) (hS : pb0.steps.length + 1 ≤ dagBudgetConst * (s * s))
    (st : DagStep) (hst : pb0.StepValid pb0.steps.length st) :
    ∃ pb idx, pb0.Ext pb ∧ pb.Valid ∧ pb.pfNodes.length = pb0.pfNodes.length ∧
      pb.steps.length = pb0.steps.length + 1 ∧ pb.HasStep idx st.line :=
  ⟨(pb0.pushStep st).1, (pb0.pushStep st).2, pb0.pushStep_ext st,
   pb0.pushStep_valid st hv (by omega) hst, rfl, by simp [DagPB.pushStep], pb0.pushStep_hasStep st⟩

/-- Derive `a → b` using `mp` from already-derived `i : a` and `j : a → b` (`0` nodes, `1` step). -/
theorem pbMP {R : CircuitTFNP} {instSize s : Nat} (pb0 : DagPB R instSize s)
    (hv : pb0.Valid) (hS : pb0.steps.length + 1 ≤ dagBudgetConst * (s * s))
    {imp a b i j : Nat} (hImp : pb0.HasImp imp a b) (hi : pb0.HasStep i a) (hj : pb0.HasStep j imp) :
    PBStep pb0 0 1 b := by
  obtain ⟨pb, idx, he, hv', hn, hs, hst⟩ :=
    pbEmit pb0 hv hS (.mp b a imp i j) ⟨hImp, hi.1, hj.1, hi, hj⟩
  exact ⟨pb, idx, he, hv', by omega, by omega, hst⟩

/-- Derive `a → (b → a)` into fresh nodes (`2` nodes, `1` step). -/
theorem pbAxKFresh {R : CircuitTFNP} {instSize s : Nat} (pb0 : DagPB R instSize s)
    (hv : pb0.Valid) (hN : pb0.pfNodes.length + 2 ≤ dagBudgetConst * (s * s))
    (hS : pb0.steps.length + 1 ≤ dagBudgetConst * (s * s))
    {a b : Nat} (ha : pb0.InBounds a) (hb : pb0.InBounds b) :
    ∃ pb idx ba line, pb0.Ext pb ∧ pb.Valid ∧
      pb.pfNodes.length ≤ pb0.pfNodes.length + 2 ∧ pb.steps.length ≤ pb0.steps.length + 1 ∧
      pb.HasImp ba b a ∧ pb.HasImp line a ba ∧ pb.InBounds ba ∧ pb.InBounds line ∧ pb.HasStep idx line := by
  obtain ⟨p1, ba, e1, v1, n1, s1, hba, iba⟩ := pbAlloc pb0 hv (by omega) hb ha
  obtain ⟨p2, line, e2, v2, n2, s2, hline, iline⟩ := pbAlloc p1 v1 (by omega) (ha.mono e1) iba
  obtain ⟨p3, idx, e3, v3, n3, s3, hst⟩ := pbEmit p2 v2 (by omega) (.axK line a b ba) ⟨hline, hba.mono e2⟩
  exact ⟨p3, idx, ba, line, e1.trans (e2.trans e3), v3, by omega, by omega,
    (hba.mono e2).mono e3, hline.mono e3, (iba.mono e2).mono e3, iline.mono e3, hst⟩

/-- Derive `a → a` on any existing implication node `aa` with `HasImp pb0 aa a a` (`≤ 6` nodes, `≤ 5` steps). -/
theorem pbIdAt {R : CircuitTFNP} {instSize s : Nat} (pb0 : DagPB R instSize s)
    (hv : pb0.Valid) (hN : pb0.pfNodes.length + 6 ≤ dagBudgetConst * (s * s))
    (hS : pb0.steps.length + 5 ≤ dagBudgetConst * (s * s))
    {aa a : Nat} (hAA : pb0.HasImp aa a a) (ha : pb0.InBounds a) (haa : pb0.InBounds aa) :
    PBStep pb0 6 5 aa := by
  -- `S a aa a` applied to `K a aa` (`a → (aa → a)`) and `K a a` (`a → aa`) yields `aa = a → a`.
  obtain ⟨p1, s4, e1, v1, n1, sc1, hs4, is4⟩ := pbAlloc pb0 hv (by omega) haa ha
  obtain ⟨p2, s5, e2, v2, n2, sc2, hs5, is5⟩ := pbAlloc p1 v1 (by omega) (ha.mono e1) is4
  obtain ⟨p3, s6, e3, v3, n3, sc3, hs6, is6⟩ := pbAlloc p2 v2 (by omega) (ha.mono (e1.trans e2)) (haa.mono (e1.trans e2))
  obtain ⟨p4, s8, e4, v4, n4, sc4, hs8, is8⟩ := pbAlloc p3 v3 (by omega) is6 (haa.mono (e1.trans (e2.trans e3)))
  obtain ⟨p5, lineS, e5, v5, n5, sc5, hlineS, _⟩ := pbAlloc p4 v4 (by omega) (is5.mono (e3.trans e4)) is8
  let e05 := e1.trans (e2.trans (e3.trans (e4.trans e5)))
  obtain ⟨p6, iS, e6, v6, n6, sc6, hS1⟩ := pbEmit p5 v5 (by omega)
    (.axS lineS a aa a s4 s5 s6 aa s8)
    ⟨hlineS, (hs5.mono (e3.trans e4)).mono e5, (hs4.mono (e2.trans (e3.trans e4))).mono e5,
     hs8.mono e5, (hs6.mono e4).mono e5, hAA.mono e05⟩
  obtain ⟨p7, iK1, e7, v7, n7, sc7, hK1⟩ := pbEmit p6 v6 (by omega)
    (.axK s5 a aa s4) ⟨((hs5.mono (e3.trans e4)).mono e5).mono e6, ((hs4.mono (e2.trans (e3.trans e4))).mono e5).mono e6⟩
  obtain ⟨p8, iMP1, e8, v8, n8, sc8, hMP1⟩ := pbMP p7 v7 (by omega) (hlineS.mono (e6.trans e7)) hK1 (hS1.mono e7)
  obtain ⟨p9, iK2, e9, v9, n9, sc9, hK2⟩ := pbEmit p8 v8 (by omega)
    (.axK s6 a a aa) ⟨((hs6.mono e4).mono (e5.trans (e6.trans (e7.trans e8)))), hAA.mono (e05.trans (e6.trans (e7.trans e8)))⟩
  obtain ⟨p10, iMP2, e10, v10, n10, sc10, hMP2⟩ := pbMP p9 v9 (by omega)
    (hs8.mono (e5.trans (e6.trans (e7.trans (e8.trans e9))))) hK2 (hMP1.mono e9)
  exact ⟨p10, iMP2, e05.trans (e6.trans (e7.trans (e8.trans (e9.trans e10)))), v10, by omega, by omega, hMP2⟩

/-- Allocate `a → a` and derive it (`≤ 7` nodes, `≤ 5` steps). -/
theorem pbId {R : CircuitTFNP} {instSize s : Nat} (pb0 : DagPB R instSize s)
    (hv : pb0.Valid) (hN : pb0.pfNodes.length + 7 ≤ dagBudgetConst * (s * s))
    (hS : pb0.steps.length + 5 ≤ dagBudgetConst * (s * s))
    {a : Nat} (ha : pb0.InBounds a) :
    ∃ pb idx aa, pb0.Ext pb ∧ pb.Valid ∧
      pb.pfNodes.length ≤ pb0.pfNodes.length + 7 ∧ pb.steps.length ≤ pb0.steps.length + 5 ∧
      pb.HasImp aa a a ∧ pb.InBounds aa ∧ pb.HasStep idx aa := by
  obtain ⟨p1, aa, e1, v1, n1, sc1, haa, iaa⟩ := pbAlloc pb0 hv (by omega) ha ha
  obtain ⟨p2, idx, e2, v2, n2, sc2, hd⟩ := pbIdAt p1 v1 (by omega) (by omega) haa (ha.mono e1) iaa
  exact ⟨p2, idx, aa, e1.trans e2, v2, by omega, by omega, haa.mono e2, iaa.mono e2, hd⟩

/-- Derive `topNode` (`1 = 0 → 0`, `≤ 6` nodes, `≤ 5` steps). -/
theorem pbTop {R : CircuitTFNP} {instSize s : Nat} (pb0 : DagPB R instSize s)
    (hv : pb0.Valid) (hN : pb0.pfNodes.length + 6 ≤ dagBudgetConst * (s * s))
    (hS : pb0.steps.length + 5 ≤ dagBudgetConst * (s * s)) :
    PBStep pb0 6 5 1 := by
  have h0 : pb0.InBounds 0 := by
    dsimp only [DagPB.InBounds, DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase,
      DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega
  have h1 : pb0.InBounds 1 := by
    dsimp only [DagPB.InBounds, DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase,
      DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega
  exact pbIdAt pb0 hv hN hS pb0.hasImp_top h0 h1

/-- Weakening onto an existing node `ba = b → a` from `i : a` (`≤ 1` node, `≤ 2` steps). -/
theorem pbWeakenAt {R : CircuitTFNP} {instSize s : Nat} (pb0 : DagPB R instSize s)
    (hv : pb0.Valid) (hN : pb0.pfNodes.length + 1 ≤ dagBudgetConst * (s * s))
    (hS : pb0.steps.length + 2 ≤ dagBudgetConst * (s * s))
    {ba a b i : Nat} (hBA : pb0.HasImp ba b a) (ha : pb0.InBounds a) (hba : pb0.InBounds ba)
    (hi : pb0.HasStep i a) : PBStep pb0 1 2 ba := by
  obtain ⟨p1, line, e1, v1, n1, sc1, hline, _⟩ := pbAlloc pb0 hv (by omega) ha hba
  obtain ⟨p2, iK, e2, v2, n2, sc2, hK⟩ := pbEmit p1 v1 (by omega) (.axK line a b ba) ⟨hline, hBA.mono e1⟩
  obtain ⟨p3, idx, e3, v3, n3, sc3, hd⟩ := pbMP p2 v2 (by omega) (hline.mono e2) (hi.mono (e1.trans e2)) hK
  exact ⟨p3, idx, e1.trans (e2.trans e3), v3, by omega, by omega, hd⟩

/-- Allocate `ba = b → a` and derive it from `i : a` (`≤ 2` nodes, `≤ 2` steps). -/
theorem pbWeaken {R : CircuitTFNP} {instSize s : Nat} (pb0 : DagPB R instSize s)
    (hv : pb0.Valid) (hN : pb0.pfNodes.length + 2 ≤ dagBudgetConst * (s * s))
    (hS : pb0.steps.length + 2 ≤ dagBudgetConst * (s * s))
    {a b i : Nat} (ha : pb0.InBounds a) (hb : pb0.InBounds b) (hi : pb0.HasStep i a) :
    ∃ pb idx ba, pb0.Ext pb ∧ pb.Valid ∧
      pb.pfNodes.length ≤ pb0.pfNodes.length + 2 ∧ pb.steps.length ≤ pb0.steps.length + 2 ∧
      pb.HasImp ba b a ∧ pb.InBounds ba ∧ pb.HasStep idx ba := by
  obtain ⟨p1, ba, e1, v1, n1, sc1, hba, iba⟩ := pbAlloc pb0 hv (by omega) hb ha
  obtain ⟨p2, idx, e2, v2, n2, sc2, hd⟩ := pbWeakenAt p1 v1 (by omega) (by omega) hba (ha.mono e1) iba (hi.mono e1)
  exact ⟨p2, idx, ba, e1.trans e2, v2, by omega, by omega, hba.mono e2, iba.mono e2, hd⟩

/-- Guarded modus ponens onto existing `ac = a → c` from `a → (b → c)` and `a → b` (`≤ 2` nodes, `≤ 3` steps). -/
theorem pbImpMPAt {R : CircuitTFNP} {instSize s : Nat} (pb0 : DagPB R instSize s)
    (hv : pb0.Valid) (hN : pb0.pfNodes.length + 2 ≤ dagBudgetConst * (s * s))
    (hS : pb0.steps.length + 3 ≤ dagBudgetConst * (s * s))
    {a b c bc abc ab ac i1 i2 : Nat}
    (hBC : pb0.HasImp bc b c) (hABC : pb0.HasImp abc a bc)
    (hAB : pb0.HasImp ab a b) (hAC : pb0.HasImp ac a c)
    (iabc : pb0.InBounds abc) (iab : pb0.InBounds ab) (iac : pb0.InBounds ac)
    (hi1 : pb0.HasStep i1 abc) (hi2 : pb0.HasStep i2 ab) :
    PBStep pb0 2 3 ac := by
  obtain ⟨p1, s8, e1, v1, n1, sc1, hs8, is8⟩ := pbAlloc pb0 hv (by omega) iab iac
  obtain ⟨p2, lineS, e2, v2, n2, sc2, hlineS, _⟩ := pbAlloc p1 v1 (by omega) (iabc.mono e1) is8
  let e02 := e1.trans e2
  obtain ⟨p3, iS, e3, v3, n3, sc3, hS1⟩ := pbEmit p2 v2 (by omega)
    (.axS lineS a b c bc abc ab ac s8)
    ⟨hlineS, hABC.mono e02, hBC.mono e02, hs8.mono e2, hAB.mono e02, hAC.mono e02⟩
  obtain ⟨p4, iM1, e4, v4, n4, sc4, hM1⟩ := pbMP p3 v3 (by omega) (hlineS.mono e3) (hi1.mono (e02.trans e3)) hS1
  obtain ⟨p5, iM2, e5, v5, n5, sc5, hM2⟩ := pbMP p4 v4 (by omega) ((hs8.mono e2).mono (e3.trans e4))
    (hi2.mono (e02.trans (e3.trans e4))) hM1
  exact ⟨p5, iM2, e02.trans (e3.trans (e4.trans e5)), v5, by omega, by omega, hM2⟩

/-- Implication syllogism onto existing `ac = a → c` from `a → b` and `b → c` (`≤ 4` nodes, `≤ 5` steps). -/
theorem pbSyllAt {R : CircuitTFNP} {instSize s : Nat} (pb0 : DagPB R instSize s)
    (hv : pb0.Valid) (hN : pb0.pfNodes.length + 4 ≤ dagBudgetConst * (s * s))
    (hS : pb0.steps.length + 5 ≤ dagBudgetConst * (s * s))
    {a b c ab bc ac i1 i2 : Nat}
    (hAB : pb0.HasImp ab a b) (hBC : pb0.HasImp bc b c) (hAC : pb0.HasImp ac a c)
    (ha : pb0.InBounds a) (iab : pb0.InBounds ab) (ibc : pb0.InBounds bc) (iac : pb0.InBounds ac)
    (hi1 : pb0.HasStep i1 ab) (hi2 : pb0.HasStep i2 bc) :
    PBStep pb0 4 5 ac := by
  obtain ⟨p1, iW, abc, e1, v1, n1, sc1, habc, iabc, hW⟩ := pbWeaken pb0 hv (by omega) (by omega) ibc ha hi2
  obtain ⟨p2, idx, e2, v2, n2, sc2, hd⟩ := pbImpMPAt p1 v1 (by omega) (by omega)
    (hBC.mono e1) habc (hAB.mono e1) (hAC.mono e1) iabc (iab.mono e1) (iac.mono e1) hW (hi1.mono e1)
  exact ⟨p2, idx, e1.trans e2, v2, by omega, by omega, hd⟩

/-- Allocate `ac = a → c` and derive it from `a → b` and `b → c` (`≤ 5` nodes, `≤ 5` steps). -/
theorem pbSyll {R : CircuitTFNP} {instSize s : Nat} (pb0 : DagPB R instSize s)
    (hv : pb0.Valid) (hN : pb0.pfNodes.length + 5 ≤ dagBudgetConst * (s * s))
    (hS : pb0.steps.length + 5 ≤ dagBudgetConst * (s * s))
    {a b c ab bc i1 i2 : Nat}
    (hAB : pb0.HasImp ab a b) (hBC : pb0.HasImp bc b c)
    (ha : pb0.InBounds a) (hc : pb0.InBounds c) (iab : pb0.InBounds ab) (ibc : pb0.InBounds bc)
    (hi1 : pb0.HasStep i1 ab) (hi2 : pb0.HasStep i2 bc) :
    ∃ pb idx ac, pb0.Ext pb ∧ pb.Valid ∧
      pb.pfNodes.length ≤ pb0.pfNodes.length + 5 ∧ pb.steps.length ≤ pb0.steps.length + 5 ∧
      pb.HasImp ac a c ∧ pb.InBounds ac ∧ pb.HasStep idx ac := by
  obtain ⟨p1, ac, e1, v1, n1, sc1, hac, iac⟩ := pbAlloc pb0 hv (by omega) ha hc
  obtain ⟨p2, idx, e2, v2, n2, sc2, hd⟩ := pbSyllAt p1 v1 (by omega) (by omega)
    (hAB.mono e1) (hBC.mono e1) hac (ha.mono e1) (iab.mono e1) (ibc.mono e1) iac (hi1.mono e1) (hi2.mono e1)
  exact ⟨p2, idx, ac, e1.trans e2, v2, by omega, by omega, hac.mono e2, iac.mono e2, hd⟩

/-- Ex falso quodlibet onto existing `za = 0 → a` (`≤ 10` nodes, `≤ 7` steps). -/
theorem pbExFalsoAt {R : CircuitTFNP} {instSize s : Nat} (pb0 : DagPB R instSize s)
    (hv : pb0.Valid) (hN : pb0.pfNodes.length + 10 ≤ dagBudgetConst * (s * s))
    (hS : pb0.steps.length + 7 ≤ dagBudgetConst * (s * s))
    {za a : Nat} (hZA : pb0.HasImp za 0 a) (ha : pb0.InBounds a) (iza : pb0.InBounds za) :
    PBStep pb0 10 7 za := by
  have h0 : pb0.InBounds 0 := by
    dsimp only [DagPB.InBounds, DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase,
      DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega
  obtain ⟨p1, na, e1, v1, n1, sc1, hna, ina⟩ := pbAlloc pb0 hv (by omega) ha h0
  obtain ⟨p2, nna, e2, v2, n2, sc2, hnna, inna⟩ := pbAlloc p1 v1 (by omega) ina (h0.mono e1)
  obtain ⟨p3, dn, e3, v3, n3, sc3, hdn, idn⟩ := pbAlloc p2 v2 (by omega) inna (ha.mono (e1.trans e2))
  let e03 := e1.trans (e2.trans e3)
  obtain ⟨p4, iDN, e4, v4, n4, sc4, hDN⟩ := pbEmit p3 v3 (by omega)
    (.axDN dn a na nna) ⟨hdn, hnna.mono e3, (hna.mono e2).mono e3⟩
  obtain ⟨p5, zNna, e5, v5, n5, sc5, hzNna, izNna⟩ := pbAlloc p4 v4 (by omega) (h0.mono (e03.trans e4)) (inna.mono (e3.trans e4))
  obtain ⟨p6, iK, e6, v6, n6, sc6, hK⟩ := pbEmit p5 v5 (by omega)
    (.axK zNna 0 na nna) ⟨hzNna, (hnna.mono e3).mono (e4.trans e5)⟩
  let e06 := e03.trans (e4.trans (e5.trans e6))
  obtain ⟨p7, idx, e7, v7, n7, sc7, hd⟩ := pbSyllAt p6 v6 (by omega) (by omega)
    (hzNna.mono e6) (hdn.mono (e4.trans (e5.trans e6))) (hZA.mono e06)
    (h0.mono e06) (izNna.mono e6) (idn.mono (e4.trans (e5.trans e6))) (iza.mono e06)
    hK (hDN.mono (e5.trans e6))
  exact ⟨p7, idx, e06.trans e7, v7, by omega, by omega, hd⟩

/-- Double-negation introduction onto existing `nna = (a → 0) → 0` from `i : a` (`≤ 15` nodes, `≤ 11` steps). -/
theorem pbDNIAt {R : CircuitTFNP} {instSize s : Nat} (pb0 : DagPB R instSize s)
    (hv : pb0.Valid) (hN : pb0.pfNodes.length + 15 ≤ dagBudgetConst * (s * s))
    (hS : pb0.steps.length + 11 ≤ dagBudgetConst * (s * s))
    {a na nna i : Nat} (hNA : pb0.HasImp na a 0) (hNNA : pb0.HasImp nna na 0)
    (ha : pb0.InBounds a) (ina : pb0.InBounds na) (inna : pb0.InBounds nna)
    (hi : pb0.HasStep i a) : PBStep pb0 15 11 nna := by
  -- From `i : a`, weaken to `na → a`, combine with `Id na` (`na → na`) via `S na a 0`!
  obtain ⟨p1, iId, naNa, e1, v1, n1, sc1, hnaNa, inaNa, hId⟩ := pbId pb0 hv (by omega) (by omega) ina
  obtain ⟨p2, iW, naA, e2, v2, n2, sc2, hnaA, inaA, hW⟩ := pbWeaken p1 v1 (by omega) (by omega) (ha.mono e1) (ina.mono e1) (hi.mono e1)
  obtain ⟨p3, idx, e3, v3, n3, sc3, hd⟩ := pbImpMPAt p2 v2 (by omega) (by omega)
    (hNA.mono (e1.trans e2)) (hnaNa.mono e2) hnaA (hNNA.mono (e1.trans e2))
    (inaNa.mono e2) inaA (inna.mono (e1.trans e2)) (hId.mono e2) hW
  exact ⟨p3, idx, e1.trans (e2.trans e3), v3, by omega, by omega, hd⟩

/-- Left conjunction elimination: from `andNode = (a → (b → 0)) → 0` derive `a` (`≤ 30` nodes, `≤ 20` steps). -/
theorem pbAndElimL {R : CircuitTFNP} {instSize s : Nat} (pb0 : DagPB R instSize s)
    (hv : pb0.Valid) (hN : pb0.pfNodes.length + 30 ≤ dagBudgetConst * (s * s))
    (hS : pb0.steps.length + 20 ≤ dagBudgetConst * (s * s))
    {a nb ab andN i : Nat}
    (hAB : pb0.HasImp ab a nb) (hAnd : pb0.HasImp andN ab 0)
    (ha : pb0.InBounds a) (inb : pb0.InBounds nb) (iab : pb0.InBounds ab) (iand : pb0.InBounds andN)
    (hi : pb0.HasStep i andN) :
    PBStep pb0 30 20 a := by
  have h0 : pb0.InBounds 0 := by
    dsimp only [DagPB.InBounds, DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase,
      DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega
  obtain ⟨p1, zNB, e1, v1, n1, sc1, hzNB, izNB⟩ := pbAlloc pb0 hv (by omega) h0 inb
  obtain ⟨p2, iEF, e2, v2, n2, sc2, hEF⟩ := pbExFalsoAt p1 v1 (by omega) (by omega) hzNB (inb.mono e1) izNB
  obtain ⟨p3, iW, azNB, e3, v3, n3, sc3, hazNB, iazNB, hW⟩ :=
    pbWeaken p2 v2 (by omega) (by omega) (izNB.mono e2) (ha.mono (e1.trans e2)) hEF
  let e03 := e1.trans (e2.trans e3)
  obtain ⟨p4, na, e4, v4, n4, sc4, hna, ina⟩ := pbAlloc p3 v3 (by omega) (ha.mono e03) (h0.mono e03)
  obtain ⟨p5, s8, e5, v5, n5, sc5, hs8, is8⟩ := pbAlloc p4 v4 (by omega) ina (iab.mono (e03.trans e4))
  obtain ⟨p6, lineS, e6, v6, n6, sc6, hlineS, _⟩ := pbAlloc p5 v5 (by omega) (iazNB.mono (e4.trans e5)) is8
  let e06 := e03.trans (e4.trans (e5.trans e6))
  obtain ⟨p7, iS, e7, v7, n7, sc7, hS1⟩ := pbEmit p6 v6 (by omega)
    (.axS lineS a 0 nb zNB azNB na ab s8)
    ⟨hlineS, hazNB.mono (e4.trans (e5.trans e6)), hzNB.mono (e2.trans (e3.trans (e4.trans (e5.trans e6)))),
     hs8.mono e6, hna.mono (e5.trans e6), hAB.mono e06⟩
  obtain ⟨p8, iM1, e8, v8, n8, sc8, hM1⟩ := pbMP p7 v7 (by omega) (hlineS.mono e7) (hW.mono (e4.trans (e5.trans (e6.trans e7)))) hS1
  let e08 := e06.trans (e7.trans e8)
  obtain ⟨p9, iNNA, nna, e9, v9, n9, sc9, hnna, inna, hNNA⟩ := pbSyll p8 v8 (by omega) (by omega)
    (hs8.mono (e6.trans (e7.trans e8))) (hAnd.mono e08) (ina.mono (e5.trans (e6.trans (e7.trans e8))))
    (h0.mono e08) (is8.mono (e6.trans (e7.trans e8))) (iand.mono e08) hM1 (hi.mono e08)
  obtain ⟨p10, dn, e10, v10, n10, sc10, hdn, _⟩ := pbAlloc p9 v9 (by omega) inna (ha.mono (e08.trans e9))
  obtain ⟨p11, iDN, e11, v11, n11, sc11, hDN⟩ := pbEmit p10 v10 (by omega)
    (.axDN dn a na nna) ⟨hdn, hnna.mono e10, hna.mono (e5.trans (e6.trans (e7.trans (e8.trans (e9.trans e10)))))⟩
  obtain ⟨p12, idx, e12, v12, n12, sc12, hd⟩ := pbMP p11 v11 (by omega) (hdn.mono e11) (hNNA.mono (e10.trans e11)) hDN
  exact ⟨p12, idx, e08.trans (e9.trans (e10.trans (e11.trans e12))), v12, by omega, by omega, hd⟩

/-- Right conjunction elimination: from `andN = (a → (b → 0)) → 0` derive `b` (`≤ 10` nodes, `≤ 8` steps). -/
theorem pbAndElimR {R : CircuitTFNP} {instSize s : Nat} (pb0 : DagPB R instSize s)
    (hv : pb0.Valid) (hN : pb0.pfNodes.length + 10 ≤ dagBudgetConst * (s * s))
    (hS : pb0.steps.length + 8 ≤ dagBudgetConst * (s * s))
    {a b nb ab andN i : Nat}
    (hNB : pb0.HasImp nb b 0) (hAB : pb0.HasImp ab a nb) (hAnd : pb0.HasImp andN ab 0)
    (hb : pb0.InBounds b) (inb : pb0.InBounds nb) (iab : pb0.InBounds ab) (iand : pb0.InBounds andN)
    (hi : pb0.HasStep i andN) :
    PBStep pb0 10 8 b := by
  have h0 : pb0.InBounds 0 := by
    dsimp only [DagPB.InBounds, DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase,
      DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega
  obtain ⟨p1, kLine, e1, v1, n1, sc1, hkLine, ikLine⟩ := pbAlloc pb0 hv (by omega) inb iab
  obtain ⟨p2, iK, e2, v2, n2, sc2, hK⟩ := pbEmit p1 v1 (by omega) (.axK kLine nb a ab) ⟨hkLine, hAB.mono e1⟩
  obtain ⟨p3, iNNB, nnb, e3, v3, n3, sc3, hnnb, innb, hNNB⟩ := pbSyll p2 v2 (by omega) (by omega)
    (hkLine.mono e2) (hAnd.mono (e1.trans e2)) (inb.mono (e1.trans e2)) (h0.mono (e1.trans e2))
    (ikLine.mono e2) (iand.mono (e1.trans e2)) hK (hi.mono (e1.trans e2))
  let e03 := e1.trans (e2.trans e3)
  obtain ⟨p4, dn, e4, v4, n4, sc4, hdn, _⟩ := pbAlloc p3 v3 (by omega) innb (hb.mono e03)
  obtain ⟨p5, iDN, e5, v5, n5, sc5, hDN⟩ := pbEmit p4 v4 (by omega)
    (.axDN dn b nb nnb) ⟨hdn, hnnb.mono e4, hNB.mono (e03.trans e4)⟩
  obtain ⟨p6, idx, e6, v6, n6, sc6, hd⟩ := pbMP p5 v5 (by omega) (hdn.mono e5) (hNNB.mono (e4.trans e5)) hDN
  exact ⟨p6, idx, e03.trans (e4.trans (e5.trans e6)), v6, by omega, by omega, hd⟩

/-- Conjunction introduction onto existing `andN = (a → (b → 0)) → 0` from `a` and `b` (`≤ 35` nodes, `≤ 26` steps). -/
theorem pbAndIntroAt {R : CircuitTFNP} {instSize s : Nat} (pb0 : DagPB R instSize s)
    (hv : pb0.Valid) (hN : pb0.pfNodes.length + 35 ≤ dagBudgetConst * (s * s))
    (hS : pb0.steps.length + 26 ≤ dagBudgetConst * (s * s))
    {a b nb ab andN ia ib : Nat}
    (hNB : pb0.HasImp nb b 0) (hAB : pb0.HasImp ab a nb) (hAnd : pb0.HasImp andN ab 0)
    (ha : pb0.InBounds a) (hb : pb0.InBounds b) (inb : pb0.InBounds nb) (iab : pb0.InBounds ab)
    (iand : pb0.InBounds andN) (hia : pb0.HasStep ia a) (hib : pb0.HasStep ib b) :
    PBStep pb0 35 26 andN := by
  have h0 : pb0.InBounds 0 := by
    dsimp only [DagPB.InBounds, DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase,
      DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega
  obtain ⟨p1, iId, abAb, e1, v1, n1, sc1, habAb, iabAb, hId⟩ := pbId pb0 hv (by omega) (by omega) iab
  obtain ⟨p2, iW, abA, e2, v2, n2, sc2, habA, iabA, hW⟩ := pbWeaken p1 v1 (by omega) (by omega) (ha.mono e1) (iab.mono e1) (hia.mono e1)
  obtain ⟨p3, abNB, e3, v3, n3, sc3, habNB, iabNB⟩ := pbAlloc p2 v2 (by omega) (iab.mono (e1.trans e2)) (inb.mono (e1.trans e2))
  let e03 := e1.trans (e2.trans e3)
  obtain ⟨p4, iM1, e4, v4, n4, sc4, hM1⟩ := pbImpMPAt p3 v3 (by omega) (by omega)
    (hAB.mono e03) (habAb.mono (e2.trans e3)) (habA.mono e3) habNB
    (iabAb.mono (e2.trans e3)) (iabA.mono e3) iabNB (hId.mono (e2.trans e3)) (hW.mono e3)
  obtain ⟨p5, nnb, e5, v5, n5, sc5, hnnb, innb⟩ := pbAlloc p4 v4 (by omega) (inb.mono (e03.trans e4)) (h0.mono (e03.trans e4))
  let e05 := e03.trans (e4.trans e5)
  obtain ⟨p6, iDNI, e6, v6, n6, sc6, hDNI⟩ := pbDNIAt p5 v5 (by omega) (by omega)
    (hNB.mono e05) hnnb (hb.mono e05) (inb.mono e05) innb (hib.mono e05)
  obtain ⟨p7, idx, e7, v7, n7, sc7, hd⟩ := pbSyllAt p6 v6 (by omega) (by omega)
    (habNB.mono (e4.trans (e5.trans e6))) (hnnb.mono e6) (hAnd.mono (e05.trans e6))
    (iab.mono (e05.trans e6)) (iabNB.mono (e4.trans (e5.trans e6))) (innb.mono e6) (iand.mono (e05.trans e6))
    (hM1.mono (e5.trans e6)) hDNI
  exact ⟨p7, idx, e05.trans (e6.trans e7), v7, by omega, by omega, hd⟩

/-- Implication congruence (`pbImpCongr`): from `l2 → l1` and `r1 → r2`, derive `(l1 → r1) → (l2 → r2)`
for existing nodes `a1 = l1 → r1`, `a2 = l2 → r2` (`≤ 30` nodes, `≤ 22` steps). -/
theorem pbImpCongr {R : CircuitTFNP} {instSize s : Nat} (pb0 : DagPB R instSize s)
    (hv : pb0.Valid) (hN : pb0.pfNodes.length + 30 ≤ dagBudgetConst * (s * s))
    (hS : pb0.steps.length + 22 ≤ dagBudgetConst * (s * s))
    {l1 l2 r1 r2 a1 a2 l21 r12 iL iR : Nat}
    (hA1 : pb0.HasImp a1 l1 r1) (hA2 : pb0.HasImp a2 l2 r2)
    (hL : pb0.HasImp l21 l2 l1) (hR : pb0.HasImp r12 r1 r2)
    (il2 : pb0.InBounds l2) (ir1 : pb0.InBounds r1) (ia1 : pb0.InBounds a1) (ia2 : pb0.InBounds a2)
    (il21 : pb0.InBounds l21) (ir12 : pb0.InBounds r12)
    (hiL : pb0.HasStep iL l21) (hiR : pb0.HasStep iR r12) :
    ∃ pb idx a12, pb0.Ext pb ∧ pb.Valid ∧
      pb.pfNodes.length ≤ pb0.pfNodes.length + 30 ∧ pb.steps.length ≤ pb0.steps.length + 22 ∧
      pb.HasImp a12 a1 a2 ∧ pb.InBounds a12 ∧ pb.HasStep idx a12 := by
  -- Part 1: `a1 → (l2 → r1)`.
  obtain ⟨p1, iKa1, l2a1, a1l2a1, e1, v1, n1, sc1, hl2a1, ha1l2a1, il2a1, ia1l2a1, hKa1⟩ :=
    pbAxKFresh pb0 hv (by omega) (by omega) ia1 il2
  obtain ⟨p2, l2r1, e2, v2, n2, sc2, hl2r1, il2r1⟩ := pbAlloc p1 v1 (by omega) (il2.mono e1) (ir1.mono e1)
  obtain ⟨p3, s8a, e3, v3, n3, sc3, hs8a, is8a⟩ := pbAlloc p2 v2 (by omega) (il21.mono (e1.trans e2)) il2r1
  obtain ⟨p4, lineSa, e4, v4, n4, sc4, hlineSa, ilineSa⟩ := pbAlloc p3 v3 (by omega) (il2a1.mono (e2.trans e3)) is8a
  let e04 := e1.trans (e2.trans (e3.trans e4))
  obtain ⟨p5, iSa, e5, v5, n5, sc5, hSa⟩ := pbEmit p4 v4 (by omega)
    (.axS lineSa l2 l1 r1 a1 l2a1 l21 l2r1 s8a)
    ⟨hlineSa, hl2a1.mono (e2.trans (e3.trans e4)), hA1.mono e04, hs8a.mono e4, hL.mono e04, hl2r1.mono (e3.trans e4)⟩
  obtain ⟨p6, iA1S, a1S8, e6, v6, n6, sc6, ha1S8, ia1S8, hA1S⟩ := pbSyll p5 v5 (by omega) (by omega)
    (ha1l2a1.mono (e2.trans (e3.trans (e4.trans e5)))) (hlineSa.mono e5)
    (ia1.mono (e04.trans e5)) (is8a.mono (e4.trans e5)) (ia1l2a1.mono (e2.trans (e3.trans (e4.trans e5))))
    (ilineSa.mono e5) (hKa1.mono (e2.trans (e3.trans (e4.trans e5)))) hSa
  let e06 := e04.trans (e5.trans e6)
  obtain ⟨p7, iWL, a1L, e7, v7, n7, sc7, ha1L, ia1L, hWL⟩ := pbWeaken p6 v6 (by omega) (by omega)
    (il21.mono e06) (ia1.mono e06) (hiL.mono e06)
  obtain ⟨p8, a1l2r1, e8, v8, n8, sc8, ha1l2r1, ia1l2r1⟩ := pbAlloc p7 v7 (by omega)
    (ia1.mono (e06.trans e7)) (il2r1.mono (e3.trans (e4.trans (e5.trans (e6.trans e7)))))
  let e08 := e06.trans (e7.trans e8)
  obtain ⟨p9, iPart1, e9, v9, n9, sc9, hPart1⟩ := pbImpMPAt p8 v8 (by omega) (by omega)
    (hs8a.mono (e4.trans (e5.trans (e6.trans (e7.trans e8))))) (ha1S8.mono (e7.trans e8)) (ha1L.mono e8) ha1l2r1
    (ia1S8.mono (e7.trans e8)) (ia1L.mono e8) ia1l2r1 (hA1S.mono (e7.trans e8)) (hWL.mono e8)
  -- Part 2: `(l2 → r1) → (l2 → r2)` from `r1 → r2`.
  let e09 := e08.trans e9
  obtain ⟨p10, iWR, l2R, e10, v10, n10, sc10, hl2R, il2R, hWR⟩ := pbWeaken p9 v9 (by omega) (by omega)
    (ir12.mono e09) (il2.mono e09) (hiR.mono e09)
  obtain ⟨p11, s8b, e11, v11, n11, sc11, hs8b, is8b⟩ := pbAlloc p10 v10 (by omega)
    (il2r1.mono (e3.trans (e4.trans (e5.trans (e6.trans (e7.trans (e8.trans (e9.trans e10)))))))) (ia2.mono (e09.trans e10))
  obtain ⟨p12, lineSb, e12, v12, n12, sc12, hlineSb, _⟩ := pbAlloc p11 v11 (by omega) (il2R.mono e11) is8b
  let e012 := e09.trans (e10.trans (e11.trans e12))
  obtain ⟨p13, iSb, e13, v13, n13, sc13, hSb⟩ := pbEmit p12 v12 (by omega)
    (.axS lineSb l2 r1 r2 r12 l2R l2r1 a2 s8b)
    ⟨hlineSb, hl2R.mono (e11.trans e12), hR.mono e012, hs8b.mono e12,
     hl2r1.mono (e3.trans (e4.trans (e5.trans (e6.trans (e7.trans (e8.trans (e9.trans (e10.trans (e11.trans e12))))))))),
     hA2.mono e012⟩
  obtain ⟨p14, iPart2, e14, v14, n14, sc14, hPart2⟩ := pbMP p13 v13 (by omega) (hlineSb.mono e13)
    (hWR.mono (e11.trans (e12.trans e13))) hSb
  -- Combine Part 1 and Part 2 via `pbSyll`!
  let e014 := e012.trans (e13.trans e14)
  obtain ⟨p15, idx, a12, e15, v15, n15, sc15, ha12, ia12, hd⟩ := pbSyll p14 v14 (by omega) (by omega)
    (ha1l2r1.mono (e9.trans (e10.trans (e11.trans (e12.trans (e13.trans e14))))))
    (hs8b.mono (e12.trans (e13.trans e14))) (ia1.mono e014) (ia2.mono e014)
    (ia1l2r1.mono (e9.trans (e10.trans (e11.trans (e12.trans (e13.trans e14))))))
    (is8b.mono (e12.trans (e13.trans e14))) (hPart1.mono (e10.trans (e11.trans (e12.trans (e13.trans e14))))) hPart2
  exact ⟨p15, idx, a12, e014.trans e15, v15, by omega, by omega, ha12, ia12, hd⟩

/-- Two-way implication equivalence helper: `PBEquiv pb a b` asserts we have derived both `a → b` and `b → a`. -/
def DagPB.Equiv {R : CircuitTFNP} {instSize s : Nat} (pb : DagPB R instSize s) (a b : Nat) : Prop :=
  ∃ ab ba i1 i2, pb.HasImp ab a b ∧ pb.HasImp ba b a ∧ pb.InBounds ab ∧ pb.InBounds ba ∧
    pb.HasStep i1 ab ∧ pb.HasStep i2 ba

/-- Monotonicity of `DagPB.Equiv` along `DagPB.Ext`. -/
theorem DagPB.Equiv.mono {R : CircuitTFNP} {instSize s : Nat}
    {p1 p2 : DagPB R instSize s} {a b : Nat} (he : p1.Ext p2) (h : p1.Equiv a b) : p2.Equiv a b := by
  obtain ⟨ab, ba, i1, i2, h1, h2, iab, iba, s1, s2⟩ := h
  exact ⟨ab, ba, i1, i2, h1.mono he, h2.mono he, iab.mono he, iba.mono he, s1.mono he, s2.mono he⟩

/-- Reflexivity of `DagPB.Equiv` (`≤ 7` nodes, `≤ 5` steps). -/
theorem pbEquivRefl {R : CircuitTFNP} {instSize s : Nat} (pb0 : DagPB R instSize s)
    (hv : pb0.Valid) (hN : pb0.pfNodes.length + 7 ≤ dagBudgetConst * (s * s))
    (hS : pb0.steps.length + 5 ≤ dagBudgetConst * (s * s))
    {a : Nat} (ha : pb0.InBounds a) :
    ∃ pb, pb0.Ext pb ∧ pb.Valid ∧ pb.pfNodes.length ≤ pb0.pfNodes.length + 7 ∧
      pb.steps.length ≤ pb0.steps.length + 5 ∧ pb.Equiv a a := by
  obtain ⟨p1, idx, aa, e1, v1, n1, sc1, haa, iaa, hd⟩ := pbId pb0 hv hN hS ha
  exact ⟨p1, e1, v1, n1, sc1, aa, aa, idx, idx, haa, haa, iaa, iaa, hd, hd⟩

/-- Symmetry of `DagPB.Equiv` (`0` nodes, `0` steps). -/
theorem DagPB.Equiv.symm {R : CircuitTFNP} {instSize s : Nat}
    {pb : DagPB R instSize s} {a b : Nat} (h : pb.Equiv a b) : pb.Equiv b a := by
  obtain ⟨ab, ba, i1, i2, h1, h2, iab, iba, s1, s2⟩ := h
  exact ⟨ba, ab, i2, i1, h2, h1, iba, iab, s2, s1⟩

/-- Transitivity of `DagPB.Equiv` (`≤ 10` nodes, `≤ 10` steps). -/
theorem pbEquivTrans {R : CircuitTFNP} {instSize s : Nat} (pb0 : DagPB R instSize s)
    (hv : pb0.Valid) (hN : pb0.pfNodes.length + 10 ≤ dagBudgetConst * (s * s))
    (hS : pb0.steps.length + 10 ≤ dagBudgetConst * (s * s))
    {a b c : Nat} (ha : pb0.InBounds a) (hc : pb0.InBounds c)
    (h1 : pb0.Equiv a b) (h2 : pb0.Equiv b c) :
    ∃ pb, pb0.Ext pb ∧ pb.Valid ∧ pb.pfNodes.length ≤ pb0.pfNodes.length + 10 ∧
      pb.steps.length ≤ pb0.steps.length + 10 ∧ pb.Equiv a c := by
  obtain ⟨ab, ba, iab1, iba1, hAB, hBA, iAB, iBA, sAB, sBA⟩ := h1
  obtain ⟨bc, cb, ibc1, icb1, hBC, hCB, iBC, iCB, sBC, sCB⟩ := h2
  obtain ⟨p1, iac1, ac, e1, v1, n1, sc1, hAC, iAC, sAC⟩ := pbSyll pb0 hv (by omega) (by omega)
    hAB hBC ha hc iAB iBC sAB sBC
  obtain ⟨p2, ica1, ca, e2, v2, n2, sc2, hCA, iCA, sCA⟩ := pbSyll p1 v1 (by omega) (by omega)
    (hCB.mono e1) (hBA.mono e1) (hc.mono e1) (ha.mono e1) (iCB.mono e1) (iBA.mono e1) (sCB.mono e1) (sBA.mono e1)
  exact ⟨p2, e1.trans e2, v2, by omega, by omega, ac, ca, iac1, ica1, hAC.mono e2, hCA, iAC.mono e2, iCA, sAC.mono e2, sCA⟩

/-- Two-way implication congruence for `DagPB.Equiv` (`≤ 60` nodes, `≤ 44` steps). -/
theorem pbEquivImp {R : CircuitTFNP} {instSize s : Nat} (pb0 : DagPB R instSize s)
    (hv : pb0.Valid) (hN : pb0.pfNodes.length + 60 ≤ dagBudgetConst * (s * s))
    (hS : pb0.steps.length + 44 ≤ dagBudgetConst * (s * s))
    {l1 l2 r1 r2 a1 a2 : Nat}
    (hA1 : pb0.HasImp a1 l1 r1) (hA2 : pb0.HasImp a2 l2 r2)
    (il1 : pb0.InBounds l1) (il2 : pb0.InBounds l2) (ir1 : pb0.InBounds r1) (ir2 : pb0.InBounds r2)
    (ia1 : pb0.InBounds a1) (ia2 : pb0.InBounds a2)
    (hL : pb0.Equiv l1 l2) (hR : pb0.Equiv r1 r2) :
    ∃ pb, pb0.Ext pb ∧ pb.Valid ∧ pb.pfNodes.length ≤ pb0.pfNodes.length + 60 ∧
      pb.steps.length ≤ pb0.steps.length + 44 ∧ pb.Equiv a1 a2 := by
  obtain ⟨l12, l21, il12, il21, hL12, hL21, bL12, bL21, sL12, sL21⟩ := hL
  obtain ⟨r12, r21, ir12, ir21, hR12, hR21, bR12, bR21, sR12, sR21⟩ := hR
  obtain ⟨p1, i1, a12, e1, v1, n1, sc1, hA12, bA12, sA12⟩ := pbImpCongr pb0 hv (by omega) (by omega)
    hA1 hA2 hL21 hR12 il2 ir1 ia1 ia2 bL21 bR12 sL21 sR12
  obtain ⟨p2, i2, a21, e2, v2, n2, sc2, hA21, bA21, sA21⟩ := pbImpCongr p1 v1 (by omega) (by omega)
    (hA2.mono e1) (hA1.mono e1) (hL12.mono e1) (hR21.mono e1) (il1.mono e1) (ir2.mono e1)
    (ia2.mono e1) (ia1.mono e1) (bL12.mono e1) (bR21.mono e1) (sL12.mono e1) (sR21.mono e1)
  exact ⟨p2, e1.trans e2, v2, by omega, by omega, a12, a21, i1, i2, hA12.mono e2, hA21, bA12.mono e2, bA21, sA12.mono e2, sA21⟩

/-- Equivalence `(1 → a) ↔ a` for any existing node `ta = 1 → a` (`≤ 24` nodes, `≤ 16` steps). -/
theorem pbTopImpEquiv {R : CircuitTFNP} {instSize s : Nat} (pb0 : DagPB R instSize s)
    (hv : pb0.Valid) (hN : pb0.pfNodes.length + 24 ≤ dagBudgetConst * (s * s))
    (hS : pb0.steps.length + 16 ≤ dagBudgetConst * (s * s))
    {ta a : Nat} (hTA : pb0.HasImp ta 1 a) (ha : pb0.InBounds a) (ita : pb0.InBounds ta) :
    ∃ pb, pb0.Ext pb ∧ pb.Valid ∧ pb.pfNodes.length ≤ pb0.pfNodes.length + 24 ∧
      pb.steps.length ≤ pb0.steps.length + 16 ∧ pb.Equiv ta a := by
  have h1 : pb0.InBounds 1 := by
    dsimp only [DagPB.InBounds, DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase,
      DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega
  obtain ⟨p1, iT, e1, v1, n1, sc1, hT⟩ := pbTop pb0 hv (by omega) (by omega)
  obtain ⟨p2, iId, taTa, e2, v2, n2, sc2, htaTa, itaTa, hId⟩ := pbId p1 v1 (by omega) (by omega) (ita.mono e1)
  obtain ⟨p3, iW, ta1, e3, v3, n3, sc3, hta1, ita1, hW⟩ := pbWeaken p2 v2 (by omega) (by omega)
    (h1.mono (e1.trans e2)) (ita.mono (e1.trans e2)) (hT.mono e2)
  obtain ⟨p4, taa, e4, v4, n4, sc4, htaa, itaa⟩ := pbAlloc p3 v3 (by omega) (ita.mono (e1.trans (e2.trans e3))) (ha.mono (e1.trans (e2.trans e3)))
  let e04 := e1.trans (e2.trans (e3.trans e4))
  obtain ⟨p5, iFwd, e5, v5, n5, sc5, hFwd⟩ := pbImpMPAt p4 v4 (by omega) (by omega)
    (hTA.mono e04) (htaTa.mono (e3.trans e4)) (hta1.mono e4) htaa
    (itaTa.mono (e3.trans e4)) (ita1.mono e4) itaa (hId.mono (e3.trans e4)) (hW.mono e4)
  obtain ⟨p6, ata, e6, v6, n6, sc6, hata, iata⟩ := pbAlloc p5 v5 (by omega) (ha.mono (e04.trans e5)) (ita.mono (e04.trans e5))
  obtain ⟨p7, iBwd, e7, v7, n7, sc7, hBwd⟩ := pbEmit p6 v6 (by omega)
    (.axK ata a 1 ta) ⟨hata, hTA.mono (e04.trans (e5.trans e6))⟩
  exact ⟨p7, e04.trans (e5.trans (e6.trans e7)), v7, by omega, by omega,
    taa, ata, iFwd, iBwd, htaa.mono (e5.trans (e6.trans e7)), hata.mono e7,
    itaa.mono (e5.trans (e6.trans e7)), iata.mono e7, hFwd.mono (e6.trans e7), hBwd⟩

/-! ### 4.2 Active Subformula Compression, Topological Sort, & `A`-Side Circuit Compilation -/

/-- Structural syntactic size of a `FregeFormula` (strictly larger than both immediate subformulas). -/
def formSize {N : Nat} : FregeFormula N → Nat
  | .var _ => 1
  | .falsum => 1
  | .imp a b => 1 + formSize a + formSize b

/-- All syntactic subformulas of `φ`. -/
def allSubforms {N : Nat} : FregeFormula N → List (FregeFormula N)
  | .var v => [.var v]
  | .falsum => [.falsum]
  | .imp a b => (.imp a b) :: (allSubforms a ++ allSubforms b)

/-- The number of entries in `allSubforms φ` equals `formSize φ`. -/
theorem allSubforms_len_eq {N : Nat} (φ : FregeFormula N) :
    (allSubforms φ).length = formSize φ := by
  induction φ with
  | var _ => rfl
  | falsum => rfl
  | imp a b iha ihb => simp [allSubforms, formSize, iha, ihb]; omega

/-- Every formula belongs to its own `allSubforms` list. -/
theorem mem_allSubforms_self {N : Nat} (φ : FregeFormula N) : φ ∈ allSubforms φ := by
  cases φ <;> simp [allSubforms]

/-- Subformula closure under implication components. -/
theorem mem_allSubforms_imp {N : Nat} {φ a b : FregeFormula N}
    (h : FregeFormula.imp a b ∈ allSubforms φ) :
    a ∈ allSubforms φ ∧ b ∈ allSubforms φ := by
  induction φ with
  | var _ => simp [allSubforms] at h
  | falsum => simp [allSubforms] at h
  | imp x y ihx ihy =>
      simp only [allSubforms, List.mem_cons, List.mem_append] at h ⊢
      rcases h with heq | hx | hy
      · cases heq; exact ⟨Or.inr (Or.inl (mem_allSubforms_self _)), Or.inr (Or.inr (mem_allSubforms_self _))⟩
      · exact ⟨Or.inr (Or.inl (ihx hx).1), Or.inr (Or.inl (ihx hx).2)⟩
      · exact ⟨Or.inr (Or.inr (ihy hy).1), Or.inr (Or.inr (ihy hy).2)⟩

/-- Constant size upper bound (`≤ 3`) on `wireToFrege`. -/
theorem formSize_wireToFrege_le {N M : Nat} (w : InterpWire N) :
    formSize (wireToFrege M w) ≤ 3 := by
  rcases w with (_ | _) | ⟨_, (_ | _)⟩ | _
  · simp [wireToFrege, formSize]
  · simp [wireToFrege, fregeTop, formSize]
  · simp [wireToFrege, FregeFormula.neg, formSize]
  · simp [wireToFrege, formSize]
  · dsimp only [wireToFrege]; split_ifs <;> simp [formSize]

/-- Constant size upper bound (`≤ 14`) on `gateToFrege`. -/
theorem formSize_gateToFrege_le {N M : Nat} (g : InterpGate N) :
    formSize (gateToFrege M g) ≤ 14 := by
  cases g with
  | not u =>
      have := formSize_wireToFrege_le (M := M) u
      simp [gateToFrege, FregeFormula.neg, formSize]; omega
  | and l r =>
      have h1 := formSize_wireToFrege_le (M := M) l
      have h2 := formSize_wireToFrege_le (M := M) r
      simp [gateToFrege, fregeAnd, FregeFormula.neg, formSize]; omega
  | or l r =>
      have h1 := formSize_wireToFrege_le (M := M) l
      have h2 := formSize_wireToFrege_le (M := M) r
      simp [gateToFrege, fregeOr, FregeFormula.neg, formSize]; omega

/-- `liftFormula` preserves `formSize`. -/
theorem formSize_liftFormula {N E : Nat} (φ : FregeFormula N) :
    formSize (liftFormula E φ) = formSize φ := by
  induction φ with
  | var _ => rfl
  | falsum => rfl
  | imp a b iha ihb => simp [liftFormula, formSize, iha, ihb]

/-- Outer spine formulas of `fregeDisj ds` (without recursing into individual disjuncts). -/
def disjSpine {N : Nat} : List (FregeFormula N) → List (FregeFormula N)
  | [] => [.falsum]
  | d :: rest => fregeDisj (d :: rest) :: d.neg :: d :: disjSpine rest

/-- Exact length `3 * ds.length + 1` of `disjSpine ds`. -/
theorem disjSpine_len {N : Nat} (ds : List (FregeFormula N)) :
    (disjSpine ds).length = 3 * ds.length + 1 := by
  induction ds with
  | nil => rfl
  | cons _ _ ih => simp [disjSpine, ih]; omega

/-- Outer `fregeAnd b (cl.neg)` template formulas (`≤ 6` formulas, not recursing into `cl`). -/
def goalDisjunctNodes {N : Nat} (b cl : FregeFormula N) : List (FregeFormula N) :=
  [fregeAnd b cl.neg, .imp b cl.neg.neg, cl.neg.neg, cl.neg, cl, b]

/-- Top-level template formulas required to validate one `EFStep` (`≤ 9` formulas). -/
def efStepTemplates {Ntot E : Nat} (extDefs prev : List (FregeFormula (Ntot + E))) :
    EFStep Ntot E → List (FregeFormula (Ntot + E))
  | .hyp φ => [liftFormula E φ]
  | .extFwd i =>
      if h : i < E then
        let v := FregeFormula.var ⟨Ntot + i, by omega⟩
        let d := extDefs.getD i .falsum
        [v.imp d, v, d]
      else [.falsum]
  | .extBwd i =>
      if h : i < E then
        let v := FregeFormula.var ⟨Ntot + i, by omega⟩
        let d := extDefs.getD i .falsum
        [d.imp v, v, d]
      else [.falsum]
  | .axK φ ψ => [.imp φ (.imp ψ φ), .imp ψ φ, φ, ψ]
  | .axS φ ψ χ =>
      [.imp (.imp φ (.imp ψ χ)) (.imp (.imp φ ψ) (.imp φ χ)),
       .imp φ (.imp ψ χ), .imp ψ χ, .imp (.imp φ ψ) (.imp φ χ),
       .imp φ ψ, .imp φ χ, φ, ψ, χ]
  | .axDN φ => [.imp φ.neg.neg φ, φ.neg.neg, φ.neg, φ, .falsum]
  | .mp i j =>
      let li := prev.getD i .falsum
      let lj := prev.getD j .falsum
      match lj with
      | .imp _ ψ => [lj, li, ψ]
      | _ => [lj, li]

/-- Constant upper bound (`≤ 9`) on `efStepTemplates`. -/
theorem efStepTemplates_len_le {Ntot E : Nat} (extDefs prev : List (FregeFormula (Ntot + E)))
    (st : EFStep Ntot E) : (efStepTemplates extDefs prev st).length ≤ 9 := by
  cases st with
  | hyp _ => simp [efStepTemplates]
  | extFwd _ => dsimp only [efStepTemplates]; split_ifs <;> simp
  | extBwd _ => dsimp only [efStepTemplates]; split_ifs <;> simp
  | axK _ _ => simp [efStepTemplates]
  | axS _ _ _ => simp [efStepTemplates]
  | axDN _ => simp [efStepTemplates]
  | mp i j => dsimp only [efStepTemplates]; cases prev.getD j .falsum <;> simp

/-- Collect all template formulas along an `efRun` execution (`≤ 9 * ss.length`). -/
def collectStepsTemplates {Ntot E : Nat} (extDefs prev : List (FregeFormula (Ntot + E))) :
    List (EFStep Ntot E) → List (FregeFormula (Ntot + E))
  | [] => []
  | st :: rest =>
      efStepTemplates extDefs prev st ++
        collectStepsTemplates extDefs (prev ++ [st.formula extDefs prev]) rest

/-- Linear upper bound (`≤ 9 * ss.length`) on `collectStepsTemplates`. -/
theorem collectStepsTemplates_len_le {Ntot E : Nat} (extDefs prev : List (FregeFormula (Ntot + E)))
    (ss : List (EFStep Ntot E)) :
    (collectStepsTemplates extDefs prev ss).length ≤ 9 * ss.length := by
  induction ss generalizing prev with
  | nil => exact Nat.zero_le _
  | cons st rest ih =>
      simp only [collectStepsTemplates, List.length_append, List.length_cons]
      have h1 := efStepTemplates_len_le extDefs prev st
      have h2 := ih (prev ++ [st.formula extDefs prev])
      omega

/-- One-pass literal closure: whenever a negated literal `.imp (.var v) .falsum` or doubly-negated
literal `.imp (.imp (.var v) .falsum) .falsum` is active, include its atomic constituents so
clause literals never become opaque inside decomposed clauses (`≤ 4` formulas per input). -/
def litCloseOne {N : Nat} : FregeFormula N → List (FregeFormula N)
  | .imp (.var v) .falsum => [.imp (.var v) .falsum, .var v, .falsum]
  | .imp (.imp (.var v) .falsum) .falsum =>
      [.imp (.imp (.var v) .falsum) .falsum, .imp (.var v) .falsum, .var v, .falsum]
  | φ => [φ]

/-- Every formula belongs to its own `litCloseOne` closure. -/
theorem mem_litCloseOne_self {N : Nat} (φ : FregeFormula N) : φ ∈ litCloseOne φ := by
  rcases φ with v | _ | ⟨a, b⟩
  · simp [litCloseOne]
  · simp [litCloseOne]
  · rcases a with v | _ | ⟨a1, a2⟩ <;> rcases b with _ | _ | ⟨_, _⟩ <;> try simp [litCloseOne]
    rcases a1 with _ | _ | ⟨_, _⟩ <;> rcases a2 with _ | _ | ⟨_, _⟩ <;> simp [litCloseOne]

/-- Constant upper bound (`≤ 4`) on `litCloseOne`. -/
theorem litCloseOne_len_le {N : Nat} (φ : FregeFormula N) : (litCloseOne φ).length ≤ 4 := by
  rcases φ with _ | _ | ⟨a, b⟩
  · simp [litCloseOne]
  · simp [litCloseOne]
  · rcases a with _ | _ | ⟨a1, a2⟩
    · rcases b with _ | _ | ⟨_, _⟩ <;> simp [litCloseOne]
    · rcases b with _ | _ | ⟨_, _⟩ <;> simp [litCloseOne]
    · rcases b with _ | _ | ⟨_, _⟩
      · simp [litCloseOne]
      · rcases a1 with _ | _ | ⟨_, _⟩ <;> rcases a2 with _ | _ | ⟨_, _⟩ <;> simp [litCloseOne]
      · simp [litCloseOne]

/-- Flat-map length bound when each image has length `≤ B`. -/
theorem flatMap_len_le {α β : Type} (xs : List α) (f : α → List β) (B : Nat)
    (h : ∀ x ∈ xs, (f x).length ≤ B) : (xs.flatMap f).length ≤ xs.length * B := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have h1 := h x List.mem_cons_self
      have h2 := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
      omega

/-- Variable dependency rank (`0` for base/witness variables `< N0 + W_R`, `k + 1` for combined
circuit gate `k < M`, `M + i + 1` for extension variable `i < E`). -/
def varRank {N : Nat} (base : Nat) : FregeFormula N → Nat
  | .falsum => 0
  | .var v => if v.val < base then 0 else v.val - base + 1
  | .imp a b => max (varRank base a) (varRank base b)

/-- Strict lexicographic topological key comparison: `(varRank, formSize)`. -/
def formLt {N : Nat} (base : Nat) (a b : FregeFormula N) : Bool :=
  decide (varRank base a < varRank base b ∨ (varRank base a = varRank base b ∧ formSize a < formSize b))

/-- Deduplicating insertion sort by `(varRank, formSize)`. -/
def insertUnique {N : Nat} (base : Nat) (x : FregeFormula N) :
    List (FregeFormula N) → List (FregeFormula N)
  | [] => [x]
  | y :: ys =>
      if x = y then y :: ys
      else if formLt base x y then x :: y :: ys
      else y :: insertUnique base x ys

/-- Deduplicating topological sort by `(varRank, formSize)`. -/
def topoSort {N : Nat} (base : Nat) : List (FregeFormula N) → List (FregeFormula N)
  | [] => []
  | x :: xs => insertUnique base x (topoSort base xs)

private theorem insertUnique_len_le {N : Nat} (base : Nat) (x : FregeFormula N) (xs : List (FregeFormula N)) :
    (insertUnique base x xs).length ≤ xs.length + 1 := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons y ys ih =>
      dsimp only [insertUnique]
      split_ifs <;> simp only [List.length_cons] <;> omega

/-- `topoSort` never increases list length. -/
theorem topoSort_len_le {N : Nat} (base : Nat) (xs : List (FregeFormula N)) :
    (topoSort base xs).length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x rest ih =>
      exact Nat.le_trans (insertUnique_len_le base x _) (Nat.add_le_add_right ih 1)

private theorem mem_insertUnique_iff {N : Nat} (base : Nat) (x z : FregeFormula N) (xs : List (FregeFormula N)) :
    z ∈ insertUnique base x xs ↔ z = x ∨ z ∈ xs := by
  induction xs with
  | nil => simp [insertUnique]
  | cons y ys ih =>
      dsimp only [insertUnique]
      split_ifs with heq hlt
      · subst heq; simp only [List.mem_cons]; exact ⟨fun h => Or.inr h, fun h => h.elim (fun h1 => Or.inl h1) id⟩
      · simp [List.mem_cons]
      · simp only [List.mem_cons, ih]; tauto

/-- `topoSort` preserves membership exactly. -/
theorem mem_topoSort_iff {N : Nat} (base : Nat) (z : FregeFormula N) (xs : List (FregeFormula N)) :
    z ∈ topoSort base xs ↔ z ∈ xs := by
  induction xs with
  | nil => simp [topoSort]
  | cons x rest ih => simp only [topoSort, mem_insertUnique_iff, List.mem_cons, ih]

/-- Pairwise non-decreasing `(varRank, formSize)` invariant for `topoSort`. -/
def IsKeySorted {N : Nat} (base : Nat) : List (FregeFormula N) → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, ¬ formLt base y x = true ∧ y ≠ x) ∧ IsKeySorted base xs

private theorem formLt_irrefl {N : Nat} (base : Nat) (x : FregeFormula N) :
    formLt base x x = false := by
  dsimp only [formLt]; exact decide_eq_false (by omega)

private theorem formLt_trans {N : Nat} (base : Nat) {a b c : FregeFormula N}
    (h1 : formLt base a b = true) (h2 : formLt base b c = true) : formLt base a c = true := by
  dsimp only [formLt] at h1 h2 ⊢
  have p1 := of_decide_eq_true h1; have p2 := of_decide_eq_true h2
  exact decide_eq_true (by omega)

private theorem formLt_asymm {N : Nat} (base : Nat) {a b : FregeFormula N}
    (h1 : formLt base a b = true) : formLt base b a = false := by
  dsimp only [formLt] at h1 ⊢
  have p1 := of_decide_eq_true h1
  exact decide_eq_false (by omega)

private theorem insertUnique_sorted {N : Nat} (base : Nat) (x : FregeFormula N)
    {xs : List (FregeFormula N)} (hs : IsKeySorted base xs) :
    IsKeySorted base (insertUnique base x xs) := by
  induction xs with
  | nil => exact ⟨(fun _ h => by cases h), trivial⟩
  | cons y ys ih =>
      dsimp only [insertUnique]
      split_ifs with heq hlt
      · exact hs
      · refine ⟨fun z hz => ?_, hs⟩
        rcases List.mem_cons.mp hz with rfl | hzy
        · exact ⟨by rw [formLt_asymm base hlt]; decide, fun h => heq h.symm⟩
        · have hnot := (hs.1 z hzy).1
          have hle : varRank base y < varRank base z ∨ (varRank base y = varRank base z ∧ formSize y ≤ formSize z) := by
            dsimp only [formLt] at hnot
            by_contra hlt2
            exact hnot (decide_eq_true (by omega))
          have hxlt : varRank base x < varRank base y ∨ (varRank base x = varRank base y ∧ formSize x < formSize y) :=
            of_decide_eq_true hlt
          refine ⟨fun hzx => ?_, fun hzx => ?_⟩
          · have p := of_decide_eq_true hzx; omega
          · subst hzx; omega
      · refine ⟨fun z hz => ?_, ih hs.2⟩
        rcases (mem_insertUnique_iff base x z ys).mp hz with rfl | hzy
        · exact ⟨fun h => hlt h, fun h => heq h⟩
        · exact hs.1 z hzy

/-- `topoSort` satisfies `IsKeySorted`. -/
theorem topoSort_sorted {N : Nat} (base : Nat) (xs : List (FregeFormula N)) :
    IsKeySorted base (topoSort base xs) := by
  induction xs with
  | nil => trivial
  | cons x rest ih => exact insertUnique_sorted base x ih

/-- Deduplicating lookup index of an element in a list (`List.idxOf` equivalent, choice-free). -/
def findIdxOf {α : Type} [DecidableEq α] (a : α) : List α → Nat
  | [] => 0
  | x :: xs => if x = a then 0 else findIdxOf a xs + 1

/-- `findIdxOf a xs < xs.length` whenever `a ∈ xs`. -/
theorem findIdxOf_lt {α : Type} [DecidableEq α] {a : α} {xs : List α} (h : a ∈ xs) :
    findIdxOf a xs < xs.length := by
  induction xs with
  | nil => cases h
  | cons x rest ih =>
      dsimp only [findIdxOf]
      split_ifs with heq
      · exact Nat.succ_pos _
      · rcases List.mem_cons.mp h with rfl | h'
        · exact False.elim (heq rfl)
        · exact Nat.succ_lt_succ (ih h')

/-- Indexing `xs` at `findIdxOf a xs` recovers `a`. -/
theorem getElem_findIdxOf {α : Type} [DecidableEq α] {a : α} {xs : List α} (h : a ∈ xs) :
    xs[findIdxOf a xs]'(findIdxOf_lt h) = a := by
  induction xs with
  | nil => cases h
  | cons x rest ih =>
      dsimp only [findIdxOf]
      split_ifs with heq
      · exact heq
      · rcases List.mem_cons.mp h with rfl | h'
        · exact False.elim (heq rfl)
        · exact ih h'

/-- Extract all literals' variables from an `InterpWire`. -/
def wireVars {N : Nat} : InterpWire N → List (Fin N)
  | .lit v _ => [v]
  | _ => []

/-- Extract all literals' variables from an `InterpGate`. -/
def gateVars {N : Nat} : InterpGate N → List (Fin N)
  | .not u => wireVars u
  | .and l r => wireVars l ++ wireVars r
  | .or l r => wireVars l ++ wireVars r

/-- Collect all top-level `.var v` variables from a list of formulas. -/
def formListVars {N : Nat} (fs : List (FregeFormula N)) : List (Fin N) :=
  fs.filterMap fun | .var v => some v | _ => none

/-- Deduplicate a list without changing membership or increasing length. -/
def dedupList {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => let r := dedupList xs; if x ∈ r then r else x :: r

/-- `dedupList` never increases list length. -/
theorem dedupList_len_le {α : Type} [DecidableEq α] (xs : List α) :
    (dedupList xs).length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x rest ih =>
      dsimp only [dedupList]; split_ifs <;> simp only [List.length_cons] <;> omega

/-- `dedupList` preserves membership exactly. -/
theorem mem_dedupList_iff {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    x ∈ dedupList xs ↔ x ∈ xs := by
  induction xs generalizing x with
  | nil => simp [dedupList]
  | cons y rest ih =>
      dsimp only [dedupList]; split_ifs with h
      · simp only [List.mem_cons, ih]
        exact ⟨Or.inr, fun h' => h'.elim (fun h1 => h1 ▸ (ih (x := y)).mp h) id⟩
      · simp only [List.mem_cons, ih]

/-- Lifted literal formula matching `liftFormula E (liftClause W_R M (l :: rest))`. -/
def liftedLitForm {N0 W_R M E : Nat} (l : Lit N0) : FregeFormula ((N0 + W_R + M) + E) :=
  let v : Fin ((N0 + W_R + M) + E) := ⟨l.var.val, by omega⟩
  if l.sign then FregeFormula.var v else (FregeFormula.var v).neg

/-- Unfolds `liftFormula E (liftClause W_R M (l :: rest))` into `fregeOr`. -/
theorem liftFormula_liftClause_cons {N0 W_R M E : Nat} (l : Lit N0) (rest : Clause N0) :
    liftFormula E (liftClause W_R M (l :: rest)) =
      fregeOr (liftedLitForm (W_R := W_R) (M := M) (E := E) l)
              (liftFormula E (liftClause W_R M rest)) := by
  dsimp only [liftClause, clauseToFrege, fregeOr, FregeFormula.neg, liftedLitForm, litToFrege]
  cases l.sign <;> rfl

/-- Active-clause decomposition predicate for a clause `c : Clause N0` with respect to active set `S`. -/
def isClauseDecomposed {N0 W_R M E : Nat} (S : List (FregeFormula ((N0 + W_R + M) + E)))
    (l : Lit N0) (rest : Clause N0) : Bool :=
  decide (liftFormula E (liftClause W_R M (l :: rest)) ∈ S ∧
    (liftedLitForm (W_R := W_R) (M := M) (E := E) l).neg ∈ S ∧
    liftFormula E (liftClause W_R M rest) ∈ S)

/-- `A`-side gate descriptor: either a shared-input `zNode` reading `z_k`, or a fixed implication `(l, r)`. -/
inductive AGateDesc (nZ : Nat) where
  | zBit (k : Fin nZ)
  | fixed (l r : Nat)

/-- Evaluate an `AGateDesc` at shared input `z : Assignment nZ` into its child pair `(l, r)`. -/
def AGateDesc.evalChildren {nZ : Nat} (z : Assignment nZ) : AGateDesc nZ → Nat × Nat
  | .zBit k => (1, if z k then 1 else 0)
  | .fixed l r => (l, r)

/-- Compile the decomposed prefix of one `A`-clause `c` into a list of `AGateDesc nZ` appended to `gs`,
returning `(gs', nodeIdx)` where `gs'` has length `≤ gs.length + 3 * c.length` (and in fact
`≤ gs.length + 3 * S.length`). -/
def compileClauseA {nA nB nZ W_R M E : Nat}
    (S : List (FregeFormula (((nA + nB + nZ) + W_R + M) + E)))
    (s : Nat) (activeX : List (Fin nA)) (activeZ : List (Fin nZ))
    (gs : List (AGateDesc nZ)) : Clause (nA + nB + nZ) → List (AGateDesc nZ) × Nat
  | [] => (gs, 0)
  | l :: rest =>
      if isClauseDecomposed S l rest then
        let (gs1, rNode) := compileClauseA S s activeX activeZ gs rest
        let vNode : Nat :=
          if hx : l.var.val < nA then DagLayout.xNode (findIdxOf ⟨l.var.val, hx⟩ activeX)
          else if hz : nA + nB ≤ l.var.val then
            DagLayout.aGateNode s (findIdxOf ⟨l.var.val - (nA + nB), by omega⟩ activeZ)
          else 0
        if l.sign then
          let lNeg := DagLayout.aGateNode s gs1.length
          let clN := DagLayout.aGateNode s (gs1.length + 1)
          (gs1 ++ [.fixed vNode 0, .fixed lNeg rNode], clN)
        else
          let lPos := DagLayout.aGateNode s gs1.length
          let lNeg := DagLayout.aGateNode s (gs1.length + 1)
          let clN := DagLayout.aGateNode s (gs1.length + 2)
          (gs1 ++ [.fixed vNode 0, .fixed lPos 0, .fixed lNeg rNode], clN)
      else (gs, 1)

/-- Number of decomposed prefix literals in clause `c` before hitting `[]` or an opaque suffix. -/
def decPrefixLen {N0 W_R M E : Nat} (S : List (FregeFormula ((N0 + W_R + M) + E))) :
    Clause N0 → Nat
  | [] => 0
  | l :: rest => if isClauseDecomposed S l rest then 1 + decPrefixLen S rest else 0

/-- Every decomposed suffix of `c` belongs to `S` and has strictly decreasing `formSize`, so
`decPrefixLen S c ≤ S.length` unconditionally (even when `c.length ≫ S.length`)! -/
theorem decPrefixLen_le_card {N0 W_R M E : Nat}
    (S : List (FregeFormula ((N0 + W_R + M) + E))) (c : Clause N0) :
    decPrefixLen S c ≤ S.length := by
  have hSub : ∀ (c : Clause N0),
      ∃ L : List (FregeFormula ((N0 + W_R + M) + E)),
        L.length = decPrefixLen S c ∧
        (∀ φ ∈ L, φ ∈ S) ∧
        (∀ φ ∈ L, formSize φ ≤ formSize (liftFormula E (liftClause W_R M c))) ∧
        L.Nodup := by
    intro c; induction c with
    | nil => exact ⟨[], rfl, (fun _ h => by cases h), (fun _ h => by cases h), List.nodup_nil⟩
    | cons l rest ih =>
        dsimp only [decPrefixLen]
        split_ifs with hd
        · obtain ⟨L, hLen, hMem, hSz, hNd⟩ := ih
          let cur := liftFormula E (liftClause W_R M (l :: rest))
          have hCurMem : cur ∈ S := (of_decide_eq_true hd).1
          have hCurGt : formSize (liftFormula E (liftClause W_R M rest)) < formSize cur := by
            dsimp only [cur]
            rw [liftFormula_liftClause_cons]
            dsimp only [fregeOr, FregeFormula.neg, formSize]
            omega
          have hNotMem : cur ∉ L := fun h => by
            have := hSz cur h; omega
          refine ⟨cur :: L, by simp [hLen]; omega, fun φ hφ => ?_, fun φ hφ => ?_, List.nodup_cons.mpr ⟨hNotMem, hNd⟩⟩
          · rcases List.mem_cons.mp hφ with rfl | h'
            · exact hCurMem
            · exact hMem φ h'
          · rcases List.mem_cons.mp hφ with rfl | h'
            · exact Nat.le_refl _
            · exact Nat.le_of_lt (Nat.lt_of_le_of_lt (hSz φ h') hCurGt)
        · exact ⟨[], rfl, (fun _ h => by cases h), (fun _ h => by cases h), List.nodup_nil⟩
  obtain ⟨L, hLen, hMem, _, hNd⟩ := hSub c
  -- Pigeonhole on nodup sublist `L` with elements in `S`: `L.length ≤ S.length`.
  have hLenLe : ∀ (A B : List (FregeFormula ((N0 + W_R + M) + E))),
      A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length := by
    intro A; induction A with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons a rest ih =>
        intro B hN hM
        rcases List.nodup_cons.mp hN with ⟨haNot, hRestN⟩
        have haB : a ∈ B := hM a List.mem_cons_self
        have hSub : ∀ x ∈ rest, x ∈ B.erase a := fun x hx =>
          (List.mem_erase_of_ne (by rintro rfl; exact haNot hx)).mpr (hM x (List.mem_cons_of_mem a hx))
        have h1 := ih (B.erase a) hRestN hSub
        have h2 : (B.erase a).length + 1 = B.length := by
          rw [List.length_erase_of_mem haB]
          have : 0 < B.length := List.length_pos_of_mem haB
          omega
        simp only [List.length_cons]; omega
  rw [← hLen]; exact hLenLe L S hNd hMem

/-- Gate-count bound (`≤ gs.length + 3 * decPrefixLen S c`) for `compileClauseA`. -/
theorem compileClauseA_len_le {nA nB nZ W_R M E : Nat}
    (S : List (FregeFormula (((nA + nB + nZ) + W_R + M) + E)))
    (s : Nat) (activeX : List (Fin nA)) (activeZ : List (Fin nZ))
    (gs : List (AGateDesc nZ)) (c : Clause (nA + nB + nZ)) :
    (compileClauseA S s activeX activeZ gs c).1.length ≤ gs.length + 3 * decPrefixLen S c := by
  induction c generalizing gs with
  | nil => simp [compileClauseA, decPrefixLen]
  | cons l rest ih =>
      dsimp only [compileClauseA, decPrefixLen]
      by_cases hd : isClauseDecomposed S l rest = true
      · simp only [hd, ↓reduceIte]
        have hih := ih gs
        cases hsg : l.sign <;>
          (simp only [hsg, Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_cons, List.length_nil]; omega)
      · simp only [hd, ↓reduceIte]; exact Nat.le_refl _

/-- Wire produced at position `pos` of `mkEncCircuit s m aGates`. -/
private def encWireAt {nZ : Nat} (s : Nat) (aGates : List (AGateDesc nZ)) (pos : Nat) : InterpWire nZ :=
  let i := pos / (2 * (2 + 2 * s))
  let rem := pos % (2 * (2 + 2 * s))
  let isR := decide (2 + 2 * s ≤ rem)
  let k := rem % (2 + 2 * s)
  if i < s ∧ k < DagLayout.aGateNode s i then
    match aGates.getD i (.fixed 1 1) with
    | .zBit zk =>
        if isR then
          if k = 0 then .lit zk false
          else if k = 1 then .lit zk true
          else .const false
        else .const (decide (k = 1))
    | .fixed l r => .const (decide (k = cond isR r l))
  else .const false

/-- Build the zero-gate `MultiCircuit nZ m` encoding `aGates : List (AGateDesc nZ)` (padded to `s`
with `1 → 1`) into the shared-input slice of length `m` (`8 * s^2 ≤ m`). -/
def mkEncCircuit {nZ : Nat} (s m : Nat) (aGates : List (AGateDesc nZ)) : MultiCircuit nZ m where
  gates := []
  outputs := (List.finRange m).map (fun p => encWireAt s aGates p.val)
  outputs_len := by simp

/-- `mkEncCircuit` is a well-formed zero-gate `MultiCircuit`. -/
theorem mkEncCircuit_wf {nZ : Nat} (s m : Nat) (aGates : List (AGateDesc nZ)) :
    (mkEncCircuit s m aGates).WellFormed := by
  refine ⟨fun w hw => ?_, fun _ h => by cases h⟩
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hw
  dsimp only [encWireAt]
  by_cases hc : p.val / (2 * (2 + 2 * s)) < s ∧
      p.val % (2 * (2 + 2 * s)) % (2 + 2 * s) < DagLayout.aGateNode s (p.val / (2 * (2 + 2 * s)))
  · simp only [hc, ↓reduceIte]
    cases aGates.getD (p.val / (2 * (2 + 2 * s))) (.fixed 1 1) with
    | zBit _ => dsimp only; split_ifs <;> rfl
    | fixed _ _ => rfl
  · simp only [hc, ↓reduceIte]; rfl

/-- Exact circuit size `m` of `mkEncCircuit s m aGates`. -/
theorem mkEncCircuit_size {nZ : Nat} (s m : Nat) (aGates : List (AGateDesc nZ)) :
    (mkEncCircuit s m aGates).size = m := by
  simp [MultiCircuit.size, mkEncCircuit]

/-- Exact bit-readback of `mkEncCircuit`: at every `zChildBit s i k isR` (`i < s`, `k < aGateNode s i`),
`(mkEncCircuit ...).evalAssign z` equals the one-hot indicator of `(aGates.getD i (.fixed 1 1)).evalChildren z`. -/
theorem mkEncCircuit_eval_zChildBit {nZ : Nat} (s m : Nat) (hs : 0 < s) (h8s : 8 * (s * s) ≤ m)
    (aGates : List (AGateDesc nZ)) (z : Assignment nZ)
    (i : Nat) (hi : i < s) (k : Nat) (hk : k < DagLayout.aGateNode s i) (isR : Bool) :
    (mkEncCircuit s m aGates).evalAssign z
      ⟨DagLayout.zChildBit s i k isR,
        DagLayout.zChildBit_lt hs h8s hi (by dsimp only [DagLayout.aGateNode] at hk; omega) isR⟩ =
      decide (k = cond isR ((aGates.getD i (.fixed 1 1)).evalChildren z).2
                           ((aGates.getD i (.fixed 1 1)).evalChildren z).1) := by
  have h4sPos : 0 < 2 * (2 + 2 * s) := by omega
  have hkLt2 : k < 2 + 2 * s := by dsimp only [DagLayout.aGateNode] at hk; omega
  have hRemLt : (if isR = true then 2 + 2 * s else 0) + k < 2 * (2 + 2 * s) := by
    cases isR <;> (simp; omega)
  have hPos : DagLayout.zChildBit s i k isR = i * (2 * (2 + 2 * s)) + ((if isR = true then 2 + 2 * s else 0) + k) := by
    dsimp only [DagLayout.zChildBit]; omega
  have hdiv : DagLayout.zChildBit s i k isR / (2 * (2 + 2 * s)) = i := by
    rw [hPos, Nat.mul_comm i (2 * (2 + 2 * s)), Nat.mul_add_div h4sPos, Nat.div_eq_of_lt hRemLt, Nat.add_zero]
  have hmod : DagLayout.zChildBit s i k isR % (2 * (2 + 2 * s)) = (if isR = true then 2 + 2 * s else 0) + k := by
    rw [hPos, Nat.mul_comm i (2 * (2 + 2 * s)), Nat.mul_add_mod, Nat.mod_eq_of_lt hRemLt]
  have hisR : decide (2 + 2 * s ≤ DagLayout.zChildBit s i k isR % (2 * (2 + 2 * s))) = isR := by
    rw [hmod]; cases isR
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact decide_eq_false (by omega)
    · simp only [↓reduceIte]; exact decide_eq_true (by omega)
  have hkMod : DagLayout.zChildBit s i k isR % (2 * (2 + 2 * s)) % (2 + 2 * s) = k := by
    rw [hmod]; cases isR
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.mod_eq_of_lt hkLt2]
    · simp only [↓reduceIte, Nat.add_mod_left, Nat.mod_eq_of_lt hkLt2]
  have hEval : (mkEncCircuit s m aGates).evalAssign z
      ⟨DagLayout.zChildBit s i k isR,
        DagLayout.zChildBit_lt hs h8s hi (by dsimp only [DagLayout.aGateNode] at hk; omega) isR⟩ =
      (encWireAt s aGates (DagLayout.zChildBit s i k isR)).eval z [] := by
    dsimp only [MultiCircuit.evalAssign, mkEncCircuit]
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_finRange]
    rfl
  rw [hEval]
  dsimp only [encWireAt]
  rw [hdiv, hisR, hkMod]
  have hcond : i < s ∧ k < DagLayout.aGateNode s i := ⟨hi, hk⟩
  simp only [hcond.1, hcond.2, and_self, ↓reduceIte]
  cases hg : aGates.getD i (.fixed 1 1) with
  | fixed l r =>
      dsimp only [AGateDesc.evalChildren]
      cases isR <;> rfl
  | zBit zk =>
      dsimp only [AGateDesc.evalChildren]
      cases isR
      · simp [InterpWire.eval]
      · simp only [↓reduceIte, Bool.cond_true]
        by_cases hk0 : k = 0
        · subst hk0; simp only [↓reduceIte, InterpWire.eval]; by_cases hz : z zk = true <;> simp [hz]
        · by_cases hk1 : k = 1
          · subst hk1; simp only [hk0, ↓reduceIte, InterpWire.eval]; by_cases hz : z zk = true <;> simp [hz]
          · simp only [hk0, hk1, ↓reduceIte, InterpWire.eval]; by_cases hz : z zk = true <;> simp [hz, hk0, hk1]

/-! ### 4.3 `A`-Side Soundness, Forward Block, Active DAG Allocation, & `B`-Side Proof Compilation -/

/-- Conjoin a list of `A`-side node indices into a single `A`-side node (`3` gates per pair). -/
def conjNodesA {nZ : Nat} (s : Nat) (gs : List (AGateDesc nZ)) :
    List Nat → List (AGateDesc nZ) × Nat
  | [] => (gs, 1)
  | [c] => (gs, c)
  | c :: rest =>
      let (gs1, r) := conjNodesA s gs rest
      let nb := DagLayout.aGateNode s gs1.length
      let ab := DagLayout.aGateNode s (gs1.length + 1)
      let andN := DagLayout.aGateNode s (gs1.length + 2)
      (gs1 ++ [.fixed r 0, .fixed c nb, .fixed ab 0], andN)

/-- Gate-count bound (`≤ gs.length + 3 * cs.length`) for `conjNodesA`. -/
theorem conjNodesA_len_le {nZ : Nat} (s : Nat) (gs : List (AGateDesc nZ)) (cs : List Nat) :
    (conjNodesA s gs cs).1.length ≤ gs.length + 3 * cs.length := by
  induction cs generalizing gs with
  | nil => simp [conjNodesA]
  | cons c rest ih =>
      cases rest with
      | nil => simp [conjNodesA]
      | cons c2 rest2 =>
          dsimp only [conjNodesA]
          have := ih gs
          simp only [List.length_append, List.length_cons, List.length_nil] at *
          omega

/-- Compile all clauses in `clausesA` sequentially into `AGateDesc nZ`, returning `(gs', clNodes)`. -/
def compileClausesAList {nA nB nZ W_R M E : Nat}
    (S : List (FregeFormula (((nA + nB + nZ) + W_R + M) + E)))
    (s : Nat) (activeX : List (Fin nA)) (activeZ : List (Fin nZ))
    (gs : List (AGateDesc nZ)) : CNF (nA + nB + nZ) → List (AGateDesc nZ) × List Nat
  | [] => (gs, [])
  | c :: rest =>
      let (gs1, n1) := compileClauseA S s activeX activeZ gs c
      let (gs2, ns) := compileClausesAList S s activeX activeZ gs1 rest
      (gs2, n1 :: ns)

/-- Gate-count bound (`≤ gs.length + 3 * cs.length * S.length`) for `compileClausesAList`. -/
theorem compileClausesAList_len_le {nA nB nZ W_R M E : Nat}
    (S : List (FregeFormula (((nA + nB + nZ) + W_R + M) + E)))
    (s : Nat) (activeX : List (Fin nA)) (activeZ : List (Fin nZ))
    (gs : List (AGateDesc nZ)) (cs : CNF (nA + nB + nZ)) :
    (compileClausesAList S s activeX activeZ gs cs).1.length ≤
      gs.length + 3 * cs.length * S.length := by
  induction cs generalizing gs with
  | nil => simp [compileClausesAList]
  | cons c rest ih =>
      dsimp only [compileClausesAList]
      have h1 := compileClauseA_len_le S s activeX activeZ gs c
      have hdec := decPrefixLen_le_card S c
      have h2 := ih (compileClauseA S s activeX activeZ gs c).1
      simp only [List.length_cons, Nat.mul_add, Nat.add_mul] at *
      omega

/-- Prefix preservation of `compileClauseA` (`gs` is a prefix of the output). -/
theorem compileClauseA_prefix {nA nB nZ W_R M E : Nat}
    (S : List (FregeFormula (((nA + nB + nZ) + W_R + M) + E)))
    (s : Nat) (activeX : List (Fin nA)) (activeZ : List (Fin nZ))
    (gs : List (AGateDesc nZ)) (c : Clause (nA + nB + nZ)) :
    gs.length ≤ (compileClauseA S s activeX activeZ gs c).1.length ∧
    (∀ i, i < gs.length → (compileClauseA S s activeX activeZ gs c).1.getD i (.fixed 1 1) = gs.getD i (.fixed 1 1)) ∧
    (compileClauseA S s activeX activeZ gs c).2 < DagLayout.aGateNode s (compileClauseA S s activeX activeZ gs c).1.length := by
  induction c generalizing gs with
  | nil =>
      refine ⟨Nat.le_refl _, fun _ _ => rfl, ?_⟩
      dsimp only [compileClauseA, DagLayout.aGateNode]; omega
  | cons l rest ih =>
      dsimp only [compileClauseA]
      by_cases hd : isClauseDecomposed S l rest = true
      · simp only [hd, ↓reduceIte]
        obtain ⟨hL, hP, _⟩ := ih gs
        cases hsg : l.sign <;> simp only [hsg, Bool.false_eq_true, ↓reduceIte]
        · refine ⟨by simp; omega, fun i hi => ?_, by dsimp only [DagLayout.aGateNode]; simp⟩
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (Nat.lt_of_lt_of_le hi hL),
            ← List.getD_eq_getElem?_getD, hP i hi]
        · refine ⟨by simp; omega, fun i hi => ?_, by dsimp only [DagLayout.aGateNode]; simp⟩
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (Nat.lt_of_lt_of_le hi hL),
            ← List.getD_eq_getElem?_getD, hP i hi]
      · simp only [hd, Bool.false_eq_true, ↓reduceIte]
        exact ⟨Nat.le_refl _, fun _ _ => trivial, by dsimp only [DagLayout.aGateNode]; omega⟩

/-- Prefix preservation of `compileClausesAList`. -/
theorem compileClausesAList_prefix {nA nB nZ W_R M E : Nat}
    (S : List (FregeFormula (((nA + nB + nZ) + W_R + M) + E)))
    (s : Nat) (activeX : List (Fin nA)) (activeZ : List (Fin nZ))
    (gs : List (AGateDesc nZ)) (cs : CNF (nA + nB + nZ)) :
    gs.length ≤ (compileClausesAList S s activeX activeZ gs cs).1.length ∧
    (∀ i, i < gs.length → (compileClausesAList S s activeX activeZ gs cs).1.getD i (.fixed 1 1) = gs.getD i (.fixed 1 1)) ∧
    (compileClausesAList S s activeX activeZ gs cs).2.length = cs.length ∧
    (∀ u ∈ (compileClausesAList S s activeX activeZ gs cs).2,
      u < DagLayout.aGateNode s (compileClausesAList S s activeX activeZ gs cs).1.length) := by
  induction cs generalizing gs with
  | nil => exact ⟨Nat.le_refl _, fun _ _ => rfl, rfl, fun _ h => by cases h⟩
  | cons c rest ih =>
      dsimp only [compileClausesAList]
      obtain ⟨hL1, hP1, hN1⟩ := compileClauseA_prefix S s activeX activeZ gs c
      obtain ⟨hL2, hP2, hLen2, hU2⟩ := ih (compileClauseA S s activeX activeZ gs c).1
      refine ⟨Nat.le_trans hL1 hL2, fun i hi => (hP2 i (Nat.lt_of_lt_of_le hi hL1)).trans (hP1 i hi),
        by simp [hLen2], fun u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl | h'
      · dsimp only [DagLayout.aGateNode] at hN1 ⊢; omega
      · exact hU2 u h'

/-- Prefix preservation of `conjNodesA`. -/
theorem conjNodesA_prefix {nZ : Nat} (s : Nat) (gs : List (AGateDesc nZ)) (cs : List Nat)
    (hcs : ∀ u ∈ cs, u < DagLayout.aGateNode s gs.length) :
    gs.length ≤ (conjNodesA s gs cs).1.length ∧
    (∀ i, i < gs.length → (conjNodesA s gs cs).1.getD i (.fixed 1 1) = gs.getD i (.fixed 1 1)) ∧
    (conjNodesA s gs cs).2 < DagLayout.aGateNode s (conjNodesA s gs cs).1.length := by
  induction cs generalizing gs with
  | nil => exact ⟨Nat.le_refl _, fun _ _ => rfl, by dsimp only [conjNodesA, DagLayout.aGateNode]; omega⟩
  | cons c rest ih =>
      cases rest with
      | nil =>
          exact ⟨Nat.le_refl _, fun _ _ => rfl, hcs c List.mem_cons_self⟩
      | cons c2 rest2 =>
          dsimp only [conjNodesA]
          obtain ⟨hL, hP, _⟩ := ih gs (fun u hu => hcs u (List.mem_cons_of_mem c hu))
          refine ⟨by simp; omega, fun i hi => ?_, by dsimp only [DagLayout.aGateNode]; simp⟩
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (Nat.lt_of_lt_of_le hi hL),
            ← List.getD_eq_getElem?_getD, hP i hi]

/-- One-step semantic evaluation of `DagLayout.evalImpCircA` when `z'` is produced by `mkEncCircuit`. -/
theorem evalImpCircA_mkEnc_step {nZ : Nat} (s m : Nat) (hs : 0 < s) (h8s : 8 * (s * s) ≤ m)
    (aGates : List (AGateDesc nZ)) (wA : Assignment s) (z : Assignment nZ) :
    let z' := (mkEncCircuit s m aGates).evalAssign z
    let vs := DagLayout.evalImpCircA hs h8s wA z' (2 + 2 * s)
    vs.getD 0 false = false ∧
    vs.getD 1 false = true ∧
    (∀ (i : Nat) (hi : i < s), vs.getD (DagLayout.xNode i) false = wA ⟨i, hi⟩) ∧
    (∀ (i : Nat), i < s →
      let (l, r) := (aGates.getD i (.fixed 1 1)).evalChildren z
      l < DagLayout.aGateNode s i → r < DagLayout.aGateNode s i →
      vs.getD (DagLayout.aGateNode s i) false = ((!vs.getD l false) || vs.getD r false)) := by
  intro z' vs
  have hPrefLe : ∀ (k j : Nat), j < k → k ≤ 2 + 2 * s →
      (DagLayout.evalImpCircA hs h8s wA z' k).getD j false = vs.getD j false := by
    intro k j hjk hle
    have hStep : ∀ (t : Nat), j < t →
        (DagLayout.evalImpCircA hs h8s wA z' (t + 1)).getD j false =
          (DagLayout.evalImpCircA hs h8s wA z' t).getD j false := fun t hj => by
      dsimp only [DagLayout.evalImpCircA]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by rw [DagLayout.evalImpCircA_length]; exact hj)]
    have hUp : ∀ d, (DagLayout.evalImpCircA hs h8s wA z' (k + d)).getD j false =
        (DagLayout.evalImpCircA hs h8s wA z' k).getD j false := by
      intro d; induction d with
      | zero => rfl
      | succ d ih => rw [← Nat.add_assoc, hStep (k + d) (by omega), ih]
    have := hUp (2 + 2 * s - k)
    rw [Nat.add_sub_cancel' hle] at this
    exact this.symm
  have hAt : ∀ (k : Nat) (hk : k < 2 + 2 * s),
      vs.getD k false =
        (DagLayout.evalImpCircA hs h8s wA z' (k + 1)).getD k false := fun k hk =>
    (hPrefLe (k + 1) k (Nat.lt_succ_self k) hk).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hAt 0 (by omega)]
    rfl
  · rw [hAt 1 (by omega)]
    rfl
  · intro i hi
    rw [hAt (DagLayout.xNode i) (by dsimp only [DagLayout.xNode]; omega)]
    dsimp only [DagLayout.evalImpCircA, DagLayout.xNode]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [DagLayout.evalImpCircA_length]),
      DagLayout.evalImpCircA_length, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    simp only [show ¬ (2 + i = 0) by omega, show ¬ (2 + i = 1) by omega, show 2 + i < 2 + s by omega, ↓reduceIte, ↓reduceDIte]
    congr 1; apply Fin.ext; dsimp; omega
  · intro i hi
    have hlt2 : DagLayout.aGateNode s i < 2 + 2 * s := by dsimp only [DagLayout.aGateNode]; omega
    intro hl hr
    let l := ((aGates.getD i (.fixed 1 1)).evalChildren z).1
    let r := ((aGates.getD i (.fixed 1 1)).evalChildren z).2
    change vs.getD (DagLayout.aGateNode s i) false = ((!vs.getD l false) || vs.getD r false)
    rw [hAt (DagLayout.aGateNode s i) hlt2]
    dsimp only [DagLayout.evalImpCircA]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [DagLayout.evalImpCircA_length]),
      DagLayout.evalImpCircA_length, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    have h0 : ¬ (DagLayout.aGateNode s i = 0) := by dsimp only [DagLayout.aGateNode]; omega
    have h1 : ¬ (DagLayout.aGateNode s i = 1) := by dsimp only [DagLayout.aGateNode]; omega
    have h2 : ¬ (DagLayout.aGateNode s i < 2 + s) := by dsimp only [DagLayout.aGateNode]; omega
    simp only [h0, h1, h2, hlt2, ↓reduceIte, ↓reduceDIte]
    have hSide : ∀ (isR : Bool) (target : Nat) (ht : target < DagLayout.aGateNode s i),
        target = cond isR r l →
        (List.finRange (DagLayout.aGateNode s i)).any (fun j =>
          z' ⟨DagLayout.zChildBit s (DagLayout.aGateNode s i - (2 + s)) j.val isR,
             DagLayout.zChildBit_lt hs h8s (by dsimp only [DagLayout.aGateNode]; omega)
                  (Nat.lt_trans j.isLt hlt2) isR⟩ &&
          (DagLayout.evalImpCircA hs h8s wA z' (DagLayout.aGateNode s i)).getD j.val false) =
        vs.getD target false := fun isR target ht htEq => by
      have hSub : DagLayout.aGateNode s i - (2 + s) = i := by dsimp only [DagLayout.aGateNode]; omega
      have hBit : ∀ j : Fin (DagLayout.aGateNode s i),
          z' ⟨DagLayout.zChildBit s (DagLayout.aGateNode s i - (2 + s)) j.val isR,
             DagLayout.zChildBit_lt hs h8s (by dsimp only [DagLayout.aGateNode]; omega)
                  (Nat.lt_trans j.isLt hlt2) isR⟩ = decide (j.val = target) := fun j => by
        have hEqFin : (⟨DagLayout.zChildBit s (DagLayout.aGateNode s i - (2 + s)) j.val isR,
              DagLayout.zChildBit_lt hs h8s (by dsimp only [DagLayout.aGateNode]; omega)
                (Nat.lt_trans j.isLt hlt2) isR⟩ : Fin m) =
            ⟨DagLayout.zChildBit s i j.val isR,
              DagLayout.zChildBit_lt hs h8s hi (Nat.lt_trans j.isLt hlt2) isR⟩ := by
          apply Fin.ext; dsimp only; rw [hSub]
        rw [hEqFin]
        dsimp only [z']
        rw [mkEncCircuit_eval_zChildBit s m hs h8s aGates z i hi j.val j.isLt isR, ← htEq]
      cases hval : vs.getD target false
      · rw [Bool.eq_false_iff]; intro hany
        obtain ⟨j, _, hj⟩ := List.any_eq_true.mp hany
        rw [Bool.and_eq_true, hBit j] at hj
        have hjeq : j.val = target := of_decide_eq_true hj.1
        rw [hPrefLe (DagLayout.aGateNode s i) j.val j.isLt (Nat.le_of_lt hlt2), hjeq, hval] at hj
        cases hj.2
      · refine List.any_eq_true.mpr ⟨⟨target, ht⟩, List.mem_finRange _, ?_⟩
        rw [Bool.and_eq_true, hBit ⟨target, ht⟩, decide_eq_true rfl,
          hPrefLe (DagLayout.aGateNode s i) target ht (Nat.le_of_lt hlt2), hval]
        exact ⟨rfl, rfl⟩
    have hL := hSide false l hl (by dsimp only [Bool.cond_false])
    have hR := hSide true r hr (by dsimp only [Bool.cond_true])
    rw [hL, hR]

/-- A list of `FregeFormula` is closed under one-pass literal decomposition `litCloseOne`. -/
def IsLitClosed {N : Nat} (S : List (FregeFormula N)) : Prop :=
  ∀ φ ∈ S, ∀ ψ ∈ litCloseOne φ, ψ ∈ S

/-- `compileClauseA` soundness: if `c` is an `A`-clause satisfied by `(x, z)`, then its compiled
`A`-side implication-DAG node evaluates to `true` under `evalImpCircA`. -/
theorem compileClauseA_sound {nA nB nZ W_R M E : Nat}
    (S : List (FregeFormula (((nA + nB + nZ) + W_R + M) + E)))
    (hLit : IsLitClosed S)
    (s m : Nat) (hs : 0 < s) (h8s : 8 * (s * s) ≤ m)
    (activeX : List (Fin nA)) (activeZ : List (Fin nZ))
    (hXLen : activeX.length ≤ s)
    (hXMem : ∀ v : Fin nA, FregeFormula.var ⟨v.val, by omega⟩ ∈ S → v ∈ activeX)
    (hZMem : ∀ v : Fin nZ, FregeFormula.var ⟨nA + nB + v.val, by omega⟩ ∈ S → v ∈ activeZ)
    (x : Assignment nA) (z : Assignment nZ)
    (wA : Assignment s)
    (hwA : ∀ (i : Nat) (hi : i < activeX.length), wA ⟨i, Nat.lt_of_lt_of_le hi hXLen⟩ = x activeX[i])
    (aGates : List (AGateDesc nZ))
    (hZPref : activeZ.length ≤ aGates.length ∧
      ∀ (j : Nat) (hj : j < activeZ.length), aGates.getD j (.fixed 1 1) = .zBit activeZ[j])
    (gs : List (AGateDesc nZ)) (hZGs : activeZ.length ≤ gs.length)
    (c : Clause (nA + nB + nZ)) (hcA : isAClause nA nB nZ c = true)
    (hPref : (compileClauseA S s activeX activeZ gs c).1.length ≤ s ∧
      ∀ i, i < (compileClauseA S s activeX activeZ gs c).1.length →
        aGates.getD i (.fixed 1 1) = (compileClauseA S s activeX activeZ gs c).1.getD i (.fixed 1 1))
    (hSat : c.eval (splitAssign x (fun _ => false) z) = true) :
    let z' := (mkEncCircuit s m aGates).evalAssign z
    let vs := DagLayout.evalImpCircA hs h8s wA z' (2 + 2 * s)
    vs.getD (compileClauseA S s activeX activeZ gs c).2 false = true := by
  intro z' vs
  have hStep := evalImpCircA_mkEnc_step s m hs h8s aGates wA z
  change vs.getD 0 false = false ∧ vs.getD 1 false = true ∧
    (∀ (i : Nat) (hi : i < s), vs.getD (DagLayout.xNode i) false = wA ⟨i, hi⟩) ∧
    (∀ (i : Nat), i < s →
      let (l, r) := (aGates.getD i (.fixed 1 1)).evalChildren z
      l < DagLayout.aGateNode s i → r < DagLayout.aGateNode s i →
      vs.getD (DagLayout.aGateNode s i) false = ((!vs.getD l false) || vs.getD r false)) at hStep
  have hFixed : ∀ (i : Nat) (hi : i < s) (l r : Nat),
      aGates.getD i (.fixed 1 1) = .fixed l r →
      l < DagLayout.aGateNode s i → r < DagLayout.aGateNode s i →
      vs.getD (DagLayout.aGateNode s i) false = ((!vs.getD l false) || vs.getD r false) := fun i hi l r hg hl hr => by
    have h := hStep.2.2.2 i hi
    rw [hg] at h
    exact h hl hr
  have hZEval : ∀ (j : Nat) (hj : j < activeZ.length),
      vs.getD (DagLayout.aGateNode s j) false = z activeZ[j] := fun j hj => by
    have hjS : j < s := by
      have hL := (compileClauseA_prefix S s activeX activeZ gs c).1
      omega
    have h := hStep.2.2.2 j hjS
    rw [hZPref.2 j hj] at h
    dsimp only [AGateDesc.evalChildren] at h
    have h1lt : 1 < DagLayout.aGateNode s j := by dsimp only [DagLayout.aGateNode]; omega
    have hrlt : (if z activeZ[j] = true then 1 else 0) < DagLayout.aGateNode s j := by
      dsimp only [DagLayout.aGateNode]; split_ifs <;> omega
    rw [h h1lt hrlt, hStep.2.1]
    cases hz : z activeZ[j] <;> simp only [hz, ↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.false_or, hStep.1, hStep.2.1]
  induction c generalizing gs with
  | nil => simp [Clause.eval] at hSat
  | cons l rest ih =>
      dsimp only [compileClauseA] at hPref ⊢
      by_cases hd : isClauseDecomposed S l rest = true
      · simp only [hd, ↓reduceIte] at hPref ⊢
        have hDec := of_decide_eq_true hd
        have hVarMem : FregeFormula.var ⟨l.var.val, by omega⟩ ∈ S := by
          have hln := hDec.2.1
          dsimp only [liftedLitForm, FregeFormula.neg] at hln
          cases hsg : l.sign
          · rw [hsg] at hln; simp only [Bool.false_eq_true, ↓reduceIte] at hln
            exact hLit _ hln _ (by simp [litCloseOne])
          · rw [hsg] at hln; simp only [↓reduceIte] at hln
            exact hLit _ hln _ (by simp [litCloseOne])
        have hACons : isVarY nA nB nZ l.var = false ∧ isAClause nA nB nZ rest = true := by
          simpa [isAClause, Bool.and_eq_true] using hcA
        have hNotY : ¬ (nA ≤ l.var.val ∧ l.var.val < nA + nB) := by
          intro h; have : isVarY nA nB nZ l.var = true := by
            dsimp only [isVarY]; exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true h.1, decide_eq_true h.2⟩
          rw [hACons.1] at this; cases this
        set res1 := compileClauseA S s activeX activeZ gs rest
        have hPre1 := compileClauseA_prefix S s activeX activeZ gs rest
        let vNode : Nat :=
          if hx : l.var.val < nA then DagLayout.xNode (findIdxOf ⟨l.var.val, hx⟩ activeX)
          else if hz : nA + nB ≤ l.var.val then
            DagLayout.aGateNode s (findIdxOf ⟨l.var.val - (nA + nB), by omega⟩ activeZ)
          else 0
        have hvLt : vNode < DagLayout.aGateNode s res1.1.length := by
          dsimp only [vNode]
          by_cases hx : l.var.val < nA
          · simp only [hx, ↓reduceDIte]
            have hmem := hXMem ⟨l.var.val, hx⟩ hVarMem
            have hlt := findIdxOf_lt hmem
            dsimp only [DagLayout.xNode, DagLayout.aGateNode]; omega
          · have hz : nA + nB ≤ l.var.val := by omega
            simp only [hx, hz, ↓reduceDIte]
            have hmem := hZMem ⟨l.var.val - (nA + nB), by omega⟩ (by
              have hEq : (⟨nA + nB + (l.var.val - (nA + nB)), by omega⟩ : Fin (((nA + nB + nZ) + W_R + M) + E)) =
                  ⟨l.var.val, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hEq]; exact hVarMem)
            have hlt := findIdxOf_lt hmem
            have hLeRes : activeZ.length ≤ res1.1.length := Nat.le_trans hZGs hPre1.1
            dsimp only [DagLayout.aGateNode]; omega
        have hvEval : vs.getD vNode false = splitAssign x (fun _ => false) z l.var := by
          dsimp only [vNode, splitAssign]
          by_cases hx : l.var.val < nA
          · simp only [hx, ↓reduceDIte]
            have hmem := hXMem ⟨l.var.val, hx⟩ hVarMem
            have hlt := findIdxOf_lt hmem
            rw [hStep.2.2.1 _ (Nat.lt_of_lt_of_le hlt hXLen), hwA _ hlt, getElem_findIdxOf hmem]
          · have hz : nA + nB ≤ l.var.val := by omega
            have hnb : ¬ (l.var.val < nA + nB) := by omega
            simp only [hx, hz, hnb, ↓reduceDIte]
            have hmem := hZMem ⟨l.var.val - (nA + nB), by omega⟩ (by
              have hEq : (⟨nA + nB + (l.var.val - (nA + nB)), by omega⟩ : Fin (((nA + nB + nZ) + W_R + M) + E)) =
                  ⟨l.var.val, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hEq]; exact hVarMem)
            have hlt := findIdxOf_lt hmem
            rw [hZEval _ hlt, getElem_findIdxOf hmem]
        have hSatOr : Lit.eval l (splitAssign x (fun _ => false) z) = true ∨
            Clause.eval rest (splitAssign x (fun _ => false) z) = true := by
          simpa [Clause.eval, Bool.or_eq_true] using hSat
        cases hsg : l.sign
        · -- `l.sign = false`: `lPos = vNode → 0`, `lNeg = lPos → 0`, `clN = lNeg → rNode`.
          simp only [hsg, Bool.false_eq_true, ↓reduceIte] at hPref ⊢
          have hLenLe : res1.1.length + 3 ≤ s := by
            have := hPref.1; simp only [List.length_append, List.length_cons, List.length_nil] at this; exact this
          have hGate0 : aGates.getD res1.1.length (.fixed 1 1) = .fixed vNode 0 := by
            have h := hPref.2 res1.1.length (by simp)
            rw [h, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
            rfl
          have hGate1 : aGates.getD (res1.1.length + 1) (.fixed 1 1) = .fixed (DagLayout.aGateNode s res1.1.length) 0 := by
            have h := hPref.2 (res1.1.length + 1) (by simp)
            rw [h, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
              show res1.1.length + 1 - res1.1.length = 1 by omega]
            rfl
          have hGate2 : aGates.getD (res1.1.length + 2) (.fixed 1 1) =
              .fixed (DagLayout.aGateNode s (res1.1.length + 1)) res1.2 := by
            have h := hPref.2 (res1.1.length + 2) (by simp)
            rw [h, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
              show res1.1.length + 2 - res1.1.length = 2 by omega]
            rfl
          have hEv0 := hFixed res1.1.length (by omega) vNode 0 hGate0 hvLt (by dsimp only [DagLayout.aGateNode]; omega)
          have hEv1 := hFixed (res1.1.length + 1) (by omega) (DagLayout.aGateNode s res1.1.length) 0 hGate1
            (by dsimp only [DagLayout.aGateNode]; omega) (by dsimp only [DagLayout.aGateNode]; omega)
          have hEv2 := hFixed (res1.1.length + 2) (by omega) (DagLayout.aGateNode s (res1.1.length + 1)) res1.2 hGate2
            (by dsimp only [DagLayout.aGateNode]; omega)
            (by have h2 : res1.2 < DagLayout.aGateNode s res1.1.length := hPre1.2.2; dsimp only [DagLayout.aGateNode] at h2 ⊢; omega)
          rw [hEv2, hEv1, hEv0, hStep.1, hvEval]
          rcases hSatOr with hlT | hrT
          · dsimp only [Lit.eval] at hlT; rw [hsg] at hlT
            have hvf : splitAssign x (fun _ => false) z l.var = false := by
              cases h : splitAssign x (fun _ => false) z l.var <;> simp [h] at hlT ⊢
            rw [hvf]; rfl
          · have hPrefRest : res1.1.length ≤ s ∧ ∀ i, i < res1.1.length →
                aGates.getD i (.fixed 1 1) = res1.1.getD i (.fixed 1 1) := by
              refine ⟨by omega, fun i hi => ?_⟩
              have h := hPref.2 i (by simp; omega)
              rw [h, List.getD_eq_getElem?_getD, List.getElem?_append_left hi, ← List.getD_eq_getElem?_getD]
            have hrVal := ih gs hZGs hACons.2 hPrefRest hrT
            change vs.getD res1.2 false = true at hrVal
            rw [hrVal, Bool.or_true]
        · -- `l.sign = true`: `lNeg = vNode → 0`, `clN = lNeg → rNode`.
          simp only [hsg, ↓reduceIte] at hPref ⊢
          have hLenLe : res1.1.length + 2 ≤ s := by
            have := hPref.1; simp only [List.length_append, List.length_cons, List.length_nil] at this; exact this
          have hGate0 : aGates.getD res1.1.length (.fixed 1 1) = .fixed vNode 0 := by
            have h := hPref.2 res1.1.length (by simp)
            rw [h, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
            rfl
          have hGate1 : aGates.getD (res1.1.length + 1) (.fixed 1 1) =
              .fixed (DagLayout.aGateNode s res1.1.length) res1.2 := by
            have h := hPref.2 (res1.1.length + 1) (by simp)
            rw [h, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
              show res1.1.length + 1 - res1.1.length = 1 by omega]
            rfl
          have hEv0 := hFixed res1.1.length (by omega) vNode 0 hGate0 hvLt (by dsimp only [DagLayout.aGateNode]; omega)
          have hEv1 := hFixed (res1.1.length + 1) (by omega) (DagLayout.aGateNode s res1.1.length) res1.2 hGate1
            (by dsimp only [DagLayout.aGateNode]; omega)
            (by have h2 : res1.2 < DagLayout.aGateNode s res1.1.length := hPre1.2.2; dsimp only [DagLayout.aGateNode] at h2 ⊢; omega)
          rw [hEv1, hEv0, hStep.1, hvEval]
          rcases hSatOr with hlT | hrT
          · dsimp only [Lit.eval] at hlT; rw [hsg] at hlT
            have hvt : splitAssign x (fun _ => false) z l.var = true := by simpa using hlT
            rw [hvt]; rfl
          · have hPrefRest : res1.1.length ≤ s ∧ ∀ i, i < res1.1.length →
                aGates.getD i (.fixed 1 1) = res1.1.getD i (.fixed 1 1) := by
              refine ⟨by omega, fun i hi => ?_⟩
              have h := hPref.2 i (by simp; omega)
              rw [h, List.getD_eq_getElem?_getD, List.getElem?_append_left hi, ← List.getD_eq_getElem?_getD]
            have hrVal := ih gs hZGs hACons.2 hPrefRest hrT
            change vs.getD res1.2 false = true at hrVal
            rw [hrVal, Bool.or_true]
      · simp only [hd, Bool.false_eq_true, ↓reduceIte]
        exact hStep.2.1

/-- `compileClausesAList` soundness: every compiled clause node evaluates to `true` when `cs` is satisfied. -/
theorem compileClausesAList_sound {nA nB nZ W_R M E : Nat}
    (S : List (FregeFormula (((nA + nB + nZ) + W_R + M) + E)))
    (hLit : IsLitClosed S)
    (s m : Nat) (hs : 0 < s) (h8s : 8 * (s * s) ≤ m)
    (activeX : List (Fin nA)) (activeZ : List (Fin nZ))
    (hXLen : activeX.length ≤ s)
    (hXMem : ∀ v : Fin nA, FregeFormula.var ⟨v.val, by omega⟩ ∈ S → v ∈ activeX)
    (hZMem : ∀ v : Fin nZ, FregeFormula.var ⟨nA + nB + v.val, by omega⟩ ∈ S → v ∈ activeZ)
    (x : Assignment nA) (z : Assignment nZ)
    (wA : Assignment s)
    (hwA : ∀ (i : Nat) (hi : i < activeX.length), wA ⟨i, Nat.lt_of_lt_of_le hi hXLen⟩ = x activeX[i])
    (aGates : List (AGateDesc nZ))
    (hZPref : activeZ.length ≤ aGates.length ∧
      ∀ (j : Nat) (hj : j < activeZ.length), aGates.getD j (.fixed 1 1) = .zBit activeZ[j])
    (gs : List (AGateDesc nZ)) (hZGs : activeZ.length ≤ gs.length)
    (cs : CNF (nA + nB + nZ)) (hcsA : ∀ c ∈ cs, isAClause nA nB nZ c = true)
    (hPref : (compileClausesAList S s activeX activeZ gs cs).1.length ≤ s ∧
      ∀ i, i < (compileClausesAList S s activeX activeZ gs cs).1.length →
        aGates.getD i (.fixed 1 1) = (compileClausesAList S s activeX activeZ gs cs).1.getD i (.fixed 1 1))
    (hSat : cs.eval (splitAssign x (fun _ => false) z) = true) :
    let z' := (mkEncCircuit s m aGates).evalAssign z
    let vs := DagLayout.evalImpCircA hs h8s wA z' (2 + 2 * s)
    ∀ u ∈ (compileClausesAList S s activeX activeZ gs cs).2, vs.getD u false = true := by
  induction cs generalizing gs with
  | nil => intro z' vs u hu; cases hu
  | cons c rest ih =>
      intro z' vs u hu
      dsimp only [compileClausesAList] at hPref hu ⊢
      set res1 := compileClauseA S s activeX activeZ gs c
      have hP1 := compileClauseA_prefix S s activeX activeZ gs c
      have hP2 := compileClausesAList_prefix S s activeX activeZ res1.1 rest
      have hSatCons : Clause.eval c (splitAssign x (fun _ => false) z) = true ∧
          CNF.eval rest (splitAssign x (fun _ => false) z) = true := by
        simpa [CNF.eval, Bool.and_eq_true] using hSat
      rcases List.mem_cons.mp hu with rfl | hu'
      · have hPref1 : res1.1.length ≤ s ∧ ∀ i, i < res1.1.length →
            aGates.getD i (.fixed 1 1) = res1.1.getD i (.fixed 1 1) := by
          refine ⟨Nat.le_trans hP2.1 hPref.1, fun i hi => ?_⟩
          exact (hPref.2 i (Nat.lt_of_lt_of_le hi hP2.1)).trans (hP2.2.1 i hi)
        exact compileClauseA_sound S hLit s m hs h8s activeX activeZ hXLen hXMem hZMem x z wA hwA
          aGates hZPref gs hZGs c (hcsA c List.mem_cons_self) hPref1 hSatCons.1
      · exact ih res1.1 (Nat.le_trans hZGs hP1.1) (fun c' hc' => hcsA c' (List.mem_cons_of_mem c hc'))
          hPref hSatCons.2 u hu'

/-- `conjNodesA` soundness: if all input nodes evaluate to `true`, then their `A`-side conjunction
node evaluates to `true`. -/
theorem conjNodesA_sound {nZ : Nat} (s m : Nat) (hs : 0 < s) (h8s : 8 * (s * s) ≤ m)
    (wA : Assignment s) (z : Assignment nZ) (aGates : List (AGateDesc nZ))
    (gs : List (AGateDesc nZ)) (cs : List Nat)
    (hcsLt : ∀ u ∈ cs, u < DagLayout.aGateNode s gs.length)
    (hPref : (conjNodesA s gs cs).1.length ≤ s ∧
      ∀ i, i < (conjNodesA s gs cs).1.length →
        aGates.getD i (.fixed 1 1) = (conjNodesA s gs cs).1.getD i (.fixed 1 1))
    (hAll : ∀ u ∈ cs, (DagLayout.evalImpCircA hs h8s wA ((mkEncCircuit s m aGates).evalAssign z) (2 + 2 * s)).getD u false = true) :
    (DagLayout.evalImpCircA hs h8s wA ((mkEncCircuit s m aGates).evalAssign z) (2 + 2 * s)).getD (conjNodesA s gs cs).2 false = true := by
  have hStep := evalImpCircA_mkEnc_step s m hs h8s aGates wA z
  induction cs generalizing gs with
  | nil => exact hStep.2.1
  | cons c rest ih =>
      cases rest with
      | nil => exact hAll c List.mem_cons_self
      | cons c2 rest2 =>
          dsimp only [conjNodesA] at hPref ⊢
          set res1 := conjNodesA s gs (c2 :: rest2)
          have hP1 := conjNodesA_prefix s gs (c2 :: rest2) (fun u hu => hcsLt u (List.mem_cons_of_mem c hu))
          have hLenLe : res1.1.length + 3 ≤ s := by
            have := hPref.1; simp only [List.length_append, List.length_cons, List.length_nil] at this; exact this
          have hPref1 : res1.1.length ≤ s ∧ ∀ i, i < res1.1.length →
              aGates.getD i (.fixed 1 1) = res1.1.getD i (.fixed 1 1) := by
            refine ⟨by omega, fun i hi => ?_⟩
            have h := hPref.2 i (by simp; omega)
            rw [h, List.getD_eq_getElem?_getD, List.getElem?_append_left hi, ← List.getD_eq_getElem?_getD]
          have hrTrue := ih gs (fun u hu => hcsLt u (List.mem_cons_of_mem c hu)) hPref1
            (fun u hu => hAll u (List.mem_cons_of_mem c hu))
          have hcTrue := hAll c List.mem_cons_self
          have hG0 : aGates.getD res1.1.length (.fixed 1 1) = .fixed res1.2 0 := by
            have h := hPref.2 res1.1.length (by simp)
            rw [h, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
          have hG1 : aGates.getD (res1.1.length + 1) (.fixed 1 1) = .fixed c (DagLayout.aGateNode s res1.1.length) := by
            have h := hPref.2 (res1.1.length + 1) (by simp)
            rw [h, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
              show res1.1.length + 1 - res1.1.length = 1 by omega]; rfl
          have hG2 : aGates.getD (res1.1.length + 2) (.fixed 1 1) = .fixed (DagLayout.aGateNode s (res1.1.length + 1)) 0 := by
            have h := hPref.2 (res1.1.length + 2) (by simp)
            rw [h, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
              show res1.1.length + 2 - res1.1.length = 2 by omega]; rfl
          have hEv0 := hStep.2.2.2 res1.1.length (by omega)
          rw [hG0] at hEv0
          have e0 := hEv0 hP1.2.2 (by dsimp only [DagLayout.aGateNode]; omega)
          have hEv1 := hStep.2.2.2 (res1.1.length + 1) (by omega)
          rw [hG1] at hEv1
          have hcLt : c < DagLayout.aGateNode s (res1.1.length + 1) := by
            have h1 := hcsLt c List.mem_cons_self
            have h2 : gs.length ≤ res1.1.length := hP1.1
            dsimp only [DagLayout.aGateNode] at h1 ⊢; omega
          have e1 := hEv1 hcLt (by dsimp only [DagLayout.aGateNode]; omega)
          have hEv2 := hStep.2.2.2 (res1.1.length + 2) (by omega)
          rw [hG2] at hEv2
          have e2 := hEv2 (by dsimp only [DagLayout.aGateNode]; omega) (by dsimp only [DagLayout.aGateNode]; omega)
          rw [e2, e1, e0, hcTrue, hrTrue, hStep.1]; rfl

/-! ### 4.3b Forward-Block Compilation & Topological Active-DAG Allocation -/

/-- Uniform base-variable node mapping at fixed `(y, activeX, activeZ)`: maps `x`-vars to `xNode`,
`y`-vars to `1`/`0` according to `y`, and `z`-vars to their `A`-side `zBit` gate node. -/
def varNodeOf {nA nB nZ : Nat} (s : Nat) (activeX : List (Fin nA)) (activeZ : List (Fin nZ))
    (y : Assignment nB) (v : Fin (nA + nB + nZ)) : Nat :=
  if hx : v.val < nA then DagLayout.xNode (findIdxOf ⟨v.val, hx⟩ activeX)
  else if hy : v.val < nA + nB then if y ⟨v.val - nA, by omega⟩ then 1 else 0
  else DagLayout.aGateNode s (findIdxOf ⟨v.val - (nA + nB), by omega⟩ activeZ)

/-- Every base variable node `varNodeOf` lies strictly below `fwdBase s`. -/
theorem varNodeOf_lt_fwdBase {nA nB nZ : Nat} (s : Nat) (activeX : List (Fin nA)) (activeZ : List (Fin nZ))
    (y : Assignment nB) (v : Fin (nA + nB + nZ))
    (hX : activeX.length ≤ s) (hZ : activeZ.length ≤ s)
    (hXMem : ∀ hx : v.val < nA, ⟨v.val, hx⟩ ∈ activeX)
    (hZMem : ∀ hz : nA + nB ≤ v.val, ⟨v.val - (nA + nB), by omega⟩ ∈ activeZ) :
    varNodeOf s activeX activeZ y v < DagLayout.fwdBase s := by
  dsimp only [varNodeOf]
  by_cases hx : v.val < nA
  · simp only [hx, ↓reduceDIte]
    have := findIdxOf_lt (hXMem hx); dsimp only [DagLayout.xNode, DagLayout.fwdBase]; omega
  · simp only [hx, ↓reduceDIte]
    by_cases hy : v.val < nA + nB
    · simp only [hy, ↓reduceDIte]
      cases y ⟨v.val - nA, by omega⟩ <;> (dsimp only [DagLayout.fwdBase]; simp only [Bool.false_eq_true, ↓reduceIte]; omega)
    · simp only [hy, ↓reduceDIte]
      have := findIdxOf_lt (hZMem (by omega)); dsimp only [DagLayout.aGateNode, DagLayout.fwdBase]; omega

/-- Output DAG node of gate `k` of `π.fwd` inside the `fwd` witness block (`5` slots per gate). -/
def fwdGateOut (s k : Nat) : Nat := DagLayout.fwdBase s + 5 * k + 4

/-- DAG node representing wire `w : InterpWire N0` inside the `fwd` block, using `negSlot` if `w`
is a negated literal. -/
def fwdWireNode {nA nB nZ : Nat} (s : Nat) (activeX : List (Fin nA)) (activeZ : List (Fin nZ))
    (y : Assignment nB) (negSlot : Nat) : InterpWire (nA + nB + nZ) → Nat
  | .const false => 0
  | .const true => 1
  | .lit v true => varNodeOf s activeX activeZ y v
  | .lit _ false => DagLayout.fwdBase s + negSlot
  | .gate idx => fwdGateOut s idx

/-- Child pair `(l, r)` for witness node `wIdx < 4 * s + 2 * instSize` compiling `π.fwd`. -/
def fwdChildAt {nA nB nZ instSize : Nat} (fwd : MultiCircuit (nA + nB + nZ) instSize)
    (s : Nat) (activeX : List (Fin nA)) (activeZ : List (Fin nZ)) (y : Assignment nB) (wIdx : Nat) :
    Nat × Nat :=
  if wIdx < 4 * s then
    let k := wIdx / 5
    let sub := wIdx % 5
    if hk : k < fwd.gates.length then
      match fwd.gates[k] with
      | .not u =>
          if sub = 0 then
            match u with | .lit v false => (varNodeOf s activeX activeZ y v, 0) | _ => (0, 0)
          else if sub = 4 then (fwdWireNode s activeX activeZ y (5 * k) u, 0)
          else (0, 0)
      | .and l r =>
          if sub = 0 then
            match l with | .lit v false => (varNodeOf s activeX activeZ y v, 0) | _ => (0, 0)
          else if sub = 1 then
            match r with | .lit v false => (varNodeOf s activeX activeZ y v, 0) | _ => (0, 0)
          else if sub = 2 then (fwdWireNode s activeX activeZ y (5 * k + 1) r, 0)
          else if sub = 3 then (fwdWireNode s activeX activeZ y (5 * k) l, DagLayout.fwdBase s + (5 * k + 2))
          else (DagLayout.fwdBase s + (5 * k + 3), 0)
      | .or l r =>
          if sub = 0 then
            match l with | .lit v false => (varNodeOf s activeX activeZ y v, 0) | _ => (0, 0)
          else if sub = 1 then
            match r with | .lit v false => (varNodeOf s activeX activeZ y v, 0) | _ => (0, 0)
          else if sub = 2 then (fwdWireNode s activeX activeZ y (5 * k) l, 0)
          else if sub = 4 then (DagLayout.fwdBase s + (5 * k + 2), fwdWireNode s activeX activeZ y (5 * k + 1) r)
          else (0, 0)
    else (0, 0)
  else if wIdx < 4 * s + instSize then
    let k := wIdx - 4 * s
    match fwd.outputs.getD k (.const false) with
    | .lit v false => (varNodeOf s activeX activeZ y v, 0)
    | _ => (0, 0)
  else
    let k := wIdx - (4 * s + instSize)
    (1, fwdWireNode s activeX activeZ y (4 * s + k) (fwd.outputs.getD k (.const false)))

/-- Lookup helper for an association list of active formulas to DAG node indices. -/
private def lookupMemo {N : Nat} (memo : List (FregeFormula N × Nat)) (φ : FregeFormula N) : Option Nat :=
  match memo with
  | [] => none
  | (ψ, g) :: rest => if ψ = φ then some g else lookupMemo rest φ

/-- Totalized node-index lookup in a formula-to-DAG memo table. -/
def getMemo {N : Nat} (memo : List (FregeFormula N × Nat)) (φ : FregeFormula N) : Nat :=
  (lookupMemo memo φ).getD 0

/-- One topological allocation step processing `φ ∈ S`, updating `(pb, memo)`. -/
private def allocOne {nA nB nZ instSize W_R M E : Nat} {R : CircuitTFNP} {s : Nat}
    (S : List (FregeFormula (((nA + nB + nZ) + W_R + M) + E)))
    (cGates : List (InterpGate ((nA + nB + nZ) + W_R)))
    (extDefs : List (FregeFormula (((nA + nB + nZ) + W_R + M) + E)))
    (activeX : List (Fin nA)) (activeZ : List (Fin nZ)) (y : Assignment nB)
    (st : DagPB R instSize s × List (FregeFormula (((nA + nB + nZ) + W_R + M) + E) × Nat))
    (φ : FregeFormula (((nA + nB + nZ) + W_R + M) + E)) :
    DagPB R instSize s × List (FregeFormula (((nA + nB + nZ) + W_R + M) + E) × Nat) :=
  let (pb, memo) := st
  let N0 := nA + nB + nZ
  match φ with
  | .falsum => (pb, (φ, 0) :: memo)
  | .var v =>
      let g :=
        if hv0 : v.val < N0 then varNodeOf s activeX activeZ y ⟨v.val, hv0⟩
        else if _hvY : v.val < N0 + W_R then DagLayout.yNode instSize s (v.val - N0)
        else if _hvM : v.val < N0 + W_R + M then
          getMemo memo (liftFormula E (gateToFrege M (cGates.getD (v.val - (N0 + W_R)) (.not (.const false)))))
        else
          getMemo memo (extDefs.getD (v.val - (N0 + W_R + M)) .falsum)
      (pb, (φ, g) :: memo)
  | .imp a b =>
      if a == .falsum && b == .falsum then
        (pb, (φ, 1) :: memo)
      else if decide (a ∈ S ∧ b ∈ S) then
        let (pb', g) := pb.pushNode (getMemo memo a) (getMemo memo b)
        (pb', (φ, g) :: memo)
      else
        (pb, (φ, 1) :: memo)

/-- Allocate all active formulas in topologically sorted list `S` into `(pb0, memo)`. -/
def allocActiveNodes {nA nB nZ instSize W_R M E : Nat} {R : CircuitTFNP} {s : Nat}
    (S : List (FregeFormula (((nA + nB + nZ) + W_R + M) + E)))
    (cGates : List (InterpGate ((nA + nB + nZ) + W_R)))
    (extDefs : List (FregeFormula (((nA + nB + nZ) + W_R + M) + E)))
    (activeX : List (Fin nA)) (activeZ : List (Fin nZ)) (y : Assignment nB)
    (pbInit : DagPB R instSize s) :
    DagPB R instSize s × List (FregeFormula (((nA + nB + nZ) + W_R + M) + E) × Nat) :=
  S.foldl (allocOne S cGates extDefs activeX activeZ y) (pbInit, [])

private theorem varRank_le_of_usesVarsLt {N : Nat} (base bound : Nat) (hbb : base ≤ bound)
    (φ : FregeFormula N) (h : formulaUsesVarsLt bound φ = true) :
    varRank base φ ≤ bound - base := by
  induction φ with
  | falsum => exact Nat.zero_le _
  | var v =>
      have hv : v.val < bound := of_decide_eq_true h
      dsimp only [varRank]; split_ifs <;> omega
  | imp a b iha ihb =>
      simp only [formulaUsesVarsLt, Bool.and_eq_true] at h
      exact Nat.max_le.mpr ⟨iha h.1, ihb h.2⟩

private theorem usesVarsLt_liftFormula {N E : Nat} (bound : Nat) (φ : FregeFormula N)
    (h : formulaUsesVarsLt bound φ = true) :
    formulaUsesVarsLt bound (liftFormula E φ) = true := by
  induction φ with
  | falsum => rfl
  | var v => simpa [liftFormula, formulaUsesVarsLt] using h
  | imp a b iha ihb =>
      simp only [formulaUsesVarsLt, Bool.and_eq_true] at h
      simp only [liftFormula, formulaUsesVarsLt, Bool.and_eq_true]
      exact ⟨iha h.1, ihb h.2⟩

private theorem usesVarsLt_gateToFrege {N M k : Nat} {g : InterpGate N}
    (hg : g.valid k = true) (hkm : k ≤ M) :
    formulaUsesVarsLt (N + k) (gateToFrege M g) = true := by
  have hW : ∀ w : InterpWire N, w.valid k = true → formulaUsesVarsLt (N + k) (wireToFrege M w) = true := fun w hw => by
    rcases w with (_ | _) | ⟨v, (_ | _)⟩ | idx
    · rfl
    · rfl
    · simp only [wireToFrege, FregeFormula.neg, formulaUsesVarsLt, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by dsimp; omega, trivial⟩
    · simp only [wireToFrege, formulaUsesVarsLt, decide_eq_true_eq]; dsimp; omega
    · have hi : idx < k := of_decide_eq_true hw
      have hm : idx < M := Nat.lt_of_lt_of_le hi hkm
      simp only [wireToFrege, hm, ↓reduceDIte, formulaUsesVarsLt, decide_eq_true_eq]; omega
  cases g with
  | not u =>
      simp only [gateToFrege, FregeFormula.neg, formulaUsesVarsLt, Bool.and_eq_true]
      exact ⟨hW u hg, trivial⟩
  | and l r =>
      simp only [InterpGate.valid, Bool.and_eq_true] at hg
      simp only [gateToFrege, fregeAnd, FregeFormula.neg, formulaUsesVarsLt, Bool.and_eq_true]
      exact ⟨⟨hW l hg.1, ⟨hW r hg.2, trivial⟩⟩, trivial⟩
  | or l r =>
      simp only [InterpGate.valid, Bool.and_eq_true] at hg
      simp only [gateToFrege, fregeOr, FregeFormula.neg, formulaUsesVarsLt, Bool.and_eq_true]
      exact ⟨⟨hW l hg.1, trivial⟩, hW r hg.2⟩

private theorem extDefsValid_getD {N E : Nat} :
    ∀ (idx : Nat) (ds : List (FregeFormula (N + E))) (j : Nat),
      extDefsValid N E idx ds = true → j < ds.length →
      formulaUsesVarsLt (N + (idx + j)) (ds.getD j .falsum) = true
  | _, [], _, _, hj => by cases hj
  | idx, d :: rest, 0, h, _ => by
      simp only [extDefsValid, Bool.and_eq_true] at h
      simpa [Nat.add_zero] using h.1
  | idx, _ :: rest, j + 1, h, hj => by
      simp only [extDefsValid, Bool.and_eq_true] at h
      have ih := extDefsValid_getD (idx + 1) rest j h.2 (by simp at hj; omega)
      have heq : idx + (j + 1) = idx + 1 + j := by omega
      rw [heq]; exact ih

/-- Golden node-mapping invariant for an allocated active formula `φ ∈ S`. -/
def GoldenNode {nA nB nZ instSize W_R M E : Nat} {R : CircuitTFNP} {s : Nat}
    (S : List (FregeFormula (((nA + nB + nZ) + W_R + M) + E)))
    (cGates : List (InterpGate ((nA + nB + nZ) + W_R)))
    (extDefs : List (FregeFormula (((nA + nB + nZ) + W_R + M) + E)))
    (activeX : List (Fin nA)) (activeZ : List (Fin nZ)) (y : Assignment nB)
    (pb : DagPB R instSize s) (nodeOf : FregeFormula (((nA + nB + nZ) + W_R + M) + E) → Nat)
    (φ : FregeFormula (((nA + nB + nZ) + W_R + M) + E)) : Prop :=
  let N0 := nA + nB + nZ
  pb.InBounds (nodeOf φ) ∧
  match φ with
  | .falsum => nodeOf φ = 0
  | .var v =>
      if hv0 : v.val < N0 then nodeOf φ = varNodeOf s activeX activeZ y ⟨v.val, hv0⟩
      else if v.val < N0 + W_R then nodeOf φ = DagLayout.yNode instSize s (v.val - N0)
      else if v.val < N0 + W_R + M then
        nodeOf φ = nodeOf (liftFormula E (gateToFrege M (cGates.getD (v.val - (N0 + W_R)) (.not (.const false)))))
      else nodeOf φ = nodeOf (extDefs.getD (v.val - (N0 + W_R + M)) .falsum)
  | .imp a b =>
      if a ∈ S ∧ b ∈ S then pb.HasImp (nodeOf φ) (nodeOf a) (nodeOf b)
      else nodeOf φ = 1

/-- Full specification of `allocActiveNodes`: produces a valid `pb0` (`≤ S.length` nodes, `0` steps)
satisfying `GoldenNode` for every `φ ∈ S`. -/
theorem allocActiveNodes_spec {nA nB nZ instSize M E : Nat} {R : CircuitTFNP} {s : Nat}
    (S : List (FregeFormula (((nA + nB + nZ) + R.outLen instSize + M) + E)))
    (hSorted : IsKeySorted ((nA + nB + nZ) + R.outLen instSize) S)
    (hSLen : S.length ≤ s) (hsPos : 1 ≤ s)
    (cGates : List (InterpGate ((nA + nB + nZ) + R.outLen instSize)))
    (hCLen : cGates.length = M) (hCWF : GateListWF cGates)
    (extDefs : List (FregeFormula (((nA + nB + nZ) + R.outLen instSize + M) + E)))
    (hExtLen : extDefs.length = E)
    (hExtVal : extDefsValid ((nA + nB + nZ) + R.outLen instSize + M) E 0 extDefs = true)
    (activeX : List (Fin nA)) (activeZ : List (Fin nZ)) (y : Assignment nB)
    (hXLen : activeX.length ≤ s) (hZLen : activeZ.length ≤ s)
    (hXMem : ∀ v : Fin nA, FregeFormula.var ⟨v.val, by omega⟩ ∈ S → v ∈ activeX)
    (hZMem : ∀ v : Fin nZ, FregeFormula.var ⟨nA + nB + v.val, by omega⟩ ∈ S → v ∈ activeZ)
    (hGateCl : ∀ k (hk : k < M), FregeFormula.var ⟨(nA + nB + nZ) + R.outLen instSize + k, by omega⟩ ∈ S →
      liftFormula E (gateToFrege M (cGates.getD k (.not (.const false)))) ∈ S)
    (hExtCl : ∀ i (hi : i < E), FregeFormula.var ⟨(nA + nB + nZ) + R.outLen instSize + M + i, by omega⟩ ∈ S →
      extDefs.getD i .falsum ∈ S)
    (pbInit : DagPB R instSize s) (hInitPf : pbInit.pfNodes = []) (hInitSt : pbInit.steps = []) :
    let res := allocActiveNodes S cGates extDefs activeX activeZ y pbInit
    res.1.Valid ∧ res.1.aChild = pbInit.aChild ∧ res.1.fwdChild = pbInit.fwdChild ∧
    res.1.pfNodes.length ≤ S.length ∧ res.1.steps.length = 0 ∧
    ∀ φ ∈ S, GoldenNode S cGates extDefs activeX activeZ y res.1 (getMemo res.2) φ := by
  let N0 := nA + nB + nZ
  let W_R := R.outLen instSize
  have hCapS : S.length ≤ dagBudgetConst * (s * s) := by
    have hs1 : s ≤ s * s := by
      cases s with | zero => omega | succ s' => exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    dsimp only [dagBudgetConst]; omega
  have hGo : ∀ (rest : List (FregeFormula ((N0 + W_R + M) + E)))
      (pb : DagPB R instSize s) (memo : List (FregeFormula ((N0 + W_R + M) + E) × Nat)),
      pb.Valid → pb.aChild = pbInit.aChild → pb.fwdChild = pbInit.fwdChild →
      pb.pfNodes.length + rest.length ≤ S.length → pb.steps.length = 0 →
      (∀ φ ∈ rest, φ ∈ S) → IsKeySorted (N0 + W_R) rest →
      (∀ ψ ∈ S, ψ ∉ rest → ∀ χ ∈ rest, ¬ formLt (N0 + W_R) χ ψ = true) →
      (∀ φ ∈ rest, lookupMemo memo φ = none) →
      (∀ ψ ∈ S, ψ ∉ rest → ∃ g, lookupMemo memo ψ = some g ∧ pb.InBounds g) →
      (∀ ψ ∈ S, ψ ∉ rest → GoldenNode S cGates extDefs activeX activeZ y pb (getMemo memo) ψ) →
      let res := rest.foldl (allocOne S cGates extDefs activeX activeZ y) (pb, memo)
      res.1.Valid ∧ res.1.aChild = pbInit.aChild ∧ res.1.fwdChild = pbInit.fwdChild ∧
      res.1.pfNodes.length ≤ S.length ∧ res.1.steps.length = 0 ∧
      ∀ φ ∈ S, GoldenNode S cGates extDefs activeX activeZ y res.1 (getMemo res.2) φ := by
    intro rest
    induction rest with
    | nil =>
        intro pb memo hv ha hf hlen hst _ _ _ _ _ hGold
        exact ⟨hv, ha, hf, by simpa using hlen, hst, fun φ hφ => hGold φ hφ (by simp)⟩
    | cons φ tail ih =>
        intro pb memo hv ha hf hlen hst hSub hSort hOrder hNone hDone hGold
        have hφMem : φ ∈ S := hSub φ List.mem_cons_self
        have hφNotTail : φ ∉ tail := fun h => (hSort.1 φ h).2 rfl
        have hLT_done : ∀ ψ ∈ S, formLt (N0 + W_R) ψ φ = true →
            ∃ g, lookupMemo memo ψ = some g ∧ pb.InBounds g := fun ψ hψ hlt => by
          apply hDone ψ hψ
          intro hIn
          rcases List.mem_cons.mp hIn with rfl | hInTail
          · rw [formLt_irrefl] at hlt; cases hlt
          · exact (hSort.1 ψ hInTail).1 hlt
        have hLookupCons : ∀ (g : Nat) (ψ : FregeFormula ((N0 + W_R + M) + E)),
            ψ ≠ φ → lookupMemo ((φ, g) :: memo) ψ = lookupMemo memo ψ := fun g ψ hne => by
          dsimp only [lookupMemo]; simp only [show ¬ (φ = ψ) from Ne.symm hne, ↓reduceIte]
        have hGetCons : ∀ (g : Nat) (ψ : FregeFormula ((N0 + W_R + M) + E)),
            ψ ≠ φ → getMemo ((φ, g) :: memo) ψ = getMemo memo ψ := fun g ψ hne => by
          dsimp only [getMemo]; rw [hLookupCons g ψ hne]
        have hStepMemo : ∀ (pb' : DagPB R instSize s) (g : Nat),
            pb.Ext pb' → pb'.Valid → pb'.pfNodes.length ≤ pb.pfNodes.length + 1 →
            pb'.steps.length = 0 →
            GoldenNode S cGates extDefs activeX activeZ y pb' (getMemo ((φ, g) :: memo)) φ →
            let res := tail.foldl (allocOne S cGates extDefs activeX activeZ y) (pb', (φ, g) :: memo)
            res.1.Valid ∧ res.1.aChild = pbInit.aChild ∧ res.1.fwdChild = pbInit.fwdChild ∧
            res.1.pfNodes.length ≤ S.length ∧ res.1.steps.length = 0 ∧
            ∀ χ ∈ S, GoldenNode S cGates extDefs activeX activeZ y res.1 (getMemo res.2) χ := by
          intro pb' g hExt hv' hpf' hst' hGφ
          apply ih pb' ((φ, g) :: memo) hv' (hExt.1.trans ha) (hExt.2.1.trans hf)
            (by simp only [List.length_cons] at hlen; omega) hst'
            (fun χ hχ => hSub χ (List.mem_cons_of_mem φ hχ)) hSort.2
          · intro ψ hψ hNotT χ hχ
            by_cases hEq : ψ = φ
            · subst hEq; exact (hSort.1 χ hχ).1
            · exact hOrder ψ hψ (fun h => by rcases List.mem_cons.mp h with rfl | ht; exact hEq rfl; exact hNotT ht)
                χ (List.mem_cons_of_mem φ hχ)
          · intro χ hχ
            rw [hLookupCons g χ (fun heq => hφNotTail (heq ▸ hχ))]
            exact hNone χ (List.mem_cons_of_mem φ hχ)
          · intro ψ hψ hNotT
            by_cases hEq : ψ = φ
            · subst hEq
              refine ⟨g, by simp [lookupMemo], ?_⟩
              have hG0 := hGφ.1; simp [getMemo, lookupMemo] at hG0; exact hG0
            · obtain ⟨g0, hlk, hib⟩ := hDone ψ hψ (fun h => by
                rcases List.mem_cons.mp h with rfl | ht; exact hEq rfl; exact hNotT ht)
              exact ⟨g0, by rw [hLookupCons g ψ hEq]; exact hlk, hib.mono hExt⟩
          · intro ψ hψ hNotT
            by_cases hEq : ψ = φ
            · subst hEq; exact hGφ
            · have hNotCons : ψ ∉ φ :: tail := fun h => by
                rcases List.mem_cons.mp h with rfl | ht; exact hEq rfl; exact hNotT ht
              have hOld := hGold ψ hψ hNotCons
              have hNeSelf : getMemo ((φ, g) :: memo) ψ = getMemo memo ψ := hGetCons g ψ hEq
              have hNoLt : ¬ formLt (N0 + W_R) φ ψ = true := hOrder ψ hψ hNotCons φ List.mem_cons_self
              refine ⟨hNeSelf ▸ hOld.1.mono hExt, ?_⟩
              cases hψCase : ψ with
              | falsum => rw [hψCase] at hOld hNeSelf; rw [hNeSelf]; exact hOld.2
              | var v =>
                  rw [hψCase] at hOld hNoLt hNeSelf
                  dsimp only [GoldenNode] at hOld ⊢
                  by_cases hv0 : v.val < nA + nB + nZ
                  · simp only [hv0, ↓reduceDIte] at hOld ⊢; rw [hNeSelf]; exact hOld.2
                  · simp only [hv0, ↓reduceDIte] at hOld ⊢
                    by_cases hvY : v.val < nA + nB + nZ + R.outLen instSize
                    · simp only [hvY, ↓reduceIte] at hOld ⊢; rw [hNeSelf]; exact hOld.2
                    · simp only [hvY, ↓reduceIte] at hOld ⊢
                      by_cases hvM : v.val < nA + nB + nZ + R.outLen instSize + M
                      · simp only [hvM, ↓reduceIte] at hOld ⊢
                        set target := liftFormula E (gateToFrege M (cGates.getD (v.val - (nA + nB + nZ + R.outLen instSize)) (.not (.const false))))
                        have hNeT : target ≠ φ := fun hEqT => hNoLt (by
                          rw [← hEqT]
                          have hgv : (cGates.getD (v.val - (nA + nB + nZ + R.outLen instSize)) (.not (.const false))).valid (v.val - (nA + nB + nZ + R.outLen instSize)) = true := by
                            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
                            exact hCWF _ (by omega)
                          have hRk := varRank_le_of_usesVarsLt (N0 + W_R) _ (by dsimp only [N0, W_R]; omega) target
                            (usesVarsLt_liftFormula (E := E) _ _ (usesVarsLt_gateToFrege hgv (by omega)))
                          dsimp only [formLt, varRank, N0, W_R] at hRk ⊢; simp only [hvY, ↓reduceIte]
                          exact decide_eq_true (Or.inl (by omega)))
                        rw [hNeSelf, hGetCons g target hNeT]; exact hOld.2
                      · simp only [hvM, ↓reduceIte] at hOld ⊢
                        set target := extDefs.getD (v.val - (nA + nB + nZ + R.outLen instSize + M)) .falsum
                        have hNeT : target ≠ φ := fun hEqT => hNoLt (by
                          rw [← hEqT]
                          have hUse := extDefsValid_getD 0 extDefs (v.val - (nA + nB + nZ + R.outLen instSize + M)) hExtVal (by omega)
                          have hRk := varRank_le_of_usesVarsLt (N0 + W_R) _ (by dsimp only [N0, W_R]; omega) target hUse
                          dsimp only [formLt, varRank, N0, W_R] at hRk ⊢; simp only [hvY, ↓reduceIte]
                          exact decide_eq_true (Or.inl (by omega)))
                        rw [hNeSelf, hGetCons g target hNeT]; exact hOld.2
              | imp a b =>
                  rw [hψCase] at hOld hNoLt hNeSelf
                  dsimp only [GoldenNode] at hOld ⊢
                  by_cases hab : a ∈ S ∧ b ∈ S
                  · simp only [hab, and_self, ↓reduceIte] at hOld ⊢
                    have hNeA : a ≠ φ := fun hEqA => hNoLt (by
                      rw [← hEqA]; dsimp only [formLt, varRank, formSize]
                      have : varRank (N0 + W_R) a ≤ max (varRank (N0 + W_R) a) (varRank (N0 + W_R) b) := Nat.le_max_left _ _
                      exact decide_eq_true (by omega))
                    have hNeB : b ≠ φ := fun hEqB => hNoLt (by
                      rw [← hEqB]; dsimp only [formLt, varRank, formSize]
                      have : varRank (N0 + W_R) b ≤ max (varRank (N0 + W_R) a) (varRank (N0 + W_R) b) := Nat.le_max_right _ _
                      exact decide_eq_true (by omega))
                    rw [hNeSelf, hGetCons g a hNeA, hGetCons g b hNeB]
                    exact hOld.2.mono hExt
                  · simp only [hab, ↓reduceIte] at hOld ⊢
                    rw [hNeSelf]; exact hOld.2
        have hIB0 : pb.InBounds 0 := by
          dsimp only [DagPB.InBounds, DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase,
            DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega
        have hIB1 : pb.InBounds 1 := by
          dsimp only [DagPB.InBounds, DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase,
            DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega
        rw [List.foldl_cons]
        cases hφCase : φ with
        | falsum =>
            dsimp only [allocOne]
            rw [← hφCase]
            apply hStepMemo pb 0 (DagPB.Ext.refl pb) hv (Nat.le_succ _) hst
            refine ⟨by simp [getMemo, lookupMemo, hIB0], ?_⟩
            rw [hφCase]; simp [getMemo, lookupMemo]
        | var v =>
            dsimp only [allocOne]
            set g : Nat :=
              if hv0 : v.val < nA + nB + nZ then varNodeOf s activeX activeZ y ⟨v.val, hv0⟩
              else if _hvY : v.val < nA + nB + nZ + R.outLen instSize then DagLayout.yNode instSize s (v.val - (nA + nB + nZ))
              else if _hvM : v.val < nA + nB + nZ + R.outLen instSize + M then
                getMemo memo (liftFormula E (gateToFrege M (cGates.getD (v.val - (nA + nB + nZ + R.outLen instSize)) (.not (.const false)))))
              else getMemo memo (extDefs.getD (v.val - (nA + nB + nZ + R.outLen instSize + M)) .falsum)
            have hgIB : pb.InBounds g := by
              dsimp only [g]
              by_cases hv0 : v.val < nA + nB + nZ
              · simp only [hv0, ↓reduceDIte]
                have hlt := varNodeOf_lt_fwdBase s activeX activeZ y ⟨v.val, hv0⟩ hXLen hZLen
                  (fun hx => hXMem ⟨v.val, hx⟩ (by
                    have hEq : (⟨v.val, by omega⟩ : Fin ((N0 + W_R + M) + E)) = v := Fin.ext rfl
                    rw [hEq, ← hφCase]; exact hφMem))
                  (fun hz => hZMem ⟨v.val - (nA + nB), by dsimp only at hz; omega⟩ (by
                    have hEq : (⟨nA + nB + (v.val - (nA + nB)), by dsimp only at hz; omega⟩ : Fin ((N0 + W_R + M) + E)) = v :=
                      Fin.ext (by dsimp only at hz ⊢; omega)
                    rw [hEq, ← hφCase]; exact hφMem))
                dsimp only [DagPB.InBounds, DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase,
                  DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase] at hlt ⊢; omega
              · simp only [hv0, ↓reduceDIte]
                by_cases hvY : v.val < nA + nB + nZ + R.outLen instSize
                · simp only [hvY, ↓reduceDIte]
                  dsimp only [DagPB.InBounds, DagLayout.yNode, DagLayout.pfBase, DagLayout.rBase,
                    DagLayout.yNegBase, DagLayout.uNegBase] at hv0 hvY ⊢; omega
                · simp only [hvY, ↓reduceDIte]
                  by_cases hvM : v.val < nA + nB + nZ + R.outLen instSize + M
                  · simp only [hvM, ↓reduceDIte]
                    set target := liftFormula E (gateToFrege M (cGates.getD (v.val - (nA + nB + nZ + R.outLen instSize)) (.not (.const false))))
                    have hTMem : target ∈ S := by
                      have hEqV : (⟨nA + nB + nZ + R.outLen instSize + (v.val - (nA + nB + nZ + R.outLen instSize)), by omega⟩ : Fin ((N0 + W_R + M) + E)) = v :=
                        Fin.ext (by dsimp; omega)
                      exact hGateCl (v.val - (nA + nB + nZ + R.outLen instSize)) (by omega) (hEqV ▸ (hφCase ▸ hφMem))
                    have hTLt : formLt (N0 + W_R) target φ = true := by
                      rw [hφCase]
                      have hgv : (cGates.getD (v.val - (nA + nB + nZ + R.outLen instSize)) (.not (.const false))).valid (v.val - (nA + nB + nZ + R.outLen instSize)) = true := by
                        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
                        exact hCWF _ (by omega)
                      have hRk := varRank_le_of_usesVarsLt (N0 + W_R) _ (by dsimp only [N0, W_R]; omega) target
                        (usesVarsLt_liftFormula (E := E) _ _ (usesVarsLt_gateToFrege hgv (by omega)))
                      dsimp only [formLt, varRank, N0, W_R] at hRk ⊢; simp only [hvY, ↓reduceIte]
                      exact decide_eq_true (Or.inl (by omega))
                    obtain ⟨gt, hlk, hib⟩ := hLT_done target hTMem hTLt
                    simpa [getMemo, hlk] using hib
                  · simp only [hvM, ↓reduceDIte]
                    set target := extDefs.getD (v.val - (nA + nB + nZ + R.outLen instSize + M)) .falsum
                    have hTMem : target ∈ S := by
                      have hEqV : (⟨nA + nB + nZ + R.outLen instSize + M + (v.val - (nA + nB + nZ + R.outLen instSize + M)), by omega⟩ : Fin ((N0 + W_R + M) + E)) = v :=
                        Fin.ext (by dsimp; omega)
                      exact hExtCl (v.val - (nA + nB + nZ + R.outLen instSize + M)) (by omega) (hEqV ▸ (hφCase ▸ hφMem))
                    have hTLt : formLt (N0 + W_R) target φ = true := by
                      rw [hφCase]
                      have hUse := extDefsValid_getD 0 extDefs (v.val - (nA + nB + nZ + R.outLen instSize + M)) hExtVal (by omega)
                      have hRk := varRank_le_of_usesVarsLt (N0 + W_R) _ (by dsimp only [N0, W_R]; omega) target hUse
                      dsimp only [formLt, varRank, N0, W_R] at hRk ⊢; simp only [hvY, ↓reduceIte]
                      exact decide_eq_true (Or.inl (by omega))
                    obtain ⟨gt, hlk, hib⟩ := hLT_done target hTMem hTLt
                    simpa [getMemo, hlk] using hib
            rw [← hφCase]
            apply hStepMemo pb g (DagPB.Ext.refl pb) hv (Nat.le_succ _) hst
            refine ⟨by simp [getMemo, lookupMemo, hgIB], ?_⟩
            rw [hφCase]
            have hSelf : getMemo ((FregeFormula.var v, g) :: memo) (.var v) = g := by simp [getMemo, lookupMemo]
            dsimp only [GoldenNode]
            by_cases hv0 : v.val < nA + nB + nZ
            · simp only [hv0, ↓reduceDIte]; rw [hSelf]; dsimp only [g]; simp only [hv0, ↓reduceDIte]
            · simp only [hv0, ↓reduceDIte]
              by_cases hvY : v.val < nA + nB + nZ + R.outLen instSize
              · simp only [hvY, ↓reduceIte]; rw [hSelf]; dsimp only [g]; simp only [hv0, hvY, ↓reduceDIte]
              · simp only [hvY, ↓reduceIte]
                by_cases hvM : v.val < nA + nB + nZ + R.outLen instSize + M
                · simp only [hvM, ↓reduceIte]
                  set target := liftFormula E (gateToFrege M (cGates.getD (v.val - (nA + nB + nZ + R.outLen instSize)) (.not (.const false))))
                  have hNe : target ≠ φ := fun heq => by
                    have hgv : (cGates.getD (v.val - (nA + nB + nZ + R.outLen instSize)) (.not (.const false))).valid (v.val - (nA + nB + nZ + R.outLen instSize)) = true := by
                      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
                      exact hCWF _ (by omega)
                    have hRk := varRank_le_of_usesVarsLt (N0 + W_R) _ (by dsimp only [N0, W_R]; omega) target
                      (usesVarsLt_liftFormula (E := E) _ _ (usesVarsLt_gateToFrege hgv (by omega)))
                    rw [heq, hφCase] at hRk; dsimp only [varRank, N0, W_R] at hRk; simp only [hvY, ↓reduceIte] at hRk; omega
                  have hGT : getMemo ((FregeFormula.var v, g) :: memo) target = getMemo memo target := by
                    rw [← hφCase]; exact hGetCons g target hNe
                  change getMemo ((FregeFormula.var v, g) :: memo) (.var v) = getMemo ((FregeFormula.var v, g) :: memo) target
                  rw [hSelf, hGT]; dsimp only [g, target]; simp only [hv0, hvY, hvM, ↓reduceDIte]
                · simp only [hvM, ↓reduceIte]
                  set target := extDefs.getD (v.val - (nA + nB + nZ + R.outLen instSize + M)) .falsum
                  have hNe : target ≠ φ := fun heq => by
                    have hUse := extDefsValid_getD 0 extDefs (v.val - (nA + nB + nZ + R.outLen instSize + M)) hExtVal (by omega)
                    have hRk := varRank_le_of_usesVarsLt (N0 + W_R) _ (by dsimp only [N0, W_R]; omega) target hUse
                    rw [heq, hφCase] at hRk; dsimp only [varRank, N0, W_R] at hRk; simp only [hvY, ↓reduceIte] at hRk; omega
                  have hGT : getMemo ((FregeFormula.var v, g) :: memo) target = getMemo memo target := by
                    rw [← hφCase]; exact hGetCons g target hNe
                  change getMemo ((FregeFormula.var v, g) :: memo) (.var v) = getMemo ((FregeFormula.var v, g) :: memo) target
                  rw [hSelf, hGT]; dsimp only [g, target]; simp only [hv0, hvY, hvM, ↓reduceDIte]
        | imp a b =>
            dsimp only [allocOne]
            have hALt : formLt (N0 + W_R) a φ = true := by
              rw [hφCase]; dsimp only [formLt, varRank, formSize]
              have : varRank (N0 + W_R) a ≤ max (varRank (N0 + W_R) a) (varRank (N0 + W_R) b) := Nat.le_max_left _ _
              exact decide_eq_true (by omega)
            have hBLt : formLt (N0 + W_R) b φ = true := by
              rw [hφCase]; dsimp only [formLt, varRank, formSize]
              have : varRank (N0 + W_R) b ≤ max (varRank (N0 + W_R) a) (varRank (N0 + W_R) b) := Nat.le_max_right _ _
              exact decide_eq_true (by omega)
            have hNeA : a ≠ φ := fun h => by rw [h, formLt_irrefl] at hALt; cases hALt
            have hNeB : b ≠ φ := fun h => by rw [h, formLt_irrefl] at hBLt; cases hBLt
            by_cases hTop : (a == .falsum && b == .falsum) = true
            · simp only [hTop, ↓reduceIte]
              have ha0 : a = .falsum := by simp only [Bool.and_eq_true, beq_iff_eq] at hTop; exact hTop.1
              have hb0 : b = .falsum := by simp only [Bool.and_eq_true, beq_iff_eq] at hTop; exact hTop.2
              rw [← hφCase]
              apply hStepMemo pb 1 (DagPB.Ext.refl pb) hv (Nat.le_succ _) hst
              refine ⟨by simp [getMemo, lookupMemo, hIB1], ?_⟩
              rw [hφCase]; dsimp only [GoldenNode]
              split_ifs with hab
              · have hGa := hGold a hab.1 (fun h => by
                  rcases List.mem_cons.mp h with rfl | ht; exact hNeA rfl; exact (hSort.1 a ht).1 hALt)
                have hGb := hGold b hab.2 (fun h => by
                  rcases List.mem_cons.mp h with rfl | ht; exact hNeB rfl; exact (hSort.1 b ht).1 hBLt)
                rw [ha0] at hGa; rw [hb0] at hGb
                have hG1 : getMemo ((FregeFormula.imp a b, 1) :: memo) (.imp a b) = 1 := by simp [getMemo, lookupMemo]
                have hGA : getMemo ((FregeFormula.imp a b, 1) :: memo) a = getMemo memo a := by
                  rw [← hφCase]; exact hGetCons 1 a hNeA
                have hGB : getMemo ((FregeFormula.imp a b, 1) :: memo) b = getMemo memo b := by
                  rw [← hφCase]; exact hGetCons 1 b hNeB
                rw [hG1, hGA, hGB, ha0, hb0, hGa.2]
                exact pb.hasImp_top
              · simp [getMemo, lookupMemo]
            · simp only [hTop, Bool.false_eq_true, ↓reduceIte]
              by_cases hab : a ∈ S ∧ b ∈ S
              · simp only [decide_eq_true hab, ↓reduceIte]
                obtain ⟨ga, hlka, hiba⟩ := hLT_done a hab.1 hALt
                obtain ⟨gb, hlkb, hibb⟩ := hLT_done b hab.2 hBLt
                have hCap : pb.pfNodes.length < dagBudgetConst * (s * s) := by
                  simp only [List.length_cons] at hlen; omega
                have hgaEq : getMemo memo a = ga := by simp [getMemo, hlka]
                have hgbEq : getMemo memo b = gb := by simp [getMemo, hlkb]
                let resP := pb.pushNode (getMemo memo a) (getMemo memo b)
                rw [← hφCase]
                apply hStepMemo resP.1 resP.2 (pb.pushNode_ext _ _)
                  (pb.pushNode_valid _ _ hv hCap (hgaEq ▸ hiba) (hgbEq ▸ hibb))
                  (by simp [resP, DagPB.pushNode]) hst
                refine ⟨by simp [getMemo, lookupMemo, resP, DagPB.pushNode, DagPB.InBounds], ?_⟩
                rw [hφCase]; dsimp only [GoldenNode]
                simp only [hab, and_self, ↓reduceIte]
                have hSelf : getMemo ((FregeFormula.imp a b, resP.2) :: memo) (.imp a b) = resP.2 := by
                  simp [getMemo, lookupMemo]
                have hGA : getMemo ((FregeFormula.imp a b, resP.2) :: memo) a = getMemo memo a := by
                  rw [← hφCase]; exact hGetCons resP.2 a hNeA
                have hGB : getMemo ((FregeFormula.imp a b, resP.2) :: memo) b = getMemo memo b := by
                  rw [← hφCase]; exact hGetCons resP.2 b hNeB
                rw [hSelf, hGA, hGB]
                exact pb.pushNode_hasImp _ _ hCap (hgaEq ▸ hiba) (hgbEq ▸ hibb)
              · simp only [decide_eq_false hab, Bool.false_eq_true, ↓reduceIte]
                rw [← hφCase]
                apply hStepMemo pb 1 (DagPB.Ext.refl pb) hv (Nat.le_succ _) hst
                refine ⟨by simp [getMemo, lookupMemo, hIB1], ?_⟩
                rw [hφCase]; dsimp only [GoldenNode]
                simp only [hab, ↓reduceIte, getMemo, lookupMemo, Option.getD_some]
  exact hGo S pbInit [] ⟨by simp [hInitPf], by simp [hInitSt], fun _ h => by simp [hInitPf] at h, fun _ h => by simp [hInitSt] at h⟩
    rfl rfl (by simp [hInitPf]) (by simp [hInitSt]) (fun _ h => h) hSorted
    (fun _ h hN => False.elim (hN h)) (fun _ _ => rfl)
    (fun _ h hN => False.elim (hN h)) (fun _ h hN => False.elim (hN h))

/-- `HasImp` for an `A`-side implication gate `aGateNode s i` (`i < s`). -/
theorem DagPB.hasImp_aGate {R : CircuitTFNP} {instSize s : Nat} (pb : DagPB R instSize s)
    (i l r : Nat) (hi : i < s) (hch : pb.aChild i = (l, r))
    (hl : l < DagLayout.aGateNode s i) (hr : r < DagLayout.aGateNode s i) :
    pb.HasImp (DagLayout.aGateNode s i) l r := by
  have hnk : DagLayout.nodeKind R instSize s (DagLayout.aGateNode s i) = .aGate i := by
    dsimp only [DagLayout.nodeKind, DagLayout.aGateNode, DagLayout.aGateBase, DagLayout.fwdBase]
    simp only [show 2 + s + i ≠ 0 by omega, show 2 + s + i ≠ 1 by omega,
      show ¬ (2 + s + i < 2 + s) by omega, show 2 + s + i < 2 + 2 * s by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  refine ⟨by dsimp only [DagLayout.aGateNode, DagLayout.totalNodes, DagLayout.pfBase, DagLayout.rBase,
    DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega,
    by rw [hnk]; rfl, hl, hr, by rw [hnk]; exact hch⟩

/-- `HasImp` for a `fwd`-block witness node `fwdBase s + wIdx` (`wIdx < 4 * s + 2 * instSize`). -/
theorem DagPB.hasImp_fwd {R : CircuitTFNP} {instSize s : Nat} (pb : DagPB R instSize s)
    (wIdx l r : Nat) (hw : wIdx < 4 * s + 2 * instSize) (hch : pb.fwdChild wIdx = (l, r))
    (hl : l < DagLayout.fwdBase s + wIdx) (hr : r < DagLayout.fwdBase s + wIdx) :
    pb.HasImp (DagLayout.fwdBase s + wIdx) l r := by
  have hnk : DagLayout.nodeKind R instSize s (DagLayout.fwdBase s + wIdx) = .wit wIdx := by
    dsimp only [DagLayout.nodeKind, DagLayout.yBase, DagLayout.fwdBase, DagLayout.aGateBase]
    simp only [show 2 + 2 * s + wIdx ≠ 0 by omega, show 2 + 2 * s + wIdx ≠ 1 by omega,
      show ¬ (2 + 2 * s + wIdx < 2 + s) by omega, show ¬ (2 + 2 * s + wIdx < 2 + 2 * s) by omega,
      show 2 + 2 * s + wIdx < 2 + 2 * s + (4 * s + 2 * instSize) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  refine ⟨by dsimp only [DagLayout.totalNodes, DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase,
    DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega,
    by rw [hnk]; rfl, hl, hr, ?_⟩
  rw [hnk]; dsimp only; simp only [hw, ↓reduceIte]; exact hch

/-- `HasImp` for any fixed node `g < totalNodes` with `nodeKind = .fixed l r`. -/
theorem DagPB.hasImp_fixed {R : CircuitTFNP} {instSize s : Nat} (pb : DagPB R instSize s)
    (g l r : Nat) (hg : g < DagLayout.totalNodes R instSize s)
    (hnk : DagLayout.nodeKind R instSize s g = .fixed l r) :
    pb.HasImp g l r := by
  obtain ⟨hl, hr⟩ := (DagLayout.nodeKind_inv R instSize s g hg).1 l r hnk
  exact ⟨hg, by rw [hnk]; rfl, hl, hr, by rw [hnk]; exact ⟨rfl, rfl⟩⟩

/-! ### 4.3c `B`-Side Proof Phases B1–B6 (`aClauses`, `bClauses`, `gateEquivHyps`, `verOut`, `soundDeriv`, `goalDisj`) -/


/-- Phase B1a: peel `conjNodesA s gs cs` into individual `HasStep` proofs for every `u ∈ cs`
(`≤ 40 * cs.length` nodes, `≤ 28 * cs.length` steps). -/
theorem peelConjNodesA {nZ instSize s : Nat} {R : CircuitTFNP}
    (z : Assignment nZ) (gs : List (AGateDesc nZ)) (cs : List Nat)
    (hcsLt : ∀ u ∈ cs, u < DagLayout.aGateNode s gs.length)
    (hLenS : (conjNodesA s gs cs).1.length ≤ s)
    (pb0 : DagPB R instSize s) (hv0 : pb0.Valid)
    (hACh : ∀ i, i < (conjNodesA s gs cs).1.length →
      pb0.aChild i = ((conjNodesA s gs cs).1.getD i (.fixed 1 1)).evalChildren z)
    {iRoot : Nat} (hRoot : pb0.HasStep iRoot (conjNodesA s gs cs).2)
    (hN : pb0.pfNodes.length + 40 * cs.length ≤ dagBudgetConst * (s * s))
    (hS : pb0.steps.length + 28 * cs.length ≤ dagBudgetConst * (s * s)) :
    ∃ pb, pb0.Ext pb ∧ pb.Valid ∧
      pb.pfNodes.length ≤ pb0.pfNodes.length + 40 * cs.length ∧
      pb.steps.length ≤ pb0.steps.length + 28 * cs.length ∧
      ∀ u ∈ cs, ∃ idx, pb.HasStep idx u := by
  induction cs generalizing gs pb0 iRoot with
  | nil => exact ⟨pb0, DagPB.Ext.refl pb0, hv0, by omega, by omega, fun _ h => by cases h⟩
  | cons c rest ih =>
      cases rest with
      | nil =>
          refine ⟨pb0, DagPB.Ext.refl pb0, hv0, by simp, by simp, fun u hu => ?_⟩
          obtain rfl := List.mem_singleton.mp hu
          exact ⟨iRoot, hRoot⟩
      | cons c2 rest2 =>
          dsimp only [conjNodesA] at hLenS hACh hRoot ⊢
          set res1 := conjNodesA s gs (c2 :: rest2)
          have hP1 := conjNodesA_prefix s gs (c2 :: rest2) (fun u hu => hcsLt u (List.mem_cons_of_mem c hu))
          have hLen3 : res1.1.length + 3 ≤ s := by
            simp only [List.length_append, List.length_cons, List.length_nil] at hLenS; exact hLenS
          have hCh0 : pb0.aChild res1.1.length = (res1.2, 0) := by
            have h := hACh res1.1.length (by simp)
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at h
            exact h
          have hCh1 : pb0.aChild (res1.1.length + 1) = (c, DagLayout.aGateNode s res1.1.length) := by
            have h := hACh (res1.1.length + 1) (by simp)
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
              show res1.1.length + 1 - res1.1.length = 1 by omega] at h
            exact h
          have hCh2 : pb0.aChild (res1.1.length + 2) = (DagLayout.aGateNode s (res1.1.length + 1), 0) := by
            have h := hACh (res1.1.length + 2) (by simp)
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
              show res1.1.length + 2 - res1.1.length = 2 by omega] at h
            exact h
          have hcLt : c < DagLayout.aGateNode s (res1.1.length + 1) := by
            have h1 := hcsLt c List.mem_cons_self; have h2 : gs.length ≤ res1.1.length := hP1.1
            dsimp only [DagLayout.aGateNode] at h1 ⊢; omega
          have hNB : pb0.HasImp (DagLayout.aGateNode s res1.1.length) res1.2 0 :=
            pb0.hasImp_aGate res1.1.length res1.2 0 (by omega) hCh0 hP1.2.2 (by dsimp only [DagLayout.aGateNode]; omega)
          have hAB : pb0.HasImp (DagLayout.aGateNode s (res1.1.length + 1)) c (DagLayout.aGateNode s res1.1.length) :=
            pb0.hasImp_aGate (res1.1.length + 1) c (DagLayout.aGateNode s res1.1.length) (by omega) hCh1 hcLt
              (by dsimp only [DagLayout.aGateNode]; omega)
          have hAnd : pb0.HasImp (DagLayout.aGateNode s (res1.1.length + 2)) (DagLayout.aGateNode s (res1.1.length + 1)) 0 :=
            pb0.hasImp_aGate (res1.1.length + 2) (DagLayout.aGateNode s (res1.1.length + 1)) 0 (by omega) hCh2
              (by dsimp only [DagLayout.aGateNode]; omega) (by dsimp only [DagLayout.aGateNode]; omega)
          have hIBOf : ∀ g, g < DagLayout.fwdBase s → pb0.InBounds g := fun g hg => by
            dsimp only [DagPB.InBounds, DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase,
              DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase] at hg ⊢; omega
          have hLenC : (c :: c2 :: rest2).length = (c2 :: rest2).length + 1 := rfl
          obtain ⟨p1, iC, e1, v1, n1, sc1, hC⟩ := pbAndElimL pb0 hv0 (by omega) (by omega)
            hAB hAnd (hIBOf c (by dsimp only [DagLayout.aGateNode, DagLayout.fwdBase] at hcLt ⊢; omega))
            (hIBOf _ (by dsimp only [DagLayout.aGateNode, DagLayout.fwdBase]; omega))
            (hIBOf _ (by dsimp only [DagLayout.aGateNode, DagLayout.fwdBase]; omega))
            (hIBOf _ (by dsimp only [DagLayout.aGateNode, DagLayout.fwdBase]; omega)) hRoot
          obtain ⟨p2, iR, e2, v2, n2, sc2, hR⟩ := pbAndElimR p1 v1 (by omega) (by omega)
            (hNB.mono e1) (hAB.mono e1) (hAnd.mono e1)
            ((hIBOf res1.2 (by have h : res1.2 < DagLayout.aGateNode s res1.1.length := hP1.2.2; dsimp only [DagLayout.aGateNode, DagLayout.fwdBase] at h ⊢; omega)).mono e1)
            ((hIBOf _ (by dsimp only [DagLayout.aGateNode, DagLayout.fwdBase]; omega)).mono e1)
            ((hIBOf _ (by dsimp only [DagLayout.aGateNode, DagLayout.fwdBase]; omega)).mono e1)
            ((hIBOf _ (by dsimp only [DagLayout.aGateNode, DagLayout.fwdBase]; omega)).mono e1)
            (hRoot.mono e1)
          have hACh1 : ∀ i, i < res1.1.length → p2.aChild i = (res1.1.getD i (.fixed 1 1)).evalChildren z := fun i hi => by
            rw [e2.1, e1.1]
            have h := hACh i (by simp; omega)
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, ← List.getD_eq_getElem?_getD] at h
            exact h
          have hLen1 : (conjNodesA s gs (c2 :: rest2)).1.length ≤ s := by
            change res1.1.length ≤ s; omega
          obtain ⟨p3, e3, v3, n3, sc3, hRest⟩ := ih gs (fun u hu => hcsLt u (List.mem_cons_of_mem c hu))
            hLen1 p2 v2 hACh1 hR (by omega) (by omega)
          refine ⟨p3, e1.trans (e2.trans e3), v3, by omega, by omega, fun u hu => ?_⟩
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact ⟨iC, (hC.mono e2).mono e3⟩
          · exact hRest u hu'

/-- Phase B1b: equivalence between `compileClauseA` output node and `nodeOf (liftFormula E (liftClause W_R M c))`
(`≤ 210 * decPrefixLen S c + 10` nodes, `≤ 155 * decPrefixLen S c + 10` steps). -/
theorem equivCompileClauseA {nA nB nZ instSize M E : Nat} {R : CircuitTFNP} {s : Nat}
    (S : List (FregeFormula (((nA + nB + nZ) + R.outLen instSize + M) + E)))
    (hLit : IsLitClosed S) (hFalsum : .falsum ∈ S)
    (cGates : List (InterpGate ((nA + nB + nZ) + R.outLen instSize)))
    (extDefs : List (FregeFormula (((nA + nB + nZ) + R.outLen instSize + M) + E)))
    (activeX : List (Fin nA)) (activeZ : List (Fin nZ))
    (hXLen : activeX.length ≤ s) (_hZLen : activeZ.length ≤ s)
    (hXMem : ∀ v : Fin nA, FregeFormula.var ⟨v.val, by omega⟩ ∈ S → v ∈ activeX)
    (hZMem : ∀ v : Fin nZ, FregeFormula.var ⟨nA + nB + v.val, by omega⟩ ∈ S → v ∈ activeZ)
    (y : Assignment nB) (z : Assignment nZ)
    (nodeOf : FregeFormula (((nA + nB + nZ) + R.outLen instSize + M) + E) → Nat)
    (gs : List (AGateDesc nZ)) (hZGs : activeZ.length ≤ gs.length)
    (c : Clause (nA + nB + nZ)) (hcA : isAClause nA nB nZ c = true)
    (hcMem : liftFormula E (liftClause (R.outLen instSize) M c) ∈ S)
    (hLenS : (compileClauseA S s activeX activeZ gs c).1.length ≤ s)
    (pb0 : DagPB R instSize s) (hv0 : pb0.Valid)
    (hG : ∀ φ ∈ S, GoldenNode S cGates extDefs activeX activeZ y pb0 nodeOf φ)
    (hACh : ∀ i, i < (compileClauseA S s activeX activeZ gs c).1.length →
      pb0.aChild i = ((compileClauseA S s activeX activeZ gs c).1.getD i (.fixed 1 1)).evalChildren z)
    (hN : pb0.pfNodes.length + (210 * decPrefixLen S c + 10) ≤ dagBudgetConst * (s * s))
    (hS : pb0.steps.length + (155 * decPrefixLen S c + 10) ≤ dagBudgetConst * (s * s)) :
    ∃ pb, pb0.Ext pb ∧ pb.Valid ∧
      pb.pfNodes.length ≤ pb0.pfNodes.length + (210 * decPrefixLen S c + 10) ∧
      pb.steps.length ≤ pb0.steps.length + (155 * decPrefixLen S c + 10) ∧
      pb.Equiv (compileClauseA S s activeX activeZ gs c).2
        (nodeOf (liftFormula E (liftClause (R.outLen instSize) M c))) := by
  have hIBOf : ∀ (p : DagPB R instSize s) (g : Nat), g < DagLayout.fwdBase s → p.InBounds g := fun p g hg => by
    dsimp only [DagPB.InBounds, DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase,
      DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase] at hg ⊢; omega
  have h0Eq : nodeOf .falsum = 0 := (hG .falsum hFalsum).2
  induction c generalizing gs pb0 with
  | nil =>
      dsimp only [compileClauseA, decPrefixLen, liftClause, clauseToFrege, substFormula, liftFormula]
      rw [h0Eq]
      obtain ⟨p1, e1, v1, n1, sc1, hEq⟩ := pbEquivRefl pb0 hv0 (by omega) (by omega)
        (hIBOf pb0 0 (by dsimp only [DagLayout.fwdBase]; omega))
      exact ⟨p1, e1, v1, by omega, by omega, hEq⟩
  | cons l rest ih =>
      dsimp only [compileClauseA, decPrefixLen] at hLenS hACh hN hS ⊢
      by_cases hd : isClauseDecomposed S l rest = true
      · simp only [hd, ↓reduceIte] at hLenS hACh hN hS ⊢
        have hDec := of_decide_eq_true hd
        have hRestMem : liftFormula E (liftClause (R.outLen instSize) M rest) ∈ S := hDec.2.2
        have hLNegMem : (liftedLitForm (W_R := R.outLen instSize) (M := M) (E := E) l).neg ∈ S := hDec.2.1
        have hACons : isVarY nA nB nZ l.var = false ∧ isAClause nA nB nZ rest = true := by
          simpa [isAClause, Bool.and_eq_true] using hcA
        have hNotY : ¬ (nA ≤ l.var.val ∧ l.var.val < nA + nB) := fun h => by
          have : isVarY nA nB nZ l.var = true := by
            dsimp only [isVarY]; exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true h.1, decide_eq_true h.2⟩
          rw [hACons.1] at this; cases this
        have hVarMem : FregeFormula.var ⟨l.var.val, by omega⟩ ∈ S := by
          dsimp only [liftedLitForm, FregeFormula.neg] at hLNegMem
          cases hsg : l.sign <;> (rw [hsg] at hLNegMem; simp only [Bool.false_eq_true, ↓reduceIte] at hLNegMem; exact hLit _ hLNegMem _ (by simp [litCloseOne]))
        set res1 := compileClauseA S s activeX activeZ gs rest
        have hPre1 := compileClauseA_prefix S s activeX activeZ gs rest
        let vNode : Nat :=
          if hx : l.var.val < nA then DagLayout.xNode (findIdxOf ⟨l.var.val, hx⟩ activeX)
          else if hz : nA + nB ≤ l.var.val then
            DagLayout.aGateNode s (findIdxOf ⟨l.var.val - (nA + nB), by omega⟩ activeZ)
          else 0
        have hvEqNode : vNode = nodeOf (.var ⟨l.var.val, by omega⟩) := by
          have hGV := (hG _ hVarMem).2
          dsimp only [GoldenNode] at hGV
          have hvLtN0 : l.var.val < nA + nB + nZ := l.var.isLt
          simp only [hvLtN0, ↓reduceDIte] at hGV
          rw [hGV]; dsimp only [vNode, varNodeOf]
          by_cases hx : l.var.val < nA
          · simp only [hx, ↓reduceDIte]
          · have hz : nA + nB ≤ l.var.val := by omega
            have hnb : ¬ (l.var.val < nA + nB) := by omega
            simp only [hx, hz, hnb, ↓reduceDIte]
        have hvLt : vNode < DagLayout.aGateNode s res1.1.length := by
          dsimp only [vNode]
          by_cases hx : l.var.val < nA
          · simp only [hx, ↓reduceDIte]
            have := findIdxOf_lt (hXMem ⟨l.var.val, hx⟩ hVarMem); dsimp only [DagLayout.xNode, DagLayout.aGateNode]; omega
          · have hz : nA + nB ≤ l.var.val := by omega
            simp only [hx, hz, ↓reduceDIte]
            have hmem := hZMem ⟨l.var.val - (nA + nB), by omega⟩ (by
              have hEq : (⟨nA + nB + (l.var.val - (nA + nB)), by omega⟩ : Fin (((nA + nB + nZ) + R.outLen instSize + M) + E)) =
                  ⟨l.var.val, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hEq]; exact hVarMem)
            have := findIdxOf_lt hmem; have : activeZ.length ≤ res1.1.length := Nat.le_trans hZGs hPre1.1
            dsimp only [DagLayout.aGateNode]; omega
        have hImpCl : pb0.HasImp (nodeOf (liftFormula E (liftClause (R.outLen instSize) M (l :: rest))))
            (nodeOf (liftedLitForm (W_R := R.outLen instSize) (M := M) (E := E) l).neg)
            (nodeOf (liftFormula E (liftClause (R.outLen instSize) M rest))) := by
          have hGc := (hG _ hcMem).2
          rw [liftFormula_liftClause_cons] at hGc ⊢
          dsimp only [fregeOr, GoldenNode] at hGc ⊢
          simp only [hLNegMem, hRestMem, and_self, ↓reduceIte] at hGc
          exact hGc
        cases hsg : l.sign
        · -- `l.sign = false`: `lPos = vNode → 0`, `lNeg = lPos → 0`, `clN = lNeg → rNode`.
          simp only [hsg, Bool.false_eq_true, ↓reduceIte] at hLenS hACh ⊢
          have hLen3 : res1.1.length + 3 ≤ s := by
            simp only [List.length_append, List.length_cons, List.length_nil] at hLenS; exact hLenS
          have hACh1 : ∀ i, i < res1.1.length → pb0.aChild i = (res1.1.getD i (.fixed 1 1)).evalChildren z := fun i hi => by
            have h := hACh i (by simp; omega)
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, ← List.getD_eq_getElem?_getD] at h
            exact h
          have hLen1 : (compileClauseA S s activeX activeZ gs rest).1.length ≤ s := by
            change res1.1.length ≤ s; omega
          obtain ⟨p1, e1, v1, n1, sc1, hEqR⟩ := ih gs hZGs hACons.2 hRestMem hLen1 pb0 hv0 hG hACh1 (by omega) (by omega)
          have hCh0 : p1.aChild res1.1.length = (vNode, 0) := by
            rw [e1.1]; have h := hACh res1.1.length (by simp)
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at h; exact h
          have hCh1 : p1.aChild (res1.1.length + 1) = (DagLayout.aGateNode s res1.1.length, 0) := by
            rw [e1.1]; have h := hACh (res1.1.length + 1) (by simp)
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
              show res1.1.length + 1 - res1.1.length = 1 by omega] at h; exact h
          have hCh2 : p1.aChild (res1.1.length + 2) = (DagLayout.aGateNode s (res1.1.length + 1), res1.2) := by
            rw [e1.1]; have h := hACh (res1.1.length + 2) (by simp)
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
              show res1.1.length + 2 - res1.1.length = 2 by omega] at h; exact h
          have hA0 : p1.HasImp (DagLayout.aGateNode s res1.1.length) vNode 0 :=
            p1.hasImp_aGate res1.1.length vNode 0 (by omega) hCh0 hvLt (by dsimp only [DagLayout.aGateNode]; omega)
          have hA1 : p1.HasImp (DagLayout.aGateNode s (res1.1.length + 1)) (DagLayout.aGateNode s res1.1.length) 0 :=
            p1.hasImp_aGate (res1.1.length + 1) _ 0 (by omega) hCh1 (by dsimp only [DagLayout.aGateNode]; omega)
              (by dsimp only [DagLayout.aGateNode]; omega)
          have hA2 : p1.HasImp (DagLayout.aGateNode s (res1.1.length + 2)) (DagLayout.aGateNode s (res1.1.length + 1)) res1.2 :=
            p1.hasImp_aGate (res1.1.length + 2) _ res1.2 (by omega) hCh2 (by dsimp only [DagLayout.aGateNode]; omega)
              (by have h2 : res1.2 < DagLayout.aGateNode s res1.1.length := hPre1.2.2; dsimp only [DagLayout.aGateNode] at h2 ⊢; omega)
          have hVNegMem : (FregeFormula.var ⟨l.var.val, by omega⟩ : FregeFormula (((nA + nB + nZ) + R.outLen instSize + M) + E)).neg ∈ S := by
            dsimp only [liftedLitForm, FregeFormula.neg] at hLNegMem ⊢
            rw [hsg] at hLNegMem; simp only [Bool.false_eq_true, ↓reduceIte] at hLNegMem
            exact hLit _ hLNegMem _ (by simp [litCloseOne])
          have hVNegMem' : FregeFormula.imp (.var ⟨l.var.val, by omega⟩) .falsum ∈ S := hVNegMem
          have hGPos : p1.HasImp (nodeOf (FregeFormula.var ⟨l.var.val, by omega⟩).neg) vNode 0 := by
            have h := (hG _ hVNegMem).2; dsimp only [FregeFormula.neg, GoldenNode] at h
            simp only [hVarMem, hFalsum, and_self, ↓reduceIte] at h
            rw [hvEqNode, ← h0Eq]; exact h.mono e1
          have hGNeg : p1.HasImp (nodeOf (liftedLitForm (W_R := R.outLen instSize) (M := M) (E := E) l).neg)
              (nodeOf (FregeFormula.var ⟨l.var.val, by omega⟩).neg) 0 := by
            have h := (hG _ hLNegMem).2
            dsimp only [liftedLitForm, FregeFormula.neg, GoldenNode] at h ⊢
            rw [hsg] at h ⊢; simp only [Bool.false_eq_true, ↓reduceIte, hVNegMem', hFalsum, and_self] at h ⊢
            rw [← h0Eq]; exact h.mono e1
          obtain ⟨p2, e2, v2, n2, sc2, hEqV⟩ := pbEquivRefl p1 v1 (by omega) (by omega)
            (hIBOf p1 vNode (by dsimp only [DagLayout.aGateNode, DagLayout.fwdBase] at hvLt ⊢; omega))
          obtain ⟨p3, e3, v3, n3, sc3, hEq0⟩ := pbEquivRefl p2 v2 (by omega) (by omega)
            (hIBOf p2 0 (by dsimp only [DagLayout.fwdBase]; omega))
          obtain ⟨p4, e4, v4, n4, sc4, hEqP⟩ := pbEquivImp p3 v3 (by omega) (by omega)
            (hA0.mono (e2.trans e3)) (hGPos.mono (e2.trans e3))
            (hIBOf p3 vNode (by dsimp only [DagLayout.aGateNode, DagLayout.fwdBase] at hvLt ⊢; omega))
            (hIBOf p3 vNode (by dsimp only [DagLayout.aGateNode, DagLayout.fwdBase] at hvLt ⊢; omega))
            (hIBOf p3 0 (by dsimp only [DagLayout.fwdBase]; omega))
            (hIBOf p3 0 (by dsimp only [DagLayout.fwdBase]; omega))
            (hIBOf p3 _ (by dsimp only [DagLayout.aGateNode, DagLayout.fwdBase]; omega))
            ((hG _ hVNegMem).1.mono (e1.trans (e2.trans e3))) (hEqV.mono e3) hEq0
          let e14 := e2.trans (e3.trans e4)
          obtain ⟨p5, e5, v5, n5, sc5, hEqN⟩ := pbEquivImp p4 v4 (by omega) (by omega)
            (hA1.mono e14) (hGNeg.mono e14)
            (hIBOf p4 _ (by dsimp only [DagLayout.aGateNode, DagLayout.fwdBase]; omega))
            ((hG _ hVNegMem).1.mono (e1.trans e14))
            (hIBOf p4 0 (by dsimp only [DagLayout.fwdBase]; omega))
            (hIBOf p4 0 (by dsimp only [DagLayout.fwdBase]; omega))
            (hIBOf p4 _ (by dsimp only [DagLayout.aGateNode, DagLayout.fwdBase]; omega))
            ((hG _ hLNegMem).1.mono (e1.trans e14)) hEqP (hEq0.mono e4)
          let e15 := e14.trans e5
          obtain ⟨p6, e6, v6, n6, sc6, hEqC⟩ := pbEquivImp p5 v5 (by omega) (by omega)
            (hA2.mono e15) (hImpCl.mono (e1.trans e15))
            (hIBOf p5 _ (by dsimp only [DagLayout.aGateNode, DagLayout.fwdBase]; omega))
            ((hG _ hLNegMem).1.mono (e1.trans e15))
            (hIBOf p5 res1.2 (by have h2 : res1.2 < DagLayout.aGateNode s res1.1.length := hPre1.2.2; dsimp only [DagLayout.aGateNode, DagLayout.fwdBase] at h2 ⊢; omega))
            ((hG _ hRestMem).1.mono (e1.trans e15))
            (hIBOf p5 _ (by dsimp only [DagLayout.aGateNode, DagLayout.fwdBase]; omega))
            ((hG _ hcMem).1.mono (e1.trans e15)) hEqN (hEqR.mono e15)
          exact ⟨p6, e1.trans (e15.trans e6), v6, by omega, by omega, hEqC⟩
        · -- `l.sign = true`: `lNeg = vNode → 0`, `clN = lNeg → rNode`.
          simp only [hsg, ↓reduceIte] at hLenS hACh ⊢
          have hLen2 : res1.1.length + 2 ≤ s := by
            simp only [List.length_append, List.length_cons, List.length_nil] at hLenS; exact hLenS
          have hACh1 : ∀ i, i < res1.1.length → pb0.aChild i = (res1.1.getD i (.fixed 1 1)).evalChildren z := fun i hi => by
            have h := hACh i (by simp; omega)
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, ← List.getD_eq_getElem?_getD] at h
            exact h
          have hLen1 : (compileClauseA S s activeX activeZ gs rest).1.length ≤ s := by
            change res1.1.length ≤ s; omega
          obtain ⟨p1, e1, v1, n1, sc1, hEqR⟩ := ih gs hZGs hACons.2 hRestMem hLen1 pb0 hv0 hG hACh1 (by omega) (by omega)
          have hCh0 : p1.aChild res1.1.length = (vNode, 0) := by
            rw [e1.1]; have h := hACh res1.1.length (by simp)
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at h; exact h
          have hCh1 : p1.aChild (res1.1.length + 1) = (DagLayout.aGateNode s res1.1.length, res1.2) := by
            rw [e1.1]; have h := hACh (res1.1.length + 1) (by simp)
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
              show res1.1.length + 1 - res1.1.length = 1 by omega] at h; exact h
          have hA0 : p1.HasImp (DagLayout.aGateNode s res1.1.length) vNode 0 :=
            p1.hasImp_aGate res1.1.length vNode 0 (by omega) hCh0 hvLt (by dsimp only [DagLayout.aGateNode]; omega)
          have hA1 : p1.HasImp (DagLayout.aGateNode s (res1.1.length + 1)) (DagLayout.aGateNode s res1.1.length) res1.2 :=
            p1.hasImp_aGate (res1.1.length + 1) _ res1.2 (by omega) hCh1 (by dsimp only [DagLayout.aGateNode]; omega)
              (by have h2 : res1.2 < DagLayout.aGateNode s res1.1.length := hPre1.2.2; dsimp only [DagLayout.aGateNode] at h2 ⊢; omega)
          have hGNeg : p1.HasImp (nodeOf (liftedLitForm (W_R := R.outLen instSize) (M := M) (E := E) l).neg) vNode 0 := by
            have h := (hG _ hLNegMem).2
            dsimp only [liftedLitForm, FregeFormula.neg, GoldenNode] at h ⊢
            rw [hsg] at h ⊢; simp only [↓reduceIte, hVarMem, hFalsum, and_self] at h ⊢
            rw [hvEqNode, ← h0Eq]; exact h.mono e1
          obtain ⟨p2, e2, v2, n2, sc2, hEqV⟩ := pbEquivRefl p1 v1 (by omega) (by omega)
            (hIBOf p1 vNode (by dsimp only [DagLayout.aGateNode, DagLayout.fwdBase] at hvLt ⊢; omega))
          obtain ⟨p3, e3, v3, n3, sc3, hEq0⟩ := pbEquivRefl p2 v2 (by omega) (by omega)
            (hIBOf p2 0 (by dsimp only [DagLayout.fwdBase]; omega))
          obtain ⟨p4, e4, v4, n4, sc4, hEqN⟩ := pbEquivImp p3 v3 (by omega) (by omega)
            (hA0.mono (e2.trans e3)) (hGNeg.mono (e2.trans e3))
            (hIBOf p3 vNode (by dsimp only [DagLayout.aGateNode, DagLayout.fwdBase] at hvLt ⊢; omega))
            (hIBOf p3 vNode (by dsimp only [DagLayout.aGateNode, DagLayout.fwdBase] at hvLt ⊢; omega))
            (hIBOf p3 0 (by dsimp only [DagLayout.fwdBase]; omega))
            (hIBOf p3 0 (by dsimp only [DagLayout.fwdBase]; omega))
            (hIBOf p3 _ (by dsimp only [DagLayout.aGateNode, DagLayout.fwdBase]; omega))
            ((hG _ hLNegMem).1.mono (e1.trans (e2.trans e3))) (hEqV.mono e3) hEq0
          let e14 := e2.trans (e3.trans e4)
          obtain ⟨p5, e5, v5, n5, sc5, hEqC⟩ := pbEquivImp p4 v4 (by omega) (by omega)
            (hA1.mono e14) (hImpCl.mono (e1.trans e14))
            (hIBOf p4 _ (by dsimp only [DagLayout.aGateNode, DagLayout.fwdBase]; omega))
            ((hG _ hLNegMem).1.mono (e1.trans e14))
            (hIBOf p4 res1.2 (by have h2 : res1.2 < DagLayout.aGateNode s res1.1.length := hPre1.2.2; dsimp only [DagLayout.aGateNode, DagLayout.fwdBase] at h2 ⊢; omega))
            ((hG _ hRestMem).1.mono (e1.trans e14))
            (hIBOf p4 _ (by dsimp only [DagLayout.aGateNode, DagLayout.fwdBase]; omega))
            ((hG _ hcMem).1.mono (e1.trans e14)) hEqN (hEqR.mono e14)
          exact ⟨p5, e1.trans (e14.trans e5), v5, by omega, by omega, hEqC⟩
      · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hN hS ⊢
        have hNotBoth : ¬ ((liftedLitForm (W_R := R.outLen instSize) (M := M) (E := E) l).neg ∈ S ∧
            liftFormula E (liftClause (R.outLen instSize) M rest) ∈ S) := fun h => by
          exact hd (decide_eq_true ⟨hcMem, h.1, h.2⟩)
        have hEq1 : nodeOf (liftFormula E (liftClause (R.outLen instSize) M (l :: rest))) = 1 := by
          have h := (hG _ hcMem).2
          rw [liftFormula_liftClause_cons] at h ⊢
          dsimp only [fregeOr, GoldenNode] at h ⊢
          simp only [hNotBoth, ↓reduceIte] at h; exact h
        rw [hEq1]
        obtain ⟨p1, e1, v1, n1, sc1, hEq⟩ := pbEquivRefl pb0 hv0 (by omega) (by omega)
          (hIBOf pb0 1 (by dsimp only [DagLayout.fwdBase]; omega))
        exact ⟨p1, e1, v1, by omega, by omega, hEq⟩

/-- Helper: from `a`, `HasImp na a 0`, and `HasImp imp na r`, derive `imp` (`≤ 31` nodes, `≤ 23` steps). -/
theorem pbDeriveNegImp {R : CircuitTFNP} {instSize s : Nat} (pb0 : DagPB R instSize s)
    (hv : pb0.Valid) (hN : pb0.pfNodes.length + 31 ≤ dagBudgetConst * (s * s))
    (hS : pb0.steps.length + 23 ≤ dagBudgetConst * (s * s))
    {a na r imp ia : Nat}
    (hNA : pb0.HasImp na a 0) (hImp : pb0.HasImp imp na r)
    (ha : pb0.InBounds a) (ina : pb0.InBounds na) (ir : pb0.InBounds r) (iimp : pb0.InBounds imp)
    (hia : pb0.HasStep ia a) : PBStep pb0 31 23 imp := by
  have h0 : pb0.InBounds 0 := by
    dsimp only [DagPB.InBounds, DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase,
      DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega
  obtain ⟨p1, nna, e1, v1, n1, sc1, hnna, inna⟩ := pbAlloc pb0 hv (by omega) ina h0
  obtain ⟨p2, iDNI, e2, v2, n2, sc2, hDNI⟩ := pbDNIAt p1 v1 (by omega) (by omega)
    (hNA.mono e1) hnna (ha.mono e1) (ina.mono e1) inna (hia.mono e1)
  obtain ⟨p3, zr, e3, v3, n3, sc3, hzr, izr⟩ := pbAlloc p2 v2 (by omega) (h0.mono (e1.trans e2)) (ir.mono (e1.trans e2))
  obtain ⟨p4, iEF, e4, v4, n4, sc4, hEF⟩ := pbExFalsoAt p3 v3 (by omega) (by omega) hzr (ir.mono (e1.trans (e2.trans e3))) izr
  let e04 := e1.trans (e2.trans (e3.trans e4))
  obtain ⟨p5, idx, e5, v5, n5, sc5, hd⟩ := pbSyllAt p4 v4 (by omega) (by omega)
    (hnna.mono (e2.trans (e3.trans e4))) (hzr.mono e4) (hImp.mono e04)
    (ina.mono e04) (inna.mono (e2.trans (e3.trans e4))) (izr.mono e4) (iimp.mono e04)
    (hDNI.mono (e3.trans e4)) hEF
  exact ⟨p5, idx, e04.trans e5, v5, by omega, by omega, hd⟩


/-- Phase B3: derive `nodeOf (liftFormula E φ)` for every `φ ∈ gateEquivHyps cGates`
(`≤ 50 * cGates.length` nodes, `≤ 40 * cGates.length` steps). -/
theorem phaseB3_gateEquivHyps {nA nB nZ instSize E : Nat} {R : CircuitTFNP} {s : Nat}
    (cGates : List (InterpGate ((nA + nB + nZ) + R.outLen instSize)))
    (S : List (FregeFormula (((nA + nB + nZ) + R.outLen instSize + cGates.length) + E)))
    (hFalsum : .falsum ∈ S)
    (extDefs : List (FregeFormula (((nA + nB + nZ) + R.outLen instSize + cGates.length) + E)))
    (activeX : List (Fin nA)) (activeZ : List (Fin nZ)) (y : Assignment nB)
    (nodeOf : FregeFormula (((nA + nB + nZ) + R.outLen instSize + cGates.length) + E) → Nat)
    (hSub : ∀ φ ∈ gateEquivHyps cGates, ∀ ψ ∈ allSubforms (liftFormula E φ), ψ ∈ S)
    (pb0 : DagPB R instSize s) (hv0 : pb0.Valid)
    (hG : ∀ φ ∈ S, GoldenNode S cGates extDefs activeX activeZ y pb0 nodeOf φ)
    (hN : pb0.pfNodes.length + 50 * cGates.length ≤ dagBudgetConst * (s * s))
    (hS : pb0.steps.length + 40 * cGates.length ≤ dagBudgetConst * (s * s)) :
    ∃ pb, pb0.Ext pb ∧ pb.Valid ∧
      pb.pfNodes.length ≤ pb0.pfNodes.length + 50 * cGates.length ∧
      pb.steps.length ≤ pb0.steps.length + 40 * cGates.length ∧
      ∀ φ ∈ gateEquivHyps cGates, ∃ idx, pb.HasStep idx (nodeOf (liftFormula E φ)) := by
  have h0Eq : nodeOf .falsum = 0 := (hG .falsum hFalsum).2
  have hOne : ∀ (k : Nat) (hk : k < cGates.length) (p : DagPB R instSize s),
      pb0.Ext p → p.Valid →
      p.pfNodes.length + 50 ≤ dagBudgetConst * (s * s) →
      p.steps.length + 40 ≤ dagBudgetConst * (s * s) →
      PBStep p 50 40 (nodeOf (liftFormula E (fregeIff (.var ⟨(nA + nB + nZ) + R.outLen instSize + k, by omega⟩)
        (gateToFrege cGates.length cGates[k])))) := fun k hk p he hv hNp hSp => by
    let φ := fregeIff (.var ⟨(nA + nB + nZ) + R.outLen instSize + k, by omega⟩) (gateToFrege cGates.length cGates[k])
    have hφMem : φ ∈ gateEquivHyps cGates := List.mem_map.mpr ⟨⟨k, hk⟩, List.mem_finRange _, rfl⟩
    have hIn : ∀ ψ ∈ allSubforms (liftFormula E φ), ψ ∈ S := hSub φ hφMem
    have hSelf : liftFormula E φ ∈ S := hIn _ (mem_allSubforms_self _)
    let vF : FregeFormula (((nA + nB + nZ) + R.outLen instSize + cGates.length) + E) :=
      .var ⟨(nA + nB + nZ) + R.outLen instSize + k, by omega⟩
    let dF : FregeFormula (((nA + nB + nZ) + R.outLen instSize + cGates.length) + E) :=
      liftFormula E (gateToFrege cGates.length cGates[k])
    have hEqLift : liftFormula E φ = fregeIff vF dF := rfl
    rw [hEqLift] at hSelf hIn ⊢
    dsimp only [fregeIff, fregeAnd, FregeFormula.neg] at hSelf hIn ⊢
    have hS1 := mem_allSubforms_imp (mem_allSubforms_self (((vF.imp dF).imp ((dF.imp vF).imp .falsum)).imp .falsum))
    have hS2 := mem_allSubforms_imp hS1.1
    have hS3 := mem_allSubforms_imp hS2.2
    have hS4 := mem_allSubforms_imp hS2.1
    have hmAB : (vF.imp dF).imp ((dF.imp vF).imp .falsum) ∈ S := hIn _ hS1.1
    have hmL : vF.imp dF ∈ S := hIn _ hS2.1
    have hmNR : (dF.imp vF).imp .falsum ∈ S := hIn _ hS2.2
    have hmR : dF.imp vF ∈ S := hIn _ hS3.1
    have hmV : vF ∈ S := hIn _ hS4.1
    have hmD : dF ∈ S := hIn _ hS4.2
    have hvEqD : nodeOf vF = nodeOf dF := by
      have h := (hG vF hmV).2; dsimp only [vF, GoldenNode] at h
      simp only [show ¬ ((nA + nB + nZ) + R.outLen instSize + k < nA + nB + nZ) by omega,
        show ¬ ((nA + nB + nZ) + R.outLen instSize + k < nA + nB + nZ + R.outLen instSize) by omega,
        show (nA + nB + nZ) + R.outLen instSize + k < nA + nB + nZ + R.outLen instSize + cGates.length by omega,
        ↓reduceDIte, ↓reduceIte, Nat.add_sub_cancel_left] at h
      rw [h]; congr 2; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    have hImpL : p.HasImp (nodeOf (vF.imp dF)) (nodeOf vF) (nodeOf vF) := by
      have h := (hG _ hmL).2; dsimp only [GoldenNode] at h
      simp only [hmV, hmD, and_self, ↓reduceIte] at h; rw [← hvEqD] at h; exact h.mono he
    have hImpR : p.HasImp (nodeOf (dF.imp vF)) (nodeOf vF) (nodeOf vF) := by
      have h := (hG _ hmR).2; dsimp only [GoldenNode] at h
      simp only [hmD, hmV, and_self, ↓reduceIte] at h; rw [← hvEqD] at h; exact h.mono he
    have hImpNR : p.HasImp (nodeOf ((dF.imp vF).imp .falsum)) (nodeOf (dF.imp vF)) 0 := by
      have h := (hG _ hmNR).2; dsimp only [GoldenNode] at h
      simp only [hmR, hFalsum, and_self, ↓reduceIte] at h; rw [← h0Eq]; exact h.mono he
    have hImpAB : p.HasImp (nodeOf ((vF.imp dF).imp ((dF.imp vF).imp .falsum))) (nodeOf (vF.imp dF)) (nodeOf ((dF.imp vF).imp .falsum)) := by
      have h := (hG _ hmAB).2; dsimp only [GoldenNode] at h
      simp only [hmL, hmNR, and_self, ↓reduceIte] at h; exact h.mono he
    have hImpAnd : p.HasImp (nodeOf (((vF.imp dF).imp ((dF.imp vF).imp .falsum)).imp .falsum))
        (nodeOf ((vF.imp dF).imp ((dF.imp vF).imp .falsum))) 0 := by
      have h := (hG _ hSelf).2; dsimp only [GoldenNode] at h
      simp only [hmAB, hFalsum, and_self, ↓reduceIte] at h; rw [← h0Eq]; exact h.mono he
    obtain ⟨p1, i1, e1, v1, n1, sc1, h1⟩ := pbIdAt p hv (by omega) (by omega) hImpL ((hG _ hmV).1.mono he) ((hG _ hmL).1.mono he)
    obtain ⟨p2, i2, e2, v2, n2, sc2, h2⟩ := pbIdAt p1 v1 (by omega) (by omega) (hImpR.mono e1)
      ((hG _ hmV).1.mono (he.trans e1)) ((hG _ hmR).1.mono (he.trans e1))
    obtain ⟨p3, idx, e3, v3, n3, sc3, hd3⟩ := pbAndIntroAt p2 v2 (by omega) (by omega)
      (hImpNR.mono (e1.trans e2)) (hImpAB.mono (e1.trans e2)) (hImpAnd.mono (e1.trans e2))
      ((hG _ hmL).1.mono (he.trans (e1.trans e2))) ((hG _ hmR).1.mono (he.trans (e1.trans e2)))
      ((hG _ hmNR).1.mono (he.trans (e1.trans e2))) ((hG _ hmAB).1.mono (he.trans (e1.trans e2)))
      ((hG _ hSelf).1.mono (he.trans (e1.trans e2))) (h1.mono e2) h2
    exact ⟨p3, idx, e1.trans (e2.trans e3), v3, by omega, by omega, hd3⟩
  have hLoop : ∀ (ks : List (Fin cGates.length)) (p : DagPB R instSize s),
      pb0.Ext p → p.Valid →
      p.pfNodes.length + 50 * ks.length ≤ dagBudgetConst * (s * s) →
      p.steps.length + 40 * ks.length ≤ dagBudgetConst * (s * s) →
      ∃ pb, p.Ext pb ∧ pb.Valid ∧
        pb.pfNodes.length ≤ p.pfNodes.length + 50 * ks.length ∧
        pb.steps.length ≤ p.steps.length + 40 * ks.length ∧
        ∀ k ∈ ks, ∃ idx, pb.HasStep idx (nodeOf (liftFormula E
          (fregeIff (.var ⟨(nA + nB + nZ) + R.outLen instSize + k.val, by omega⟩) (gateToFrege cGates.length cGates[k.val])))) := by
    intro ks; induction ks with
    | nil => intro p _ hv _ _; exact ⟨p, DagPB.Ext.refl p, hv, by omega, by omega, fun _ h => by cases h⟩
    | cons k rest ih =>
        intro p he hv hNp hSp
        obtain ⟨p1, i1, e1, v1, n1, sc1, hd1⟩ := hOne k.val k.isLt p he hv
          (by simp only [List.length_cons] at hNp; omega) (by simp only [List.length_cons] at hSp; omega)
        obtain ⟨p2, e2, v2, n2, sc2, hRest⟩ := ih p1 (he.trans e1) v1
          (by simp only [List.length_cons] at hNp; omega) (by simp only [List.length_cons] at hSp; omega)
        refine ⟨p2, e1.trans e2, v2, by simp only [List.length_cons]; omega, by simp only [List.length_cons]; omega, fun j hj => ?_⟩
        rcases List.mem_cons.mp hj with rfl | hj'
        · exact ⟨i1, hd1.mono e2⟩
        · exact hRest j hj'
  obtain ⟨pb, he, hv, hnp, hsp, hAll⟩ := hLoop (List.finRange cGates.length) pb0 (DagPB.Ext.refl pb0) hv0
    (by rw [List.length_finRange]; exact hN) (by rw [List.length_finRange]; exact hS)
  refine ⟨pb, he, hv, by rw [List.length_finRange] at hnp; exact hnp,
    by rw [List.length_finRange] at hsp; exact hsp, fun φ hφ => ?_⟩
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hφ
  exact hAll k (List.mem_finRange k)


end SplitReduce

end PNP.EFTFNPCanonicalPair
