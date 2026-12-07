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
    (pb : DagPB R instSize s) (l r : Nat) : pb.Ext (pb.pushNode l r).1 :=
  ⟨rfl, rfl, by simp [DagPB.pushNode], fun i hi => by
    dsimp only [DagPB.pushNode]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi],
   Nat.le_refl _, fun _ _ => rfl⟩

private theorem nodeKind_ge_pfBase (R : CircuitTFNP) (instSize s g : Nat)
    (hg : DagLayout.pfBase R instSize s ≤ g) :
    DagLayout.nodeKind R instSize s g =
      .wit ((4 * s + 2 * instSize) + (g - DagLayout.pfBase R instSize s)) := by
  have h1 : DagLayout.rBase R instSize s ≤ g := Nat.le_trans (Nat.le_add_right _ _) hg
  have h2 : DagLayout.yNegBase R instSize s ≤ g := Nat.le_trans (Nat.le_add_right _ _) h1
  have h3 : DagLayout.uNegBase R instSize s ≤ g := Nat.le_trans (Nat.le_add_right _ _) h2
  have h4 : DagLayout.yBase instSize s ≤ g := Nat.le_trans (Nat.le_add_right _ _) h3
  have h5 : DagLayout.fwdBase s ≤ g := Nat.le_trans (Nat.le_add_right _ _) h4
  have h6 : DagLayout.aGateBase s ≤ g :=
    Nat.le_trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left s Nat.two_pos) 2) h5
  have h7 : 2 ≤ g := Nat.le_trans (Nat.le_add_right 2 s) h6
  dsimp only [DagLayout.nodeKind]
  rw [ite_eq_right fun h => (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.two_pos h7)) h,
    ite_eq_right fun h => (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.one_lt_two h7)) h,
    ite_eq_right fun h => (Nat.not_lt.mpr h6) h,
    ite_eq_right fun h => (Nat.not_lt.mpr h5) h,
    ite_eq_right fun h => (Nat.not_lt.mpr h4) h,
    ite_eq_right fun h => (Nat.not_lt.mpr h3) h,
    ite_eq_right fun h => (Nat.not_lt.mpr h2) h,
    ite_eq_right fun h => (Nat.not_lt.mpr h1) h,
    ite_eq_right fun h => (Nat.not_lt.mpr hg) h]

/-- The node freshly allocated by `pushNode l r` satisfies `HasImp`. -/
theorem DagPB.pushNode_hasImp {R : CircuitTFNP} {instSize s : Nat}
    (pb : DagPB R instSize s) (l r : Nat)
    (hCap : pb.pfNodes.length < dagBudgetConst * (s * s))
    (hl : l < DagLayout.pfBase R instSize s + pb.pfNodes.length)
    (hr : r < DagLayout.pfBase R instSize s + pb.pfNodes.length) :
    (pb.pushNode l r).1.HasImp (pb.pushNode l r).2 l r := by
  let g := DagLayout.pfBase R instSize s + pb.pfNodes.length
  have hnk : DagLayout.nodeKind R instSize s g =
      .wit ((4 * s + 2 * instSize) + pb.pfNodes.length) := by
    rw [nodeKind_ge_pfBase R instSize s g (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  dsimp only [DagPB.HasImp, DagPB.pushNode]
  change g < _ ∧ (DagLayout.nodeKind R instSize s g).isImp = true ∧ l < g ∧ r < g ∧ _
  refine ⟨Nat.add_lt_add_left hCap _, by rw [hnk]; rfl, hl, hr, ?_⟩
  rw [hnk]
  simp only [Nat.not_lt.mpr (Nat.le_add_right _ _), ↓reduceIte, Nat.add_sub_cancel_left,
    DagPB.pushNode, List.length_append, List.length_cons, List.length_nil, Nat.lt_succ_self,
    true_and, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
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
    (pb : DagPB R instSize s) (st : DagStep) : pb.Ext (pb.pushStep st).1 :=
  ⟨rfl, rfl, Nat.le_refl _, fun _ _ => rfl, by simp [DagPB.pushStep], fun i hi => by
    dsimp only [DagPB.pushStep]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]⟩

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

private theorem mul_add_div_eq {k m r : Nat} (hm : 0 < m) (hr : r < m) : (k * m + r) / m = k := by
  rw [Nat.mul_comm k m, Nat.mul_add_div hm, Nat.div_eq_of_lt hr, Nat.add_zero]

private theorem mul_add_mod_eq {k m r : Nat} (hr : r < m) : (k * m + r) % m = r := by
  rw [Nat.mul_comm k m, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

private theorem toWitB_eqMask {W n G : Nat} (a : Assignment (W + n))
    (p q : Fin G → InterpWire (W + n)) (vp vq : Nat)
    (hp : ∀ k : Fin G, (p k).eval a [] = decide (k.val = vp))
    (hq : ∀ k : Fin G, (q k).eval a [] = decide (k.val = vq))
    (heq : vp = vq) : DagLayout.eqMaskSpec p q a = true := by
  subst heq
  exact List.all_eq_true.mpr fun k _ => by rw [hp k, hq k, beq_self_eq_true]

private theorem toWitB_childWire {R : CircuitTFNP} {instSize s n : Nat}
    (hs : 0 < s) (h8s : 8 * (s * s) ≤ n) (pb : DagPB R instSize s)
    (wB : Assignment (DagLayout.witLenB R instSize s)) (z' : Assignment n)
    (witPair : Nat → Nat × Nat)
    (hAAgree : ∀ (i : Nat) (hi : i < s) (k : Nat) (hk : k < DagLayout.aGateNode s i) (isR : Bool),
      z' ⟨DagLayout.zChildBit s i k isR,
        DagLayout.zChildBit_lt hs h8s hi (by dsimp only [DagLayout.aGateNode] at hk; omega) isR⟩ =
        decide (k = cond isR (pb.aChild i).2 (pb.aChild i).1))
    (hWit : ∀ (wIdx k : Nat) (isR : Bool) (hw : wIdx < 4 * s + 2 * instSize + dagBudgetConst * (s * s))
        (hk : k < DagLayout.totalNodes R instSize s),
      wB ⟨DagLayout.witChildBit (DagLayout.totalNodes R instSize s) wIdx k isR,
        DagLayout.witChildBit_lt R instSize s wIdx k isR hw hk⟩ =
        decide (k = cond isR (witPair wIdx).2 (witPair wIdx).1))
    (hWP : ∀ wIdx l r, (if wIdx < 4 * s + 2 * instSize then pb.fwdChild wIdx = (l, r)
        else (wIdx - (4 * s + 2 * instSize) < pb.pfNodes.length ∧
          pb.pfNodes.getD (wIdx - (4 * s + 2 * instSize)) (0, 0) = (l, r))) →
      witPair wIdx = (l, r))
    (g l r : Nat) (hg : g < DagLayout.totalNodes R instSize s) (hImp : pb.HasImp g l r)
    (isR : Bool) (k : Fin (DagLayout.totalNodes R instSize s)) :
    (DagLayout.childMaskWire R instSize s n hs h8s isR g hg k).eval (concatAssign wB z') [] =
      decide (k.val = cond isR r l) := by
  have hm := hImp.2.2.2.2
  have hFalse : ¬ k.val < g →
      (Bool.false : Bool) = decide (k.val = cond isR r l) := fun hkg =>
    (decide_eq_false (by have := hImp.2.2.1; have := hImp.2.2.2.1; cases isR <;> simp <;> omega)).symm
  dsimp only [DagLayout.childMaskWire]
  cases hnk : DagLayout.nodeKind R instSize s g with
  | leaf => rw [hnk] at hm; exact False.elim hm
  | fixed fl fr => rw [hnk] at hm; rcases hm with ⟨rfl, rfl⟩; rfl
  | aGate i =>
      rw [hnk] at hm
      have hi := (DagLayout.nodeKind_inv R instSize s g hg).2.1 i hnk
      cases Nat.decLt k.val g with
      | isTrue hkg =>
        have hk2 : k.val < 2 + 2 * s := by rw [hi.2] at hkg; omega
        dsimp only
        rw [dite_eq_left_of_eq_true (eq_true ⟨hi.1, hkg, hk2⟩)]
        dsimp only [InterpWire.eval]
        rw [concatAssign_right wB z' _ (by dsimp only; omega)]
        have hzk := hAAgree i hi.1 k.val (by dsimp only [DagLayout.aGateNode]; omega) isR
        rw [hm] at hzk
        simpa only [Nat.add_sub_cancel_left, beq_true] using hzk
      | isFalse hkg =>
        dsimp only
        rw [dite_eq_right_of_eq_false (eq_false fun h => hkg h.2.1)]
        cases isR <;> exact hFalse hkg
  | wit wIdx =>
      rw [hnk] at hm
      have hwLt := (DagLayout.nodeKind_inv R instSize s g hg).2.2 wIdx hnk
      cases Nat.decLt k.val g with
      | isTrue hkg =>
        dsimp only
        rw [dite_eq_left_of_eq_true (eq_true ⟨hwLt, hkg⟩)]
        dsimp only [InterpWire.eval]
        rw [concatAssign_left wB z' _ (DagLayout.witChildBit_lt R instSize s wIdx k.val isR hwLt k.isLt)]
        have hrw := hWit wIdx k.val isR hwLt k.isLt
        rw [hWP wIdx l r hm] at hrw
        simpa only [beq_true] using hrw
      | isFalse hkg =>
        dsimp only
        rw [dite_eq_right_of_eq_false (eq_false fun h => hkg h.2)]
        cases isR <;> exact hFalse hkg

private theorem toWitB_isImp {R : CircuitTFNP} {instSize s n : Nat}
    (hs : 0 < s) (h8s : 8 * (s * s) ≤ n) (pb : DagPB R instSize s)
    (a : Assignment (DagLayout.witLenB R instSize s + n))
    (hCW : ∀ (g l r : Nat) (hg : g < DagLayout.totalNodes R instSize s), pb.HasImp g l r →
      ∀ (isR : Bool) (k : Fin (DagLayout.totalNodes R instSize s)),
        (DagLayout.childMaskWire R instSize s n hs h8s isR g hg k).eval a [] = decide (k.val = cond isR r l))
    (m p q : Fin (DagLayout.totalNodes R instSize s) → InterpWire (DagLayout.witLenB R instSize s + n))
    (g l r : Nat) (hImp : pb.HasImp g l r)
    (hm : ∀ k, (m k).eval a [] = decide (k.val = g))
    (hp : ∀ k, (p k).eval a [] = decide (k.val = l))
    (hq : ∀ k, (q k).eval a [] = decide (k.val = r)) :
    DagLayout.isImpSpec R instSize s n hs h8s m p q a = true := by
  dsimp only [DagLayout.isImpSpec]
  rw [Bool.and_eq_true]
  refine ⟨List.any_eq_true.mpr ⟨⟨g, hImp.1⟩, List.mem_finRange _, by rw [hm]; exact decide_eq_true rfl⟩,
    List.all_eq_true.mpr fun k _ => ?_⟩
  cases Nat.decEq k.val g with
  | isTrue hkg =>
    have hImpK : (DagLayout.nodeKind R instSize s k.val).isImp = true := hkg ▸ hImp.2.1
    simp only [hImpK, ↓reduceIte, Bool.or_eq_true]
    right; rw [Bool.and_eq_true]
    exact ⟨toWitB_eqMask a _ p l l (hCW k.val l r k.isLt (hkg ▸ hImp) false) hp rfl,
      toWitB_eqMask a _ q r r (hCW k.val l r k.isLt (hkg ▸ hImp) true) hq rfl⟩
  | isFalse hkg =>
    have hmf : (m k).eval a [] = false := by rw [hm k]; exact decide_eq_false hkg
    rw [hmf]; split_ifs <;> rfl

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
    have : 1 ≤ s * s := Nat.mul_le_mul hs hs
    dsimp only [T, dagBudgetConst]; omega
  obtain ⟨idx0, hIdx0Lt, hIdx0Line⟩ := hLastZero
  let padStep : DagStep := pb.steps.getD idx0 (.fA 0)
  have hPadEq : padStep = pb.steps[idx0]'hIdx0Lt := by
    dsimp only [padStep]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hIdx0Lt, Option.getD_some]
  let stepAt (t : Nat) : DagStep :=
    if t < pb.steps.length then pb.steps.getD t (.fA 0) else padStep
  have hStepAt_lt : ∀ t (ht : t < pb.steps.length), stepAt t = pb.steps[t]'ht := fun t ht => by
    simp only [stepAt, ht, ↓reduceIte, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem ht, Option.getD_some]
  have hStepAt_ge : ∀ t, ¬ t < pb.steps.length → stepAt t = padStep := fun t ht => by
    simp only [stepAt, ht, ↓reduceIte]
  let witPair (wIdx : Nat) : Nat × Nat :=
    if wIdx < Nwit then pb.fwdChild wIdx
    else let pi := wIdx - Nwit
      if pi < pb.pfNodes.length then pb.pfNodes.getD pi (0, 0) else (0, 0)
  let witEnd := (Nwit + T) * (2 * G)
  let wB : Assignment W := fun v =>
    if v.val < witEnd then
      let wIdx := v.val / (2 * G); let rem := v.val % (2 * G)
      decide (rem % G = cond (decide (G ≤ rem)) (witPair wIdx).2 (witPair wIdx).1)
    else
      let off := v.val - witEnd; let q := off / G
      decide (off % G = (stepAt (q / 9)).slot (q % 9))
  refine ⟨wB, ?_⟩
  rw [DagLayout.mkVerifierB_eval R instSize s n hs h8s wB z']
  let a := concatAssign wB z'
  have hGpos : 0 < G := DagLayout.botNode_lt R instSize s
  have hReadWit : ∀ (wIdx k : Nat) (isR : Bool) (hw : wIdx < Nwit + T) (hk : k < G),
      wB ⟨DagLayout.witChildBit G wIdx k isR,
        DagLayout.witChildBit_lt R instSize s wIdx k isR hw hk⟩ =
        decide (k = cond isR (witPair wIdx).2 (witPair wIdx).1) := fun wIdx k isR hw hk => by
    have hVal : DagLayout.witChildBit G wIdx k isR =
        wIdx * (2 * G) + ((if isR = true then G else 0) + k) := by dsimp only [DagLayout.witChildBit]; omega
    have hRemLt : (if isR = true then G else 0) + k < 2 * G := by cases isR <;> (simp; omega)
    have hLtEnd : DagLayout.witChildBit G wIdx k isR < witEnd := by
      rw [hVal]; have h1 := Nat.mul_le_mul_right (2 * G) (show wIdx + 1 ≤ Nwit + T by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1; dsimp only [witEnd]; omega
    have hwB : wB ⟨DagLayout.witChildBit G wIdx k isR,
        DagLayout.witChildBit_lt R instSize s wIdx k isR hw hk⟩ =
        decide (DagLayout.witChildBit G wIdx k isR % (2 * G) % G =
          cond (decide (G ≤ DagLayout.witChildBit G wIdx k isR % (2 * G)))
            (witPair (DagLayout.witChildBit G wIdx k isR / (2 * G))).2
            (witPair (DagLayout.witChildBit G wIdx k isR / (2 * G))).1) :=
      ite_eq_left_iff.mpr fun h => absurd hLtEnd h
    rw [hwB, hVal, mul_add_div_eq (by omega) hRemLt, mul_add_mod_eq hRemLt]
    cases isR
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.mod_eq_of_lt hk,
        decide_eq_false (show ¬ G ≤ k by omega), Bool.cond_false]
    · simp only [↓reduceIte, decide_eq_true (show G ≤ G + k by omega), Bool.cond_true,
        Nat.add_mod_left, Nat.mod_eq_of_lt hk]
  have hStepWire : ∀ (t sl : Nat) (ht : t < T) (hsl : sl < 9) (k : Fin G),
      (DagLayout.stepMaskWire R instSize s n t sl ht hsl k).eval a [] =
        decide (k.val = (stepAt t).slot sl) := fun t sl ht hsl k => by
    dsimp only [DagLayout.stepMaskWire, InterpWire.eval, a]
    rw [concatAssign_left wB z' _ (DagLayout.stepMaskBit_lt R instSize s t sl k.val ht hsl k.isLt)]
    have hGeEnd : ¬ DagLayout.stepMaskBit G Nwit T t sl k.val < witEnd := by
      dsimp only [DagLayout.stepMaskBit, witEnd]; omega
    dsimp only [wB]; rw [ite_eq_right_iff.mpr fun h => absurd h hGeEnd]
    have hsub : DagLayout.stepMaskBit G Nwit T t sl k.val - witEnd = (t * 9 + sl) * G + k.val := by
      dsimp only [DagLayout.stepMaskBit, witEnd]; omega
    rw [hsub, mul_add_div_eq hGpos k.isLt, mul_add_mod_eq k.isLt,
      mul_add_div_eq (by decide) hsl, mul_add_mod_eq hsl, beq_true]
  have hCW := toWitB_childWire hs h8s pb wB z' witPair hAAgree hReadWit fun wIdx l r hm => by
    dsimp only [witPair]; split_ifs at hm ⊢ <;> [exact hm; exact hm.2; exact False.elim (by omega)]
  have hIsImp := toWitB_isImp hs h8s pb a hCW
  have hEqMask := toWitB_eqMask (G := G) a
  dsimp only [DagLayout.verifierBSpec]
  rw [Bool.and_eq_true]
  refine ⟨List.all_eq_true.mpr fun t _ => ?_, ?_⟩
  · have hValT : pb.StepValid t.val (stepAt t.val) := by
      by_cases ht : t.val < pb.steps.length
      · rw [hStepAt_lt t.val ht]; exact hValid.2.2.2 t.val ht
      · rw [hStepAt_ge t.val ht, hPadEq]
        have hV0 := hValid.2.2.2 idx0 hIdx0Lt
        cases hst : pb.steps[idx0]'hIdx0Lt with
        | mp line a imp i j =>
            rw [hst] at hV0
            exact ⟨hV0.1, Nat.lt_trans hV0.2.1 (by omega), Nat.lt_trans hV0.2.2.1 (by omega),
              hV0.2.2.2.1, hV0.2.2.2.2⟩
        | axK _ _ _ _ | axS _ _ _ _ _ _ _ _ _ | axDN _ _ _ _ | fA _ | fR _ =>
            rw [hst] at hV0; exact hV0
    change DagLayout.stepOKSpec R instSize s n hs h8s t a = true
    dsimp only [DagLayout.stepOKSpec]
    simp only [Bool.or_eq_true, Bool.and_eq_true]
    have hsl (st : DagStep) (hst : stepAt t.val = st) (sl : Fin 9) (k : Fin G) :
        (DagLayout.stepMaskWire R instSize s n t.val sl.val t.isLt sl.isLt k).eval a [] =
          decide (k.val = st.slot sl.val) := by rw [hStepWire t.val sl.val t.isLt sl.isLt k, hst]

    have hSlotAt : ∀ (u : Nat) (hu : u < pb.steps.length) (x : Nat),
        pb.HasStep u x → (stepAt u).slot 0 = x := fun u hu x hx => by
      rw [hStepAt_lt u hu]
      have hl := hx.2
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some] at hl
      cases hs' : pb.steps[u]'hu <;> (rw [hs'] at hl; exact hl)
    cases hst : stepAt t.val with
    | axK line a0 b0 ba =>
        rw [hst] at hValT; let f := hsl _ hst
        exact Or.inl ⟨hIsImp _ _ _ line a0 ba hValT.1 (f 0) (f 1) (f 3),
          hIsImp _ _ _ ba b0 a0 hValT.2 (f 3) (f 2) (f 1)⟩
    | axS line a0 b0 c0 s4 s5 s6 s7 s8 =>
        rw [hst] at hValT; let f := hsl _ hst
        exact Or.inr (Or.inl ⟨hIsImp _ _ _ line s5 s8 hValT.1 (f 0) (f 5) (f 8),
          hIsImp _ _ _ s5 a0 s4 hValT.2.1 (f 5) (f 1) (f 4),
          hIsImp _ _ _ s4 b0 c0 hValT.2.2.1 (f 4) (f 2) (f 3),
          hIsImp _ _ _ s8 s6 s7 hValT.2.2.2.1 (f 8) (f 6) (f 7),
          hIsImp _ _ _ s6 a0 b0 hValT.2.2.2.2.1 (f 6) (f 1) (f 2),
          hIsImp _ _ _ s7 a0 c0 hValT.2.2.2.2.2 (f 7) (f 1) (f 3)⟩)
    | axDN line a0 na nna =>
        rw [hst] at hValT; let f := hsl _ hst
        exact Or.inr (Or.inr (Or.inl ⟨hIsImp _ _ _ line nna a0 hValT.1 (f 0) (f 3) (f 1),
          hIsImp _ _ _ nna na 0 hValT.2.1 (f 3) (f 2) (fun _ => rfl),
          hIsImp _ _ _ na a0 0 hValT.2.2 (f 2) (f 1) (fun _ => rfl)⟩))
    | mp line a0 imp i j =>
        rw [hst] at hValT; let f := hsl _ hst
        have hAny (k : Nat) (hk : k < t.val) (sl : Fin 9) (x : Nat)
            (hs : pb.HasStep k x) (hx : (DagStep.mp line a0 imp i j).slot sl.val = x) :
            (List.finRange t.val).any (fun u => DagLayout.eqMaskSpec (DagLayout.stepMaskWire R instSize s n u.val 0
              (Nat.lt_trans u.isLt t.isLt) (by decide))
              (DagLayout.stepMaskWire R instSize s n t.val sl.val t.isLt sl.isLt) a) = true :=
          List.any_eq_true.mpr ⟨⟨k, hk⟩, List.mem_finRange _,
            hEqMask _ _ _ _ (hStepWire k 0 _ (by decide)) (f sl) ((hSlotAt k hs.1 x hs).trans hx.symm)⟩
        exact Or.inr <| Or.inr <| Or.inr <| Or.inl
          ⟨hIsImp _ _ _ imp a0 line hValT.1 (f 2) (f 1) (f 0),
           hAny i hValT.2.1 1 a0 hValT.2.2.2.1 rfl, hAny j hValT.2.2.1 2 imp hValT.2.2.2.2 rfl⟩
    | fA line =>
        rw [hst] at hValT
        exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
          (hEqMask _ _ line _ (hsl _ hst 0) (fun _ => rfl) hValT)
    | fR line =>
        rw [hst] at hValT
        exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr
          (hEqMask _ _ line _ (hsl _ hst 0) (fun _ => rfl) hValT)
  · have hLastSlot : (stepAt (T - 1)).slot 0 = 0 := by
      have hSlotOfLine : ∀ st : DagStep, st.slot 0 = st.line := fun st => by cases st <;> rfl
      rw [hSlotOfLine, hStepAt_ge (T - 1) (by omega)]; exact hIdx0Line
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

private theorem bud_use {a k d cap : Nat} (h : a + (k + d) ≤ cap) : a + k ≤ cap :=
  Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right k d) a) h

private theorem bu {a k tot cap : Nat} (d : Nat) (h : a + tot ≤ cap) (hk : k + d = tot := by rfl) :
    a + k ≤ cap :=
  Nat.le_trans (Nat.add_le_add_left (hk ▸ Nat.le_add_right k d) a) h

private theorem bud_le {a b k1 tot cap : Nat} (k2 : Nat)
    (h1 : a ≤ b + k1) (h2 : b + tot ≤ cap) (hk : k1 + k2 = tot := by rfl) : a + k2 ≤ cap :=
  Nat.le_trans (Nat.add_le_add_right h1 k2) (Nat.add_assoc b k1 k2 ▸ hk ▸ h2)

private theorem bud_eq {a b k1 tot cap : Nat} (k2 : Nat)
    (h1 : a = b + k1) (h2 : b + tot ≤ cap) (hk : k1 + k2 = tot := by rfl) : a + k2 ≤ cap :=
  bud_le k2 h1.le h2 hk

private theorem used_le {a b c k1 k2 : Nat}
    (h1 : b ≤ a + k1) (h2 : c ≤ b + k2) : c ≤ a + (k1 + k2) :=
  Nat.le_trans h2 (Nat.add_assoc a k1 k2 ▸ Nat.add_le_add_right h1 k2)

private theorem ul2 {a b c d k1 k2 k3 : Nat}
    (h1 : b ≤ a + k1) (h2 : c ≤ b + k2) (h3 : d ≤ c + k3) : d ≤ a + (k1 + k2 + k3) :=
  used_le (used_le h1 h2) h3

private theorem used_eq {a b c k1 k2 : Nat}
    (h1 : b ≤ a + k1) (h2 : c = b + k2) : c ≤ a + (k1 + k2) :=
  used_le h1 h2.le

private theorem ue2 {a b c d k1 k2 k3 : Nat}
    (h1 : b ≤ a + k1) (h2 : c = b + k2) (h3 : d = c + k3) : d ≤ a + (k1 + k2 + k3) :=
  used_eq (used_eq h1 h2) h3

private theorem used_pad {a b k d : Nat} (h : b ≤ a + k) : b ≤ a + (k + d) :=
  Nat.le_trans h (Nat.add_le_add_left (Nat.le_add_right k d) a)

private theorem up {a b k tot : Nat} (d : Nat) (h : b ≤ a + k) (hk : k + d = tot := by rfl) :
    b ≤ a + tot :=
  hk ▸ used_pad h

private theorem zero_eq {a b : Nat} (h : b = a) : b ≤ a + 0 := h.le

private theorem DagPB.inBounds_of_lt_fwdBase {R : CircuitTFNP} {instSize s : Nat}
    (pb : DagPB R instSize s) {g : Nat} (hg : g < DagLayout.fwdBase s) : pb.InBounds g := by
  have hlt : DagLayout.fwdBase s ≤ DagLayout.pfBase R instSize s := by
    dsimp only [DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase,
      DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega
  exact Nat.lt_of_lt_of_le hg (Nat.le_trans hlt (Nat.le_add_right _ _))

private theorem DagPB.inBounds_zero {R : CircuitTFNP} {instSize s : Nat}
    (pb : DagPB R instSize s) : pb.InBounds 0 :=
  pb.inBounds_of_lt_fwdBase (by dsimp only [DagLayout.fwdBase]; omega)

private theorem DagPB.inBounds_one {R : CircuitTFNP} {instSize s : Nat}
    (pb : DagPB R instSize s) : pb.InBounds 1 :=
  pb.inBounds_of_lt_fwdBase (by dsimp only [DagLayout.fwdBase]; omega)

private theorem DagPB.inBounds_aGate {R : CircuitTFNP} {instSize s : Nat}
    (pb : DagPB R instSize s) {i : Nat} (hi : i < s) :
    pb.InBounds (DagLayout.aGateNode s i) :=
  pb.inBounds_of_lt_fwdBase (by dsimp only [DagLayout.aGateNode, DagLayout.fwdBase]; omega)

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
  refine ⟨res.1, res.2, pb0.pushNode_ext l r, pb0.pushNode_valid l r hv hN hl hr,
    by simp [res, DagPB.pushNode], rfl, pb0.pushNode_hasImp l r hN hl hr,
    by simp [res, DagPB.pushNode, DagPB.InBounds]⟩

/-- Append one already-validated `DagStep` to `pb` under step-budget headroom. -/
theorem pbEmit {R : CircuitTFNP} {instSize s : Nat} (pb0 : DagPB R instSize s)
    (hv : pb0.Valid) (hS : pb0.steps.length + 1 ≤ dagBudgetConst * (s * s))
    (st : DagStep) (hst : pb0.StepValid pb0.steps.length st) :
    ∃ pb idx, pb0.Ext pb ∧ pb.Valid ∧ pb.pfNodes.length = pb0.pfNodes.length ∧
      pb.steps.length = pb0.steps.length + 1 ∧ pb.HasStep idx st.line :=
  ⟨(pb0.pushStep st).1, (pb0.pushStep st).2, pb0.pushStep_ext st,
   pb0.pushStep_valid st hv hS hst, rfl, by simp [DagPB.pushStep], pb0.pushStep_hasStep st⟩

/-- Derive `a → b` using `mp` from already-derived `i : a` and `j : a → b` (`0` nodes, `1` step). -/
theorem pbMP {R : CircuitTFNP} {instSize s : Nat} (pb0 : DagPB R instSize s)
    (hv : pb0.Valid) (hS : pb0.steps.length + 1 ≤ dagBudgetConst * (s * s))
    {imp a b i j : Nat} (hImp : pb0.HasImp imp a b) (hi : pb0.HasStep i a) (hj : pb0.HasStep j imp) :
    PBStep pb0 0 1 b := by
  obtain ⟨pb, idx, he, hv', hn, hs, hst⟩ :=
    pbEmit pb0 hv hS (.mp b a imp i j) ⟨hImp, hi.1, hj.1, hi, hj⟩
  exact ⟨pb, idx, he, hv', hn.le, hs.le, hst⟩

/-- Derive `a → (b → a)` into fresh nodes (`2` nodes, `1` step). -/
theorem pbAxKFresh {R : CircuitTFNP} {instSize s : Nat} (pb0 : DagPB R instSize s)
    (hv : pb0.Valid) (hN : pb0.pfNodes.length + 2 ≤ dagBudgetConst * (s * s))
    (hS : pb0.steps.length + 1 ≤ dagBudgetConst * (s * s))
    {a b : Nat} (ha : pb0.InBounds a) (hb : pb0.InBounds b) :
    ∃ pb idx ba line, pb0.Ext pb ∧ pb.Valid ∧
      pb.pfNodes.length ≤ pb0.pfNodes.length + 2 ∧ pb.steps.length ≤ pb0.steps.length + 1 ∧
      pb.HasImp ba b a ∧ pb.HasImp line a ba ∧ pb.InBounds ba ∧ pb.InBounds line ∧ pb.HasStep idx line := by
  obtain ⟨p1, ba, e1, v1, n1, s1, hba, iba⟩ := pbAlloc pb0 hv (bu 1 hN) hb ha
  obtain ⟨p2, line, e2, v2, n2, s2, hline, iline⟩ := pbAlloc p1 v1 (bud_eq 1 n1 hN) (ha.mono e1) iba
  obtain ⟨p3, idx, e3, v3, n3, s3, hst⟩ := pbEmit p2 v2 (s2.symm ▸ s1.symm ▸ hS) (.axK line a b ba)
    ⟨hline, hba.mono e2⟩
  exact ⟨p3, idx, ba, line, e1.trans (e2.trans e3), v3,
    n3 ▸ used_eq n1.le n2, s3.le.trans (s2.symm ▸ s1.symm ▸ Nat.le_refl _),
    (hba.mono e2).mono e3, hline.mono e3, (iba.mono e2).mono e3, iline.mono e3, hst⟩

/-- Derive `a → a` on any existing implication node `aa` with `HasImp pb0 aa a a` (`≤ 6` nodes, `≤ 5` steps). -/
theorem pbIdAt {R : CircuitTFNP} {instSize s : Nat} (pb0 : DagPB R instSize s)
    (hv : pb0.Valid) (hN : pb0.pfNodes.length + 6 ≤ dagBudgetConst * (s * s))
    (hS : pb0.steps.length + 5 ≤ dagBudgetConst * (s * s))
    {aa a : Nat} (hAA : pb0.HasImp aa a a) (ha : pb0.InBounds a) (haa : pb0.InBounds aa) :
    PBStep pb0 6 5 aa := by
  obtain ⟨p1, s4, e1, v1, n1, sc1, hs4, is4⟩ := pbAlloc pb0 hv (bu 5 hN) haa ha
  have hN1 := bud_eq 5 n1 hN
  obtain ⟨p2, s5, e2, v2, n2, sc2, hs5, is5⟩ := pbAlloc p1 v1 (bu 4 hN1) (ha.mono e1) is4
  have e02 := e1.trans e2; have hN2 := bud_eq 4 n2 hN1
  obtain ⟨p3, s6, e3, v3, n3, sc3, hs6, is6⟩ := pbAlloc p2 v2 (bu 3 hN2) (ha.mono e02) (haa.mono e02)
  have hN3 := bud_eq 3 n3 hN2
  obtain ⟨p4, s8, e4, v4, n4, sc4, hs8, is8⟩ := pbAlloc p3 v3 (bu 2 hN3) is6 (haa.mono (e02.trans e3))
  obtain ⟨p5, lineS, e5, v5, n5, sc5, hlineS, _⟩ :=
    pbAlloc p4 v4 (bu 1 (bud_eq 2 n4 hN3)) (is5.mono (e3.trans e4)) is8
  have hS1 := sc1.symm ▸ hS; have hS2 := sc2.symm ▸ hS1; have hS3 := sc3.symm ▸ hS2; have hS4 := sc4.symm ▸ hS3
  have hS5 := sc5.symm ▸ hS4
  have hs05 : p5.steps.length = pb0.steps.length := sc5.trans (sc4.trans (sc3.trans (sc2.trans sc1)))
  let e05 := e02.trans (e3.trans (e4.trans e5))
  have h5 := (hs5.mono (e3.trans e4)).mono e5; have h4 := (hs4.mono (e2.trans (e3.trans e4))).mono e5
  have h6 := (hs6.mono e4).mono e5
  obtain ⟨p6, iS, e6, v6, n6, sc6, hS1⟩ := pbEmit p5 v5 (bu 4 hS5)
    (.axS lineS a aa a s4 s5 s6 aa s8) ⟨hlineS, h5, h4, hs8.mono e5, h6, hAA.mono e05⟩
  have hS6 := bud_eq 4 sc6 hS5
  obtain ⟨p7, iK1, e7, v7, n7, sc7, hK1⟩ :=
    pbEmit p6 v6 (bu 3 hS6) (.axK s5 a aa s4) ⟨h5.mono e6, h4.mono e6⟩
  have hS7 := bud_eq 3 sc7 hS6
  obtain ⟨p8, iMP1, e8, v8, n8, sc8, hMP1⟩ := pbMP p7 v7 (bu 2 hS7)
    (hlineS.mono (e6.trans e7)) hK1 (hS1.mono e7)
  have hS8 := bud_le 2 sc8 hS7
  obtain ⟨p9, iK2, e9, v9, n9, sc9, hK2⟩ := pbEmit p8 v8 (bu 1 hS8) (.axK s6 a a aa)
    ⟨h6.mono (e6.trans (e7.trans e8)), hAA.mono (e05.trans (e6.trans (e7.trans e8)))⟩
  obtain ⟨p10, iMP2, e10, v10, n10, sc10, hMP2⟩ := pbMP p9 v9 (bud_eq 1 sc9 hS8)
    (hs8.mono (e5.trans (e6.trans (e7.trans (e8.trans e9))))) hK2 (hMP1.mono e9)
  exact ⟨p10, iMP2, e05.trans (e6.trans (e7.trans (e8.trans (e9.trans e10)))), v10,
    up 1 (used_le (n9 ▸ used_le (n7 ▸ n6 ▸ ue2 (ue2 n1.le n2 n3) n4 n5) n8) n10),
    used_le (used_eq (used_le (used_eq (hs05 ▸ sc6).le sc7) sc8) sc9) sc10, hMP2⟩

/-- Allocate `a → a` and derive it (`≤ 7` nodes, `≤ 5` steps). -/
theorem pbId {R : CircuitTFNP} {instSize s : Nat} (pb0 : DagPB R instSize s)
    (hv : pb0.Valid) (hN : pb0.pfNodes.length + 7 ≤ dagBudgetConst * (s * s))
    (hS : pb0.steps.length + 5 ≤ dagBudgetConst * (s * s))
    {a : Nat} (ha : pb0.InBounds a) :
    ∃ pb idx aa, pb0.Ext pb ∧ pb.Valid ∧
      pb.pfNodes.length ≤ pb0.pfNodes.length + 7 ∧ pb.steps.length ≤ pb0.steps.length + 5 ∧
      pb.HasImp aa a a ∧ pb.InBounds aa ∧ pb.HasStep idx aa := by
  obtain ⟨p1, aa, e1, v1, n1, sc1, haa, iaa⟩ := pbAlloc pb0 hv (bu 6 hN) ha ha
  obtain ⟨p2, idx, e2, v2, n2, sc2, hd⟩ := pbIdAt p1 v1 (bud_eq 6 n1 hN) (sc1.symm ▸ hS) haa (ha.mono e1) iaa
  exact ⟨p2, idx, aa, e1.trans e2, v2, used_le n1.le n2, sc1 ▸ sc2, haa.mono e2, iaa.mono e2, hd⟩

/-- Derive `topNode` (`1 = 0 → 0`, `≤ 6` nodes, `≤ 5` steps). -/
theorem pbTop {R : CircuitTFNP} {instSize s : Nat} (pb0 : DagPB R instSize s)
    (hv : pb0.Valid) (hN : pb0.pfNodes.length + 6 ≤ dagBudgetConst * (s * s))
    (hS : pb0.steps.length + 5 ≤ dagBudgetConst * (s * s)) :
    PBStep pb0 6 5 1 :=
  pbIdAt pb0 hv hN hS pb0.hasImp_top pb0.inBounds_zero pb0.inBounds_one

/-- Weakening onto an existing node `ba = b → a` from `i : a` (`≤ 1` node, `≤ 2` steps). -/
theorem pbWeakenAt {R : CircuitTFNP} {instSize s : Nat} (pb0 : DagPB R instSize s)
    (hv : pb0.Valid) (hN : pb0.pfNodes.length + 1 ≤ dagBudgetConst * (s * s))
    (hS : pb0.steps.length + 2 ≤ dagBudgetConst * (s * s))
    {ba a b i : Nat} (hBA : pb0.HasImp ba b a) (ha : pb0.InBounds a) (hba : pb0.InBounds ba)
    (hi : pb0.HasStep i a) : PBStep pb0 1 2 ba := by
  obtain ⟨p1, line, e1, v1, n1, sc1, hline, _⟩ := pbAlloc pb0 hv hN ha hba
  have hS := sc1.symm ▸ hS
  obtain ⟨p2, iK, e2, v2, n2, sc2, hK⟩ := pbEmit p1 v1 (bu 1 hS)
    (.axK line a b ba) ⟨hline, hBA.mono e1⟩
  obtain ⟨p3, idx, e3, v3, n3, sc3, hd⟩ := pbMP p2 v2 (bud_eq 1 sc2 hS)
    (hline.mono e2) (hi.mono (e1.trans e2)) hK
  exact ⟨p3, idx, e1.trans (e2.trans e3), v3, used_le (n2 ▸ n1.le) n3, used_le (sc1 ▸ sc2.le) sc3, hd⟩

/-- Allocate `ba = b → a` and derive it from `i : a` (`≤ 2` nodes, `≤ 2` steps). -/
theorem pbWeaken {R : CircuitTFNP} {instSize s : Nat} (pb0 : DagPB R instSize s)
    (hv : pb0.Valid) (hN : pb0.pfNodes.length + 2 ≤ dagBudgetConst * (s * s))
    (hS : pb0.steps.length + 2 ≤ dagBudgetConst * (s * s))
    {a b i : Nat} (ha : pb0.InBounds a) (hb : pb0.InBounds b) (hi : pb0.HasStep i a) :
    ∃ pb idx ba, pb0.Ext pb ∧ pb.Valid ∧
      pb.pfNodes.length ≤ pb0.pfNodes.length + 2 ∧ pb.steps.length ≤ pb0.steps.length + 2 ∧
      pb.HasImp ba b a ∧ pb.InBounds ba ∧ pb.HasStep idx ba := by
  obtain ⟨p1, ba, e1, v1, n1, sc1, hba, iba⟩ := pbAlloc pb0 hv (bu 1 hN) hb ha
  obtain ⟨p2, idx, e2, v2, n2, sc2, hd⟩ := pbWeakenAt p1 v1 (bud_eq 1 n1 hN) (sc1.symm ▸ hS)
    hba (ha.mono e1) iba (hi.mono e1)
  exact ⟨p2, idx, ba, e1.trans e2, v2, used_le n1.le n2, sc1 ▸ sc2, hba.mono e2, iba.mono e2, hd⟩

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
  obtain ⟨p1, s8, e1, v1, n1, sc1, hs8, is8⟩ := pbAlloc pb0 hv (bu 1 hN) iab iac
  obtain ⟨p2, lineS, e2, v2, n2, sc2, hlineS, _⟩ := pbAlloc p1 v1 (bud_eq 1 n1 hN) (iabc.mono e1) is8
  have hn := used_eq n1.le n2
  have hs02 : p2.steps.length = pb0.steps.length := sc2.trans sc1
  have hS := hs02.symm ▸ hS
  let e02 := e1.trans e2
  obtain ⟨p3, iS, e3, v3, n3, sc3, hS1⟩ := pbEmit p2 v2 (bu 2 hS)
    (.axS lineS a b c bc abc ab ac s8)
    ⟨hlineS, hABC.mono e02, hBC.mono e02, hs8.mono e2, hAB.mono e02, hAC.mono e02⟩
  have hn := n3.symm ▸ hn; have hS := bud_eq 2 sc3 hS
  obtain ⟨p4, iM1, e4, v4, n4, sc4, hM1⟩ := pbMP p3 v3 (bu 1 hS)
    (hlineS.mono e3) (hi1.mono (e02.trans e3)) hS1
  have hn := used_le hn n4; have hS := bud_le 1 sc4 hS
  obtain ⟨p5, iM2, e5, v5, n5, sc5, hM2⟩ := pbMP p4 v4 hS
    ((hs8.mono e2).mono (e3.trans e4)) (hi2.mono (e02.trans (e3.trans e4))) hM1
  exact ⟨p5, iM2, e02.trans (e3.trans (e4.trans e5)), v5,
    used_le hn n5, used_le (used_le (hs02 ▸ sc3).le sc4) sc5, hM2⟩

/-- Implication syllogism onto existing `ac = a → c` from `a → b` and `b → c` (`≤ 4` nodes, `≤ 5` steps). -/
theorem pbSyllAt {R : CircuitTFNP} {instSize s : Nat} (pb0 : DagPB R instSize s)
    (hv : pb0.Valid) (hN : pb0.pfNodes.length + 4 ≤ dagBudgetConst * (s * s))
    (hS : pb0.steps.length + 5 ≤ dagBudgetConst * (s * s))
    {a b c ab bc ac i1 i2 : Nat}
    (hAB : pb0.HasImp ab a b) (hBC : pb0.HasImp bc b c) (hAC : pb0.HasImp ac a c)
    (ha : pb0.InBounds a) (iab : pb0.InBounds ab) (ibc : pb0.InBounds bc) (iac : pb0.InBounds ac)
    (hi1 : pb0.HasStep i1 ab) (hi2 : pb0.HasStep i2 bc) :
    PBStep pb0 4 5 ac := by
  obtain ⟨p1, iW, abc, e1, v1, n1, sc1, habc, iabc, hW⟩ :=
    pbWeaken pb0 hv (bu 2 hN) (bu 3 hS) ibc ha hi2
  obtain ⟨p2, idx, e2, v2, n2, sc2, hd⟩ := pbImpMPAt p1 v1 (bud_le 2 n1 hN) (bud_le 3 sc1 hS)
    (hBC.mono e1) habc (hAB.mono e1) (hAC.mono e1) iabc (iab.mono e1) (iac.mono e1) hW (hi1.mono e1)
  exact ⟨p2, idx, e1.trans e2, v2, used_le n1 n2, used_le sc1 sc2, hd⟩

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
  obtain ⟨p1, ac, e1, v1, n1, sc1, hac, iac⟩ := pbAlloc pb0 hv (bu 4 hN) ha hc
  obtain ⟨p2, idx, e2, v2, n2, sc2, hd⟩ := pbSyllAt p1 v1 (bud_eq 4 n1 hN) (sc1.symm ▸ hS)
    (hAB.mono e1) (hBC.mono e1) hac (ha.mono e1) (iab.mono e1) (ibc.mono e1) iac (hi1.mono e1) (hi2.mono e1)
  exact ⟨p2, idx, ac, e1.trans e2, v2, used_le n1.le n2, sc1 ▸ sc2, hac.mono e2, iac.mono e2, hd⟩

/-- Ex falso quodlibet onto existing `za = 0 → a` (`≤ 10` nodes, `≤ 7` steps). -/
theorem pbExFalsoAt {R : CircuitTFNP} {instSize s : Nat} (pb0 : DagPB R instSize s)
    (hv : pb0.Valid) (hN : pb0.pfNodes.length + 10 ≤ dagBudgetConst * (s * s))
    (hS : pb0.steps.length + 7 ≤ dagBudgetConst * (s * s))
    {za a : Nat} (hZA : pb0.HasImp za 0 a) (ha : pb0.InBounds a) (iza : pb0.InBounds za) :
    PBStep pb0 10 7 za := by
  obtain ⟨p1, na, e1, v1, n1, sc1, hna, ina⟩ := pbAlloc pb0 hv (bu 9 hN) ha pb0.inBounds_zero
  have hN1 := bud_eq 9 n1 hN
  obtain ⟨p2, nna, e2, v2, n2, sc2, hnna, inna⟩ := pbAlloc p1 v1 (bu 8 hN1) ina p1.inBounds_zero
  have hN2 := bud_eq 8 n2 hN1
  obtain ⟨p3, dn, e3, v3, n3, sc3, hdn, idn⟩ := pbAlloc p2 v2 (bu 7 hN2) inna (ha.mono (e1.trans e2))
  have hs03 : p3.steps.length = pb0.steps.length := sc3.trans (sc2.trans sc1)
  have hS3 := hs03.symm ▸ hS
  let e03 := e1.trans (e2.trans e3)
  obtain ⟨p4, iDN, e4, v4, n4, sc4, hDN⟩ := pbEmit p3 v3 (bu 6 hS3)
    (.axDN dn a na nna) ⟨hdn, hnna.mono e3, (hna.mono e2).mono e3⟩
  have hN4 := n4.symm ▸ bud_eq 7 n3 hN2; have hS4 := bud_eq 6 sc4 hS3
  obtain ⟨p5, zNna, e5, v5, n5, sc5, hzNna, izNna⟩ := pbAlloc p4 v4 (bu 6 hN4)
    p4.inBounds_zero (inna.mono (e3.trans e4))
  obtain ⟨p6, iK, e6, v6, n6, sc6, hK⟩ := pbEmit p5 v5 (bu 5 (sc5.symm ▸ hS4))
    (.axK zNna 0 na nna) ⟨hzNna, (hnna.mono e3).mono (e4.trans e5)⟩
  let e06 := e03.trans (e4.trans (e5.trans e6))
  obtain ⟨p7, idx, e7, v7, n7, sc7, hd⟩ := pbSyllAt p6 v6 (bu 2 (n6.symm ▸ bud_eq 6 n5 hN4))
    (bud_eq 5 sc6 (sc5.symm ▸ hS4)) (hzNna.mono e6) (hdn.mono (e4.trans (e5.trans e6))) (hZA.mono e06)
    p6.inBounds_zero (izNna.mono e6) (idn.mono (e4.trans (e5.trans e6))) (iza.mono e06)
    hK (hDN.mono (e5.trans e6))
  exact ⟨p7, idx, e06.trans e7, v7,
    up 2 (used_le (n6 ▸ used_eq (n4 ▸ ue2 n1.le n2 n3) n5) n7),
    used_le (used_eq (sc5 ▸ (hs03 ▸ sc4).le) sc6) sc7, hd⟩

/-- Double-negation introduction onto existing `nna = (a → 0) → 0` from `i : a` (`≤ 15` nodes, `≤ 11` steps). -/
theorem pbDNIAt {R : CircuitTFNP} {instSize s : Nat} (pb0 : DagPB R instSize s)
    (hv : pb0.Valid) (hN : pb0.pfNodes.length + 15 ≤ dagBudgetConst * (s * s))
    (hS : pb0.steps.length + 11 ≤ dagBudgetConst * (s * s))
    {a na nna i : Nat} (hNA : pb0.HasImp na a 0) (hNNA : pb0.HasImp nna na 0)
    (ha : pb0.InBounds a) (ina : pb0.InBounds na) (inna : pb0.InBounds nna)
    (hi : pb0.HasStep i a) : PBStep pb0 15 11 nna := by
  obtain ⟨p1, iId, naNa, e1, v1, n1, sc1, hnaNa, inaNa, hId⟩ :=
    pbId pb0 hv (bu 8 hN) (bu 6 hS) ina
  obtain ⟨p2, iW, naA, e2, v2, n2, sc2, hnaA, inaA, hW⟩ :=
    pbWeaken p1 v1 (bu 6 (bud_le 8 n1 hN)) (bu 4 (bud_le 6 sc1 hS))
      (ha.mono e1) (ina.mono e1) (hi.mono e1)
  obtain ⟨p3, idx, e3, v3, n3, sc3, hd⟩ :=
    pbImpMPAt p2 v2 (bu 4 (bud_le 6 (used_le n1 n2) hN)) (bu 1 (bud_le 4 (used_le sc1 sc2) hS))
      (hNA.mono (e1.trans e2)) (hnaNa.mono e2) hnaA (hNNA.mono (e1.trans e2))
      (inaNa.mono e2) inaA (inna.mono (e1.trans e2)) (hId.mono e2) hW
  exact ⟨p3, idx, e1.trans (e2.trans e3), v3,
    up 4 (used_le (used_le n1 n2) n3),
    up 1 (used_le (used_le sc1 sc2) sc3), hd⟩

/-- Left conjunction elimination: from `andNode = (a → (b → 0)) → 0` derive `a` (`≤ 30` nodes, `≤ 20` steps). -/
theorem pbAndElimL {R : CircuitTFNP} {instSize s : Nat} (pb0 : DagPB R instSize s)
    (hv : pb0.Valid) (hN : pb0.pfNodes.length + 30 ≤ dagBudgetConst * (s * s))
    (hS : pb0.steps.length + 20 ≤ dagBudgetConst * (s * s))
    {a nb ab andN i : Nat}
    (hAB : pb0.HasImp ab a nb) (hAnd : pb0.HasImp andN ab 0)
    (ha : pb0.InBounds a) (inb : pb0.InBounds nb) (iab : pb0.InBounds ab) (iand : pb0.InBounds andN)
    (hi : pb0.HasStep i andN) :
    PBStep pb0 30 20 a := by
  obtain ⟨p1, zNB, e1, v1, n1, sc1, hzNB, izNB⟩ := pbAlloc pb0 hv (bu 29 hN) pb0.inBounds_zero inb
  have hN1 := bud_eq 29 n1 hN; have hS1 := sc1.symm ▸ hS
  obtain ⟨p2, iEF, e2, v2, n2, sc2, hEF⟩ := pbExFalsoAt p1 v1 (bu 19 hN1) (bu 13 hS1)
    hzNB (inb.mono e1) izNB
  obtain ⟨p3, iW, azNB, e3, v3, n3, sc3, hazNB, iazNB, hW⟩ := pbWeaken p2 v2
    (bu 17 (bud_le 19 n2 hN1)) (bu 11 (bud_le 13 sc2 hS1))
    (izNB.mono e2) (ha.mono (e1.trans e2)) hEF
  let e03 := e1.trans (e2.trans e3)
  have hN3 := bud_le 17 n3 (bud_le 19 n2 hN1); have hS3 := bud_le 11 sc3 (bud_le 13 sc2 hS1)
  obtain ⟨p4, na, e4, v4, n4, sc4, hna, ina⟩ := pbAlloc p3 v3 (bu 16 hN3) (ha.mono e03) p3.inBounds_zero
  obtain ⟨p5, s8, e5, v5, n5, sc5, hs8, is8⟩ :=
    pbAlloc p4 v4 (bu 15 (bud_eq 16 n4 hN3)) ina (iab.mono (e03.trans e4))
  obtain ⟨p6, lineS, e6, v6, n6, sc6, hlineS, _⟩ :=
    pbAlloc p5 v5 (bu 14 (bud_eq 15 n5 (bud_eq 16 n4 hN3))) (iazNB.mono (e4.trans e5)) is8
  let e06 := e03.trans (e4.trans (e5.trans e6))
  have hS6 := sc6.symm ▸ sc5.symm ▸ sc4.symm ▸ hS3
  obtain ⟨p7, iS, e7, v7, n7, sc7, hS1⟩ := pbEmit p6 v6 (bu 10 hS6)
    (.axS lineS a 0 nb zNB azNB na ab s8)
    ⟨hlineS, hazNB.mono (e4.trans (e5.trans e6)), hzNB.mono (e2.trans (e3.trans (e4.trans (e5.trans e6)))),
     hs8.mono e6, hna.mono (e5.trans e6), hAB.mono e06⟩
  have hN7 := n7.symm ▸ bud_eq 14 n6 (bud_eq 15 n5 (bud_eq 16 n4 hN3))
  obtain ⟨p8, iM1, e8, v8, n8, sc8, hM1⟩ := pbMP p7 v7 (bu 9 (bud_eq 10 sc7 hS6))
    (hlineS.mono e7) (hW.mono (e4.trans (e5.trans (e6.trans e7)))) hS1
  let e08 := e06.trans (e7.trans e8)
  have hN8 := bud_le 14 n8 hN7; have hS8 := bud_le 9 sc8 (bud_eq 10 sc7 hS6)
  obtain ⟨p9, iNNA, nna, e9, v9, n9, sc9, hnna, inna, hNNA⟩ :=
    pbSyll p8 v8 (bu 9 hN8) (bu 4 hS8)
    (hs8.mono (e6.trans (e7.trans e8))) (hAnd.mono e08) (ina.mono (e5.trans (e6.trans (e7.trans e8))))
    p8.inBounds_zero (is8.mono (e6.trans (e7.trans e8))) (iand.mono e08) hM1 (hi.mono e08)
  obtain ⟨p10, dn, e10, v10, n10, sc10, hdn, _⟩ :=
    pbAlloc p9 v9 (bu 8 (bud_le 9 n9 hN8)) inna (ha.mono (e08.trans e9))
  have hS10 := sc10.symm ▸ bud_le 4 sc9 hS8
  obtain ⟨p11, iDN, e11, v11, n11, sc11, hDN⟩ := pbEmit p10 v10 (bu 3 hS10)
    (.axDN dn a na nna) ⟨hdn, hnna.mono e10, hna.mono (e5.trans (e6.trans (e7.trans (e8.trans (e9.trans e10)))))⟩
  obtain ⟨p12, idx, e12, v12, n12, sc12, hd⟩ := pbMP p11 v11 (bu 2 (bud_eq 3 sc11 hS10))
    (hdn.mono e11) (hNNA.mono (e10.trans e11)) hDN
  exact ⟨p12, idx, e08.trans (e9.trans (e10.trans (e11.trans e12))), v12,
    up 8 (used_le (n11 ▸ used_eq (ul2 (n7 ▸ ue2 (used_eq (ul2 n1.le n2 n3) n4) n5 n6) n8 n9) n10) n12),
    up 2 (used_le (used_eq (sc10 ▸ ul2 (used_eq (sc6 ▸ sc5 ▸ sc4 ▸ ul2 (zero_eq sc1) sc2 sc3) sc7) sc8 sc9) sc11)
      sc12), hd⟩

/-- Right conjunction elimination: from `andN = (a → (b → 0)) → 0` derive `b` (`≤ 10` nodes, `≤ 8` steps). -/
theorem pbAndElimR {R : CircuitTFNP} {instSize s : Nat} (pb0 : DagPB R instSize s)
    (hv : pb0.Valid) (hN : pb0.pfNodes.length + 10 ≤ dagBudgetConst * (s * s))
    (hS : pb0.steps.length + 8 ≤ dagBudgetConst * (s * s))
    {a b nb ab andN i : Nat}
    (hNB : pb0.HasImp nb b 0) (hAB : pb0.HasImp ab a nb) (hAnd : pb0.HasImp andN ab 0)
    (hb : pb0.InBounds b) (inb : pb0.InBounds nb) (iab : pb0.InBounds ab) (iand : pb0.InBounds andN)
    (hi : pb0.HasStep i andN) :
    PBStep pb0 10 8 b := by
  obtain ⟨p1, kLine, e1, v1, n1, sc1, hkLine, ikLine⟩ := pbAlloc pb0 hv (bu 9 hN) inb iab
  have hN1 := bud_eq 9 n1 hN; have hS1 := sc1.symm ▸ hS
  obtain ⟨p2, iK, e2, v2, n2, sc2, hK⟩ := pbEmit p1 v1 (bu 7 hS1)
    (.axK kLine nb a ab) ⟨hkLine, hAB.mono e1⟩
  have hN2 := n2.symm ▸ hN1; have hS2 := bud_eq 7 sc2 hS1
  obtain ⟨p3, iNNB, nnb, e3, v3, n3, sc3, hnnb, innb, hNNB⟩ :=
    pbSyll p2 v2 (bu 4 hN2) (bu 2 hS2)
    (hkLine.mono e2) (hAnd.mono (e1.trans e2)) (inb.mono (e1.trans e2)) p2.inBounds_zero
    (ikLine.mono e2) (iand.mono (e1.trans e2)) hK (hi.mono (e1.trans e2))
  let e03 := e1.trans (e2.trans e3)
  obtain ⟨p4, dn, e4, v4, n4, sc4, hdn, _⟩ := pbAlloc p3 v3 (bu 3 (bud_le 4 n3 hN2)) innb (hb.mono e03)
  have hS4 := sc4.symm ▸ bud_le 2 sc3 hS2
  obtain ⟨p5, iDN, e5, v5, n5, sc5, hDN⟩ := pbEmit p4 v4 (bu 1 hS4)
    (.axDN dn b nb nnb) ⟨hdn, hnnb.mono e4, hNB.mono (e03.trans e4)⟩
  obtain ⟨p6, idx, e6, v6, n6, sc6, hd⟩ := pbMP p5 v5 (bud_eq 1 sc5 hS4)
    (hdn.mono e5) (hNNB.mono (e4.trans e5)) hDN
  exact ⟨p6, idx, e03.trans (e4.trans (e5.trans e6)), v6,
    up 3 (used_le (n5 ▸ used_eq (used_le (n2 ▸ n1.le) n3) n4) n6),
    used_le (used_eq (sc4 ▸ used_le (sc1 ▸ sc2).le sc3) sc5) sc6, hd⟩

/-- Conjunction introduction onto existing `andN = (a → (b → 0)) → 0` from `a` and `b` (`≤ 35` nodes, `≤ 26` steps). -/
theorem pbAndIntroAt {R : CircuitTFNP} {instSize s : Nat} (pb0 : DagPB R instSize s)
    (hv : pb0.Valid) (hN : pb0.pfNodes.length + 35 ≤ dagBudgetConst * (s * s))
    (hS : pb0.steps.length + 26 ≤ dagBudgetConst * (s * s))
    {a b nb ab andN ia ib : Nat}
    (hNB : pb0.HasImp nb b 0) (hAB : pb0.HasImp ab a nb) (hAnd : pb0.HasImp andN ab 0)
    (ha : pb0.InBounds a) (hb : pb0.InBounds b) (inb : pb0.InBounds nb) (iab : pb0.InBounds ab)
    (iand : pb0.InBounds andN) (hia : pb0.HasStep ia a) (hib : pb0.HasStep ib b) :
    PBStep pb0 35 26 andN := by
  obtain ⟨p1, iId, abAb, e1, v1, n1, sc1, habAb, iabAb, hId⟩ :=
    pbId pb0 hv (bu 28 hN) (bu 21 hS) iab
  have hN1 := bud_le 28 n1 hN; have hS1 := bud_le 21 sc1 hS
  obtain ⟨p2, iW, abA, e2, v2, n2, sc2, habA, iabA, hW⟩ :=
    pbWeaken p1 v1 (bu 26 hN1) (bu 19 hS1) (ha.mono e1) (iab.mono e1) (hia.mono e1)
  have hN2 := bud_le 26 n2 hN1; have hS2 := bud_le 19 sc2 hS1
  obtain ⟨p3, abNB, e3, v3, n3, sc3, habNB, iabNB⟩ :=
    pbAlloc p2 v2 (bu 25 hN2) (iab.mono (e1.trans e2)) (inb.mono (e1.trans e2))
  let e03 := e1.trans (e2.trans e3)
  have hN3 := bud_eq 25 n3 hN2; have hS3 := sc3.symm ▸ hS2
  obtain ⟨p4, iM1, e4, v4, n4, sc4, hM1⟩ := pbImpMPAt p3 v3 (bu 23 hN3) (bu 16 hS3)
    (hAB.mono e03) (habAb.mono (e2.trans e3)) (habA.mono e3) habNB
    (iabAb.mono (e2.trans e3)) (iabA.mono e3) iabNB (hId.mono (e2.trans e3)) (hW.mono e3)
  have hN4 := bud_le 23 n4 hN3; have hS4 := bud_le 16 sc4 hS3
  obtain ⟨p5, nnb, e5, v5, n5, sc5, hnnb, innb⟩ :=
    pbAlloc p4 v4 (bu 22 hN4) (inb.mono (e03.trans e4)) p4.inBounds_zero
  let e05 := e03.trans (e4.trans e5)
  have hN5 := bud_eq 22 n5 hN4; have hS5 := sc5.symm ▸ hS4
  obtain ⟨p6, iDNI, e6, v6, n6, sc6, hDNI⟩ := pbDNIAt p5 v5 (bu 7 hN5) (bu 5 hS5)
    (hNB.mono e05) hnnb (hb.mono e05) (inb.mono e05) innb (hib.mono e05)
  obtain ⟨p7, idx, e7, v7, n7, sc7, hd⟩ := pbSyllAt p6 v6 (bu 3 (bud_le 7 n6 hN5)) (bud_le 5 sc6 hS5)
    (habNB.mono (e4.trans (e5.trans e6))) (hnnb.mono e6) (hAnd.mono (e05.trans e6))
    (iab.mono (e05.trans e6)) (iabNB.mono (e4.trans (e5.trans e6))) (innb.mono e6) (iand.mono (e05.trans e6))
    (hM1.mono (e5.trans e6)) hDNI
  exact ⟨p7, idx, e05.trans (e6.trans e7), v7,
    up 3 (ul2 (used_eq (used_le (used_eq (used_le n1 n2) n3) n4) n5) n6 n7),
    ul2 (sc5 ▸ used_le (sc3 ▸ used_le sc1 sc2) sc4) sc6 sc7, hd⟩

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
  obtain ⟨p1, iKa1, l2a1, a1l2a1, e1, v1, n1, sc1, hl2a1, ha1l2a1, il2a1, ia1l2a1, hKa1⟩ :=
    pbAxKFresh pb0 hv (bu 28 hN) (bu 21 hS) ia1 il2
  have hN1 := bud_le 28 n1 hN; have hS1 := bud_le 21 sc1 hS
  obtain ⟨p2, l2r1, e2, v2, n2, sc2, hl2r1, il2r1⟩ :=
    pbAlloc p1 v1 (bu 27 hN1) (il2.mono e1) (ir1.mono e1)
  have hN2 := bud_eq 27 n2 hN1
  obtain ⟨p3, s8a, e3, v3, n3, sc3, hs8a, is8a⟩ :=
    pbAlloc p2 v2 (bu 26 hN2) (il21.mono (e1.trans e2)) il2r1
  have hN3 := bud_eq 26 n3 hN2
  obtain ⟨p4, lineSa, e4, v4, n4, sc4, hlineSa, ilineSa⟩ :=
    pbAlloc p3 v3 (bu 25 hN3) (il2a1.mono (e2.trans e3)) is8a
  let e04 := e1.trans (e2.trans (e3.trans e4)); have hS4 := sc4.symm ▸ sc3.symm ▸ sc2.symm ▸ hS1
  obtain ⟨p5, iSa, e5, v5, n5, sc5, hSa⟩ := pbEmit p4 v4 (bu 20 hS4)
    (.axS lineSa l2 l1 r1 a1 l2a1 l21 l2r1 s8a)
    ⟨hlineSa, hl2a1.mono (e2.trans (e3.trans e4)), hA1.mono e04, hs8a.mono e4, hL.mono e04, hl2r1.mono (e3.trans e4)⟩
  let e25 := e2.trans (e3.trans (e4.trans e5))
  have hN5 := n5.symm ▸ bud_eq 25 n4 hN3; have hS5 := bud_eq 20 sc5 hS4
  obtain ⟨p6, iA1S, a1S8, e6, v6, n6, sc6, ha1S8, ia1S8, hA1S⟩ :=
    pbSyll p5 v5 (bu 20 hN5) (bu 15 hS5)
      (ha1l2a1.mono e25) (hlineSa.mono e5) (ia1.mono (e04.trans e5)) (is8a.mono (e4.trans e5))
      (ia1l2a1.mono e25) (ilineSa.mono e5) (hKa1.mono e25) hSa
  let e06 := e04.trans (e5.trans e6)
  have hN6 := bud_le 20 n6 hN5; have hS6 := bud_le 15 sc6 hS5
  obtain ⟨p7, iWL, a1L, e7, v7, n7, sc7, ha1L, ia1L, hWL⟩ :=
    pbWeaken p6 v6 (bu 18 hN6) (bu 13 hS6) (il21.mono e06) (ia1.mono e06) (hiL.mono e06)
  let e37 := e3.trans (e4.trans (e5.trans (e6.trans e7)))
  have hN7 := bud_le 18 n7 hN6; have hS7 := bud_le 13 sc7 hS6
  obtain ⟨p8, a1l2r1, e8, v8, n8, sc8, ha1l2r1, ia1l2r1⟩ :=
    pbAlloc p7 v7 (bu 17 hN7) (ia1.mono (e06.trans e7)) (il2r1.mono e37)
  let e08 := e06.trans (e7.trans e8)
  have hN8 := bud_eq 17 n8 hN7; have hS8 := sc8.symm ▸ hS7
  obtain ⟨p9, iPart1, e9, v9, n9, sc9, hPart1⟩ :=
    pbImpMPAt p8 v8 (bu 15 hN8) (bu 10 hS8)
      (hs8a.mono (e4.trans (e5.trans (e6.trans (e7.trans e8))))) (ha1S8.mono (e7.trans e8)) (ha1L.mono e8) ha1l2r1
      (ia1S8.mono (e7.trans e8)) (ia1L.mono e8) ia1l2r1 (hA1S.mono (e7.trans e8)) (hWL.mono e8)
  let e09 := e08.trans e9
  have hN9 := bud_le 15 n9 hN8; have hS9 := bud_le 10 sc9 hS8
  obtain ⟨p10, iWR, l2R, e10, v10, n10, sc10, hl2R, il2R, hWR⟩ :=
    pbWeaken p9 v9 (bu 13 hN9) (bu 8 hS9) (ir12.mono e09) (il2.mono e09) (hiR.mono e09)
  let e3_10 := e37.trans (e8.trans (e9.trans e10))
  have hN10 := bud_le 13 n10 hN9
  obtain ⟨p11, s8b, e11, v11, n11, sc11, hs8b, is8b⟩ :=
    pbAlloc p10 v10 (bu 12 hN10) (il2r1.mono e3_10) (ia2.mono (e09.trans e10))
  have hN11 := bud_eq 12 n11 hN10
  obtain ⟨p12, lineSb, e12, v12, n12, sc12, hlineSb, _⟩ :=
    pbAlloc p11 v11 (bu 11 hN11) (il2R.mono e11) is8b
  let e012 := e09.trans (e10.trans (e11.trans e12))
  have hS12 := sc12.symm ▸ sc11.symm ▸ bud_le 8 sc10 hS9
  obtain ⟨p13, iSb, e13, v13, n13, sc13, hSb⟩ := pbEmit p12 v12 (bu 7 hS12)
    (.axS lineSb l2 r1 r2 r12 l2R l2r1 a2 s8b)
    ⟨hlineSb, hl2R.mono (e11.trans e12), hR.mono e012, hs8b.mono e12,
     hl2r1.mono (e3_10.trans (e11.trans e12)), hA2.mono e012⟩
  have hN13 := n13.symm ▸ bud_eq 11 n12 hN11; have hS13 := bud_eq 7 sc13 hS12
  obtain ⟨p14, iPart2, e14, v14, n14, sc14, hPart2⟩ := pbMP p13 v13 (bu 6 hS13)
    (hlineSb.mono e13) (hWR.mono (e11.trans (e12.trans e13))) hSb
  let e014 := e012.trans (e13.trans e14); let e12_14 := e12.trans (e13.trans e14)
  let e9_14 := e9.trans (e10.trans (e11.trans e12_14))
  obtain ⟨p15, idx, a12, e15, v15, n15, sc15, ha12, ia12, hd⟩ := pbSyll p14 v14
    (bu 6 (bud_le 11 n14 hN13)) (bu 1 (bud_le 6 sc14 hS13))
    (ha1l2r1.mono e9_14) (hs8b.mono e12_14) (ia1.mono e014) (ia2.mono e014)
    (ia1l2r1.mono e9_14) (is8b.mono e12_14) (hPart1.mono (e10.trans (e11.trans e12_14))) hPart2
  exact ⟨p15, idx, a12, e014.trans e15, v15,
    up 6 (ul2 (n13 ▸ ue2 (ul2 (used_eq (ul2 (n5 ▸ ue2 (used_eq n1 n2) n3 n4) n6 n7) n8) n9 n10) n11 n12) n14 n15),
    up 1 (ul2 (used_eq (sc12 ▸ sc11 ▸ ul2 (sc8 ▸ ul2 (used_eq (sc4 ▸ sc3 ▸ sc2 ▸ sc1) sc5) sc6 sc7) sc9 sc10) sc13)
      sc14 sc15),
    ha12, ia12, hd⟩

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
  obtain ⟨p1, iac1, ac, e1, v1, n1, sc1, hAC, iAC, sAC⟩ :=
    pbSyll pb0 hv (bu 5 hN) (bu 5 hS) hAB hBC ha hc iAB iBC sAB sBC
  obtain ⟨p2, ica1, ca, e2, v2, n2, sc2, hCA, iCA, sCA⟩ :=
    pbSyll p1 v1 (bud_le 5 n1 hN) (bud_le 5 sc1 hS)
      (hCB.mono e1) (hBA.mono e1) (hc.mono e1) (ha.mono e1) (iCB.mono e1) (iBA.mono e1) (sCB.mono e1) (sBA.mono e1)
  exact ⟨p2, e1.trans e2, v2, used_le n1 n2, used_le sc1 sc2,
    ac, ca, iac1, ica1, hAC.mono e2, hCA, iAC.mono e2, iCA, sAC.mono e2, sCA⟩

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
  obtain ⟨p1, i1, a12, e1, v1, n1, sc1, hA12, bA12, sA12⟩ :=
    pbImpCongr pb0 hv (bu 30 hN) (bu 22 hS)
      hA1 hA2 hL21 hR12 il2 ir1 ia1 ia2 bL21 bR12 sL21 sR12
  obtain ⟨p2, i2, a21, e2, v2, n2, sc2, hA21, bA21, sA21⟩ :=
    pbImpCongr p1 v1 (bud_le 30 n1 hN) (bud_le 22 sc1 hS)
      (hA2.mono e1) (hA1.mono e1) (hL12.mono e1) (hR21.mono e1) (il1.mono e1) (ir2.mono e1)
      (ia2.mono e1) (ia1.mono e1) (bL12.mono e1) (bR21.mono e1) (sL12.mono e1) (sR21.mono e1)
  exact ⟨p2, e1.trans e2, v2, used_le n1 n2, used_le sc1 sc2,
    a12, a21, i1, i2, hA12.mono e2, hA21, bA12.mono e2, bA21, sA12.mono e2, sA21⟩

/-- Equivalence `(1 → a) ↔ a` for any existing node `ta = 1 → a` (`≤ 24` nodes, `≤ 16` steps). -/
theorem pbTopImpEquiv {R : CircuitTFNP} {instSize s : Nat} (pb0 : DagPB R instSize s)
    (hv : pb0.Valid) (hN : pb0.pfNodes.length + 24 ≤ dagBudgetConst * (s * s))
    (hS : pb0.steps.length + 16 ≤ dagBudgetConst * (s * s))
    {ta a : Nat} (hTA : pb0.HasImp ta 1 a) (ha : pb0.InBounds a) (ita : pb0.InBounds ta) :
    ∃ pb, pb0.Ext pb ∧ pb.Valid ∧ pb.pfNodes.length ≤ pb0.pfNodes.length + 24 ∧
      pb.steps.length ≤ pb0.steps.length + 16 ∧ pb.Equiv ta a := by
  obtain ⟨p1, iT, e1, v1, n1, sc1, hT⟩ := pbTop pb0 hv (bu 18 hN) (bu 11 hS)
  have hN1 := bud_le 18 n1 hN; have hS1 := bud_le 11 sc1 hS
  obtain ⟨p2, iId, taTa, e2, v2, n2, sc2, htaTa, itaTa, hId⟩ :=
    pbId p1 v1 (bu 11 hN1) (bu 6 hS1) (ita.mono e1)
  have hN2 := bud_le 11 n2 hN1; have hS2 := bud_le 6 sc2 hS1
  obtain ⟨p3, iW, ta1, e3, v3, n3, sc3, hta1, ita1, hW⟩ :=
    pbWeaken p2 v2 (bu 9 hN2) (bu 4 hS2) p2.inBounds_one (ita.mono (e1.trans e2)) (hT.mono e2)
  have hN3 := bud_le 9 n3 hN2; have hS3 := bud_le 4 sc3 hS2
  obtain ⟨p4, taa, e4, v4, n4, sc4, htaa, itaa⟩ :=
    pbAlloc p3 v3 (bu 8 hN3) (ita.mono (e1.trans (e2.trans e3))) (ha.mono (e1.trans (e2.trans e3)))
  let e04 := e1.trans (e2.trans (e3.trans e4))
  have hN4 := bud_eq 8 n4 hN3; have hS4 := sc4.symm ▸ hS3
  obtain ⟨p5, iFwd, e5, v5, n5, sc5, hFwd⟩ := pbImpMPAt p4 v4 (bu 6 hN4) (bu 1 hS4)
    (hTA.mono e04) (htaTa.mono (e3.trans e4)) (hta1.mono e4) htaa
    (itaTa.mono (e3.trans e4)) (ita1.mono e4) itaa (hId.mono (e3.trans e4)) (hW.mono e4)
  obtain ⟨p6, ata, e6, v6, n6, sc6, hata, iata⟩ :=
    pbAlloc p5 v5 (bu 5 (bud_le 6 n5 hN4)) (ha.mono (e04.trans e5)) (ita.mono (e04.trans e5))
  obtain ⟨p7, iBwd, e7, v7, n7, sc7, hBwd⟩ := pbEmit p6 v6 (sc6.symm ▸ bud_le 1 sc5 hS4)
    (.axK ata a 1 ta) ⟨hata, hTA.mono (e04.trans (e5.trans e6))⟩
  exact ⟨p7, e04.trans (e5.trans (e6.trans e7)), v7,
    up 5 (n7 ▸ used_eq (used_le (used_eq (ul2 n1 n2 n3) n4) n5) n6),
    used_eq (sc6 ▸ used_le (sc4 ▸ ul2 sc1 sc2 sc3) sc5) sc7,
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
  · dsimp only [wireToFrege]; (split_ifs <;> simp [formSize])

/-- Constant size upper bound (`≤ 14`) on `gateToFrege`. -/
theorem formSize_gateToFrege_le {N M : Nat} (g : InterpGate N) :
    formSize (gateToFrege M g) ≤ 14 := by
  cases g with
  | not u => have := formSize_wireToFrege_le (M := M) u; simp [gateToFrege, FregeFormula.neg, formSize]; omega
  | and l r =>
      have := formSize_wireToFrege_le (M := M) l; have := formSize_wireToFrege_le (M := M) r
      simp [gateToFrege, fregeAnd, FregeFormula.neg, formSize]; omega
  | or l r =>
      have := formSize_wireToFrege_le (M := M) l; have := formSize_wireToFrege_le (M := M) r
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
  | extFwd _ | extBwd _ => dsimp only [efStepTemplates]; split_ifs <;> simp
  | mp _ j => dsimp only [efStepTemplates]; cases prev.getD j .falsum <;> simp
  | _ => simp [efStepTemplates]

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
  rcases φ with _ | _ | ⟨_ | _ | ⟨_ | _ | ⟨_, _⟩, _ | _ | ⟨_, _⟩⟩, _ | _ | ⟨_, _⟩⟩ <;>
    exact List.mem_cons_self

/-- Constant upper bound (`≤ 4`) on `litCloseOne`. -/
theorem litCloseOne_len_le {N : Nat} (φ : FregeFormula N) : (litCloseOne φ).length ≤ 4 := by
  rcases φ with _ | _ | ⟨_ | _ | ⟨_ | _ | ⟨_, _⟩, _ | _ | ⟨_, _⟩⟩, _ | _ | ⟨_, _⟩⟩ <;>
    exact Nat.le_of_ble_eq_true rfl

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
  | nil => exact ⟨fun h => Or.inl (List.mem_singleton.mp h),
      fun h => h.elim List.mem_singleton.mpr (fun hm => by cases hm)⟩
  | cons y ys ih =>
      dsimp only [insertUnique]
      split_ifs with heq hlt
      · subst heq; rw [List.mem_cons]; exact ⟨Or.inr, fun h => h.elim Or.inl id⟩
      · rw [List.mem_cons, List.mem_cons]
      · rw [List.mem_cons, ih, List.mem_cons, or_left_comm]

/-- `topoSort` preserves membership exactly. -/
theorem mem_topoSort_iff {N : Nat} (base : Nat) (z : FregeFormula N) (xs : List (FregeFormula N)) :
    z ∈ topoSort base xs ↔ z ∈ xs := by
  induction xs with
  | nil => exact Iff.rfl
  | cons x rest ih => rw [topoSort, mem_insertUnique_iff, ih, List.mem_cons]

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
  rcases of_decide_eq_true h1 with h1a | ⟨e1, s1⟩ <;> rcases of_decide_eq_true h2 with h2a | ⟨e2, s2⟩
  · exact decide_eq_true (Or.inl (Nat.lt_trans h1a h2a))
  · exact decide_eq_true (Or.inl (e2 ▸ h1a))
  · exact decide_eq_true (Or.inl (e1.symm ▸ h2a))
  · exact decide_eq_true (Or.inr ⟨e1.trans e2, Nat.lt_trans s1 s2⟩)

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
      · refine ⟨fun z hz => (List.mem_cons.mp hz).elim
          (fun h => h ▸ ⟨by rw [formLt_asymm base hlt]; exact Bool.false_ne_true, fun e => heq e.symm⟩)
          (fun hzy => ?_), hs⟩
        have hnot := (hs.1 z hzy).1
        exact ⟨fun hzx => hnot (formLt_trans base hzx hlt), fun hzx => hnot (hzx ▸ hlt)⟩
      · refine ⟨fun z hz => (mem_insertUnique_iff base x z ys).mp hz |>.elim
          (fun h => h ▸ ⟨fun e => hlt e, fun e => heq e⟩) (hs.1 z), ih hs.2⟩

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
  have hSub : ∀ c : Clause N0, ∃ L : List (FregeFormula ((N0 + W_R + M) + E)),
      L.length = decPrefixLen S c ∧ (∀ φ ∈ L, φ ∈ S) ∧
      (∀ φ ∈ L, formSize φ ≤ formSize (liftFormula E (liftClause W_R M c))) ∧ L.Nodup := by
    intro c
    induction c with
    | nil => exact ⟨[], rfl, (fun _ h => by cases h), (fun _ h => by cases h), List.nodup_nil⟩
    | cons l rest ih =>
        dsimp only [decPrefixLen]
        split_ifs with hd
        · obtain ⟨L, hLen, hMem, hSz, hNd⟩ := ih
          let cur := liftFormula E (liftClause W_R M (l :: rest))
          have hCurGt : formSize (liftFormula E (liftClause W_R M rest)) < formSize cur := by
            dsimp only [cur]; rw [liftFormula_liftClause_cons]
            dsimp only [fregeOr, FregeFormula.neg, formSize]; omega
          refine ⟨cur :: L, by simp [hLen, Nat.add_comm], fun φ hφ => ?_, fun φ hφ => ?_,
            List.nodup_cons.mpr ⟨fun h => absurd (hSz cur h) (by omega), hNd⟩⟩
          · rcases List.mem_cons.mp hφ with rfl | h'
            · exact (of_decide_eq_true hd).1
            · exact hMem φ h'
          · rcases List.mem_cons.mp hφ with rfl | h'
            · exact Nat.le_refl _
            · exact Nat.le_of_lt (Nat.lt_of_le_of_lt (hSz φ h') hCurGt)
        · exact ⟨[], rfl, (fun _ h => by cases h), (fun _ h => by cases h), List.nodup_nil⟩
  obtain ⟨L, hLen, hMem, _, hNd⟩ := hSub c
  have hLenLe : ∀ A B : List (FregeFormula ((N0 + W_R + M) + E)),
      A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length := by
    intro A
    induction A with
    | nil => exact fun _ _ _ => Nat.zero_le _
    | cons a rest ih =>
        intro B hN hM
        rcases List.nodup_cons.mp hN with ⟨haNot, hRestN⟩
        have haB := hM a List.mem_cons_self
        have h1 := ih (B.erase a) hRestN fun x hx =>
          (List.mem_erase_of_ne (by rintro rfl; exact haNot hx)).mpr (hM x (List.mem_cons_of_mem a hx))
        rw [List.length_erase_of_mem haB] at h1
        have := List.length_pos_of_mem haB
        simp only [List.length_cons]
        omega
  exact hLen ▸ hLenLe L S hNd hMem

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
          (simp only [hsg, Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_cons,
            List.length_nil]; omega)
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
  have hkLt2 : k < 2 + 2 * s := by dsimp only [DagLayout.aGateNode] at hk; omega
  have hRemLt : (if isR = true then 2 + 2 * s else 0) + k < 2 * (2 + 2 * s) := by cases isR <;> (simp; omega)
  have hPos : DagLayout.zChildBit s i k isR =
      i * (2 * (2 + 2 * s)) + ((if isR = true then 2 + 2 * s else 0) + k) := by
    dsimp only [DagLayout.zChildBit]; omega
  have hdiv : DagLayout.zChildBit s i k isR / (2 * (2 + 2 * s)) = i := by
    rw [hPos, mul_add_div_eq (by omega) hRemLt]
  have hmod : DagLayout.zChildBit s i k isR % (2 * (2 + 2 * s)) = (if isR = true then 2 + 2 * s else 0) + k := by
    rw [hPos, mul_add_mod_eq hRemLt]
  have hisR : decide (2 + 2 * s ≤ DagLayout.zChildBit s i k isR % (2 * (2 + 2 * s))) = isR := by
    rw [hmod]; cases isR
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact decide_eq_false (by omega)
    · simp only [↓reduceIte]; exact decide_eq_true (by omega)
  have hkMod : DagLayout.zChildBit s i k isR % (2 * (2 + 2 * s)) % (2 + 2 * s) = k := by
    rw [hmod]
    cases isR
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.mod_eq_of_lt hkLt2]
    · simp only [↓reduceIte, Nat.add_mod_left, Nat.mod_eq_of_lt hkLt2]
  have hEval : (mkEncCircuit s m aGates).evalAssign z
      ⟨DagLayout.zChildBit s i k isR,
        DagLayout.zChildBit_lt hs h8s hi (by dsimp only [DagLayout.aGateNode] at hk; omega) isR⟩ =
      (encWireAt s aGates (DagLayout.zChildBit s i k isR)).eval z [] := by
    dsimp only [MultiCircuit.evalAssign, mkEncCircuit]
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_finRange]; rfl
  rw [hEval]
  dsimp only [encWireAt]
  rw [hdiv, hisR, hkMod]
  simp only [hi, hk, and_self, ↓reduceIte]
  cases aGates.getD i (.fixed 1 1) with
  | fixed l r => cases isR <;> rfl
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

private theorem getD_append_left {α : Type} {xs ys : List α} {d : α} {i : Nat} (hi : i < xs.length) :
    (xs ++ ys).getD i d = xs.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, ← List.getD_eq_getElem?_getD]

private theorem getD_append_len {α : Type} (xs ys : List α) (d : α) :
    (xs ++ ys).getD xs.length d = ys.getD 0 d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    ← List.getD_eq_getElem?_getD]

private theorem getD_append_of_add {α : Type} (xs ys : List α) (d : α) (k : Nat) :
    (xs ++ ys).getD (xs.length + k) d = ys.getD k d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]

private theorem zero_lt_aGate (s i : Nat) : 0 < DagLayout.aGateNode s i := by
  dsimp only [DagLayout.aGateNode]; omega

private theorem aGate_lt_succ (s i : Nat) :
    DagLayout.aGateNode s i < DagLayout.aGateNode s (i + 1) := by
  dsimp only [DagLayout.aGateNode]; omega

private theorem aGate_lt_add (s i d : Nat) (hd : 0 < d := by decide) :
    DagLayout.aGateNode s i < DagLayout.aGateNode s (i + d) := by
  dsimp only [DagLayout.aGateNode]; omega

private theorem aGate_lt_fwd (s i : Nat) (hi : i < s) :
    DagLayout.aGateNode s i < DagLayout.fwdBase s := by
  dsimp only [DagLayout.aGateNode, DagLayout.fwdBase]; omega

private theorem len_app2 {α : Type} (xs : List α) (a b : α) : (xs ++ [a, b]).length = xs.length + 2 := by simp
private theorem len_app3 {α : Type} (xs : List α) (a b c : α) : (xs ++ [a, b, c]).length = xs.length + 3 := by simp

/-- Prefix preservation of `compileClauseA` (`gs` is a prefix of the output). -/
theorem compileClauseA_prefix {nA nB nZ W_R M E : Nat}
    (S : List (FregeFormula (((nA + nB + nZ) + W_R + M) + E)))
    (s : Nat) (activeX : List (Fin nA)) (activeZ : List (Fin nZ))
    (gs : List (AGateDesc nZ)) (c : Clause (nA + nB + nZ)) :
    gs.length ≤ (compileClauseA S s activeX activeZ gs c).1.length ∧
    (∀ i, i < gs.length → (compileClauseA S s activeX activeZ gs c).1.getD i (.fixed 1 1) = gs.getD i (.fixed 1 1)) ∧
    (compileClauseA S s activeX activeZ gs c).2 <
      DagLayout.aGateNode s (compileClauseA S s activeX activeZ gs c).1.length := by
  induction c generalizing gs with
  | nil =>
      refine ⟨Nat.le_refl _, fun _ _ => rfl, ?_⟩
      dsimp only [compileClauseA, DagLayout.aGateNode]; omega
  | cons l rest ih =>
      dsimp only [compileClauseA]
      by_cases hd : isClauseDecomposed S l rest = true
      · simp only [hd, ↓reduceIte]
        obtain ⟨hL, hP, _⟩ := ih gs
        cases hsg : l.sign <;> simp only [hsg, Bool.false_eq_true, ↓reduceIte] <;>
          exact ⟨by simp; omega, fun i hi => by
            rw [getD_append_left (Nat.lt_of_lt_of_le hi hL), hP i hi], by dsimp only [DagLayout.aGateNode]; simp⟩
      · simp only [hd, Bool.false_eq_true, ↓reduceIte]
        exact ⟨Nat.le_refl _, fun _ _ => trivial, by dsimp only [DagLayout.aGateNode]; omega⟩

/-- Prefix preservation of `compileClausesAList`. -/
theorem compileClausesAList_prefix {nA nB nZ W_R M E : Nat}
    (S : List (FregeFormula (((nA + nB + nZ) + W_R + M) + E)))
    (s : Nat) (activeX : List (Fin nA)) (activeZ : List (Fin nZ))
    (gs : List (AGateDesc nZ)) (cs : CNF (nA + nB + nZ)) :
    gs.length ≤ (compileClausesAList S s activeX activeZ gs cs).1.length ∧
    (∀ i, i < gs.length →
      (compileClausesAList S s activeX activeZ gs cs).1.getD i (.fixed 1 1) = gs.getD i (.fixed 1 1)) ∧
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
          exact ⟨by simp; omega, fun i hi => by
            rw [getD_append_left (Nat.lt_of_lt_of_le hi hL), hP i hi], by dsimp only [DagLayout.aGateNode]; simp⟩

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
    have hUp : ∀ d, (DagLayout.evalImpCircA hs h8s wA z' (k + d)).getD j false =
        (DagLayout.evalImpCircA hs h8s wA z' k).getD j false := fun d => by
      induction d with
      | zero => rfl
      | succ d ih =>
          rw [← Nat.add_assoc]; dsimp only [DagLayout.evalImpCircA]
          rw [getD_append_left (by rw [DagLayout.evalImpCircA_length]; omega), ih]
    simpa [Nat.add_sub_cancel' hle] using (hUp (2 + 2 * s - k)).symm
  have hAt (k : Nat) (hk : k < 2 + 2 * s) : vs.getD k false =
      (DagLayout.evalImpCircA hs h8s wA z' (k + 1)).getD k false :=
    (hPrefLe (k + 1) k (Nat.lt_succ_self k) hk).symm
  refine ⟨by rw [hAt 0 (by omega)]; rfl, by rw [hAt 1 (by omega)]; rfl, ?_, ?_⟩
  · intro i hi
    rw [hAt (DagLayout.xNode i) (by dsimp only [DagLayout.xNode]; omega)]
    dsimp only [DagLayout.evalImpCircA, DagLayout.xNode]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [DagLayout.evalImpCircA_length]),
      DagLayout.evalImpCircA_length, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    simp only [show ¬ (2 + i = 0) by omega, show ¬ (2 + i = 1) by omega,
      show 2 + i < 2 + s by omega, ↓reduceIte, ↓reduceDIte]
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
    simp only [show ¬ (DagLayout.aGateNode s i = 0) by dsimp only [DagLayout.aGateNode]; omega,
      show ¬ (DagLayout.aGateNode s i = 1) by dsimp only [DagLayout.aGateNode]; omega,
      show ¬ (DagLayout.aGateNode s i < 2 + s) by dsimp only [DagLayout.aGateNode]; omega,
      hlt2, ↓reduceIte, ↓reduceDIte]
    have hSub : DagLayout.aGateNode s i - (2 + s) = i := by dsimp only [DagLayout.aGateNode]; omega
    have hSide (isR : Bool) (target : Nat) (ht : target < DagLayout.aGateNode s i)
        (htEq : target = cond isR r l) :
        (List.finRange (DagLayout.aGateNode s i)).any (fun j =>
          z' ⟨DagLayout.zChildBit s (DagLayout.aGateNode s i - (2 + s)) j.val isR,
             DagLayout.zChildBit_lt hs h8s (by omega) (Nat.lt_trans j.isLt hlt2) isR⟩ &&
          (DagLayout.evalImpCircA hs h8s wA z' (DagLayout.aGateNode s i)).getD j.val false) =
        vs.getD target false := by
      have hBit (j : Fin (DagLayout.aGateNode s i)) :
          z' ⟨DagLayout.zChildBit s (DagLayout.aGateNode s i - (2 + s)) j.val isR,
             DagLayout.zChildBit_lt hs h8s (by omega) (Nat.lt_trans j.isLt hlt2) isR⟩ = decide (j.val = target) := by
        rw [show (⟨DagLayout.zChildBit s (DagLayout.aGateNode s i - (2 + s)) j.val isR, _⟩ : Fin m) =
          ⟨DagLayout.zChildBit s i j.val isR, DagLayout.zChildBit_lt hs h8s hi (Nat.lt_trans j.isLt hlt2) isR⟩
          from Fin.ext (by dsimp; rw [hSub])]
        exact (mkEncCircuit_eval_zChildBit s m hs h8s aGates z i hi j.val j.isLt isR).trans (by rw [← htEq])
      cases hval : vs.getD target false
      · rw [Bool.eq_false_iff]; intro hany; obtain ⟨j, _, hj⟩ := List.any_eq_true.mp hany
        rw [Bool.and_eq_true, hBit j] at hj
        rw [hPrefLe (DagLayout.aGateNode s i) j.val j.isLt (Nat.le_of_lt hlt2),
          of_decide_eq_true hj.1, hval] at hj; cases hj.2
      · refine List.any_eq_true.mpr ⟨⟨target, ht⟩, List.mem_finRange _, ?_⟩
        rw [Bool.and_eq_true, hBit ⟨target, ht⟩, decide_eq_true rfl,
          hPrefLe (DagLayout.aGateNode s i) target ht (Nat.le_of_lt hlt2), hval]; exact ⟨rfl, rfl⟩
    rw [hSide false l hl rfl, hSide true r hr rfl]

/-- A list of `FregeFormula` is closed under one-pass literal decomposition `litCloseOne`. -/
def IsLitClosed {N : Nat} (S : List (FregeFormula N)) : Prop :=
  ∀ φ ∈ S, ∀ ψ ∈ litCloseOne φ, ψ ∈ S

private theorem varMem_of_liftedLitNeg {N0 W_R M E : Nat}
    {S : List (FregeFormula ((N0 + W_R + M) + E))} (hLit : IsLitClosed S)
    (l : Lit N0) (hLNeg : (liftedLitForm (W_R := W_R) (M := M) (E := E) l).neg ∈ S) :
    FregeFormula.var ⟨l.var.val, by omega⟩ ∈ S := by
  dsimp only [liftedLitForm, FregeFormula.neg] at hLNeg
  cases hsg : l.sign <;>
    (rw [hsg] at hLNeg; simp only [Bool.false_eq_true, ↓reduceIte] at hLNeg
     exact hLit _ hLNeg _ (by simp [litCloseOne]))

private theorem aClause_notY {nA nB nZ : Nat} {l : Lit (nA + nB + nZ)}
    {rest : Clause (nA + nB + nZ)} (hcA : isAClause nA nB nZ (l :: rest) = true) :
    isVarY nA nB nZ l.var = false ∧ isAClause nA nB nZ rest = true ∧
      ¬ (nA ≤ l.var.val ∧ l.var.val < nA + nB) := by
  have hACons : isVarY nA nB nZ l.var = false ∧ isAClause nA nB nZ rest = true := by
    simpa [isAClause, Bool.and_eq_true] using hcA
  refine ⟨hACons.1, hACons.2, fun h => ?_⟩
  have : isVarY nA nB nZ l.var = true := by
    dsimp only [isVarY]; exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true h.1, decide_eq_true h.2⟩
  rw [hACons.1] at this; cases this

private theorem vNode_lt_aGateNode {nA nB nZ W_R M E : Nat}
    {S : List (FregeFormula (((nA + nB + nZ) + W_R + M) + E))}
    (s : Nat) (activeX : List (Fin nA)) (activeZ : List (Fin nZ))
    (hXLen : activeX.length ≤ s)
    (hXMem : ∀ v : Fin nA, FregeFormula.var ⟨v.val, by omega⟩ ∈ S → v ∈ activeX)
    (hZMem : ∀ v : Fin nZ, FregeFormula.var ⟨nA + nB + v.val, by omega⟩ ∈ S → v ∈ activeZ)
    (l : Lit (nA + nB + nZ)) (hVarMem : FregeFormula.var ⟨l.var.val, by omega⟩ ∈ S)
    (hNotY : ¬ (nA ≤ l.var.val ∧ l.var.val < nA + nB))
    (resLen : Nat) (hZLe : activeZ.length ≤ resLen) :
    (if hx : l.var.val < nA then DagLayout.xNode (findIdxOf ⟨l.var.val, hx⟩ activeX)
     else if hz : nA + nB ≤ l.var.val then
       DagLayout.aGateNode s (findIdxOf ⟨l.var.val - (nA + nB), by omega⟩ activeZ)
     else 0) < DagLayout.aGateNode s resLen := by
  cases Nat.decLt l.var.val nA with
  | isTrue hx =>
      simp only [hx, ↓reduceDIte]
      have h1 := Nat.lt_of_lt_of_le (findIdxOf_lt (hXMem ⟨l.var.val, hx⟩ hVarMem)) hXLen
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left h1 2) (Nat.le_add_right _ resLen)
  | isFalse hx =>
      have hz : nA + nB ≤ l.var.val := by
        rcases Nat.lt_or_ge l.var.val (nA + nB) with hlt | hge
        · exact False.elim (hNotY ⟨Nat.not_lt.mp hx, hlt⟩)
        · exact hge
      simp only [hx, hz, ↓reduceDIte]
      have hz' : l.var.val - (nA + nB) < nZ := Nat.sub_lt_left_of_lt_add hz l.var.isLt
      have hLtN : l.var.val < ((nA + nB + nZ) + W_R + M) + E :=
        Nat.lt_of_lt_of_le l.var.isLt (Nat.le_trans (Nat.le_add_right _ _)
          (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
      have hEq : (⟨nA + nB + (l.var.val - (nA + nB)), (Nat.add_sub_of_le hz).symm ▸ hLtN⟩ :
          Fin (((nA + nB + nZ) + W_R + M) + E)) = ⟨l.var.val, hLtN⟩ :=
        Fin.ext (Nat.add_sub_of_le hz)
      exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le (findIdxOf_lt (hZMem ⟨_, hz'⟩ (hEq ▸ hVarMem))) hZLe) (2 + s)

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
  have hFixed (i : Nat) (hi : i < s) (l r : Nat) (hg : aGates.getD i (.fixed 1 1) = .fixed l r)
      (hl : l < DagLayout.aGateNode s i) (hr : r < DagLayout.aGateNode s i) :
      vs.getD (DagLayout.aGateNode s i) false = ((!vs.getD l false) || vs.getD r false) := by
    have h := hStep.2.2.2 i hi; rw [hg] at h; exact h hl hr
  have hZEval (j : Nat) (hj : j < activeZ.length) :
      vs.getD (DagLayout.aGateNode s j) false = z activeZ[j] := by
    have hjS : j < s := Nat.lt_of_lt_of_le
      (Nat.lt_of_lt_of_le hj (Nat.le_trans hZGs (compileClauseA_prefix S s activeX activeZ gs c).1)) hPref.1
    have h := hStep.2.2.2 j hjS
    rw [hZPref.2 j hj] at h
    dsimp only [AGateDesc.evalChildren] at h
    have hlt1 : (if z activeZ[j] = true then 1 else 0) < DagLayout.aGateNode s j := by
      dsimp only [DagLayout.aGateNode]; split_ifs <;> omega
    rw [h (by dsimp only [DagLayout.aGateNode]; omega) hlt1]
    cases hz : z activeZ[j] <;>
      simp only [hz, ↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.false_or, hStep.1, hStep.2.1]
  induction c generalizing gs with
  | nil => simp [Clause.eval] at hSat
  | cons l rest ih =>
      dsimp only [compileClauseA] at hPref ⊢
      cases hd : isClauseDecomposed S l rest with
      | false => simp only [hd, Bool.false_eq_true, ↓reduceIte]; exact hStep.2.1
      | true =>
        simp only [hd, ↓reduceIte] at hPref ⊢
        have hVarMem := varMem_of_liftedLitNeg hLit l (of_decide_eq_true hd).2.1
        obtain ⟨_, hRestA, hNotY⟩ := aClause_notY hcA
        set res1 := compileClauseA S s activeX activeZ gs rest
        have hPre1 := compileClauseA_prefix S s activeX activeZ gs rest
        let vNode : Nat :=
          if hx : l.var.val < nA then DagLayout.xNode (findIdxOf ⟨l.var.val, hx⟩ activeX)
          else if hz : nA + nB ≤ l.var.val then
            DagLayout.aGateNode s (findIdxOf ⟨l.var.val - (nA + nB), by omega⟩ activeZ)
          else 0
        have hvLt : vNode < DagLayout.aGateNode s res1.1.length :=
          vNode_lt_aGateNode s activeX activeZ hXLen hXMem hZMem l hVarMem hNotY res1.1.length
            (Nat.le_trans hZGs hPre1.1)
        have hvEval : vs.getD vNode false = splitAssign x (fun _ => false) z l.var := by
          dsimp only [vNode, splitAssign]
          cases Nat.decLt l.var.val nA with
          | isTrue hx =>
            simp only [hx, ↓reduceDIte]
            have hmem := hXMem ⟨l.var.val, hx⟩ hVarMem
            have hlt := findIdxOf_lt hmem
            rw [hStep.2.2.1 _ (Nat.lt_of_lt_of_le hlt hXLen), hwA _ hlt, getElem_findIdxOf hmem]
          | isFalse hx =>
            have hz : nA + nB ≤ l.var.val := by omega
            simp only [hx, hz, ↓reduceDIte]; rw [dite_eq_right fun h => absurd h (by omega)]
            have hmem := hZMem ⟨l.var.val - (nA + nB), by omega⟩
              (by rw [show (⟨nA + nB + (l.var.val - (nA + nB)), by omega⟩ : Fin _) = ⟨l.var.val, by omega⟩
                from Fin.ext (by dsimp; omega)]; exact hVarMem)
            rw [hZEval _ (findIdxOf_lt hmem), getElem_findIdxOf hmem]
        have hSatOr : Lit.eval l (splitAssign x (fun _ => false) z) = true ∨
            Clause.eval rest (splitAssign x (fun _ => false) z) = true := by
          simpa [Clause.eval, Bool.or_eq_true] using hSat
        have hlt2 : res1.2 < DagLayout.aGateNode s res1.1.length := hPre1.2.2
        have hGate0 : aGates.getD res1.1.length (.fixed 1 1) = .fixed vNode 0 := by
          cases hsg0 : l.sign <;> simp only [hsg0, Bool.false_eq_true, ↓reduceIte] at hPref <;>
            · rw [hPref.2 res1.1.length (by simp), getD_append_len]; rfl
        have hrEval (hLe : res1.1.length ≤ s) (hAll : ∀ i, i < res1.1.length →
            aGates.getD i (.fixed 1 1) = res1.1.getD i (.fixed 1 1))
            (hrT : Clause.eval rest (splitAssign x (fun _ => false) z) = true) :
            vs.getD res1.2 false = true := ih gs hZGs hRestA ⟨hLe, hAll⟩ hrT
        cases hsg : l.sign
        · simp only [hsg, Bool.false_eq_true, ↓reduceIte] at hPref ⊢
          rw [len_app3] at hPref
          have hGate1 : aGates.getD (res1.1.length + 1) (.fixed 1 1) =
              .fixed (DagLayout.aGateNode s res1.1.length) 0 := by
            rw [hPref.2 (res1.1.length + 1) (by simp), getD_append_of_add]; rfl
          have hGate2 : aGates.getD (res1.1.length + 2) (.fixed 1 1) =
              .fixed (DagLayout.aGateNode s (res1.1.length + 1)) res1.2 := by
            rw [hPref.2 (res1.1.length + 2) (by simp), getD_append_of_add]; rfl
          rw [hFixed (res1.1.length + 2) (by omega) _ res1.2 hGate2
                (aGate_lt_succ s (res1.1.length + 1)) (Nat.lt_trans hlt2 (aGate_lt_add s _ 2)),
              hFixed (res1.1.length + 1) (by omega) _ 0 hGate1
                (aGate_lt_succ s res1.1.length) (zero_lt_aGate s _),
              hFixed res1.1.length (by omega) vNode 0 hGate0 hvLt (zero_lt_aGate s _), hStep.1, hvEval]
          rcases hSatOr with hlT | hrT
          · dsimp only [Lit.eval] at hlT; rw [hsg] at hlT
            cases h : splitAssign x (fun _ => false) z l.var <;> simp [h] at hlT ⊢
          · rw [hrEval (by omega) (fun i hi => by
              rw [hPref.2 i (by omega), getD_append_left hi]) hrT, Bool.or_true]
        · simp only [hsg, ↓reduceIte] at hPref ⊢
          rw [len_app2] at hPref
          have hGate1 : aGates.getD (res1.1.length + 1) (.fixed 1 1) =
              .fixed (DagLayout.aGateNode s res1.1.length) res1.2 := by
            rw [hPref.2 (res1.1.length + 1) (by simp), getD_append_of_add]; rfl
          rw [hFixed (res1.1.length + 1) (by omega) _ res1.2 hGate1
                (aGate_lt_succ s res1.1.length) (Nat.lt_trans hlt2 (aGate_lt_succ s _)),
              hFixed res1.1.length (by omega) vNode 0 hGate0 hvLt (zero_lt_aGate s _), hStep.1, hvEval]
          rcases hSatOr with hlT | hrT
          · dsimp only [Lit.eval] at hlT; rw [hsg] at hlT
            have hvt : splitAssign x (fun _ => false) z l.var = true := by simpa using hlT
            rw [hvt]; rfl
          · rw [hrEval (by omega) (fun i hi => by
              rw [hPref.2 i (by omega), getD_append_left hi]) hrT, Bool.or_true]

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
      · exact compileClauseA_sound S hLit s m hs h8s activeX activeZ hXLen hXMem hZMem x z wA hwA
          aGates hZPref gs hZGs c (hcsA c List.mem_cons_self)
          ⟨Nat.le_trans hP2.1 hPref.1, fun i hi => (hPref.2 i (Nat.lt_of_lt_of_le hi hP2.1)).trans (hP2.2.1 i hi)⟩
          hSatCons.1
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
    (hAll : ∀ u ∈ cs,
      (DagLayout.evalImpCircA hs h8s wA ((mkEncCircuit s m aGates).evalAssign z) (2 + 2 * s)).getD u false = true) :
    (DagLayout.evalImpCircA hs h8s wA ((mkEncCircuit s m aGates).evalAssign z) (2 + 2 * s)).getD
      (conjNodesA s gs cs).2 false = true := by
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
          have hLenLe : res1.1.length + 3 ≤ s := by simpa only [len_app3] using hPref.1
          have hPref1 : res1.1.length ≤ s ∧ ∀ i, i < res1.1.length →
              aGates.getD i (.fixed 1 1) = res1.1.getD i (.fixed 1 1) :=
            ⟨by omega, fun i hi => by rw [hPref.2 i (by rw [len_app3]; omega), getD_append_left hi]⟩
          have hrTrue := ih gs (fun u hu => hcsLt u (List.mem_cons_of_mem c hu)) hPref1
            (fun u hu => hAll u (List.mem_cons_of_mem c hu))
          have hG0 : aGates.getD res1.1.length (.fixed 1 1) = .fixed res1.2 0 := by
            rw [hPref.2 res1.1.length (by simp), getD_append_len]; rfl
          have hG1 : aGates.getD (res1.1.length + 1) (.fixed 1 1) = .fixed c (DagLayout.aGateNode s res1.1.length) := by
            rw [hPref.2 (res1.1.length + 1) (by simp), getD_append_of_add]; rfl
          have hG2 : aGates.getD (res1.1.length + 2) (.fixed 1 1) =
              .fixed (DagLayout.aGateNode s (res1.1.length + 1)) 0 := by
            rw [hPref.2 (res1.1.length + 2) (by simp), getD_append_of_add]; rfl
          have hcLt : c < DagLayout.aGateNode s (res1.1.length + 1) := by
            have h1 := hcsLt c List.mem_cons_self
            have h2 : gs.length ≤ res1.1.length := hP1.1
            dsimp only [DagLayout.aGateNode] at h1 ⊢; omega
          have e0 := (hG0 ▸ hStep.2.2.2 res1.1.length (by omega)) hP1.2.2 (zero_lt_aGate s _)
          have e1 := (hG1 ▸ hStep.2.2.2 (res1.1.length + 1) (by omega)) hcLt (aGate_lt_succ s res1.1.length)
          have e2 := (hG2 ▸ hStep.2.2.2 (res1.1.length + 2) (by omega))
            (aGate_lt_succ s (res1.1.length + 1)) (zero_lt_aGate s _)
          rw [e2, e1, e0, hAll c List.mem_cons_self, hrTrue, hStep.1]; rfl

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
      cases y ⟨v.val - nA, by omega⟩ <;>
        (dsimp only [DagLayout.fwdBase]; simp only [Bool.false_eq_true, ↓reduceIte]; omega)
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

private theorem formLt_gateTarget {nA nB nZ W_R M E : Nat}
    {cGates : List (InterpGate ((nA + nB + nZ) + W_R))} (hCLen : cGates.length = M)
    (hCWF : GateListWF cGates) (v : Fin (((nA + nB + nZ) + W_R + M) + E))
    (hvY : ¬ v.val < nA + nB + nZ + W_R) (hvM : v.val < nA + nB + nZ + W_R + M) :
    formLt (nA + nB + nZ + W_R)
      (liftFormula E (gateToFrege M (cGates.getD (v.val - (nA + nB + nZ + W_R)) (.not (.const false)))))
      (.var v) = true := by
  let k := v.val - (nA + nB + nZ + W_R)
  have hgv : (cGates.getD k (.not (.const false))).valid k = true := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact hCWF _ (by omega)
  have hRk := varRank_le_of_usesVarsLt (nA + nB + nZ + W_R) (((nA + nB + nZ) + W_R) + k)
    (by omega) _ (usesVarsLt_liftFormula (E := E) (((nA + nB + nZ) + W_R) + k) _
      (usesVarsLt_gateToFrege hgv (show k ≤ M by omega)))
  dsimp only [k] at hRk; dsimp only [formLt, varRank] at hRk ⊢
  simp only [hvY, ↓reduceIte]; exact decide_eq_true (Or.inl (by omega))

private theorem formLt_extTarget {nA nB nZ W_R M E : Nat}
    {extDefs : List (FregeFormula (((nA + nB + nZ) + W_R + M) + E))}
    (hExtLen : extDefs.length = E) (hExtVal : extDefsValid ((nA + nB + nZ) + W_R + M) E 0 extDefs = true)
    (v : Fin (((nA + nB + nZ) + W_R + M) + E)) (hvM : ¬ v.val < nA + nB + nZ + W_R + M) :
    formLt (nA + nB + nZ + W_R) (extDefs.getD (v.val - (nA + nB + nZ + W_R + M)) .falsum) (.var v) = true := by
  let j := v.val - (nA + nB + nZ + W_R + M)
  have hUse : formulaUsesVarsLt (((nA + nB + nZ) + W_R + M) + j) (extDefs.getD j .falsum) = true := by
    simpa [Nat.zero_add] using extDefsValid_getD 0 extDefs j hExtVal (by omega)
  have hRk := varRank_le_of_usesVarsLt (nA + nB + nZ + W_R) (((nA + nB + nZ) + W_R + M) + j)
    (by omega) _ hUse
  dsimp only [j] at hRk; dsimp only [formLt, varRank] at hRk ⊢
  simp only [show ¬ v.val < nA + nB + nZ + W_R by omega, ↓reduceIte]
  exact decide_eq_true (Or.inl (by omega))

private theorem formLt_imp_side {N : Nat} (base : Nat) (a b : FregeFormula N) :
    formLt base a (.imp a b) = true ∧ formLt base b (.imp a b) = true := by
  dsimp only [formLt, varRank, formSize]
  have step {s m r k : Nat} (hle : r ≤ m) (hlt : s < k) :
      decide (r < m ∨ (r = m ∧ s < k)) = true :=
    decide_eq_true ((Nat.lt_or_eq_of_le hle).elim Or.inl fun h => Or.inr ⟨h, hlt⟩)
  exact ⟨step (Nat.le_max_left _ _) (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_left Nat.one_pos) (Nat.le_add_right _ _)),
    step (Nat.le_max_right _ _) (Nat.lt_add_of_pos_left (Nat.add_pos_left Nat.one_pos _))⟩

private theorem ne_of_formLt {N : Nat} {base : Nat} {a b : FregeFormula N}
    (h : formLt base a b = true) : a ≠ b := fun heq => by
  rw [heq, formLt_irrefl] at h; cases h

private theorem getMemo_cons_self {N : Nat} (φ : FregeFormula N) (g : Nat) (memo : List (FregeFormula N × Nat)) :
    getMemo ((φ, g) :: memo) φ = g := by
  simp [getMemo, lookupMemo]

private theorem getMemo_cons_ne {N : Nat} (φ ψ : FregeFormula N) (g : Nat)
    (memo : List (FregeFormula N × Nat)) (hne : ψ ≠ φ) :
    lookupMemo ((φ, g) :: memo) ψ = lookupMemo memo ψ ∧
    getMemo ((φ, g) :: memo) ψ = getMemo memo ψ := by
  have hl : lookupMemo ((φ, g) :: memo) ψ = lookupMemo memo ψ := by
    dsimp only [lookupMemo]; simp only [show ¬ (φ = ψ) from Ne.symm hne, ↓reduceIte]
  exact ⟨hl, by dsimp only [getMemo]; rw [hl]⟩

private theorem goldenNode_cons {nA nB nZ instSize M E : Nat} {R : CircuitTFNP} {s : Nat}
    {S : List (FregeFormula (((nA + nB + nZ) + R.outLen instSize + M) + E))}
    {cGates : List (InterpGate ((nA + nB + nZ) + R.outLen instSize))}
    (hCLen : cGates.length = M) (hCWF : GateListWF cGates)
    {extDefs : List (FregeFormula (((nA + nB + nZ) + R.outLen instSize + M) + E))} (hExtLen : extDefs.length = E)
    (hExtVal : extDefsValid ((nA + nB + nZ) + R.outLen instSize + M) E 0 extDefs = true)
    (activeX : List (Fin nA)) (activeZ : List (Fin nZ)) (y : Assignment nB)
    {pb pb' : DagPB R instSize s} (hExt : pb.Ext pb')
    (memo : List (FregeFormula (((nA + nB + nZ) + R.outLen instSize + M) + E) × Nat))
    {φ ψ : FregeFormula (((nA + nB + nZ) + R.outLen instSize + M) + E)} (g : Nat)
    (hOld : GoldenNode S cGates extDefs activeX activeZ y pb (getMemo memo) ψ)
    (hNe : ψ ≠ φ) (hNoLt : ¬ formLt ((nA + nB + nZ) + R.outLen instSize) φ ψ = true) :
    GoldenNode S cGates extDefs activeX activeZ y pb' (getMemo ((φ, g) :: memo)) ψ := by
  have hNeSelf := (getMemo_cons_ne φ ψ g memo hNe).2
  refine ⟨hNeSelf ▸ hOld.1.mono hExt, ?_⟩
  cases ψ with
  | falsum => exact hNeSelf ▸ hOld.2
  | var v =>
      dsimp only [GoldenNode] at hOld ⊢
      split_ifs at hOld ⊢ with hv0 hvY hvM
      · exact hNeSelf ▸ hOld.2
      · exact hNeSelf ▸ hOld.2
      · have hNeT : _ ≠ φ := fun h => hNoLt (h ▸ formLt_gateTarget hCLen hCWF v hvY hvM)
        rw [hNeSelf, (getMemo_cons_ne φ _ g memo hNeT).2]
        exact hOld.2
      · have hNeT : _ ≠ φ := fun h => hNoLt (h ▸ formLt_extTarget hExtLen hExtVal v hvM)
        rw [hNeSelf, (getMemo_cons_ne φ _ g memo hNeT).2]
        exact hOld.2
  | imp a b =>
      dsimp only [GoldenNode] at hOld ⊢
      by_cases hab : a ∈ S ∧ b ∈ S
      · simp only [hab, and_self, ↓reduceIte] at hOld ⊢
        have hNeA : a ≠ φ := fun h => hNoLt (h ▸ (formLt_imp_side _ a b).1)
        have hNeB : b ≠ φ := fun h => hNoLt (h ▸ (formLt_imp_side _ a b).2)
        rw [hNeSelf, (getMemo_cons_ne φ a g memo hNeA).2, (getMemo_cons_ne φ b g memo hNeB).2]
        exact hOld.2.mono hExt
      · simp only [hab, ↓reduceIte] at hOld ⊢
        exact hNeSelf ▸ hOld.2

private theorem allocActiveNodes_go {nA nB nZ instSize M E : Nat} {R : CircuitTFNP} {s : Nat}
    (S : List (FregeFormula (((nA + nB + nZ) + R.outLen instSize + M) + E)))
    (cGates : List (InterpGate ((nA + nB + nZ) + R.outLen instSize)))
    (hCLen : cGates.length = M) (hCWF : GateListWF cGates)
    (extDefs : List (FregeFormula (((nA + nB + nZ) + R.outLen instSize + M) + E))) (hExtLen : extDefs.length = E)
    (hExtVal : extDefsValid ((nA + nB + nZ) + R.outLen instSize + M) E 0 extDefs = true)
    (activeX : List (Fin nA)) (activeZ : List (Fin nZ)) (y : Assignment nB)
    (hXLen : activeX.length ≤ s) (hZLen : activeZ.length ≤ s)
    (hXMem : ∀ v : Fin nA, FregeFormula.var ⟨v.val, by omega⟩ ∈ S → v ∈ activeX)
    (hZMem : ∀ v : Fin nZ, FregeFormula.var ⟨nA + nB + v.val, by omega⟩ ∈ S → v ∈ activeZ)
    (hGateCl : ∀ k (hk : k < M), FregeFormula.var ⟨(nA + nB + nZ) + R.outLen instSize + k, by omega⟩ ∈ S →
      liftFormula E (gateToFrege M (cGates.getD k (.not (.const false)))) ∈ S)
    (hExtCl : ∀ i (hi : i < E), FregeFormula.var ⟨(nA + nB + nZ) + R.outLen instSize + M + i, by omega⟩ ∈ S →
      extDefs.getD i .falsum ∈ S)
    (pbInit : DagPB R instSize s)
    (rest : List (FregeFormula (((nA + nB + nZ) + R.outLen instSize + M) + E))) (pb : DagPB R instSize s)
    (memo : List (FregeFormula (((nA + nB + nZ) + R.outLen instSize + M) + E) × Nat))
    (hv : pb.Valid) (ha : pb.aChild = pbInit.aChild) (hf : pb.fwdChild = pbInit.fwdChild)
    (hlen : pb.pfNodes.length + rest.length ≤ S.length) (hCapS : S.length ≤ dagBudgetConst * (s * s))
    (hst : pb.steps.length = 0)
    (hSub : ∀ φ ∈ rest, φ ∈ S) (hSort : IsKeySorted ((nA + nB + nZ) + R.outLen instSize) rest)
    (hOrder : ∀ ψ ∈ S, ψ ∉ rest → ∀ χ ∈ rest, ¬ formLt ((nA + nB + nZ) + R.outLen instSize) χ ψ = true)
    (hNone : ∀ φ ∈ rest, lookupMemo memo φ = none)
    (hDone : ∀ ψ ∈ S, ψ ∉ rest → ∃ g, lookupMemo memo ψ = some g ∧ pb.InBounds g)
    (hGold : ∀ ψ ∈ S, ψ ∉ rest → GoldenNode S cGates extDefs activeX activeZ y pb (getMemo memo) ψ) :
    let res := rest.foldl (allocOne S cGates extDefs activeX activeZ y) (pb, memo)
    res.1.Valid ∧ res.1.aChild = pbInit.aChild ∧ res.1.fwdChild = pbInit.fwdChild ∧
    res.1.pfNodes.length ≤ S.length ∧ res.1.steps.length = 0 ∧
    ∀ φ ∈ S, GoldenNode S cGates extDefs activeX activeZ y res.1 (getMemo res.2) φ := by
  induction rest generalizing pb memo with
  | nil => exact ⟨hv, ha, hf, by simpa using hlen, hst, fun φ hφ => hGold φ hφ (by simp)⟩
  | cons φ tail ih =>
      have hφMem := hSub φ List.mem_cons_self
      have hφNotTail : φ ∉ tail := fun h => (hSort.1 φ h).2 rfl
      have hLT_done : ∀ ψ ∈ S, formLt ((nA + nB + nZ) + R.outLen instSize) ψ φ = true →
          ∃ g, lookupMemo memo ψ = some g ∧ pb.InBounds g := fun ψ hψ hlt =>
        hDone ψ hψ fun h => (List.mem_cons.mp h).elim (fun e => by rw [e, formLt_irrefl] at hlt; cases hlt)
          (fun ht => (hSort.1 ψ ht).1 hlt)
      have hStepMemo (pb' : DagPB R instSize s) (g : Nat) (hExt : pb.Ext pb') (hv' : pb'.Valid)
          (hpf' : pb'.pfNodes.length ≤ pb.pfNodes.length + 1) (hst' : pb'.steps.length = 0)
          (hGφ : GoldenNode S cGates extDefs activeX activeZ y pb' (getMemo ((φ, g) :: memo)) φ) :
          let res := tail.foldl (allocOne S cGates extDefs activeX activeZ y) (pb', (φ, g) :: memo)
          res.1.Valid ∧ res.1.aChild = pbInit.aChild ∧ res.1.fwdChild = pbInit.fwdChild ∧
          res.1.pfNodes.length ≤ S.length ∧ res.1.steps.length = 0 ∧
          ∀ χ ∈ S, GoldenNode S cGates extDefs activeX activeZ y res.1 (getMemo res.2) χ := by
        refine ih pb' ((φ, g) :: memo) hv' (hExt.1.trans ha) (hExt.2.1.trans hf)
          (by simp only [List.length_cons] at hlen; omega) hst' (fun χ hχ => hSub χ (List.mem_cons_of_mem φ hχ))
          hSort.2 ?_ ?_ ?_ ?_
        · intro ψ hψ hNotT χ hχ
          exact (decEq ψ φ).byCases (fun e => e ▸ (hSort.1 χ hχ).1)
            (fun hne => hOrder ψ hψ (fun h => (List.mem_cons.mp h).elim hne hNotT) χ (List.mem_cons_of_mem φ hχ))
        · exact fun χ hχ => (getMemo_cons_ne φ χ g memo (fun e => hφNotTail (e ▸ hχ))).1 ▸
            hNone χ (List.mem_cons_of_mem φ hχ)
        · intro ψ hψ hNotT
          cases decEq ψ φ with
          | isTrue hEq => exact hEq ▸ ⟨g, by simp [lookupMemo], by simpa [getMemo, lookupMemo] using hGφ.1⟩
          | isFalse hEq =>
              obtain ⟨g0, hlk, hib⟩ := hDone ψ hψ (fun h => (List.mem_cons.mp h).elim hEq hNotT)
              exact ⟨g0, (getMemo_cons_ne φ ψ g memo hEq).1 ▸ hlk, hib.mono hExt⟩
        · intro ψ hψ hNotT
          cases decEq ψ φ with
          | isTrue hEq => exact hEq ▸ hGφ
          | isFalse hEq =>
              exact goldenNode_cons hCLen hCWF hExtLen hExtVal activeX activeZ y hExt memo g
                (hGold ψ hψ (fun h => (List.mem_cons.mp h).elim hEq hNotT)) hEq
                (hOrder ψ hψ (fun h => (List.mem_cons.mp h).elim hEq hNotT) φ List.mem_cons_self)
      rw [List.foldl_cons]
      cases hφCase : φ with
      | falsum =>
          dsimp only [allocOne]; rw [← hφCase]
          exact hStepMemo pb 0 (DagPB.Ext.refl pb) hv (Nat.le_succ _) hst
            ⟨by simp [getMemo, lookupMemo, pb.inBounds_zero], by rw [hφCase]; simp [getMemo, lookupMemo]⟩
      | var v =>
          dsimp only [allocOne]
          set g : Nat :=
            if hv0 : v.val < nA + nB + nZ then varNodeOf s activeX activeZ y ⟨v.val, hv0⟩
            else if _hvY : v.val < nA + nB + nZ + R.outLen instSize then
              DagLayout.yNode instSize s (v.val - (nA + nB + nZ))
            else if _hvM : v.val < nA + nB + nZ + R.outLen instSize + M then
              getMemo memo (liftFormula E (gateToFrege M
                (cGates.getD (v.val - (nA + nB + nZ + R.outLen instSize)) (.not (.const false)))))
            else getMemo memo (extDefs.getD (v.val - (nA + nB + nZ + R.outLen instSize + M)) .falsum)
          rw [← hφCase]; apply hStepMemo pb g (DagPB.Ext.refl pb) hv (Nat.le_succ _) hst
          by_cases hv0 : v.val < nA + nB + nZ
          · have hIB := pb.inBounds_of_lt_fwdBase (varNodeOf_lt_fwdBase s activeX activeZ y ⟨v.val, hv0⟩ hXLen hZLen
              (fun hx => hXMem ⟨v.val, hx⟩ (by
                have h : v = ⟨v.val, by omega⟩ := Fin.ext rfl
                rw [← h, ← hφCase]; exact hφMem))
              (fun hz => hZMem ⟨v.val - (nA + nB), by dsimp only at hz; omega⟩ (by
                have h : v = ⟨nA + nB + (v.val - (nA + nB)), by dsimp only at hz; omega⟩ :=
                  Fin.ext (by dsimp only at hz ⊢; omega)
                rw [← h, ← hφCase]; exact hφMem)))
            refine ⟨by simp [getMemo, lookupMemo]; dsimp only [g]; simp [hv0, hIB], ?_⟩
            rw [hφCase]; dsimp only [GoldenNode]
            simp only [hv0, ↓reduceDIte, getMemo_cons_self]; dsimp only [g]; simp only [hv0, ↓reduceDIte]
          · by_cases hvY : v.val < nA + nB + nZ + R.outLen instSize
            · have hIB : pb.InBounds g := by
                dsimp only [g]; simp only [hv0, hvY, ↓reduceDIte]
                dsimp only [DagPB.InBounds, DagLayout.yNode, DagLayout.pfBase, DagLayout.rBase,
                  DagLayout.yNegBase, DagLayout.uNegBase] at hv0 hvY ⊢; omega
              refine ⟨by simp [getMemo, lookupMemo, hIB], ?_⟩
              rw [hφCase]; dsimp only [GoldenNode]
              simp only [hv0, hvY, ↓reduceDIte, ↓reduceIte, getMemo_cons_self]
              dsimp only [g]; simp only [hv0, hvY, ↓reduceDIte]
            · have hVarRest (target : FregeFormula _)
                  (hTMem : target ∈ S) (hLt : formLt ((nA + nB + nZ) + R.outLen instSize) target (.var v) = true)
                  (hGEq : g = getMemo memo target) :
                  pb.InBounds (getMemo ((φ, g) :: memo) φ) ∧
                  getMemo ((FregeFormula.var v, g) :: memo) (.var v) =
                    getMemo ((FregeFormula.var v, g) :: memo) target := by
                obtain ⟨_, hlk, hib⟩ := hLT_done target hTMem (hφCase ▸ hLt)
                have hNeT := ne_of_formLt (hφCase ▸ hLt)
                refine ⟨by rw [getMemo_cons_self, hGEq]; simpa [getMemo, hlk] using hib, ?_⟩
                rw [getMemo_cons_self, ← hφCase, (getMemo_cons_ne φ target g memo hNeT).2, hGEq]
              by_cases hvM : v.val < nA + nB + nZ + R.outLen instSize + M
              · have hEqV : v = ⟨nA + nB + nZ + R.outLen instSize + (v.val - (nA + nB + nZ + R.outLen instSize)),
                    by omega⟩ := Fin.ext (by dsimp; omega)
                have hm := hVarRest _ (hGateCl _ (by omega) (hEqV ▸ hφCase ▸ hφMem))
                  (formLt_gateTarget hCLen hCWF v hvY hvM) (by dsimp only [g]; simp only [hv0, hvY, hvM, ↓reduceDIte])
                exact ⟨hm.1, by
                  rw [hφCase]; dsimp only [GoldenNode]; simp only [hv0, hvY, hvM, ↓reduceDIte, ↓reduceIte, hm.2]⟩
              · have hEqV : v = ⟨nA + nB + nZ + R.outLen instSize + M +
                    (v.val - (nA + nB + nZ + R.outLen instSize + M)), by omega⟩ := Fin.ext (by dsimp; omega)
                have hm := hVarRest _ (hExtCl _ (by omega) (hEqV ▸ hφCase ▸ hφMem))
                  (formLt_extTarget hExtLen hExtVal v hvM) (by dsimp only [g]; simp only [hv0, hvY, hvM, ↓reduceDIte])
                exact ⟨hm.1, by
                  rw [hφCase]; dsimp only [GoldenNode]; simp only [hv0, hvY, hvM, ↓reduceDIte, ↓reduceIte, hm.2]⟩
      | imp a b =>
          dsimp only [allocOne]
          have hABLt := formLt_imp_side ((nA + nB + nZ) + R.outLen instSize) a b
          have hALt := hφCase ▸ hABLt.1; have hBLt := hφCase ▸ hABLt.2
          have hNeA := ne_of_formLt hALt; have hNeB := ne_of_formLt hBLt
          by_cases hTop : (a == .falsum && b == .falsum) = true
          · simp only [hTop, ↓reduceIte]
            have ha0 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hTop).1
            have hb0 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hTop).2
            rw [← hφCase]; apply hStepMemo pb 1 (DagPB.Ext.refl pb) hv (Nat.le_succ _) hst
            refine ⟨by simp [getMemo, lookupMemo, pb.inBounds_one], ?_⟩
            rw [hφCase]; dsimp only [GoldenNode]; split_ifs with hab
            · have hGa : GoldenNode S cGates extDefs activeX activeZ y pb (getMemo memo) .falsum :=
                ha0 ▸ hGold a hab.1 (fun h => (List.mem_cons.mp h).elim hNeA (fun ht => (hSort.1 a ht).1 hALt))
              have hG1 := getMemo_cons_self (FregeFormula.imp a b) 1 memo
              have hGA := hφCase ▸ (getMemo_cons_ne φ a 1 memo hNeA).2
              have hGB := hφCase ▸ (getMemo_cons_ne φ b 1 memo hNeB).2
              rw [hG1, hGA, hGB, ha0, hb0, hGa.2]; exact pb.hasImp_top
            · simp [getMemo, lookupMemo]
          · simp only [hTop, Bool.false_eq_true, ↓reduceIte]
            by_cases hab : a ∈ S ∧ b ∈ S
            · simp only [decide_eq_true hab, ↓reduceIte]
              obtain ⟨ga, hlka, hiba⟩ := hLT_done a hab.1 hALt
              obtain ⟨gb, hlkb, hibb⟩ := hLT_done b hab.2 hBLt
              have hCap : pb.pfNodes.length < dagBudgetConst * (s * s) := by
                simp only [List.length_cons] at hlen; omega
              have hiba' : pb.InBounds (getMemo memo a) := by simpa [getMemo, hlka] using hiba
              have hibb' : pb.InBounds (getMemo memo b) := by simpa [getMemo, hlkb] using hibb
              let resP := pb.pushNode (getMemo memo a) (getMemo memo b)
              rw [← hφCase]
              apply hStepMemo resP.1 resP.2 (pb.pushNode_ext _ _) (pb.pushNode_valid _ _ hv hCap hiba' hibb')
                (by simp [resP, DagPB.pushNode]) hst
              refine ⟨by simp [getMemo, lookupMemo, resP, DagPB.pushNode, DagPB.InBounds], ?_⟩
              rw [hφCase]; dsimp only [GoldenNode]; simp only [hab, and_self, ↓reduceIte]
              have hGA := hφCase ▸ (getMemo_cons_ne φ a resP.2 memo hNeA).2
              have hGB := hφCase ▸ (getMemo_cons_ne φ b resP.2 memo hNeB).2
              rw [getMemo_cons_self (FregeFormula.imp a b) resP.2 memo, hGA, hGB]
              exact pb.pushNode_hasImp _ _ hCap hiba' hibb'
            · simp only [decide_eq_false hab, Bool.false_eq_true, ↓reduceIte]
              rw [← hφCase]; apply hStepMemo pb 1 (DagPB.Ext.refl pb) hv (Nat.le_succ _) hst
              refine ⟨by simp [getMemo, lookupMemo, pb.inBounds_one], ?_⟩
              rw [hφCase]; dsimp only [GoldenNode]; simp only [hab, ↓reduceIte, getMemo, lookupMemo, Option.getD_some]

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
  have hCapS : S.length ≤ dagBudgetConst * (s * s) := by
    have hs1 : s ≤ s * s := by
      cases s with | zero => omega | succ s' => exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    dsimp only [dagBudgetConst]; omega
  exact allocActiveNodes_go S cGates hCLen hCWF extDefs hExtLen hExtVal
    activeX activeZ y hXLen hZLen hXMem hZMem hGateCl hExtCl pbInit S pbInit []
    ⟨by simp [hInitPf], by simp [hInitSt], fun _ h => by simp [hInitPf] at h, fun _ h => by simp [hInitSt] at h⟩
    rfl rfl (by simp [hInitPf]) hCapS (by simp [hInitSt]) (fun _ h => h) hSorted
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

/-! ### 4.3c `B`-Side Proof Phases B1–B6 (`aClauses`, `bClauses`, `gateEquivHyps`, `verOut`, `soundDeriv`) -/


private theorem bud_split_mul {a c d k n cap : Nat}
    (h : a + k * (n + 1) ≤ cap) (hk : k = c + d := by rfl) : a + (c + (d + k * n)) ≤ cap := by
  simp only [Nat.mul_succ] at h; omega

private theorem used_mul_succ {a b e c d k n : Nat}
    (h1 : e ≤ a + c) (h2 : b ≤ e + (d + k * n)) (hk : k = c + d := by rfl) : b ≤ a + k * (n + 1) := by
  simp only [Nat.mul_succ]; omega

private theorem bud_k_succ (K : Nat) {a k cap : Nat}
    (h : a + (K * (1 + k) + 10) ≤ cap) : a + ((K * k + 10) + K) ≤ cap := by
  have h1 : K * (1 + k) + 10 = (K * k + 10) + K := by rw [Nat.mul_add, Nat.mul_one]; omega
  rwa [← h1]

private theorem used_k_succ (K : Nat) {a b e k : Nat}
    (h1 : e ≤ a + (K * k + 10)) (h2 : b ≤ e + K) : b ≤ a + (K * (1 + k) + 10) := by
  have h3 := used_le h1 h2
  have h4 : (K * k + 10) + K = K * (1 + k) + 10 := by rw [Nat.mul_add, Nat.mul_one]; omega
  rwa [h4] at h3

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
          obtain rfl := List.mem_singleton.mp hu; exact ⟨iRoot, hRoot⟩
      | cons c2 rest2 =>
          dsimp only [conjNodesA] at hLenS hACh hRoot ⊢
          set res1 := conjNodesA s gs (c2 :: rest2)
          have hP1 := conjNodesA_prefix s gs (c2 :: rest2) (fun u hu => hcsLt u (List.mem_cons_of_mem c hu))
          have hLen3 : res1.1.length + 3 ≤ s := by
            simp only [List.length_append, List.length_cons, List.length_nil] at hLenS; exact hLenS
          have hCh0 : pb0.aChild res1.1.length = (res1.2, 0) := by
            have h := hACh res1.1.length (by simp); rwa [getD_append_len] at h
          have hCh1 : pb0.aChild (res1.1.length + 1) = (c, DagLayout.aGateNode s res1.1.length) := by
            have h := hACh (res1.1.length + 1) (by simp); rwa [getD_append_of_add] at h
          have hCh2 : pb0.aChild (res1.1.length + 2) = (DagLayout.aGateNode s (res1.1.length + 1), 0) := by
            have h := hACh (res1.1.length + 2) (by simp); rwa [getD_append_of_add] at h
          have hcLt : c < DagLayout.aGateNode s (res1.1.length + 1) := by
            have h1 := hcsLt c List.mem_cons_self
            have h2 : gs.length ≤ res1.1.length := hP1.1
            dsimp only [DagLayout.aGateNode] at h1 ⊢; omega
          have hNB := pb0.hasImp_aGate res1.1.length res1.2 0 (by omega) hCh0 hP1.2.2 (zero_lt_aGate s _)
          have hAB := pb0.hasImp_aGate (res1.1.length + 1) c (DagLayout.aGateNode s res1.1.length) (by omega) hCh1
            hcLt (aGate_lt_succ s res1.1.length)
          have hAnd := pb0.hasImp_aGate (res1.1.length + 2) (DagLayout.aGateNode s (res1.1.length + 1)) 0 (by omega)
            hCh2 (aGate_lt_succ s (res1.1.length + 1)) (zero_lt_aGate s _)
          have hN' : pb0.pfNodes.length + (30 + (10 + 40 * (c2 :: rest2).length)) ≤ dagBudgetConst * (s * s) :=
            bud_split_mul (by rwa [List.length_cons] at hN)
          have hS' : pb0.steps.length + (20 + (8 + 28 * (c2 :: rest2).length)) ≤ dagBudgetConst * (s * s) :=
            bud_split_mul (by rwa [List.length_cons] at hS)
          have hl0 : res1.1.length < s := by omega
          have hl1 : res1.1.length + 1 < s := by omega
          have hl2 : res1.1.length + 2 < s := by omega
          obtain ⟨p1, iC, e1, v1, n1, sc1, hC⟩ := pbAndElimL pb0 hv0 (bud_use hN') (bud_use hS')
            hAB hAnd (pb0.inBounds_of_lt_fwdBase (Nat.lt_trans hcLt (aGate_lt_fwd s _ hl1)))
            (pb0.inBounds_aGate hl0) (pb0.inBounds_aGate hl1) (pb0.inBounds_aGate hl2) hRoot
          have hN1 := Nat.le_trans (Nat.add_le_add_right n1 _) (Nat.add_assoc pb0.pfNodes.length 30 _ ▸ hN')
          have hS1 := Nat.le_trans (Nat.add_le_add_right sc1 _) (Nat.add_assoc pb0.steps.length 20 _ ▸ hS')
          obtain ⟨p2, iR, e2, v2, n2, sc2, hR⟩ := pbAndElimR p1 v1 (bud_use hN1) (bud_use hS1)
            (hNB.mono e1) (hAB.mono e1) (hAnd.mono e1)
            (p1.inBounds_of_lt_fwdBase (Nat.lt_trans hP1.2.2 (aGate_lt_fwd s _ hl0)))
            (p1.inBounds_aGate hl0) (p1.inBounds_aGate hl1) (p1.inBounds_aGate hl2) (hRoot.mono e1)
          have hN2 := Nat.le_trans (Nat.add_le_add_right n2 _) (Nat.add_assoc p1.pfNodes.length 10 _ ▸ hN1)
          have hS2 := Nat.le_trans (Nat.add_le_add_right sc2 _) (Nat.add_assoc p1.steps.length 8 _ ▸ hS1)
          have hACh1 : ∀ i, i < res1.1.length → p2.aChild i = (res1.1.getD i (.fixed 1 1)).evalChildren z :=
            fun i hi => by
              rw [e2.1, e1.1]
              have h := hACh i (by simp; omega)
              rwa [getD_append_left hi] at h
          obtain ⟨p3, e3, v3, n3, sc3, hRest⟩ := ih gs (fun u hu => hcsLt u (List.mem_cons_of_mem c hu))
            (by change res1.1.length ≤ s; omega) p2 v2 hACh1 hR hN2 hS2
          refine ⟨p3, e1.trans (e2.trans e3), v3,
            by rw [List.length_cons]; exact used_mul_succ n1 (used_le n2 n3),
            by rw [List.length_cons]; exact used_mul_succ sc1 (used_le sc2 sc3), fun u hu => ?_⟩
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact ⟨iC, (hC.mono e2).mono e3⟩
          · exact hRest u hu'

private theorem equiv_cons_step {R : CircuitTFNP} {instSize s : Nat} (p1 : DagPB R instSize s)
    (v1 : p1.Valid) (hN : p1.pfNodes.length + 134 ≤ dagBudgetConst * (s * s))
    (hS : p1.steps.length + 98 ≤ dagBudgetConst * (s * s))
    {vNode rA rF idx lNegF clF : Nat} (hvLt : vNode < DagLayout.fwdBase s)
    (irA : p1.InBounds rA) (hLen : idx + 2 ≤ s) (hA0 : p1.HasImp (DagLayout.aGateNode s idx) vNode 0)
    (hA1 : p1.HasImp (DagLayout.aGateNode s (idx + 1)) (DagLayout.aGateNode s idx) rA)
    (hGNeg : p1.HasImp lNegF vNode 0) (hImpCl : p1.HasImp clF lNegF rF)
    (ilNegF : p1.InBounds lNegF) (irF : p1.InBounds rF) (iclF : p1.InBounds clF) (hEqR : p1.Equiv rA rF) :
    ∃ pb, p1.Ext pb ∧ pb.Valid ∧ pb.pfNodes.length ≤ p1.pfNodes.length + 134 ∧
      pb.steps.length ≤ p1.steps.length + 98 ∧ pb.Equiv (DagLayout.aGateNode s (idx + 1)) clF := by
  have iv := p1.inBounds_of_lt_fwdBase hvLt
  obtain ⟨p2, e2, v2, n2, sc2, hEqV⟩ := pbEquivRefl p1 v1 (bu 127 hN) (bu 93 hS) iv
  have hN2 := bud_le 127 n2 hN; have hS2 := bud_le 93 sc2 hS
  obtain ⟨p3, e3, v3, n3, sc3, hEq0⟩ :=
    pbEquivRefl p2 v2 (bu 120 hN2) (bu 88 hS2) p2.inBounds_zero
  let e13 := e2.trans e3; have hN3 := bud_le 120 n3 hN2; have hS3 := bud_le 88 sc3 hS2
  obtain ⟨p4, e4, v4, n4, sc4, hEqN⟩ := pbEquivImp p3 v3 (bu 60 hN3) (bu 44 hS3)
    (hA0.mono e13) (hGNeg.mono e13) (iv.mono e13) (iv.mono e13) p3.inBounds_zero p3.inBounds_zero
    ((p1.inBounds_aGate (by omega)).mono e13) (ilNegF.mono e13) (hEqV.mono e3) hEq0
  let e14 := e13.trans e4
  obtain ⟨p5, e5, v5, n5, sc5, hEqC⟩ := pbEquivImp p4 v4 (bud_le 60 n4 hN3) (bud_le 44 sc4 hS3)
    (hA1.mono e14) (hImpCl.mono e14) ((p1.inBounds_aGate (by omega)).mono e14) (ilNegF.mono e14)
    (irA.mono e14) (irF.mono e14) ((p1.inBounds_aGate (by omega)).mono e14)
    (iclF.mono e14) hEqN (hEqR.mono e14)
  exact ⟨p5, e14.trans e5, v5, used_le (used_le (used_le n2 n3) n4) n5,
    used_le (used_le (used_le sc2 sc3) sc4) sc5, hEqC⟩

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
  have h0Eq : nodeOf .falsum = 0 := (hG .falsum hFalsum).2
  induction c generalizing gs pb0 with
  | nil =>
      dsimp only [compileClauseA, decPrefixLen, liftClause, clauseToFrege, substFormula, liftFormula] at hN hS ⊢
      simp only [Nat.mul_zero, Nat.zero_add] at hN hS ⊢; rw [h0Eq]
      obtain ⟨p1, e1, v1, n1, sc1, hEq⟩ := pbEquivRefl pb0 hv0 (bu 3 hN)
        (bu 5 hS) pb0.inBounds_zero
      exact ⟨p1, e1, v1, up 3 n1, up 5 sc1, hEq⟩
  | cons l rest ih =>
      dsimp only [compileClauseA, decPrefixLen] at hLenS hACh hN hS ⊢
      by_cases hd : isClauseDecomposed S l rest = true
      · simp only [hd, ↓reduceIte] at hLenS hACh hN hS ⊢
        have hDec := of_decide_eq_true hd
        have hRestMem : liftFormula E (liftClause (R.outLen instSize) M rest) ∈ S := hDec.2.2
        have hLNegMem : (liftedLitForm (W_R := R.outLen instSize) (M := M) (E := E) l).neg ∈ S := hDec.2.1
        obtain ⟨_, hRestA, hNotY⟩ := aClause_notY hcA
        have hVarMem := varMem_of_liftedLitNeg hLit l hLNegMem
        set res1 := compileClauseA S s activeX activeZ gs rest
        have hPre1 := compileClauseA_prefix S s activeX activeZ gs rest
        let vNode : Nat :=
          if hx : l.var.val < nA then DagLayout.xNode (findIdxOf ⟨l.var.val, hx⟩ activeX)
          else if hz : nA + nB ≤ l.var.val then
            DagLayout.aGateNode s (findIdxOf ⟨l.var.val - (nA + nB), by omega⟩ activeZ)
          else 0
        have hvEqNode : vNode = nodeOf (.var ⟨l.var.val, by omega⟩) := by
          have hGV := (hG _ hVarMem).2; dsimp only [GoldenNode] at hGV
          simp only [l.var.isLt, ↓reduceDIte] at hGV; rw [hGV]; dsimp only [vNode, varNodeOf]
          by_cases hx : l.var.val < nA
          · simp only [hx, ↓reduceDIte]
          · have hz : nA + nB ≤ l.var.val := by omega
            simp only [hx, hz, ↓reduceDIte]; rw [dite_eq_right fun h => absurd h (by omega)]
        have hvLt := vNode_lt_aGateNode s activeX activeZ hXLen hXMem hZMem l hVarMem hNotY
          res1.1.length (Nat.le_trans hZGs hPre1.1)
        have hImpCl : pb0.HasImp (nodeOf (liftFormula E (liftClause (R.outLen instSize) M (l :: rest))))
            (nodeOf (liftedLitForm (W_R := R.outLen instSize) (M := M) (E := E) l).neg)
            (nodeOf (liftFormula E (liftClause (R.outLen instSize) M rest))) := by
          have hGc := (hG _ hcMem).2; rw [liftFormula_liftClause_cons] at hGc ⊢
          dsimp only [fregeOr, GoldenNode] at hGc ⊢; simp only [hLNegMem, hRestMem, and_self, ↓reduceIte] at hGc
          exact hGc
        have hN' := bud_k_succ 210 hN
        have hS' := bud_k_succ 155 hS
        have hResLt : res1.2 < DagLayout.aGateNode s res1.1.length := hPre1.2.2
        have hResLenLe : res1.1.length ≤ s := by
          cases hsg0 : l.sign <;> simp only [hsg0, Bool.false_eq_true, ↓reduceIte] at hLenS
          · rw [len_app3] at hLenS; omega
          · rw [len_app2] at hLenS; omega
        have hACh1 : ∀ i, i < res1.1.length → pb0.aChild i = (res1.1.getD i (.fixed 1 1)).evalChildren z := by
          intro i hi
          have h := hACh i (by cases hsg0 : l.sign <;> simp [hsg0, len_app2, len_app3] <;> omega)
          cases hsg0 : l.sign <;> simp only [hsg0, Bool.false_eq_true, ↓reduceIte] at h <;>
            · rw [getD_append_left hi] at h; exact h
        obtain ⟨p1, e1, v1, n1, sc1, hEqR⟩ :=
          ih gs hZGs hRestA hRestMem hResLenLe pb0 hv0 hG hACh1 (bud_use hN') (bud_use hS')
        have hAGLe : DagLayout.aGateNode s res1.1.length ≤ DagLayout.fwdBase s := by
          dsimp only [DagLayout.aGateNode, DagLayout.fwdBase]; omega
        have hvFwd := Nat.lt_of_lt_of_le hvLt hAGLe; have hrFwd := Nat.lt_of_lt_of_le hResLt hAGLe
        have hCh0 : p1.aChild res1.1.length = (vNode, 0) := by
          rw [e1.1]
          cases hsg0 : l.sign <;> simp only [hsg0, Bool.false_eq_true, ↓reduceIte] at hACh <;>
            · have h := hACh res1.1.length (by simp); rwa [getD_append_len] at h
        have hAG0 : p1.HasImp (DagLayout.aGateNode s res1.1.length) vNode 0 :=
          p1.hasImp_aGate res1.1.length vNode 0 (by cases hsg0 : l.sign <;> simp [hsg0] at hLenS <;> omega)
            hCh0 hvLt (zero_lt_aGate s _)
        have iL := (hG _ hLNegMem).1.mono e1
        have iR := (hG _ hRestMem).1.mono e1
        have iC := (hG _ hcMem).1.mono e1
        have hN1 := bud_le 210 n1 hN'; have hS1 := bud_le 155 sc1 hS'
        cases hsg : l.sign
        · simp only [hsg, Bool.false_eq_true, ↓reduceIte] at hLenS hACh ⊢
          rw [len_app3] at hLenS
          have hCh1 : p1.aChild (res1.1.length + 1) = (DagLayout.aGateNode s res1.1.length, 0) := by
            rw [e1.1]; have h := hACh (res1.1.length + 1) (by simp); rwa [getD_append_of_add] at h
          have hCh2 : p1.aChild (res1.1.length + 2) = (DagLayout.aGateNode s (res1.1.length + 1), res1.2) := by
            rw [e1.1]; have h := hACh (res1.1.length + 2) (by simp); rwa [getD_append_of_add] at h
          have hVNegMem : (FregeFormula.var ⟨l.var.val, by omega⟩ :
              FregeFormula (((nA + nB + nZ) + R.outLen instSize + M) + E)).neg ∈ S := by
            dsimp only [liftedLitForm, FregeFormula.neg] at hLNegMem ⊢
            rw [hsg] at hLNegMem; simp only [Bool.false_eq_true, ↓reduceIte] at hLNegMem
            exact hLit _ hLNegMem _ (by simp [litCloseOne])
          have hGPos : p1.HasImp (nodeOf (FregeFormula.var ⟨l.var.val, by omega⟩).neg) vNode 0 := by
            have h := (hG _ hVNegMem).2; dsimp only [FregeFormula.neg, GoldenNode] at h
            simp only [hVarMem, hFalsum, and_self, ↓reduceIte] at h; rw [hvEqNode, ← h0Eq]; exact h.mono e1
          have hGNeg : p1.HasImp (nodeOf (liftedLitForm (W_R := R.outLen instSize) (M := M) (E := E) l).neg)
              (nodeOf (FregeFormula.var ⟨l.var.val, by omega⟩).neg) 0 := by
            have h := (hG _ hLNegMem).2
            dsimp only [liftedLitForm, FregeFormula.neg, GoldenNode] at hVNegMem h ⊢
            rw [hsg] at h ⊢; simp only [Bool.false_eq_true, ↓reduceIte, hVNegMem, hFalsum, and_self] at h ⊢
            rw [← h0Eq]; exact h.mono e1
          obtain ⟨p2, e2, v2, n2, sc2, hEq0⟩ :=
            pbEquivRefl p1 v1 (bu 203 hN1) (bu 150 hS1) p1.inBounds_zero
          have hN2 := bud_le 203 n2 hN1; have hS2 := bud_le 150 sc2 hS1
          obtain ⟨p5, e5, v5, n5, sc5, hEqN⟩ := equiv_cons_step p2 v2 (bu 69 hN2)
            (bu 52 hS2) hvFwd p2.inBounds_zero (by omega) (hAG0.mono e2)
            ((p1.hasImp_aGate (res1.1.length + 1) _ 0 (by omega) hCh1
              (aGate_lt_succ s res1.1.length) (zero_lt_aGate s _)).mono e2)
            (hGPos.mono e2) (hGNeg.mono e2) ((hG _ hVNegMem).1.mono (e1.trans e2)) p2.inBounds_zero
            (iL.mono e2) hEq0
          let e25 := e2.trans e5
          obtain ⟨p6, e6, v6, n6, sc6, hEqC⟩ := pbEquivImp p5 v5 (bu 9 (bud_le 69 n5 hN2))
            (bu 8 (bud_le 52 sc5 hS2))
            ((p1.hasImp_aGate (res1.1.length + 2) _ res1.2 (by omega) hCh2
              (aGate_lt_succ s (res1.1.length + 1))
              (Nat.lt_trans hResLt (aGate_lt_add s _ 2))).mono e25)
            (hImpCl.mono (e1.trans e25)) ((p1.inBounds_aGate (show res1.1.length + 1 < s by omega)).mono e25)
            (iL.mono e25) ((p1.inBounds_of_lt_fwdBase hrFwd).mono e25) (iR.mono e25)
            ((p1.inBounds_aGate (show res1.1.length + 2 < s by omega)).mono e25) (iC.mono e25)
            hEqN (hEqR.mono e25)
          exact ⟨p6, e1.trans (e25.trans e6), v6, used_k_succ 210 n1 (up 9 (used_le (used_le n2 n5) n6)),
            used_k_succ 155 sc1 (up 8 (used_le (used_le sc2 sc5) sc6)), hEqC⟩
        · simp only [hsg, ↓reduceIte] at hLenS hACh ⊢
          rw [len_app2] at hLenS
          have hCh1 : p1.aChild (res1.1.length + 1) = (DagLayout.aGateNode s res1.1.length, res1.2) := by
            rw [e1.1]; have h := hACh (res1.1.length + 1) (by simp); rwa [getD_append_of_add] at h
          have hGNeg : p1.HasImp (nodeOf (liftedLitForm (W_R := R.outLen instSize) (M := M) (E := E) l).neg)
              vNode 0 := by
            have h := (hG _ hLNegMem).2; dsimp only [liftedLitForm, FregeFormula.neg, GoldenNode] at h ⊢
            rw [hsg] at h ⊢; simp only [↓reduceIte, hVarMem, hFalsum, and_self] at h ⊢
            rw [hvEqNode, ← h0Eq]; exact h.mono e1
          obtain ⟨p5, e5, v5, n5, sc5, hEqC⟩ := equiv_cons_step p1 v1
            (bu 76 hN1) (bu 57 hS1) hvFwd
            (p1.inBounds_of_lt_fwdBase hrFwd) hLenS hAG0
            (p1.hasImp_aGate (res1.1.length + 1) _ res1.2 (by omega) hCh1
              (aGate_lt_succ s res1.1.length) (Nat.lt_trans hResLt (aGate_lt_succ s _)))
            hGNeg (hImpCl.mono e1) iL iR iC hEqR
          exact ⟨p5, e1.trans e5, v5, used_k_succ 210 n1 (up 76 n5),
            used_k_succ 155 sc1 (up 57 sc5), hEqC⟩
      · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hN hS ⊢
        have hNotBoth : ¬ ((liftedLitForm (W_R := R.outLen instSize) (M := M) (E := E) l).neg ∈ S ∧
            liftFormula E (liftClause (R.outLen instSize) M rest) ∈ S) := fun h =>
          hd (decide_eq_true ⟨hcMem, h.1, h.2⟩)
        have hEq1 : nodeOf (liftFormula E (liftClause (R.outLen instSize) M (l :: rest))) = 1 := by
          have h := (hG _ hcMem).2; rw [liftFormula_liftClause_cons] at h ⊢
          dsimp only [fregeOr, GoldenNode] at h ⊢; simp only [hNotBoth, ↓reduceIte] at h; exact h
        rw [hEq1]
        obtain ⟨p1, e1, v1, n1, sc1, hEq⟩ := pbEquivRefl pb0 hv0 (bu 3 hN) (bu 5 hS)
          pb0.inBounds_one
        exact ⟨p1, e1, v1, up 3 n1, up 5 sc1, hEq⟩

/-- Helper: from `a`, `HasImp na a 0`, and `HasImp imp na r`, derive `imp` (`≤ 31` nodes, `≤ 23` steps). -/
theorem pbDeriveNegImp {R : CircuitTFNP} {instSize s : Nat} (pb0 : DagPB R instSize s)
    (hv : pb0.Valid) (hN : pb0.pfNodes.length + 31 ≤ dagBudgetConst * (s * s))
    (hS : pb0.steps.length + 23 ≤ dagBudgetConst * (s * s))
    {a na r imp ia : Nat}
    (hNA : pb0.HasImp na a 0) (hImp : pb0.HasImp imp na r)
    (ha : pb0.InBounds a) (ina : pb0.InBounds na) (ir : pb0.InBounds r) (iimp : pb0.InBounds imp)
    (hia : pb0.HasStep ia a) : PBStep pb0 31 23 imp := by
  obtain ⟨p1, nna, e1, v1, n1, sc1, hnna, inna⟩ := pbAlloc pb0 hv (bu 30 hN) ina pb0.inBounds_zero
  have hN1 := bud_eq 30 n1 hN; have hS1 := sc1.symm ▸ hS
  obtain ⟨p2, iDNI, e2, v2, n2, sc2, hDNI⟩ := pbDNIAt p1 v1 (bu 15 hN1) (bu 12 hS1)
    (hNA.mono e1) hnna (ha.mono e1) (ina.mono e1) inna (hia.mono e1)
  have hN2 := bud_le 15 n2 hN1; have hS2 := bud_le 12 sc2 hS1
  obtain ⟨p3, zr, e3, v3, n3, sc3, hzr, izr⟩ :=
    pbAlloc p2 v2 (bu 14 hN2) p2.inBounds_zero (ir.mono (e1.trans e2))
  obtain ⟨p4, iEF, e4, v4, n4, sc4, hEF⟩ := pbExFalsoAt p3 v3
    (bu 4 (bud_eq 14 n3 hN2)) (bu 5 (sc3.symm ▸ hS2)) hzr (ir.mono (e1.trans (e2.trans e3))) izr
  let e04 := e1.trans (e2.trans (e3.trans e4))
  obtain ⟨p5, idx, e5, v5, n5, sc5, hd⟩ :=
    pbSyllAt p4 v4 (bud_le 4 n4 (bud_eq 14 n3 hN2)) (bud_le 5 sc4 (sc3.symm ▸ hS2))
    (hnna.mono (e2.trans (e3.trans e4))) (hzr.mono e4) (hImp.mono e04)
    (ina.mono e04) (inna.mono (e2.trans (e3.trans e4))) (izr.mono e4) (iimp.mono e04)
    (hDNI.mono (e3.trans e4)) hEF
  exact ⟨p5, idx, e04.trans e5, v5,
    ul2 (used_eq (used_le n1.le n2) n3) n4 n5, ul2 (sc3 ▸ sc1 ▸ sc2) sc4 sc5, hd⟩

private theorem phaseB3_one {nA nB nZ instSize E : Nat} {R : CircuitTFNP} {s : Nat}
    (cGates : List (InterpGate ((nA + nB + nZ) + R.outLen instSize)))
    (S : List (FregeFormula (((nA + nB + nZ) + R.outLen instSize + cGates.length) + E))) (hFalsum : .falsum ∈ S)
    (extDefs : List (FregeFormula (((nA + nB + nZ) + R.outLen instSize + cGates.length) + E)))
    (activeX : List (Fin nA)) (activeZ : List (Fin nZ)) (y : Assignment nB)
    (nodeOf : FregeFormula (((nA + nB + nZ) + R.outLen instSize + cGates.length) + E) → Nat)
    (hSub : ∀ φ ∈ gateEquivHyps cGates, ∀ ψ ∈ allSubforms (liftFormula E φ), ψ ∈ S)
    (pb0 : DagPB R instSize s) (hG : ∀ φ ∈ S, GoldenNode S cGates extDefs activeX activeZ y pb0 nodeOf φ)
    (k : Nat) (hk : k < cGates.length) (p : DagPB R instSize s) (he : pb0.Ext p) (hv : p.Valid)
    (hNp : p.pfNodes.length + 50 ≤ dagBudgetConst * (s * s))
    (hSp : p.steps.length + 40 ≤ dagBudgetConst * (s * s)) :
    PBStep p 50 40 (nodeOf (liftFormula E (fregeIff
      (.var ⟨(nA + nB + nZ) + R.outLen instSize + k, by omega⟩) (gateToFrege cGates.length cGates[k])))) := by
  have h0Eq : nodeOf .falsum = 0 := (hG .falsum hFalsum).2
  let vF : FregeFormula (((nA + nB + nZ) + R.outLen instSize + cGates.length) + E) :=
    .var ⟨(nA + nB + nZ) + R.outLen instSize + k, by omega⟩
  let dF : FregeFormula (((nA + nB + nZ) + R.outLen instSize + cGates.length) + E) :=
    liftFormula E (gateToFrege cGates.length cGates[k])
  let gF := ((vF.imp dF).imp ((dF.imp vF).imp .falsum)).imp .falsum
  have hIn : ∀ ψ ∈ allSubforms gF, ψ ∈ S :=
    hSub _ (List.mem_map.mpr ⟨⟨k, hk⟩, List.mem_finRange _, rfl⟩)
  have hS1 := mem_allSubforms_imp (mem_allSubforms_self gF)
  have hS2 := mem_allSubforms_imp hS1.1
  have hS3 := mem_allSubforms_imp hS2.2
  have hS4 := mem_allSubforms_imp hS2.1
  have hSelf := hIn _ (mem_allSubforms_self _)
  have hmAB := hIn _ hS1.1
  have hmL := hIn _ hS2.1
  have hmNR := hIn _ hS2.2
  have hmR := hIn _ hS3.1
  have hmV := hIn _ hS4.1
  have hmD := hIn _ hS4.2
  have hvEqD : nodeOf vF = nodeOf dF := by
    have h := (hG vF hmV).2
    dsimp only [vF, GoldenNode] at h
    split_ifs at h with h1 h2 h3 <;> try (exfalso; omega)
    simp only [Nat.add_sub_cancel_left] at h
    rw [h]
    congr 2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  have hImp {a b : FregeFormula _} (ha : a ∈ S) (hb : b ∈ S) (hab : a.imp b ∈ S) :
      p.HasImp (nodeOf (a.imp b)) (nodeOf a) (nodeOf b) := by
    have h := (hG _ hab).2
    dsimp only [GoldenNode] at h
    simp only [ha, hb, and_self, ↓reduceIte] at h
    exact h.mono he
  obtain ⟨p1, i1, e1, v1, n1, sc1, h1⟩ := pbIdAt p hv (bu 44 hNp) (bu 35 hSp)
    (hvEqD ▸ hImp hmV hmD hmL) ((hG _ hmV).1.mono he) ((hG _ hmL).1.mono he)
  have hNp1 := bud_le 44 n1 hNp
  have hSp1 := bud_le 35 sc1 hSp
  have hImpR : p.HasImp (nodeOf (dF.imp vF)) (nodeOf vF) (nodeOf vF) := by
    have h := hImp hmD hmV hmR; rwa [← hvEqD] at h
  obtain ⟨p2, i2, e2, v2, n2, sc2, h2⟩ := pbIdAt p1 v1 (bu 38 hNp1) (bu 30 hSp1)
    (hImpR.mono e1) ((hG _ hmV).1.mono (he.trans e1)) ((hG _ hmR).1.mono (he.trans e1))
  let e12 := e1.trans e2; let he12 := he.trans e12
  let ib {φ} (h : φ ∈ S) := (hG _ h).1.mono he12
  obtain ⟨p3, idx, e3, v3, n3, sc3, hd3⟩ :=
    pbAndIntroAt p2 v2 (bu 3 (bud_le 38 n2 hNp1)) (bu 4 (bud_le 30 sc2 hSp1))
      ((h0Eq ▸ hImp hmR hFalsum hmNR).mono e12) ((hImp hmL hmNR hmAB).mono e12)
      ((h0Eq ▸ hImp hmAB hFalsum hSelf).mono e12)
      (ib hmL) (ib hmR) (ib hmNR) (ib hmAB) (ib hSelf) (h1.mono e2) h2
  exact ⟨p3, idx, e12.trans e3, v3,
    up 3 (used_le (used_le n1 n2) n3), up 4 (used_le (used_le sc1 sc2) sc3), hd3⟩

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
  have hLoop : ∀ (ks : List (Fin cGates.length)) (p : DagPB R instSize s),
      pb0.Ext p → p.Valid →
      p.pfNodes.length + 50 * ks.length ≤ dagBudgetConst * (s * s) →
      p.steps.length + 40 * ks.length ≤ dagBudgetConst * (s * s) →
      ∃ pb, p.Ext pb ∧ pb.Valid ∧
        pb.pfNodes.length ≤ p.pfNodes.length + 50 * ks.length ∧
        pb.steps.length ≤ p.steps.length + 40 * ks.length ∧
        ∀ k ∈ ks, ∃ idx, pb.HasStep idx (nodeOf (liftFormula E
          (fregeIff (.var ⟨(nA + nB + nZ) + R.outLen instSize + k.val, by omega⟩)
            (gateToFrege cGates.length cGates[k.val])))) := by
    intro ks; induction ks with
    | nil => intro p _ hv _ _; exact ⟨p, DagPB.Ext.refl p, hv, by omega, by omega, fun _ h => by cases h⟩
    | cons k rest ih =>
        intro p he hv hNp hSp
        have hNp' : p.pfNodes.length + (50 + (0 + 50 * rest.length)) ≤ dagBudgetConst * (s * s) :=
          bud_split_mul (by rwa [List.length_cons] at hNp)
        have hSp' : p.steps.length + (40 + (0 + 40 * rest.length)) ≤ dagBudgetConst * (s * s) :=
          bud_split_mul (by rwa [List.length_cons] at hSp)
        obtain ⟨p1, i1, e1, v1, n1, sc1, hd1⟩ := phaseB3_one cGates S hFalsum extDefs activeX activeZ y nodeOf
          hSub pb0 hG k.val k.isLt p he hv (bud_use hNp') (bud_use hSp')
        have hN1 := Nat.le_trans (Nat.add_le_add_right n1 _) (Nat.add_assoc p.pfNodes.length 50 _ ▸ hNp')
        have hS1 := Nat.le_trans (Nat.add_le_add_right sc1 _) (Nat.add_assoc p.steps.length 40 _ ▸ hSp')
        obtain ⟨p2, e2, v2, n2, sc2, hRest⟩ := ih p1 (he.trans e1) v1
          (by simpa only [Nat.zero_add] using hN1) (by simpa only [Nat.zero_add] using hS1)
        exact ⟨p2, e1.trans e2, v2,
          by rw [List.length_cons]; exact used_mul_succ n1 (Nat.zero_add (50 * rest.length) ▸ n2),
          by rw [List.length_cons]; exact used_mul_succ sc1 (Nat.zero_add (40 * rest.length) ▸ sc2),
          fun j hj => (List.mem_cons.mp hj).elim (fun h => h ▸ ⟨i1, hd1.mono e2⟩) (hRest j)⟩
  obtain ⟨pb, he, hv, hnp, hsp, hAll⟩ := hLoop (List.finRange cGates.length) pb0 (DagPB.Ext.refl pb0) hv0
    (by rw [List.length_finRange]; exact hN) (by rw [List.length_finRange]; exact hS)
  refine ⟨pb, he, hv, by rwa [List.length_finRange] at hnp, by rwa [List.length_finRange] at hsp, fun φ hφ => ?_⟩
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hφ
  exact hAll k (List.mem_finRange k)


end SplitReduce

end PNP.EFTFNPCanonicalPair
