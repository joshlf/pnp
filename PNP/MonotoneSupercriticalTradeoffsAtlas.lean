/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 or MIT license as described in the file LICENSE.
-/
import PNP.BracketGameLowerBoundCore
import PNP.GGKSDepthLiftingCore
import PNP.ACDM18UniformBMWordArithCore
import PNP.HeytingFPBinaryBridge
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Supercritical Tradeoffs for Monotone Circuits: Atlas (`GMRS25`)

Top-level Atlas for Göös, Maystre, Risse, & Sokolov (*Supercritical Tradeoffs for Monotone Circuits*,
STOC 2025, `arXiv:2411.14268v1`, `https://doi.org/10.1145/3717823.3718229`), assembling the bracket-formula
cores `PNP.BracketFormulaCore`, `PNP.BracketGameLowerBoundCore`, and `PNP.GGKSDepthLiftingCore` with zero
direct Mathlib imports:

1. **Section 1 — Resolution refutations as Rectangle-DAGs:** any `DAGResProof` of a CNF whose variables are
   split between Alice and Bob is a `RectDAG` of the same size and depth (`dagResProofToRectDAG`), specialized
   to the composed formula `composedIndCNF F t` and the search problem `liftedSearchCNF F t`
   (`composedIndCNF_to_rectDAG`).
2. **Section 2 — `Theorems 1–4` (`[GMRS25-E1..E4]`):** the bracket formulas `brCNF n` have width-`O(log n)`,
   size-`n^{O(log n)}` refutations (`Theorem 3`) but every width-`w` refutation has depth `> d ^ ℓ₀ / 5` in the
   regime `AdversaryParams` (`Theorem 4`); lifting through `ggks_rectDAG_width_and_depth_simulation` gives the
   supercritical size–depth tradeoffs for Resolution on `composedIndCNF (brCNF n) (M ^ 5)` (`Theorem 2`) and for
   monotone circuits computing `f := C₀.eval` (`Theorem 1`), with an explicit inhabited finite regime.
3. **Section 3 — Clocked `Type 0` builders, four barriers, and the `Peano`-isolated capstone:** `CorePolyTimeFn`,
   `BMPolyTimeFn`, and `BMDecidableInP` witnesses for the word-level monotone OR / AND gate evaluators, the
   Peano-free barrier fence, and the final capstone scoped to
   `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`.

Scope notes. `Theorem 2` is stated for the composed formula `F ∘ Ind_t^N` exactly as defined in §5 of the paper
(pointer-totality clauses of width `t` and lifted clauses of width `≤ 2 * k` for a `k`-CNF `F`); the further
folklore re-encoding of that formula as a literal `3`-CNF is not formalized. The semantic Cutting Planes
extension remarked after `Theorem 2` is excluded. All results depend only on the axioms
`[propext, Classical.choice, Quot.sound]`.
-/

namespace PNP.MonotoneSupercriticalTradeoffsAtlas

open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.TreeCPDensityCore (XDom YDom)
open PNP.BracketFormulaCore
open PNP.BracketGameLowerBoundCore
open PNP.RectangleDAGCore
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.GGKSResolutionLifting
open PNP.MonotoneCircuitFromResolutionLB
open PNP.GGKSDepthLiftingCore

/-! ## Section 1: Resolution Refutations as Rectangle-DAGs (Size- and Depth-Preserving) -/

/-- Two-party reading of an assignment: variable `v` is Alice's bit `fa x v` when `isA v`, else Bob's `fb y v`. -/
def splitAssign {K : Nat} {X Y : Type} (isA : Fin K → Bool) (fa : X → Fin K → Bool) (fb : Y → Fin K → Bool)
    (x : X) (y : Y) : Assignment K := fun v => if isA v = true then fa x v else fb y v

/-- Rectangle of the inputs `(x, y)` whose `splitAssign` falsifies the clause `c`. -/
def clauseFalsRect {K : Nat} {X Y : Type} (isA : Fin K → Bool) (fa : X → Fin K → Bool) (fb : Y → Fin K → Bool)
    (c : Clause K) : Rect X Y where
  A := fun x => c.all fun l => !isA l.var || !(fa x l.var == l.sign)
  B := fun y => c.all fun l => isA l.var || !(fb y l.var == l.sign)

/-- `(x, y)` lies in `clauseFalsRect … c` exactly when `splitAssign … x y` falsifies `c`. -/
theorem clauseFalsRect_mem_iff {K : Nat} {X Y : Type} (isA : Fin K → Bool) (fa : X → Fin K → Bool)
    (fb : Y → Fin K → Bool) (c : Clause K) (x : X) (y : Y) :
    (clauseFalsRect isA fa fb c).mem x y = true ↔ c.eval (splitAssign isA fa fb x y) = false := by
  rw [Rect.mem_eq_true_iff]; dsimp only [clauseFalsRect]; rw [List.all_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨hA, hB⟩
    cases he : c.eval (splitAssign isA fa fb x y) with
    | false => rfl
    | true =>
        obtain ⟨l, hl, hle⟩ := (Clause.eval_eq_true_iff _ _).mp he
        have ha := hA l hl; have hb := hB l hl
        dsimp only [Lit.eval, splitAssign] at hle
        cases hi : isA l.var <;> simp_all
  · intro he
    have hl : ∀ l ∈ c, (splitAssign isA fa fb x y l.var == l.sign) = false := fun l hl => by
      cases h : (splitAssign isA fa fb x y l.var == l.sign) with
      | false => rfl
      | true => rw [(Clause.eval_eq_true_iff c _).mpr ⟨l, hl, h⟩] at he; cases he
    refine ⟨fun l hl' => ?_, fun l hl' => ?_⟩ <;>
      (have h := hl l hl'; dsimp only [splitAssign] at h; cases hi : isA l.var <;> simp_all)

/-- `RectDAG` node of a refutation step (in a refutation of length `L`, step `k` becomes node `L - 1 - k`). -/
def resStepNode {K : Nat} {X Y Out : Type} (isA : Fin K → Bool) (fa : X → Fin K → Bool) (fb : Y → Fin K → Bool)
    (out : Clause K → Out) (L : Nat) : DAGResStep K → RectDAGNode X Y Out
  | .axiomClause c => .leaf (clauseFalsRect isA fa fb c) (out c)
  | .weaken idx c => .internal (clauseFalsRect isA fa fb c) (L - 1 - idx) (L - 1 - idx)
  | .resolve _ iL iR c => .internal (clauseFalsRect isA fa fb c) (L - 1 - iL) (L - 1 - iR)

private theorem resStepNode_rect {K : Nat} {X Y Out : Type} (isA : Fin K → Bool) (fa : X → Fin K → Bool)
    (fb : Y → Fin K → Bool) (out : Clause K → Out) (L : Nat) (s : DAGResStep K) :
    (resStepNode isA fa fb out L s).rect = clauseFalsRect isA fa fb s.clause := by cases s <;> rfl

private theorem resNodes_get {K : Nat} {X Y Out : Type} (f : DAGResStep K → RectDAGNode X Y Out)
    (steps : List (DAGResStep K)) (i : Nat) (hi : i < (steps.reverse.map f).length) :
    getElem (steps.reverse.map f) i hi = f (steps[steps.length - 1 - i]'(by
      rw [List.length_map, List.length_reverse] at hi; omega)) := by
  rw [List.getElem_map, List.getElem_reverse]

private theorem stepClause_eq {K : Nat} (steps : List (DAGResStep K)) (k : Nat) (hk : k < steps.length) :
    stepClause steps k = (steps[k]'hk).clause := by simp [stepClause, hk]

/-- **Resolution refutation ⟹ Rectangle-DAG.** Let the variables of `G` be split between Alice (`isA`) and Bob, and
let `out` map every clause of `G` to an output valid on all inputs falsifying it. Then every `π : DAGResProof G` is a
`RectDAG` solving `S` whose nodes are the steps of `π` in reverse order, each carrying its falsifying rectangle. -/
def dagResProofToRectDAG {K : Nat} {X Y Out : Type} {G : CNF K} {S : X → Y → Out → Prop}
    (isA : Fin K → Bool) (fa : X → Fin K → Bool) (fb : Y → Fin K → Bool) (out : Clause K → Out)
    (hout : ∀ c ∈ G, ∀ x y, c.eval (splitAssign isA fa fb x y) = false → S x y (out c))
    (π : DAGResProof G) : RectDAG X Y Out S where
  nodes := π.steps.reverse.map (resStepNode isA fa fb out π.steps.length)
  nonempty := fun h => π.nonempty (List.reverse_eq_nil_iff.mp (List.map_eq_nil_iff.mp h))
  root_univ := fun x y => by
    have hL : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
    rw [resNodes_get, resStepNode_rect, clauseFalsRect_mem_iff]
    have hlast : (π.steps[π.steps.length - 1 - 0]'(by omega)).clause = [] := by
      rw [← π.last_nil, List.getLast_eq_getElem]; rfl
    rw [hlast]; rfl
  dag_valid := fun i hi => by
    have hL : i < π.steps.length := by rw [List.length_map, List.length_reverse] at hi; exact hi
    have hk : π.steps.length - 1 - i < π.steps.length := by omega
    have hrect : ∀ (j : Nat) (hj : j < (π.steps.reverse.map (resStepNode isA fa fb out π.steps.length)).length)
        (x : X) (y : Y), (stepClause π.steps (π.steps.length - 1 - j)).eval (splitAssign isA fa fb x y) = false →
        (getElem (π.steps.reverse.map (resStepNode isA fa fb out π.steps.length)) j hj).rect.mem x y = true :=
      fun j hj x y h => by
        rw [resNodes_get, resStepNode_rect, clauseFalsRect_mem_iff, ← stepClause_eq]; exact h
    have hfalse : ∀ {c₀ c : Clause K} (a : Assignment K), (∀ l ∈ c₀, l ∈ c) → c.eval a = false → c₀.eval a = false :=
      fun {c₀ c} a hsub hc => by
        cases h : c₀.eval a with
        | false => rfl
        | true =>
            obtain ⟨l, hl, hle⟩ := (Clause.eval_eq_true_iff _ _).mp h
            rw [(Clause.eval_eq_true_iff c a).mpr ⟨l, hsub l hl, hle⟩] at hc; cases hc
    have hspec := dagResProof_step_spec π _ hk
    rw [resNodes_get]
    cases hs : π.steps[π.steps.length - 1 - i]'hk with
    | axiomClause c =>
        rw [hs] at hspec
        exact fun x y hm => hout c hspec x y ((clauseFalsRect_mem_iff isA fa fb c x y).mp hm)
    | weaken idx c =>
        rw [hs] at hspec
        have hlen : (π.steps.reverse.map (resStepNode isA fa fb out π.steps.length)).length = π.steps.length := by
          rw [List.length_map, List.length_reverse]
        have h1 : i < π.steps.length - 1 - idx ∧ π.steps.length - 1 - idx <
            (π.steps.reverse.map (resStepNode isA fa fb out π.steps.length)).length := by
          rw [hlen]; have := hspec.1; omega
        refine ⟨h1, h1, fun x y hm => Or.inl (hrect _ h1.2 x y ?_)⟩
        rw [show π.steps.length - 1 - (π.steps.length - 1 - idx) = idx by have := hspec.1; omega]
        exact hfalse _ hspec.2 ((clauseFalsRect_mem_iff isA fa fb c x y).mp hm)
    | resolve v iL iR c =>
        rw [hs] at hspec
        obtain ⟨hiL, hiR, hvL, hvR, hsL, hsR⟩ := hspec
        have hlen : (π.steps.reverse.map (resStepNode isA fa fb out π.steps.length)).length = π.steps.length := by
          rw [List.length_map, List.length_reverse]
        have h1 : i < π.steps.length - 1 - iL ∧ π.steps.length - 1 - iL <
            (π.steps.reverse.map (resStepNode isA fa fb out π.steps.length)).length := by rw [hlen]; omega
        have h2 : i < π.steps.length - 1 - iR ∧ π.steps.length - 1 - iR <
            (π.steps.reverse.map (resStepNode isA fa fb out π.steps.length)).length := by rw [hlen]; omega
        refine ⟨h1, h2, fun x y hm => ?_⟩
        have hc := (clauseFalsRect_mem_iff isA fa fb c x y).mp hm
        have hside : ∀ (j : Nat) (sg : Bool), (∀ l ∈ stepClause π.steps j, l = ⟨v, sg⟩ ∨ l ∈ c) →
            splitAssign isA fa fb x y v = !sg → (stepClause π.steps j).eval (splitAssign isA fa fb x y) = false :=
          fun j sg hsub hv => by
            cases h : (stepClause π.steps j).eval (splitAssign isA fa fb x y) with
            | false => rfl
            | true =>
                obtain ⟨l, hl, hle⟩ := (Clause.eval_eq_true_iff _ _).mp h
                rcases hsub l hl with rfl | hlc
                · dsimp only [Lit.eval] at hle; rw [hv] at hle; cases sg <;> cases hle
                · rw [(Clause.eval_eq_true_iff c _).mpr ⟨l, hlc, hle⟩] at hc; cases hc
        cases hv : splitAssign isA fa fb x y v with
        | false =>
            refine Or.inl (hrect _ h1.2 x y ?_)
            rw [show π.steps.length - 1 - (π.steps.length - 1 - iL) = iL by omega]; exact hside iL true hsL hv
        | true =>
            refine Or.inr (hrect _ h2.2 x y ?_)
            rw [show π.steps.length - 1 - (π.steps.length - 1 - iR) = iR by omega]; exact hside iR false hsR hv

/-- Size preservation: `dagResProofToRectDAG` has exactly one node per refutation step. -/
theorem dagResProofToRectDAG_size {K : Nat} {X Y Out : Type} {G : CNF K} {S : X → Y → Out → Prop}
    (isA : Fin K → Bool) (fa : X → Fin K → Bool) (fb : Y → Fin K → Bool) (out : Clause K → Out)
    (hout : ∀ c ∈ G, ∀ x y, c.eval (splitAssign isA fa fb x y) = false → S x y (out c)) (π : DAGResProof G) :
    (dagResProofToRectDAG isA fa fb out hout π).size = π.size := by
  simp [RectDAG.size, dagResProofToRectDAG, DAGResProof.size]

private theorem rectDAGNodeDepth_unfold {X Y Out : Type} (nodes : List (RectDAGNode X Y Out)) (i : Nat) :
    rectDAGNodeDepth nodes i = if hi : i < nodes.length then (match nodes[i]'hi with
      | .leaf _ _ => 0 | .internal _ l r =>
          max (if i < l then rectDAGNodeDepth nodes l else 0) (if i < r then rectDAGNodeDepth nodes r else 0) + 1)
    else 0 := by rw [rectDAGNodeDepth]; split_ifs with hi <;> rfl

private theorem dagStepsDepths_take_getD {K : Nat} (steps : List (DAGResStep K)) (k idx : Nat)
    (hk : k ≤ steps.length) (hidx : idx < k) :
    (dagStepsDepths (steps.take k)).getD idx 0 = (dagStepsDepths steps).getD idx 0 := by
  have h1 := dagStepsDepths_getElem? (steps.take k) idx (by rw [List.length_take]; omega)
  have h2 := dagStepsDepths_getElem? steps idx (by omega)
  rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hidx), List.getElem_take] at h1
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, h1, h2]

/-- Depth preservation: the `RectDAG` depth of `dagResProofToRectDAG` equals the DAG depth of the refutation. -/
theorem dagResProofToRectDAG_depth {K : Nat} {X Y Out : Type} {G : CNF K} {S : X → Y → Out → Prop}
    (isA : Fin K → Bool) (fa : X → Fin K → Bool) (fb : Y → Fin K → Bool) (out : Clause K → Out)
    (hout : ∀ c ∈ G, ∀ x y, c.eval (splitAssign isA fa fb x y) = false → S x y (out c)) (π : DAGResProof G) :
    (dagResProofToRectDAG isA fa fb out hout π).depth = π.depth := by
  have hL : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  show rectDAGNodeDepth (π.steps.reverse.map (resStepNode isA fa fb out π.steps.length)) 0 =
    (dagStepsDepths π.steps).getLastD 0
  generalize hnodes : π.steps.reverse.map (resStepNode isA fa fb out π.steps.length) = nodes
  have hlen : nodes.length = π.steps.length := by rw [← hnodes, List.length_map, List.length_reverse]
  have hmain : ∀ k (hk : k < π.steps.length),
      rectDAGNodeDepth nodes (π.steps.length - 1 - k) = (dagStepsDepths π.steps).getD k 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      have hi : π.steps.length - 1 - k < nodes.length := by omega
      have hdk : (dagStepsDepths π.steps).getD k 0 =
          dagStepDepth (dagStepsDepths (π.steps.take k)) (π.steps[k]'hk) := by
        rw [List.getD_eq_getElem?_getD, dagStepsDepths_getElem? π.steps k hk]; rfl
      have hnode : nodes[π.steps.length - 1 - k]'hi = resStepNode isA fa fb out π.steps.length (π.steps[k]'hk) := by
        subst hnodes; rw [resNodes_get]; congr 1; congr 1; omega
      have hspec := dagResProof_step_spec π k hk
      rw [rectDAGNodeDepth_unfold nodes _]; simp only [hi, ↓reduceDIte]; rw [hnode, hdk]
      cases hs : π.steps[k]'hk with
      | axiomClause c => rfl
      | weaken idx c =>
          rw [hs] at hspec
          have hlt : π.steps.length - 1 - k < π.steps.length - 1 - idx := by have := hspec.1; omega
          dsimp only [resStepNode, dagStepDepth]
          rw [ite_eq_left hlt, ih idx hspec.1 (by omega), dagStepsDepths_take_getD π.steps k idx (by omega) hspec.1,
            Nat.max_self]
      | resolve v iL iR c =>
          rw [hs] at hspec
          have hltL : π.steps.length - 1 - k < π.steps.length - 1 - iL := by have := hspec.1; omega
          have hltR : π.steps.length - 1 - k < π.steps.length - 1 - iR := by have := hspec.2.1; omega
          dsimp only [resStepNode, dagStepDepth]
          rw [ite_eq_left hltL, ite_eq_left hltR, ih iL hspec.1 (by omega), ih iR hspec.2.1 (by omega),
            dagStepsDepths_take_getD π.steps k iL (by omega) hspec.1,
            dagStepsDepths_take_getD π.steps k iR (by omega) hspec.2.1]
  have h0 := hmain (π.steps.length - 1) (by omega)
  rw [show π.steps.length - 1 - (π.steps.length - 1) = 0 by omega] at h0
  rw [h0, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, dagStepsDepths_length, List.getD_eq_getElem?_getD]

/-- Alice's honest value of variable `i` of `composedIndCNF F t`: the pointer variable `x_{v,j}` is true iff
`x v = j` (Bob's variables read `false`). -/
def indAliceBit {N t : Nat} (x : XDom N t) (i : Fin (2 * (N * t))) : Bool :=
  if h : i.val < N * t then
    decide ((x ⟨i.val / t, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq h (Nat.mul_comm N t))⟩).val = i.val % t)
  else false

/-- Bob's honest value of variable `i` of `composedIndCNF F t`: the truth-table variable `y_{v,j}` is `y v j`
(Alice's variables read `false`). -/
def indBobBit {N t : Nat} (y : YDom N t) (i : Fin (2 * (N * t))) : Bool :=
  if h : N * t ≤ i.val ∧ 0 < t then
    y ⟨(i.val - N * t) / t, Nat.div_lt_of_lt_mul
        (Nat.lt_of_lt_of_eq (by have := i.isLt; omega : i.val - N * t < N * t) (Nat.mul_comm N t))⟩
      ⟨(i.val - N * t) % t, Nat.mod_lt _ h.2⟩
  else false

/-- The honest two-party assignment `Ind(x, y)` of `composedIndCNF F t`. -/
def indSplitAssign {N t : Nat} (x : XDom N t) (y : YDom N t) : Assignment (2 * (N * t)) :=
  splitAssign (fun i => decide (i.val < N * t)) indAliceBit indBobBit x y

private theorem indPair_facts {N t : Nat} (v : Fin N) (j : Fin t) :
    v.val * t + j.val < N * t ∧ (v.val * t + j.val) / t = v.val ∧ (v.val * t + j.val) % t = j.val := by
  have ht : 0 < t := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  refine ⟨?_, ?_, ?_⟩
  · calc v.val * t + j.val < v.val * t + t := Nat.add_lt_add_left j.isLt _
      _ = (v.val + 1) * t := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ N * t := Nat.mul_le_mul_right _ v.isLt
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ ht, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]

/-- Under `Ind(x, y)` the pointer variable `x_{v,j}` reads `x v = j`. -/
theorem indSplitAssign_indXVar {N t : Nat} (x : XDom N t) (y : YDom N t) (v : Fin N) (j : Fin t) :
    indSplitAssign x y (indXVar v j) = decide (x v = j) := by
  obtain ⟨hlt, hdiv, hmod⟩ := indPair_facts v j
  have hval : (indXVar v j : Fin (2 * (N * t))).val = v.val * t + j.val := rfl
  dsimp only [indSplitAssign, splitAssign, indAliceBit]
  simp only [hval, hlt, decide_true, ↓reduceIte, ↓reduceDIte, hdiv, hmod, Fin.eta, Fin.ext_iff]

/-- Under `Ind(x, y)` the truth-table variable `y_{v,j}` reads `y v j`. -/
theorem indSplitAssign_indYVar {N t : Nat} (x : XDom N t) (y : YDom N t) (v : Fin N) (j : Fin t) :
    indSplitAssign x y (indYVar v j) = y v j := by
  obtain ⟨hlt, hdiv, hmod⟩ := indPair_facts v j
  have ht : 0 < t := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hval : (indYVar v j : Fin (2 * (N * t))).val = N * t + (v.val * t + j.val) := rfl
  have hnlt : ¬ (N * t + (v.val * t + j.val) < N * t) := by omega
  have hsub : N * t + (v.val * t + j.val) - N * t = v.val * t + j.val := by omega
  dsimp only [indSplitAssign, splitAssign, indBobBit]
  simp only [hval, hnlt, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.le_add_right, ht, and_self, ↓reduceDIte,
    hsub, hdiv, hmod, Fin.eta]

/-- Clause of `F` recovered from a lifted clause of `composedIndCNF F t` (`[]` on the pointer-totality clauses). -/
def indClauseOrigin {N t : Nat} (F : CNF N) (ht : 0 < t) (c' : Clause (2 * (N * t))) : Clause N :=
  (F.find? fun c => (allXOn ht (clauseVarList c)).any fun β => decide (indLiftClause c β = c')).getD []

/-- Soundness of the honest assignment: any clause of `composedIndCNF F t` falsified by `Ind(x, y)` is a lifted
clause, and its origin is a clause of `F` falsified by `indAssign x y`. -/
theorem composedIndCNF_falsified {N t : Nat} (F : CNF N) (ht : 0 < t) :
    ∀ c' ∈ composedIndCNF F t ht, ∀ (x : XDom N t) (y : YDom N t), c'.eval (indSplitAssign x y) = false →
      liftedSearchCNF F t x y (indClauseOrigin F ht c') := by
  intro c' hc' x y hev
  have hlit : ∀ l ∈ c', (indSplitAssign x y l.var == l.sign) = false := fun l hl => by
    cases h : (indSplitAssign x y l.var == l.sign) with
    | false => rfl
    | true => rw [(Clause.eval_eq_true_iff c' _).mpr ⟨l, hl, h⟩] at hev; cases hev
  have hlift : ∃ c ∈ F, ∃ β ∈ allXOn ht (clauseVarList c), indLiftClause c β = c' := by
    rcases List.mem_append.mp hc' with h | h
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp h
      have h1 := hlit ⟨indXVar v (x v), true⟩ (List.mem_map.mpr ⟨x v, List.mem_finRange _, rfl⟩)
      rw [indSplitAssign_indXVar] at h1; simp at h1
    · obtain ⟨c, hc, hmem⟩ := List.mem_flatMap.mp h
      obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hmem
      exact ⟨c, hc, β, hβ, rfl⟩
  obtain ⟨c₀, hc₀, β₀, hβ₀, hl₀⟩ := hlift
  cases hf : F.find? (fun c => (allXOn ht (clauseVarList c)).any fun β => decide (indLiftClause c β = c')) with
  | none =>
      exact absurd (List.find?_eq_none.mp hf c₀ hc₀) (by
        simp only [List.any_eq_true, decide_eq_true_eq, not_exists, not_and, not_forall, Decidable.not_not]
        exact ⟨β₀, hβ₀, hl₀⟩)
  | some c =>
      have hcF : c ∈ F := List.mem_of_find?_eq_some hf
      obtain ⟨β, _, hβeq⟩ := List.any_eq_true.mp (List.find?_some
        (p := fun c => (allXOn ht (clauseVarList c)).any fun β => decide (indLiftClause c β = c')) hf)
      have hβeq' : indLiftClause c β = c' := of_decide_eq_true hβeq
      have hx : ∀ v ∈ clauseVarList c, x v = β v := fun v hv => by
        have h1 := hlit ⟨indXVar v (β v), false⟩ (hβeq' ▸ List.mem_append_left _ (List.mem_map.mpr ⟨v, hv, rfl⟩))
        rw [indSplitAssign_indXVar] at h1; simpa using h1
      refine ⟨by dsimp only [indClauseOrigin]; rw [hf]; exact hcF, ?_⟩
      dsimp only [indClauseOrigin]; rw [hf]
      show c.eval (indAssign x y) = false
      cases he : c.eval (indAssign x y) with
      | false => rfl
      | true =>
          obtain ⟨l, hl, hle⟩ := (Clause.eval_eq_true_iff _ _).mp he
          have h1 := hlit ⟨indYVar l.var (β l.var), l.sign⟩
            (hβeq' ▸ List.mem_append_right _ (List.mem_map.mpr ⟨l, hl, rfl⟩))
          rw [indSplitAssign_indYVar, ← hx l.var (mem_clauseVarList_of_mem hl)] at h1
          rw [show l.eval (indAssign x y) = (y l.var (x l.var) == l.sign) from rfl, h1] at hle; cases hle

/-- **Refutations of the composed formula are Rectangle-DAGs for the lifted search problem (`Theorem 2` pipeline).**
Every `π : DAGResProof (composedIndCNF F t ht)` yields a `RectDAG` solving `liftedSearchCNF F t` with exactly
`π.size` nodes and depth `π.depth`. -/
theorem composedIndCNF_to_rectDAG {N t : Nat} {F : CNF N} (ht : 0 < t) (π : DAGResProof (composedIndCNF F t ht)) :
    ∃ D : RectDAG (XDom N t) (YDom N t) (Clause N) (liftedSearchCNF F t), D.size = π.size ∧ D.depth = π.depth :=
  ⟨dagResProofToRectDAG _ indAliceBit indBobBit (indClauseOrigin F ht) (composedIndCNF_falsified F ht) π,
    dagResProofToRectDAG_size _ _ _ _ _ π, dagResProofToRectDAG_depth _ _ _ _ _ π⟩

/-! ## Section 2: `Theorems 1–4` — Supercritical Size–Depth Tradeoffs (`[GMRS25-E1..E4]`) -/

/-- Quasipolynomial size bound `n^{O(log n)}` of the `Theorem 3` refutation of `brCNF n`. -/
def brRefSizeBound (n : Nat) : Nat :=
  (4 * (Nat.clog 2 n + 7) + 25) * ((36 * n ^ 4 + 2) ^ (Nat.clog 2 n + 3) * (900 * n ^ 2) + 6000 * n ^ 3 + 64)

/-- `[GMRS25-E2]` Every admissible parameter regime has `1 ≤ p.n`. -/
theorem adversaryParams_one_le_n (p : AdversaryParams) : 1 ≤ p.n := by
  have h := Nat.le_trans (Nat.le_max_right _ _) p.hn_big
  rcases Nat.eq_zero_or_pos p.n with h0 | hpos
  · rw [h0, Nat.zero_div] at h; omega
  · exact hpos

/-- `brCNF n` has at least one variable for `n ≥ 1`. -/
theorem brNumVars_pos {n : Nat} (hn : 1 ≤ n) : 1 ≤ brNumVars n :=
  Nat.le_trans (Nat.mul_pos hn (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))) (Nat.le_add_right _ _)

/-- **`Theorems 3 & 4` (`GMRS25`, `[GMRS25-E1..E3]`): width upper bound vs. width–depth lower bound for `Br_n`.**
In every regime `p : AdversaryParams`, `brCNF p.n` has a refutation of width `≤ 2 ⌈log₂ n⌉ + 19` and size
`≤ brRefSizeBound p.n = n^{O(log n)}` (`Theorem 3`), while every refutation `π` with `4 * π.width + 4 ≤ p.w` has
depth `> p.d ^ p.l0 / 5`, and no Prover of memory `p.w` wins the bracket game in `p.d ^ p.l0` rounds
(`Theorem 4`). -/
theorem gmrs25_theorem3_theorem4 (p : AdversaryParams) :
    (∃ π : DAGResProof (brCNF p.n), π.width ≤ 2 * Nat.clog 2 p.n + 19 ∧ π.size ≤ brRefSizeBound p.n) ∧
    (∀ π : DAGResProof (brCNF p.n), 4 * π.width + 4 ≤ p.w → p.d ^ p.l0 < 5 * π.depth) ∧
    (∀ P : BracketProver p.n, ¬ ProverForcesWin p.n p.w (p.d ^ p.l0) P (emptyPartial p.n)) :=
  ⟨brCNF_width_upper_bound p.n (adversaryParams_one_le_n p), (brCNF_depth_lower_bound p).2,
    (brCNF_depth_lower_bound p).1⟩

/-- **Lifted depth lower bound (`Theorem 4` + `[GMRS25-E4]` lifting).** If `12 * d + 4 ≤ p.w`, every `RectDAG` solving
`liftedSearchCNF (brCNF p.n) (M ^ 5)` with `4 * D.size ≤ M ^ d` has `p.d ^ p.l0 < 5 * ((2 * d + 2) * (D.depth + 2))`. -/
theorem brCNF_rectDAG_depth_lower_bound (p : AdversaryParams) {d M : Nat} (hd1 : 1 ≤ d)
    (hdN : d ≤ brNumVars p.n) (hM : 512 * brNumVars p.n ≤ M) (hw : 12 * d + 4 ≤ p.w)
    (D : RectDAG (XDom (brNumVars p.n) (M ^ 5)) (YDom (brNumVars p.n) (M ^ 5)) (Clause (brNumVars p.n))
      (liftedSearchCNF (brCNF p.n) (M ^ 5))) (hsz : 4 * D.size ≤ M ^ d) :
    p.d ^ p.l0 < 5 * ((2 * d + 2) * (D.depth + 2)) := by
  obtain ⟨π, hπw, hπd⟩ := ggks_rectDAG_width_and_depth_simulation (by omega) hd1 hdN hM D hsz
  exact Nat.lt_of_lt_of_le ((brCNF_depth_lower_bound p).2 π (by omega)) (Nat.mul_le_mul_left 5 hπd)

/-- **Monotone circuits as Rectangle-DAGs for the lifted search problem (`Theorem 1` pipeline).** Every well-formed
monotone circuit accepting all `aliceEnc F m x` and rejecting all `bobEnc F m y` yields a `RectDAG` solving
`liftedSearchCNF F m` of size `≤ 3 * C.size + 1` and depth `≤ C.depth + 1` (`[GMRS25-E4]`). -/
theorem monotoneCircuit_sep_to_liftedSearch_rectDAG {N m : Nat} {F : CNF N} (hpos : 0 < liftedInputLen F m)
    (C : MonotoneCircuit (liftedInputLen F m)) (hWF : C.WellFormed)
    (hA : ∀ x : XDom N m, C.eval (aliceEnc F m x) = true) (hB : ∀ y : YDom N m, C.eval (bobEnc F m y) = false) :
    ∃ D : RectDAG (XDom N m) (YDom N m) (Clause N) (liftedSearchCNF F m),
      D.size ≤ 3 * C.size + 1 ∧ D.depth ≤ C.depth + 1 := by
  obtain ⟨D0, hs, hd⟩ : ∃ D0 : RectDAG { x : Assignment (liftedInputLen F m) // C.eval x = true }
      { y : Assignment (liftedInputLen F m) // (!C.eval y) = true } (Fin (liftedInputLen F m))
      (monoSepRel C.eval fun u => !C.eval u), D0.size ≤ 3 * C.size + 1 ∧ D0.depth ≤ C.depth + 1 :=
    ⟨monotoneCircuit_to_rectDAG_sep hpos _ _ C hWF (fun _ h => h) (fun y hy => by simpa using hy),
      (monotoneCircuit_to_rectDAG_sep_bounds hpos _ _ C hWF _ _).2,
      monotoneCircuit_to_rectDAG_sep_depth hpos _ _ C hWF _ _⟩
  refine ⟨D0.mapRelation (fun x => ⟨aliceEnc F m x, hA x⟩) (fun y => ⟨bobEnc F m y, by simp [hB y]⟩)
    (fun q => getElem F (getLiftedCoord F m q).1.val (getLiftedCoord F m q).1.isLt)
    (fun x y q hq => mKW_liftedMonotoneFn_to_liftedSearchCNF x y q hq.1 hq.2), ?_, ?_⟩
  · rw [RectDAG.mapRelation_size]; exact hs
  · rw [RectDAG.mapRelation_depth]; exact hd

/-- **`Theorem 2` (`GMRS25`, main result for proofs).** For the composed formula
`F := composedIndCNF (brCNF p.n) (M ^ 5)` (`Br_n ∘ Ind`, `poly(n)` variables and clauses for `M = poly(n)`):
(i') `F` has a Resolution refutation of size `≤ brRefSizeBound n * (m ^ (2 ⌈log₂ n⌉ + 19) * (2 m + 2)) + 1`, i.e.
`n^{O(log n)}` (`Theorem 3` + `Claim 20`, `m := M ^ 5`); (ii') every refutation `π` of `F` of size `≤ M ^ d / 4` (with
`12 * d + 4 ≤ p.w`) has depth `> p.d ^ p.l0 / (5 * (2 * d + 2)) - 2`. -/
theorem gmrs25_theorem2 (p : AdversaryParams) {d M : Nat} (hd1 : 1 ≤ d) (hdN : d ≤ brNumVars p.n)
    (hM : 512 * brNumVars p.n ≤ M) (hw : 12 * d + 4 ≤ p.w) (hM5 : 0 < M ^ 5) :
    (∃ π : DAGResProof (composedIndCNF (brCNF p.n) (M ^ 5) hM5),
      π.size ≤ brRefSizeBound p.n * ((M ^ 5) ^ (2 * Nat.clog 2 p.n + 19) * (2 * M ^ 5 + 2)) + 1) ∧
    (∀ π : DAGResProof (composedIndCNF (brCNF p.n) (M ^ 5) hM5), 4 * π.size ≤ M ^ d →
      p.d ^ p.l0 < 5 * ((2 * d + 2) * (π.depth + 2))) := by
  refine ⟨?_, fun π hsz => ?_⟩
  · obtain ⟨π₀, hw₀, hs₀⟩ := brCNF_width_upper_bound p.n (adversaryParams_one_le_n p)
    obtain ⟨π, hπ⟩ := resProof_to_composedIndCNF hM5 π₀
    exact ⟨π, Nat.le_trans hπ (Nat.succ_le_succ (Nat.mul_le_mul hs₀
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hM5 hw₀))))⟩
  · obtain ⟨D, hDs, hDd⟩ := composedIndCNF_to_rectDAG hM5 π
    have h := brCNF_rectDAG_depth_lower_bound p hd1 hdN hM hw D (by rw [hDs]; exact hsz)
    rwa [hDd] at h

/-- **`Theorem 1` (`GMRS25`, main result for circuits).** There is a monotone function `f := C₀.eval` on the
`liftedInputLen (brCNF p.n) (M ^ 5) = poly(n)` lifted inputs such that: (i) `f` is computed by the well-formed monotone
circuit `C₀ = resProofToMonotoneCircuit …` of size `≤ 2 * brRefSizeBound n * m ^ (2 ⌈log₂ n⌉ + 20) = n^{O(log n)}`
(`m := M ^ 5`); (ii) every well-formed monotone circuit `C` computing `f` with `4 * (3 * C.size + 1) ≤ M ^ d` (and
`12 * d + 4 ≤ p.w`) has depth `> p.d ^ p.l0 / (5 * (2 * d + 2)) - 3`. -/
theorem gmrs25_theorem1 (p : AdversaryParams) {d M : Nat} (hd1 : 1 ≤ d) (hdN : d ≤ brNumVars p.n)
    (hM : 512 * brNumVars p.n ≤ M) (hw : 12 * d + 4 ≤ p.w) :
    ∃ C₀ : MonotoneCircuit (liftedInputLen (brCNF p.n) (M ^ 5)), C₀.WellFormed ∧
      C₀.size ≤ 2 * brRefSizeBound p.n * (M ^ 5) ^ (2 * Nat.clog 2 p.n + 20) ∧
      (∀ u v : Assignment (liftedInputLen (brCNF p.n) (M ^ 5)), (∀ q, u q = true → v q = true) →
        C₀.eval u = true → C₀.eval v = true) ∧
      ∀ C : MonotoneCircuit (liftedInputLen (brCNF p.n) (M ^ 5)), C.WellFormed →
        (∀ u, C.eval u = C₀.eval u) → 4 * (3 * C.size + 1) ≤ M ^ d →
        p.d ^ p.l0 < 5 * ((2 * d + 2) * (C.depth + 3)) := by
  have hM1 : 1 ≤ M ^ 5 := Nat.pow_pos (by omega)
  obtain ⟨π₀, hw₀, hs₀⟩ := brCNF_width_upper_bound p.n (adversaryParams_one_le_n p)
  obtain ⟨hWF, hsize, hA, hB⟩ := resProofToMonotoneCircuit_spec hM1 π₀
  refine ⟨resProofToMonotoneCircuit hM1 π₀, hWF, Nat.le_trans hsize (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hs₀)
    (Nat.pow_le_pow_right hM1 (by omega))), fun u v huv => MonotoneCircuit.eval_monotone _ huv,
    fun C hCWF hcomp hsz => ?_⟩
  obtain ⟨D, hDs, hDd⟩ := monotoneCircuit_sep_to_liftedSearch_rectDAG
    (liftedInputLen_pos (dagRes_sound π₀) hM1) C hCWF (fun x => by rw [hcomp]; exact hA x)
    (fun y => by rw [hcomp]; exact hB y)
  exact Nat.lt_of_lt_of_le (brCNF_rectDAG_depth_lower_bound p hd1 hdN hM hw D (by omega))
    (Nat.mul_le_mul_left 5 (Nat.mul_le_mul_left _ (by omega)))

/-- `[GMRS25-E2]` Explicit finite lifting regime `w = 16 = 12 * 1 + 4`, `d = 100`, `ℓ₀ = 4`,
`n = 2726767362048000 = 4 * A₄ * 64 ^ 4` (with cover bound `A₄ = 40632000`). -/
def gmrs25LiftParams : AdversaryParams :=
  { w := 16, d := 100, l0 := 4, n := 2726767362048000, hw := by decide, hd := by decide,
    hl0 := by decide, hl0_dw := by decide, hn_big := by decide }

/-- **Finite instance of `Theorems 1 & 2` (the lifting regime is inhabited).** In the regime `gmrs25LiftParams`
(`n = 2726767362048000`, lifting parameter `d = 1`), for every `M ≥ 512 * brNumVars n`: every refutation of
`composedIndCNF (brCNF n) (M ^ 5)` with `4 * π.size ≤ M` has depth `≥ 4999999`, and every well-formed monotone circuit
computing `f = C₀.eval` with `4 * (3 * C.size + 1) ≤ M` has depth `≥ 4999998`. This certifies that the hypotheses of
`gmrs25_theorem1` and `gmrs25_theorem2` are jointly satisfiable; it does not assert that refutations or circuits within
the size budget `M / 4` of this `d = 1` instance exist. -/
theorem gmrs25_explicit_tradeoff_instance {M : Nat} (hM : 512 * brNumVars gmrs25LiftParams.n ≤ M)
    (hM5 : 0 < M ^ 5) :
    (∀ π : DAGResProof (composedIndCNF (brCNF gmrs25LiftParams.n) (M ^ 5) hM5), 4 * π.size ≤ M →
      4999999 ≤ π.depth) ∧
    (∃ C₀ : MonotoneCircuit (liftedInputLen (brCNF gmrs25LiftParams.n) (M ^ 5)), C₀.WellFormed ∧
      ∀ C : MonotoneCircuit (liftedInputLen (brCNF gmrs25LiftParams.n) (M ^ 5)), C.WellFormed →
        (∀ u, C.eval u = C₀.eval u) → 4 * (3 * C.size + 1) ≤ M → 4999998 ≤ C.depth) := by
  have hN := brNumVars_pos (adversaryParams_one_le_n gmrs25LiftParams)
  have hpow : gmrs25LiftParams.d ^ gmrs25LiftParams.l0 = 100000000 := by decide
  have hw : 12 * 1 + 4 ≤ gmrs25LiftParams.w := by decide
  refine ⟨fun π hsz => ?_, ?_⟩
  · have h := (gmrs25_theorem2 gmrs25LiftParams (d := 1) (Nat.le_refl 1) hN hM hw hM5).2 π
      (by rw [Nat.pow_one]; exact hsz)
    rw [hpow] at h; omega
  · obtain ⟨C₀, hWF, _, _, hlb⟩ := gmrs25_theorem1 gmrs25LiftParams (d := 1) (M := M) (Nat.le_refl 1) hN hM hw
    refine ⟨C₀, hWF, fun C hCWF hcomp hsz => ?_⟩
    have h := hlb C hCWF hcomp (by rw [Nat.pow_one]; exact hsz)
    rw [hpow] at h; omega

/-! ## Section 3: Clocked `Type 0` Builders, Four Barriers, & `Peano`-Isolated Capstone -/

section Type0AndBarriers

open PNP.HeytingRefutationLattice (Word fstWord sndWord)
open PNP.HeytingFPBinaryBridge
open PNP.ACDM18UniformBMWordArithCore (bmDecidableInP_of_corePolyTimeFn)

/-- Clocked `Type 0` monotone OR-gate evaluator `[w.any id]`: the value of a clause (or `MonoGate.or` fan-in)
whose literal values are the bits of `w`. -/
def gmrs25MonoOrW (w : Word) : Word :=
  [w.any id]

/-- Clocked `Type 0` monotone AND-gate evaluator `[w.all id]`: the value of a CNF (or `MonoGate.and` fan-in)
whose clause values are the bits of `w`. -/
def gmrs25MonoAndW (w : Word) : Word :=
  [w.all id]

private theorem core_headBitD : CorePolyTimeFn (fun p : Word => [((fstWord p).headD false)]) :=
  (core_eq (core_comp core_headBit core_fst) (core_const [true])).of_eq fun p => by
    cases fstWord p with | nil => rfl | cons b _ => cases b <;> rfl

/-- Exact `CorePolyTimeFn`, `BMPolyTimeFn`, and `BMDecidableInP` witness for `gmrs25MonoOrW`. -/
theorem gmrs25MonoOrW_inBM :
    CorePolyTimeFn gmrs25MonoOrW ∧ BMPolyTimeFn gmrs25MonoOrW ∧ BMDecidableInP (fun w => w.any id) := by
  let stepFn : Bool → Word → Word → Word := fun bit acc _ => if acc == [true] then [true] else [bit]
  have hstep : CorePolyTimeFn (fun p =>
      stepFn ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_eq (core_fst_of core_snd) (core_const [true])) (core_const [true]) core_headBitD).of_eq
      fun _ => rfl
  have hcore : CorePolyTimeFn gmrs25MonoOrW := by
    refine (core_loopBits_bounded core_id (core_const [false]) hstep
      (fun _ acc => acc = [true] ∨ acc = [false]) 1 0 (fun _ => Or.inr rfl)
      (fun u bit acc h => ⟨by rcases h with rfl | rfl <;> simp,
        by rcases h with rfl | rfl <;> cases bit <;> simp [stepFn]⟩)).of_eq fun w => ?_
    dsimp only [gmrs25MonoOrW]
    have hgen : ∀ b : Bool, w.foldl (fun a c => stepFn c a w) [b] = [b || w.any id] := by
      intro b; induction w generalizing b with
      | nil => simp
      | cons c cs ih =>
          cases b <;> cases c <;> (simp only [List.foldl_cons, stepFn]; exact ih _)
    exact hgen false
  exact ⟨hcore, (corePolyTimeFn_iff_bmPolyTimeFn _).mp hcore, bmDecidableInP_of_corePolyTimeFn hcore⟩

/-- Exact `CorePolyTimeFn`, `BMPolyTimeFn`, and `BMDecidableInP` witness for `gmrs25MonoAndW`. -/
theorem gmrs25MonoAndW_inBM :
    CorePolyTimeFn gmrs25MonoAndW ∧ BMPolyTimeFn gmrs25MonoAndW ∧ BMDecidableInP (fun w => w.all id) := by
  let stepFn : Bool → Word → Word → Word := fun bit acc _ => if acc == [true] then [bit] else [false]
  have hstep : CorePolyTimeFn (fun p =>
      stepFn ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_eq (core_fst_of core_snd) (core_const [true])) core_headBitD (core_const [false])).of_eq
      fun _ => rfl
  have hcore : CorePolyTimeFn gmrs25MonoAndW := by
    refine (core_loopBits_bounded core_id (core_const [true]) hstep
      (fun _ acc => acc = [true] ∨ acc = [false]) 1 0 (fun _ => Or.inl rfl)
      (fun u bit acc h => ⟨by rcases h with rfl | rfl <;> simp,
        by rcases h with rfl | rfl <;> cases bit <;> simp [stepFn]⟩)).of_eq fun w => ?_
    dsimp only [gmrs25MonoAndW]
    have hgen : ∀ b : Bool, w.foldl (fun a c => stepFn c a w) [b] = [b && w.all id] := by
      intro b; induction w generalizing b with
      | nil => simp
      | cons c cs ih =>
          cases b <;> cases c <;> (simp only [List.foldl_cons, stepFn]; exact ih _)
    exact hgen true
  exact ⟨hcore, (corePolyTimeFn_iff_bmPolyTimeFn _).mp hcore, bmDecidableInP_of_corePolyTimeFn hcore⟩

/-- **Peano-free four-barrier & `Type 0` fence for `GMRS25`.** Unconditionally (no arithmetic-consistency hypothesis):
constructive separations, relativization, algebrization, Pich's bounded-arithmetic witnessing contrast
(`V⁰ ⊊ VTC⁰`), the clocked `Type 0` monotone-gate builders, and `CorePolyTimeFn ↔ BMPolyTimeFn`. -/
theorem gmrs25_four_barriers_and_type0_peano_free :
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    (∃ p₁ p₂ : PNP.BinaryMachine.Program,
      (∀ (x : Word) (m T : Nat) (w : Word), w.length = m →
        PNP.BinaryMachine.evaluate p₁ (x ++ w) T = PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
      (∀ (x : Word) (m T : Nat),
        PNP.SATCertificate.compileTableauWord p₁ x m T ≠
          PNP.SATCertificate.compileTableauWord p₂ x m T)) ∧
    (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
        (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
      ¬ PNP.OracleComplexityClasses.InPA
        (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
        (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle)) ∧
    (Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
      IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm])) ∧
    (BMDecidableInP (fun w => w.any id) ∧ BMDecidableInP (fun w => w.all id)) ∧
    (∀ f : Word → Word, CorePolyTimeFn f ↔ BMPolyTimeFn f) := by
  have h1 := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have h3 := PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis
  have hpich := PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast
  have hhey := PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis
  exact ⟨h1.2.1, h3.2.1.2.2, h3.2.2.2.2.2, ⟨hpich.1.2.2.2.1, hpich.1.2.2.2.2.2⟩,
    ⟨gmrs25MonoOrW_inBM.2.2, gmrs25MonoAndW_inBM.2.2⟩, hhey.1⟩

/-- Bundled `GMRS25` atlas: `Theorems 1–4`, the lifting and compiler pipeline, the inhabited finite regime, the
clocked `Type 0` builders, and the unconditional Peano-free barrier fence (`Prop`-bundled). -/
structure GMRS25SupercriticalPackage : Prop where
  -- `Theorems 3 & 4`: width upper bound vs. width–depth lower bound for the bracket formulas.
  theorem3_theorem4 : ∀ p : AdversaryParams,
    (∃ π : DAGResProof (brCNF p.n), π.width ≤ 2 * Nat.clog 2 p.n + 19 ∧ π.size ≤ brRefSizeBound p.n) ∧
    (∀ π : DAGResProof (brCNF p.n), 4 * π.width + 4 ≤ p.w → p.d ^ p.l0 < 5 * π.depth)
  -- `Theorem 2`: supercritical size–depth tradeoff for Resolution on `Br_n ∘ Ind`.
  theorem2 : ∀ (p : AdversaryParams) {d M : Nat}, 1 ≤ d → d ≤ brNumVars p.n → 512 * brNumVars p.n ≤ M →
    12 * d + 4 ≤ p.w → ∀ hM5 : 0 < M ^ 5,
    (∃ π : DAGResProof (composedIndCNF (brCNF p.n) (M ^ 5) hM5),
      π.size ≤ brRefSizeBound p.n * ((M ^ 5) ^ (2 * Nat.clog 2 p.n + 19) * (2 * M ^ 5 + 2)) + 1) ∧
    (∀ π : DAGResProof (composedIndCNF (brCNF p.n) (M ^ 5) hM5), 4 * π.size ≤ M ^ d →
      p.d ^ p.l0 < 5 * ((2 * d + 2) * (π.depth + 2)))
  -- `Theorem 1`: supercritical size–depth tradeoff for monotone circuits computing `f = C₀.eval`.
  theorem1 : ∀ (p : AdversaryParams) {d M : Nat}, 1 ≤ d → d ≤ brNumVars p.n → 512 * brNumVars p.n ≤ M →
    12 * d + 4 ≤ p.w →
    ∃ C₀ : MonotoneCircuit (liftedInputLen (brCNF p.n) (M ^ 5)), C₀.WellFormed ∧
      C₀.size ≤ 2 * brRefSizeBound p.n * (M ^ 5) ^ (2 * Nat.clog 2 p.n + 20) ∧
      ∀ C : MonotoneCircuit (liftedInputLen (brCNF p.n) (M ^ 5)), C.WellFormed →
        (∀ u, C.eval u = C₀.eval u) → 4 * (3 * C.size + 1) ≤ M ^ d →
        p.d ^ p.l0 < 5 * ((2 * d + 2) * (C.depth + 3))
  -- Depth-preserving GGKS lifting (`[GMRS25-E4]`).
  depth_lifting : ∀ {N d M : Nat} {F : CNF N}, 1 ≤ N → 1 ≤ d → d ≤ N → 512 * N ≤ M →
    ∀ D : RectDAG (XDom N (M ^ 5)) (YDom N (M ^ 5)) (Clause N) (liftedSearchCNF F (M ^ 5)),
      4 * D.size ≤ M ^ d → ∃ π : DAGResProof F, π.width ≤ 3 * d ∧ π.depth ≤ (2 * d + 2) * (D.depth + 2)
  -- Inhabited finite regime (`[GMRS25-E2]`, `gmrs25LiftParams`): any refutation of `brCNF gmrs25LiftParams.n` of
  -- width `≤ 3` would have `10 ^ 8 < 5 * π.depth` (an instance of the hypotheses, not an existence claim).
  finite_instance : ∀ π : DAGResProof (brCNF gmrs25LiftParams.n), π.width ≤ 3 → 100000000 < 5 * π.depth
  -- Clocked `Type 0` monotone-gate builders and the Peano-free barrier fence.
  type0_and_barriers :
    BMDecidableInP (fun w => w.any id) ∧ BMDecidableInP (fun w => w.all id) ∧
    Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
      [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
    IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
      [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm])

/-- **Peano-free master theorem (`gmrs25_supercritical_tradeoffs_peano_free_atlas`).** The full `GMRS25` package,
verified without `FFL.Entailment.Consistent Peano`. -/
theorem gmrs25_supercritical_tradeoffs_peano_free_atlas : GMRS25SupercriticalPackage where
  theorem3_theorem4 p := ⟨(gmrs25_theorem3_theorem4 p).1, (gmrs25_theorem3_theorem4 p).2.1⟩
  theorem2 p _ _ hd1 hdN hM hw hM5 := gmrs25_theorem2 p hd1 hdN hM hw hM5
  theorem1 p _ _ hd1 hdN hM hw :=
    let ⟨C₀, hWF, hsz, _, hlb⟩ := gmrs25_theorem1 p hd1 hdN hM hw
    ⟨C₀, hWF, hsz, hlb⟩
  depth_lifting hN hd1 hdN hM D hsz := ggks_rectDAG_width_and_depth_simulation hN hd1 hdN hM D hsz
  finite_instance π hπ := by
    have h := (brCNF_depth_lower_bound gmrs25LiftParams).2 π
      (Nat.le_trans (by omega : 4 * π.width + 4 ≤ 16) (by decide))
    rwa [show gmrs25LiftParams.d ^ gmrs25LiftParams.l0 = 100000000 by decide] at h
  type0_and_barriers :=
    ⟨gmrs25MonoOrW_inBM.2.2, gmrs25MonoAndW_inBM.2.2,
     gmrs25_four_barriers_and_type0_peano_free.2.2.2.1.1,
     gmrs25_four_barriers_and_type0_peano_free.2.2.2.1.2⟩

/-- **Isolated `Peano`-consistent grand capstone (`gmrs25_supercritical_tradeoffs_grand_capstone`).** Combines
`gmrs25_supercritical_tradeoffs_peano_free_atlas` with the repository-wide
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` four-barrier synthesis
(`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`); the consistency hypothesis is used only for
the conjuncts imported from that synthesis. -/
theorem gmrs25_supercritical_tradeoffs_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    GMRS25SupercriticalPackage ∧
    (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
           PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
           PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    (∀ (p : PNP.BinaryMachine.Program) (x : Word) (m T : Nat),
      20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
        (PNP.SATCertificate.compileTableauFormula p x m T)).card) ∧
    (∀ {B S D_bound T_fast : Nat → Nat},
      PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False) := by
  obtain ⟨⟨⟨_, _, _, _, _, _, hpeano⟩, _⟩, ⟨hnat, _⟩, ⟨hquart, _, _⟩, ⟨hwill, _⟩⟩ :=
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨gmrs25_supercritical_tradeoffs_peano_free_atlas, hpeano, hnat,
    fun p x m T => (hquart p x m T).1, hwill⟩

end Type0AndBarriers

end PNP.MonotoneSupercriticalTradeoffsAtlas
