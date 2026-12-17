/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Nat.Log
import PNP.SaptharishiT18UPTFoundationsCore

/-!
# `UPT ⊗`-Depth Reduction (`Lemma 3.2`) and Shuffling (`Theorem 1.4`)

This module formalizes Section 3 (`O(log d)` shuffling depth reduction) of Ramprasad Saptharishi
and Anamay Tengse, *"Quasipolynomial Hitting Sets for Circuits with Restricted Parse Trees"*
(*FSTTCS 2018*, LIPIcs Vol. 122, pp. 6:1–6:19, `doi:10.4230/LIPIcs.FSTTCS.2018.6`; full
version `arXiv:1709.03068v2`):

1. **`UPT ⊗`-Circuits and Shuffling Elimination (`Lemma 3.6`):**
   - Defines `OtimesShape`, `OtimesGate`, `UPTOtimesCircuit`, and `TypedOtimesUPT`.
   - Proves `lemma36_otimes_to_shuffling`: replacing every `×_p` gate in a canonical
     `UPT ⊗`-circuit of shape `S` by a standard `×` gate yields a canonical `UPT` circuit
     computing `Δ_σ(f)` for the permutation `σ = S.shapePerm`.
2. **Strict Heavy-Child Splitting & Self-Contained `OtimesFrag` Combinators:**
   - Defines `findNodeSplit` (`2 * d_m > d_u`, `2 * d_L ≤ d_u`, `2 * d_R ≤ d_u`) and
     `findQuotSplit` (`2 * d_m > d_u + d_v`, `2 * d_c ≤ d_u + d_v`) for degree-halving frontier
     selection without leaf-collapse edge cases.
   - Builds modular `OtimesFrag` circuit combinators (`mkLeafFrag`, `prependSumFrag`, `mkMulFrag`)
     with disjoint position-tag namespaces, bounded `≤ w` sum fan-in, and exact `≤ w^3`
     preimage-width preservation (`Observation 3.8`).
3. **Depth Reduction (`Lemma 3.2`) and Shuffling (`Theorem 1.4`):**
   - Proves `lemma32_depth_red_to_otimes` with coupled bounds `mulDepth ≤ 4 * Nat.log 2 d`,
     `depth ≤ 5 * Nat.log 2 d + 1` (hence `≤ 6 * Nat.log 2 d + 1`), `size ≤ 5 * d * w^3`, and
     preimage-width `≤ w^3`.
   - Composes `lemma27_canonical_wlog`, `lemma32_depth_red_to_otimes`, and
     `lemma36_otimes_to_shuffling` into `theorem14_upt_depth_reduction` (`Theorem 1.4`).
-/

set_option autoImplicit false

namespace PNP.SaptharishiT18UPTDepthReductionCore

open scoped BigOperators
open PNP.Nisan91NonCommABPCore
open PNP.SaptharishiT18UPTFoundationsCore

/-! ## Section 1: `UPT ⊗`-Circuits and Shuffling Elimination (`Lemma 3.6`) -/

/-- Parse-tree shape for `UPT ⊗`-circuits, tagging each multiplication node with `p`. -/
inductive OtimesShape : Type where
  -- Leaf computing a single degree-`1` variable.
  | leaf : OtimesShape
  -- Addition layer preserving the child subtree degree.
  | sum (child : OtimesShape) : OtimesShape
  -- `×_p`-product node combining `left` and `right` at offset `p`.
  | mul (p : Nat) (left right : OtimesShape) : OtimesShape
  deriving DecidableEq, Repr

/-- Erase `×_p` offsets to obtain the underlying `ParseShape`. -/
def OtimesShape.toParseShape : OtimesShape → ParseShape
  | .leaf => .leaf
  | .sum c => .sum c.toParseShape
  | .mul _ l r => .mul l.toParseShape r.toParseShape

/-- Leaf count (homogeneous degree) of an `OtimesShape`. -/
def OtimesShape.leafCount : OtimesShape → Nat
  | .leaf => 1
  | .sum c => c.leafCount
  | .mul _ l r => l.leafCount + r.leafCount

/-- Every `OtimesShape` has at least one leaf (`1 ≤ S.leafCount`). -/
theorem OtimesShape.leafCount_pos : ∀ S : OtimesShape, 1 ≤ S.leafCount
  | .leaf => le_rfl
  | .sum c => c.leafCount_pos
  | .mul _ l _ => Nat.le_add_right_of_le l.leafCount_pos

/-- `toParseShape` preserves `leafCount`. -/
@[simp]
theorem OtimesShape.leafCount_toParseShape : ∀ S : OtimesShape,
    S.toParseShape.leafCount = S.leafCount
  | .leaf => rfl
  | .sum c => c.leafCount_toParseShape
  | .mul _ l r => by
      simp [OtimesShape.toParseShape, OtimesShape.leafCount, ParseShape.leafCount,
        l.leafCount_toParseShape, r.leafCount_toParseShape]

/-- Total number of nodes in a `ParseShape`. -/
def parseShapeNumNodes : ParseShape → Nat
  | .leaf => 1
  | .sum c => 1 + parseShapeNumNodes c
  | .mul l r => 1 + parseShapeNumNodes l + parseShapeNumNodes r

/-- Total number of nodes in an `OtimesShape`. -/
def OtimesShape.numNodes : OtimesShape → Nat
  | .leaf => 1
  | .sum c => 1 + c.numNodes
  | .mul _ l r => 1 + l.numNodes + r.numNodes

/-- `toParseShape` preserves `numNodes`. -/
@[simp]
theorem OtimesShape.numNodes_toParseShape : ∀ S : OtimesShape,
    parseShapeNumNodes S.toParseShape = S.numNodes
  | .leaf => rfl
  | .sum c => by simp [OtimesShape.toParseShape, parseShapeNumNodes, OtimesShape.numNodes,
      c.numNodes_toParseShape]
  | .mul _ l r => by simp [OtimesShape.toParseShape, parseShapeNumNodes, OtimesShape.numNodes,
      l.numNodes_toParseShape, r.numNodes_toParseShape]

/-- Well-formedness of `OtimesShape`: every `mul p l r` satisfies `p ≤ r.leafCount`. -/
def OtimesShape.WF : OtimesShape → Prop
  | .leaf => True
  | .sum c => c.WF
  | .mul p l r => p ≤ r.leafCount ∧ l.WF ∧ r.WF

/-- Multiplicative depth (maximum number of `mul` nodes on a root-to-leaf path). -/
def OtimesShape.mulDepth : OtimesShape → Nat
  | .leaf => 0
  | .sum c => c.mulDepth
  | .mul _ l r => max l.mulDepth r.mulDepth + 1

/-- Total depth of an `OtimesShape`. -/
def OtimesShape.depth : OtimesShape → Nat
  | .leaf => 0
  | .sum c => c.depth + 1
  | .mul _ l r => max l.depth r.depth + 1

/-- Subtree of an `OtimesShape` at position `pos`. -/
def OtimesShape.subtree? : OtimesShape → TreePos → Option OtimesShape
  | S, [] => some S
  | .sum c, .sumChild :: rest => c.subtree? rest
  | .mul _ l _, .mulLeft :: rest => l.subtree? rest
  | .mul _ _ r, .mulRight :: rest => r.subtree? rest
  | _, _ => none

/-- `toParseShape` commutes with `subtree?`. -/
theorem OtimesShape.toParseShape_subtree? : ∀ (S : OtimesShape) (pos : TreePos),
    S.toParseShape.subtree? pos = (S.subtree? pos).map OtimesShape.toParseShape
  | .leaf, [] => rfl
  | .leaf, _ :: _ => by simp [OtimesShape.toParseShape, OtimesShape.subtree?, ParseShape.subtree?]
  | .sum _, [] => rfl
  | .sum c, .sumChild :: rest => c.toParseShape_subtree? rest
  | .sum _, .mulLeft :: _ => rfl
  | .sum _, .mulRight :: _ => rfl
  | .mul _ _ _, [] => rfl
  | .mul _ l _, .mulLeft :: rest => l.toParseShape_subtree? rest
  | .mul _ _ r, .mulRight :: rest => r.toParseShape_subtree? rest
  | .mul _ _ _, .sumChild :: _ => rfl

private theorem OtimesShape.subtree?_append : ∀ (S : OtimesShape) (pos₁ pos₂ : TreePos),
    S.subtree? (pos₁ ++ pos₂) = (S.subtree? pos₁).bind (fun U => U.subtree? pos₂)
  | .leaf, [], _ => rfl
  | .leaf, _ :: _, _ => by simp [OtimesShape.subtree?]
  | .sum _, [], _ => rfl
  | .sum c, .sumChild :: r, p₂ => c.subtree?_append r p₂
  | .sum _, .mulLeft :: _, _ => rfl
  | .sum _, .mulRight :: _, _ => rfl
  | .mul _ _ _, [], _ => rfl
  | .mul _ l _, .mulLeft :: r, p₂ => l.subtree?_append r p₂
  | .mul _ _ r, .mulRight :: rest, p₂ => r.subtree?_append rest p₂
  | .mul _ _ _, .sumChild :: _, _ => rfl

/-- Gate of a `UPT ⊗`-circuit (`OtimesGate F n`). -/
inductive OtimesGate (F : Type*) (n : Nat) : Type _ where
  -- Input variable leaf `x_i`.
  | var (i : Fin n)
  -- `F`-linear combination gate over earlier gate indices.
  | sum (terms : List (F × Nat))
  -- Binary `×_p`-product gate over earlier left and right gate indices.
  | mul (p : Nat) (l r : Nat)
  deriving DecidableEq, Repr

/-- Topological acyclicity invariant for an `OtimesGate` at index `i`. -/
def OtimesGate.ValidBelow {F : Type*} {n : Nat} (i : Nat) : OtimesGate F n → Prop
  | .var _ => True
  | .sum terms => ∀ t ∈ terms, t.2 < i
  | .mul _ l r => l < i ∧ r < i

/-- Directed acyclic `UPT ⊗`-circuit over `F⟨x₀, …, x_{n-1}⟩`. -/
structure UPTOtimesCircuit (F : Type*) (n : Nat) : Type _ where
  -- Topologically sorted gate array.
  gates : List (OtimesGate F n)
  -- Index of the output gate.
  out : Nat
  -- Output gate index is in bounds.
  out_lt : out < gates.length
  -- Every gate references strictly earlier gates.
  wf : ∀ {i : Nat} {g : OtimesGate F n}, gates[i]? = some g → g.ValidBelow i

/-- Fuel-bounded polynomial evaluator for `OtimesGate` lists. -/
noncomputable def otimesEvalFuel {F : Type*} [Semiring F] {n : Nat}
    (gates : List (OtimesGate F n)) : Nat → Nat → NCPoly F n
  | 0, _ => 0
  | fuel + 1, i =>
      match gates[i]? with
      | some (.var v) => ncVar F v
      | some (.sum terms) => (terms.map fun (c, ch) => c • otimesEvalFuel gates fuel ch).sum
      | some (.mul p l r) => xProd p (otimesEvalFuel gates fuel l) (otimesEvalFuel gates fuel r)
      | none => 0

/-- Fuel-bounded multiplicative depth evaluator for `OtimesGate` lists. -/
def otimesMulDepthFuel {F : Type*} {n : Nat} (gates : List (OtimesGate F n)) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, i =>
      match gates[i]? with
      | some (.var _) | none => 0
      | some (.sum terms) => (terms.map fun (_, ch) => otimesMulDepthFuel gates fuel ch).foldr max 0
      | some (.mul _ l r) =>
          max (otimesMulDepthFuel gates fuel l) (otimesMulDepthFuel gates fuel r) + 1

/-- Fuel-bounded total depth evaluator for `OtimesGate` lists. -/
def otimesDepthFuel {F : Type*} {n : Nat} (gates : List (OtimesGate F n)) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, i =>
      match gates[i]? with
      | some (.var _) | none => 0
      | some (.sum terms) => (terms.map fun (_, ch) => otimesDepthFuel gates fuel ch).foldr max 0 + 1
      | some (.mul _ l r) =>
          max (otimesDepthFuel gates fuel l) (otimesDepthFuel gates fuel r) + 1

/-- Polynomial computed at gate `i` of a `UPTOtimesCircuit`. -/
noncomputable def UPTOtimesCircuit.evalGate {F : Type*} [Semiring F] {n : Nat}
    (C : UPTOtimesCircuit F n) (i : Nat) : NCPoly F n :=
  otimesEvalFuel C.gates (i + 1) i

/-- Polynomial computed at the output gate of a `UPTOtimesCircuit`. -/
noncomputable def UPTOtimesCircuit.evalPoly {F : Type*} [Semiring F] {n : Nat}
    (C : UPTOtimesCircuit F n) : NCPoly F n :=
  C.evalGate C.out

/-- Multiplicative depth of a `UPTOtimesCircuit`. -/
def UPTOtimesCircuit.mulDepth {F : Type*} {n : Nat} (C : UPTOtimesCircuit F n) : Nat :=
  otimesMulDepthFuel C.gates (C.out + 1) C.out

/-- Total circuit depth of a `UPTOtimesCircuit`. -/
def UPTOtimesCircuit.depth {F : Type*} {n : Nat} (C : UPTOtimesCircuit F n) : Nat :=
  otimesDepthFuel C.gates (C.out + 1) C.out

/-- Number of gates in a `UPTOtimesCircuit`. -/
def UPTOtimesCircuit.size {F : Type*} {n : Nat} (C : UPTOtimesCircuit F n) : Nat :=
  C.gates.length

/-- Fuel-bounded multiplicative depth evaluator for standard `UPTCircuit` gate lists. -/
def uptMulDepthFuel {F : Type*} {n : Nat} (gates : List (UPTGate F n)) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, i =>
      match gates[i]? with
      | some (.var _) | none => 0
      | some (.sum terms) => (terms.map fun (_, ch) => uptMulDepthFuel gates fuel ch).foldr max 0
      | some (.mul l r) => max (uptMulDepthFuel gates fuel l) (uptMulDepthFuel gates fuel r) + 1

/-- Fuel-bounded total depth evaluator for standard `UPTCircuit` gate lists. -/
def uptDepthFuel {F : Type*} {n : Nat} (gates : List (UPTGate F n)) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, i =>
      match gates[i]? with
      | some (.var _) | none => 0
      | some (.sum terms) => (terms.map fun (_, ch) => uptDepthFuel gates fuel ch).foldr max 0 + 1
      | some (.mul l r) => max (uptDepthFuel gates fuel l) (uptDepthFuel gates fuel r) + 1

/-- Multiplicative depth of a `UPTCircuit`. -/
def uptMulDepth {F : Type*} {n : Nat} (C : UPTCircuit F n) : Nat :=
  uptMulDepthFuel C.gates (C.out + 1) C.out

/-- Total circuit depth of a `UPTCircuit`. -/
def uptDepth {F : Type*} {n : Nat} (C : UPTCircuit F n) : Nat :=
  uptDepthFuel C.gates (C.out + 1) C.out

/-- Syntactically typed canonical `UPT ⊗`-circuit (`TypedOtimesUPT`). -/
structure TypedOtimesUPT {F : Type*} {n : Nat} (C : UPTOtimesCircuit F n) (S : OtimesShape)
    (typeOf : Nat → TreePos) (w : Nat) : Prop where
  -- Output gate is typed at the root position `[]`.
  out_pos : typeOf C.out = []
  -- Every gate index has a valid position inside `S.toParseShape`.
  gate_validPos : ∀ g < C.gates.length, S.toParseShape.ValidPos (typeOf g)
  -- Variable gates sit only at leaf positions of `S`.
  var_leaf : ∀ g i, C.gates[g]? = some (.var i) → S.subtree? (typeOf g) = some .leaf
  -- Sum gates sit at `.sum` positions of `S` and wire to `.sumChild`.
  sum_step : ∀ g terms, C.gates[g]? = some (.sum terms) →
    (∃ S', S.subtree? (typeOf g) = some (.sum S')) ∧
    ∀ t ∈ terms, typeOf t.2 = typeOf g ++ [.sumChild]
  -- Multiplication gates sit at `.mul p` positions of `S` and wire to `.mulLeft`/`.mulRight`.
  mul_step : ∀ g p l r, C.gates[g]? = some (.mul p l r) →
    (∃ L R, S.subtree? (typeOf g) = some (.mul p L R)) ∧
    typeOf l = typeOf g ++ [.mulLeft] ∧ typeOf r = typeOf g ++ [.mulRight]
  -- At most `w` gates share any position `pos`.
  width_bound : ∀ pos : TreePos,
    (Finset.range C.gates.length |>.filter (fun g => typeOf g = pos)).card ≤ w

private def eraseOtimesGate {F : Type*} {n : Nat} : OtimesGate F n → UPTGate F n
  | .var v => .var v
  | .sum terms => .sum terms
  | .mul _ l r => .mul l r

/-- Replace every `×_p` gate in `UPTOtimesCircuit` with an ordinary `×` gate (`Lemma 3.6`). -/
def UPTOtimesCircuit.toUPTCircuit {F : Type*} {n : Nat}
    (C : UPTOtimesCircuit F n) : UPTCircuit F n where
  gates := C.gates.map eraseOtimesGate
  out := C.out
  out_lt := by simpa using C.out_lt
  wf := by
    intro i g hg
    simp only [List.getElem?_map] at hg
    cases hcg : C.gates[i]? with
    | none => simp [hcg] at hg
    | some og =>
        rw [hcg] at hg; simp only [Option.map_some, Option.some.injEq] at hg
        have hwf := C.wf hcg
        cases og <;> subst hg <;> exact hwf

/-- `toUPTCircuit` preserves circuit size. -/
theorem UPTOtimesCircuit.toUPTCircuit_size {F : Type*} {n : Nat} (C : UPTOtimesCircuit F n) :
    C.toUPTCircuit.size = C.size := by
  simp [UPTCircuit.size, UPTOtimesCircuit.size, UPTOtimesCircuit.toUPTCircuit]

private theorem uptMulDepthFuel_toUPTCircuit {F : Type*} {n : Nat}
    (gates : List (OtimesGate F n)) : ∀ fuel i,
    uptMulDepthFuel (gates.map eraseOtimesGate) fuel i = otimesMulDepthFuel gates fuel i
  | 0, _ => rfl
  | fuel + 1, i => by
      simp only [uptMulDepthFuel, otimesMulDepthFuel, List.getElem?_map]
      cases hg : gates[i]? with
      | none => rfl
      | some og =>
          cases og with
          | var _ => rfl
          | sum terms =>
              simp only [Option.map_some, eraseOtimesGate]; congr 1
              clear hg
              induction terms with
              | nil => rfl
              | cons a as ih =>
                  simp only [List.map_cons]
                  rw [uptMulDepthFuel_toUPTCircuit gates fuel a.2, ih]
          | mul _ l r =>
              simp only [Option.map_some, eraseOtimesGate]
              rw [uptMulDepthFuel_toUPTCircuit gates fuel l,
                uptMulDepthFuel_toUPTCircuit gates fuel r]

private theorem uptDepthFuel_toUPTCircuit {F : Type*} {n : Nat}
    (gates : List (OtimesGate F n)) : ∀ fuel i,
    uptDepthFuel (gates.map eraseOtimesGate) fuel i = otimesDepthFuel gates fuel i
  | 0, _ => rfl
  | fuel + 1, i => by
      simp only [uptDepthFuel, otimesDepthFuel, List.getElem?_map]
      cases hg : gates[i]? with
      | none => rfl
      | some og =>
          cases og with
          | var _ => rfl
          | sum terms =>
              simp only [Option.map_some, eraseOtimesGate]; congr 1; congr 1
              clear hg
              induction terms with
              | nil => rfl
              | cons a as ih =>
                  simp only [List.map_cons]
                  rw [uptDepthFuel_toUPTCircuit gates fuel a.2, ih]
          | mul _ l r =>
              simp only [Option.map_some, eraseOtimesGate]
              rw [uptDepthFuel_toUPTCircuit gates fuel l,
                uptDepthFuel_toUPTCircuit gates fuel r]

/-- `toUPTCircuit` preserves `mulDepth`. -/
theorem UPTOtimesCircuit.toUPTCircuit_mulDepth {F : Type*} {n : Nat} (C : UPTOtimesCircuit F n) :
    uptMulDepth C.toUPTCircuit = C.mulDepth :=
  uptMulDepthFuel_toUPTCircuit C.gates (C.out + 1) C.out

/-- `toUPTCircuit` preserves `depth`. -/
theorem UPTOtimesCircuit.toUPTCircuit_depth {F : Type*} {n : Nat} (C : UPTOtimesCircuit F n) :
    uptDepth C.toUPTCircuit = C.depth :=
  uptDepthFuel_toUPTCircuit C.gates (C.out + 1) C.out

/-- Replacing `×_p` by `×` preserves `TypedUPT` with shape `S.toParseShape`. -/
theorem UPTOtimesCircuit.toUPTCircuit_typedUPT {F : Type*} {n : Nat}
    {C : UPTOtimesCircuit F n} {S : OtimesShape} {typeOf : Nat → TreePos} {w : Nat}
    (hT : TypedOtimesUPT C S typeOf w) :
    TypedUPT C.toUPTCircuit S.toParseShape typeOf w where
  out_pos := hT.out_pos
  gate_validPos := fun g hg => hT.gate_validPos g (by simpa [toUPTCircuit] using hg)
  var_leaf := fun g i h => by
    simp only [toUPTCircuit, List.getElem?_map] at h
    cases hc : C.gates[g]? with
    | none => simp [hc] at h
    | some og =>
        rw [hc] at h; dsimp only [Option.map_some, eraseOtimesGate] at h
        cases og with
        | var v =>
            simp only [Option.some.injEq, UPTGate.var.injEq] at h; subst h
            rw [OtimesShape.toParseShape_subtree?, hT.var_leaf g v hc]; rfl
        | sum _ | mul _ _ _ => simp at h
  sum_step := fun g terms h => by
    simp only [toUPTCircuit, List.getElem?_map] at h
    cases hc : C.gates[g]? with
    | none => simp [hc] at h
    | some og =>
        rw [hc] at h; dsimp only [Option.map_some, eraseOtimesGate] at h
        cases og with
        | sum terms' =>
            simp only [Option.some.injEq, UPTGate.sum.injEq] at h; subst h
            rcases hT.sum_step g terms' hc with ⟨⟨S', hS'⟩, hch⟩
            exact ⟨⟨S'.toParseShape, by rw [OtimesShape.toParseShape_subtree?, hS']; rfl⟩, hch⟩
        | var _ | mul _ _ _ => simp at h
  mul_step := fun g l r h => by
    simp only [toUPTCircuit, List.getElem?_map] at h
    cases hc : C.gates[g]? with
    | none => simp [hc] at h
    | some og =>
        rw [hc] at h; dsimp only [Option.map_some, eraseOtimesGate] at h
        cases og with
        | var _ | sum _ => simp at h
        | mul p l' r' =>
            simp only [Option.some.injEq, UPTGate.mul.injEq] at h; rcases h with ⟨rfl, rfl⟩
            rcases hT.mul_step g p l' r' hc with ⟨⟨L, R, hLR⟩, hl, hr⟩
            exact ⟨⟨L.toParseShape, R.toParseShape,
              by rw [OtimesShape.toParseShape_subtree?, hLR]; rfl⟩, hl, hr⟩
  width_bound := fun pos => by simpa [toUPTCircuit] using hT.width_bound pos

private theorem otimesFuel_stable {F : Type*} [Semiring F] {n : Nat}
    (gates ext : List (OtimesGate F n))
    (hwf : ∀ {i : Nat} {g : OtimesGate F n}, gates[i]? = some g → g.ValidBelow i) :
    ∀ i f₁ f₂, i < gates.length → i < f₁ → i < f₂ →
      otimesEvalFuel (gates ++ ext) f₁ i = otimesEvalFuel gates f₂ i ∧
      otimesMulDepthFuel (gates ++ ext) f₁ i = otimesMulDepthFuel gates f₂ i ∧
      otimesDepthFuel (gates ++ ext) f₁ i = otimesDepthFuel gates f₂ i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h k ih =>
      intro f₁ f₂ hk hf₁ hf₂
      cases f₁ with
      | zero => omega
      | succ m₁ =>
          cases f₂ with
          | zero => omega
          | succ m₂ =>
              have hget : (gates ++ ext)[k]? = gates[k]? := List.getElem?_append_left hk
              simp only [otimesEvalFuel, otimesMulDepthFuel, otimesDepthFuel, hget]
              cases hg : gates[k]? with
              | none => exact ⟨rfl, rfl, rfl⟩
              | some gate =>
                  cases gate with
                  | var _ => exact ⟨rfl, rfl, rfl⟩
                  | sum terms =>
                      dsimp only
                      have hts : ∀ t ∈ terms,
                          otimesEvalFuel (gates ++ ext) m₁ t.2 = otimesEvalFuel gates m₂ t.2 ∧
                          otimesMulDepthFuel (gates ++ ext) m₁ t.2 =
                            otimesMulDepthFuel gates m₂ t.2 ∧
                          otimesDepthFuel (gates ++ ext) m₁ t.2 = otimesDepthFuel gates m₂ t.2 := by
                        intro t ht
                        have hlt : t.2 < k := hwf hg t ht
                        exact ih t.2 hlt m₁ m₂ (by omega) (by omega) (by omega)
                      refine ⟨?_, ?_, ?_⟩
                      · congr 1; exact List.map_congr_left fun t ht => by rw [(hts t ht).1]
                      · congr 1; exact List.map_congr_left fun t ht => (hts t ht).2.1
                      · congr 1; congr 1; exact List.map_congr_left fun t ht => (hts t ht).2.2
                  | mul p l r =>
                      dsimp only
                      rcases hwf hg with ⟨hl, hr⟩
                      have ihl := ih l hl m₁ m₂ (by omega) (by omega) (by omega)
                      have ihr := ih r hr m₁ m₂ (by omega) (by omega) (by omega)
                      exact ⟨by rw [ihl.1, ihr.1], by rw [ihl.2.1, ihr.2.1],
                        by rw [ihl.2.2, ihr.2.2]⟩

private theorem otimesDepthFuel_stable_pure {F : Type*} {n : Nat}
    (gates ext : List (OtimesGate F n))
    (hwf : ∀ {i : Nat} {g : OtimesGate F n}, gates[i]? = some g → g.ValidBelow i) :
    ∀ i f₁ f₂, i < gates.length → i < f₁ → i < f₂ →
      otimesMulDepthFuel (gates ++ ext) f₁ i = otimesMulDepthFuel gates f₂ i ∧
      otimesDepthFuel (gates ++ ext) f₁ i = otimesDepthFuel gates f₂ i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h k ih =>
      intro f₁ f₂ hk hf₁ hf₂
      cases f₁ with
      | zero => omega
      | succ m₁ =>
          cases f₂ with
          | zero => omega
          | succ m₂ =>
              have hget : (gates ++ ext)[k]? = gates[k]? := List.getElem?_append_left hk
              simp only [otimesMulDepthFuel, otimesDepthFuel, hget]
              cases hg : gates[k]? with
              | none => exact ⟨rfl, rfl⟩
              | some gate =>
                  cases gate with
                  | var _ => exact ⟨rfl, rfl⟩
                  | sum terms =>
                      dsimp only
                      have hts : ∀ t ∈ terms,
                          otimesMulDepthFuel (gates ++ ext) m₁ t.2 =
                            otimesMulDepthFuel gates m₂ t.2 ∧
                          otimesDepthFuel (gates ++ ext) m₁ t.2 = otimesDepthFuel gates m₂ t.2 := by
                        intro t ht
                        have hlt : t.2 < k := hwf hg t ht
                        exact ih t.2 hlt m₁ m₂ (by omega) (by omega) (by omega)
                      refine ⟨?_, ?_⟩
                      · congr 1; exact List.map_congr_left fun t ht => (hts t ht).1
                      · congr 1; congr 1; exact List.map_congr_left fun t ht => (hts t ht).2
                  | mul _ l r =>
                      dsimp only
                      rcases hwf hg with ⟨hl, hr⟩
                      have ihl := ih l hl m₁ m₂ (by omega) (by omega) (by omega)
                      have ihr := ih r hr m₁ m₂ (by omega) (by omega) (by omega)
                      exact ⟨by rw [ihl.1, ihr.1], by rw [ihl.2, ihr.2]⟩

private theorem UPTOtimesCircuit.evalGate_eq {F : Type*} [Semiring F] {n : Nat}
    (C : UPTOtimesCircuit F n) {i : Nat} (hi : i < C.gates.length) :
    C.evalGate i =
      match C.gates[i]? with
      | some (.var v) => ncVar F v
      | some (.sum terms) => (terms.map fun (c, ch) => c • C.evalGate ch).sum
      | some (.mul p l r) => xProd p (C.evalGate l) (C.evalGate r)
      | none => 0 := by
  unfold UPTOtimesCircuit.evalGate; conv_lhs => unfold otimesEvalFuel
  cases hg : C.gates[i]? with
  | none => rfl
  | some gate =>
      cases gate with
      | var _ => rfl
      | sum terms =>
          dsimp only; congr 1; refine List.map_congr_left fun t ht => ?_
          have hlt : t.2 < i := C.wf hg t ht
          have hst := (otimesFuel_stable C.gates [] C.wf t.2 i (t.2 + 1)
            (by omega) hlt (by omega)).1
          simp only [List.append_nil] at hst; rw [hst]
      | mul p l r =>
          rcases C.wf hg with ⟨hl, hr⟩
          have hsl := (otimesFuel_stable C.gates [] C.wf l i (l + 1) (by omega) hl (by omega)).1
          have hsr := (otimesFuel_stable C.gates [] C.wf r i (r + 1) (by omega) hr (by omega)).1
          simp only [List.append_nil] at hsl hsr; dsimp only; rw [hsl, hsr]

/-- Explicit shuffling permutation associated to a well-formed `OtimesShape`. -/
def OtimesShape.shapePerm : (S : OtimesShape) → S.WF → Equiv.Perm (Fin S.leafCount)
  | .leaf, _ => (1 : Equiv.Perm (Fin 1))
  | .sum c, h => c.shapePerm h
  | .mul p l r, ⟨hp, hl, hr⟩ => insertShufflePerm p hp (l.shapePerm hl) (r.shapePerm hr)

/-- **`Lemma 3.6` (`otimes-ckts-to-shuffling`):**
Replacing every `×_p` gate in a canonical `UPT ⊗`-circuit `C` of well-formed shape `S` by a
standard `×` gate yields a canonical `UPT` circuit computing `Δ_σ(C.evalPoly)` for
`σ = S.shapePerm hwf`. -/
theorem lemma36_otimes_to_shuffling {F : Type*} [Semiring F] {n : Nat}
    (C : UPTOtimesCircuit F n) (S : OtimesShape) (hwf : S.WF) (typeOf : Nat → TreePos) (w : Nat)
    (hT : TypedOtimesUPT C S typeOf w) :
    C.toUPTCircuit.evalPoly = shufflePoly (S.shapePerm hwf) C.evalPoly := by
  have hS : ∀ (U : OtimesShape) (hU : U.WF) (pos : TreePos), S.subtree? pos = some U →
      ∀ g, g < C.gates.length → typeOf g = pos →
        C.toUPTCircuit.evalGate g = shufflePoly (U.shapePerm hU) (C.evalGate g) ∧
        IsHomogNCPoly U.leafCount (C.evalGate g) := by
    intro U
    induction U with
    | leaf =>
        intro hU pos hsub g hg hpos
        rw [C.toUPTCircuit.evalGate_eq (by simpa [UPTOtimesCircuit.toUPTCircuit] using hg),
          C.evalGate_eq hg]
        cases hcg : C.gates[g]? with
        | none => exact absurd hcg (by simp [hg])
        | some og =>
            cases og with
            | var v =>
                have hv : C.toUPTCircuit.gates[g]? = some (.var v) := by
                  simp [UPTOtimesCircuit.toUPTCircuit, eraseOtimesGate, hcg]
                simp only [hv, OtimesShape.shapePerm, OtimesShape.leafCount, shufflePoly_one]
                exact ⟨trivial, by simpa [ncVar, OtimesShape.leafCount] using
                  isHomogNCPoly_ncMonomial [v] (1 : F)⟩
            | sum terms =>
                exfalso; rcases hT.sum_step g terms hcg with ⟨⟨S', hS'⟩, _⟩
                rw [hpos, hsub] at hS'; cases hS'
            | mul p l r =>
                exfalso; rcases hT.mul_step g p l r hcg with ⟨⟨L, R, hLR⟩, _⟩
                rw [hpos, hsub] at hLR; cases hLR
    | sum U_ch ih =>
        intro hU pos hsub
        have hsub' : S.subtree? (pos ++ [.sumChild]) = some U_ch := by
          rw [OtimesShape.subtree?_append, hsub]; simp [OtimesShape.subtree?]
        have hih := ih hU (pos ++ [.sumChild]) hsub'
        intro g hg hpos
        induction g using Nat.strong_induction_on with
        | h m ihm =>
            rw [C.toUPTCircuit.evalGate_eq (by simpa [UPTOtimesCircuit.toUPTCircuit] using hg),
              C.evalGate_eq hg]
            cases hcm : C.gates[m]? with
            | none => exact absurd hcm (by simp [hg])
            | some og =>
                cases og with
                | var v =>
                    exfalso; have := hT.var_leaf m v hcm; rw [hpos, hsub] at this; cases this
                | mul p l r =>
                    exfalso; rcases hT.mul_step m p l r hcm with ⟨⟨L, R, hLR⟩, _⟩
                    rw [hpos, hsub] at hLR; cases hLR
                | sum terms =>
                    have hsum_gate : C.toUPTCircuit.gates[m]? = some (.sum terms) := by
                      simp [UPTOtimesCircuit.toUPTCircuit, eraseOtimesGate, hcm]
                    rw [hsum_gate]; dsimp only
                    have hch_pos := (hT.sum_step m terms hcm).2
                    have hts : ∀ ts : List (F × Nat), (∀ t ∈ ts, t ∈ terms) →
                        (ts.map fun (c, ch) => c • C.toUPTCircuit.evalGate ch).sum =
                          shufflePoly (U_ch.shapePerm hU)
                            (ts.map fun (c, ch) => c • C.evalGate ch).sum ∧
                        IsHomogNCPoly U_ch.leafCount
                          (ts.map fun (c, ch) => c • C.evalGate ch).sum := by
                      intro ts hts_sub
                      induction ts with
                      | nil => simp [isHomogNCPoly_zero]
                      | cons a as ihas =>
                          rcases a with ⟨ca, cha⟩
                          have hin := hts_sub (ca, cha) List.mem_cons_self
                          have hchlt : cha < m := C.wf hcm (ca, cha) hin
                          have h1 := hih cha (by omega) ((hch_pos (ca, cha) hin).trans (by rw [hpos]))
                          have hrest := ihas fun t ht => hts_sub t (List.mem_cons_of_mem _ ht)
                          simp only [List.map_cons, List.sum_cons, shufflePoly_add,
                            shufflePoly_smul, h1.1, hrest.1, true_and]
                          apply isHomogNCPoly_add _ hrest.2
                          intro wd hwd; apply h1.2 wd; intro hz; apply hwd
                          simp only [ncCoeff, MonoidAlgebra.coeff_smul_apply, smul_eq_mul] at hz ⊢
                          rw [hz, mul_zero]
                    exact hts terms fun _ ht => ht
    | mul p U₁ U₂ ih₁ ih₂ =>
        intro hU pos hsub g hg hpos
        rcases hU with ⟨hp, hU₁, hU₂⟩
        have hsub₁ : S.subtree? (pos ++ [.mulLeft]) = some U₁ := by
          rw [OtimesShape.subtree?_append, hsub]; simp [OtimesShape.subtree?]
        have hsub₂ : S.subtree? (pos ++ [.mulRight]) = some U₂ := by
          rw [OtimesShape.subtree?_append, hsub]; simp [OtimesShape.subtree?]
        have hih₁ := ih₁ hU₁ (pos ++ [.mulLeft]) hsub₁
        have hih₂ := ih₂ hU₂ (pos ++ [.mulRight]) hsub₂
        rw [C.toUPTCircuit.evalGate_eq (by simpa [UPTOtimesCircuit.toUPTCircuit] using hg),
          C.evalGate_eq hg]
        cases hcg : C.gates[g]? with
        | none => exact absurd hcg (by simp [hg])
        | some og =>
            cases og with
            | var v =>
                exfalso; have := hT.var_leaf g v hcg; rw [hpos, hsub] at this; cases this
            | sum terms =>
                exfalso; rcases hT.sum_step g terms hcg with ⟨⟨S', hS'⟩, _⟩
                rw [hpos, hsub] at hS'; cases hS'
            | mul p' l r =>
                rcases C.wf hcg with ⟨hl, hr⟩
                rcases hT.mul_step g p' l r hcg with ⟨⟨L, R, hLR⟩, htl, htr⟩
                rw [hpos, hsub] at hLR
                injection hLR with h_eq
                cases h_eq
                have hmg : C.toUPTCircuit.gates[g]? = some (.mul l r) := by
                  simp [UPTOtimesCircuit.toUPTCircuit, eraseOtimesGate, hcg]
                have h1 := hih₁ l (by omega) (htl.trans (by rw [hpos]))
                have h2 := hih₂ r (by omega) (htr.trans (by rw [hpos]))
                rw [hmg]; dsimp only
                rw [h1.1, h2.1]
                dsimp only [OtimesShape.shapePerm]
                rw [← shufflePoly_xProd_eq p hp (U₁.shapePerm hU₁) (U₂.shapePerm hU₂)
                    (C.evalGate l) (C.evalGate r) h1.2 h2.2]
                exact ⟨rfl, xProd_isHomog p h1.2 h2.2⟩
  exact (hS S hwf [] (by simp [OtimesShape.subtree?]) C.out C.out_lt hT.out_pos).1

private theorem list_foldr_max_le {α : Type*} (l : List α) (f : α → Nat) (M : Nat)
    (hf : ∀ x ∈ l, f x ≤ M) : (l.map f).foldr max 0 ≤ M := by
  induction l with
  | nil => simp
  | cons a as ih =>
      simp only [List.map_cons, List.foldr_cons]
      exact max_le (hf a List.mem_cons_self) (ih fun x hx => hf x (List.mem_cons_of_mem _ hx))

/-- In any `TypedOtimesUPT` circuit, every gate's multiplicative and total depths are bounded by
its subtree shape's `mulDepth` and `depth`. -/
theorem TypedOtimesUPT.depth_le_shape {F : Type*} {n : Nat}
    {C : UPTOtimesCircuit F n} {S : OtimesShape} {typeOf : Nat → TreePos} {w : Nat}
    (hT : TypedOtimesUPT C S typeOf w) :
    C.mulDepth ≤ S.mulDepth ∧ C.depth ≤ S.depth := by
  have haux : ∀ g, g < C.gates.length → ∀ U, S.subtree? (typeOf g) = some U →
      otimesMulDepthFuel C.gates (g + 1) g ≤ U.mulDepth ∧
      otimesDepthFuel C.gates (g + 1) g ≤ U.depth := by
    intro g
    induction g using Nat.strong_induction_on with
    | h k ih =>
        intro hk U hsub
        have hmul_eq : otimesMulDepthFuel C.gates (k + 1) k =
            match C.gates[k]? with
            | some (.var _) | none => 0
            | some (.sum terms) =>
                (terms.map fun (_, ch) => otimesMulDepthFuel C.gates (ch + 1) ch).foldr max 0
            | some (.mul _ l r) =>
                max (otimesMulDepthFuel C.gates (l + 1) l)
                  (otimesMulDepthFuel C.gates (r + 1) r) + 1 := by
          conv_lhs => unfold otimesMulDepthFuel
          cases hcg : C.gates[k]? with
          | none => rfl
          | some og =>
              cases og with
              | var _ => rfl
              | sum terms =>
                  dsimp only; congr 1; refine List.map_congr_left fun t ht => ?_
                  have hlt : t.2 < k := C.wf hcg t ht
                  simpa only [List.append_nil] using
                    (otimesDepthFuel_stable_pure C.gates [] C.wf t.2 k (t.2 + 1)
                      (by omega) hlt (by omega)).1
              | mul _ l r =>
                  rcases C.wf hcg with ⟨hl, hr⟩
                  have hsl := (otimesDepthFuel_stable_pure C.gates [] C.wf l k (l + 1)
                    (by omega) hl (by omega)).1
                  have hsr := (otimesDepthFuel_stable_pure C.gates [] C.wf r k (r + 1)
                    (by omega) hr (by omega)).1
                  simp only [List.append_nil] at hsl hsr
                  dsimp only; rw [hsl, hsr]
        have hdep_eq : otimesDepthFuel C.gates (k + 1) k =
            match C.gates[k]? with
            | some (.var _) | none => 0
            | some (.sum terms) =>
                (terms.map fun (_, ch) => otimesDepthFuel C.gates (ch + 1) ch).foldr max 0 + 1
            | some (.mul _ l r) =>
                max (otimesDepthFuel C.gates (l + 1) l)
                  (otimesDepthFuel C.gates (r + 1) r) + 1 := by
          conv_lhs => unfold otimesDepthFuel
          cases hcg : C.gates[k]? with
          | none => rfl
          | some og =>
              cases og with
              | var _ => rfl
              | sum terms =>
                  dsimp only; congr 1; congr 1; refine List.map_congr_left fun t ht => ?_
                  have hlt : t.2 < k := C.wf hcg t ht
                  simpa only [List.append_nil] using
                    (otimesDepthFuel_stable_pure C.gates [] C.wf t.2 k (t.2 + 1)
                      (by omega) hlt (by omega)).2
              | mul _ l r =>
                  rcases C.wf hcg with ⟨hl, hr⟩
                  have hsl := (otimesDepthFuel_stable_pure C.gates [] C.wf l k (l + 1)
                    (by omega) hl (by omega)).2
                  have hsr := (otimesDepthFuel_stable_pure C.gates [] C.wf r k (r + 1)
                    (by omega) hr (by omega)).2
                  simp only [List.append_nil] at hsl hsr
                  dsimp only; rw [hsl, hsr]
        rw [hmul_eq, hdep_eq]
        cases hcg : C.gates[k]? with
        | none => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
        | some og =>
            cases og with
            | var v =>
                have hleaf := hT.var_leaf k v hcg
                rw [hsub] at hleaf; injection hleaf with hU; subst hU
                exact ⟨le_rfl, le_rfl⟩
            | sum terms =>
                rcases hT.sum_step k terms hcg with ⟨⟨S', hS'⟩, hch⟩
                rw [hsub] at hS'; injection hS' with hU; subst hU
                have hsub_ch : S.subtree? (typeOf k ++ [.sumChild]) = some S' := by
                  rw [OtimesShape.subtree?_append, hsub]; simp [OtimesShape.subtree?]
                have hle : ∀ t ∈ terms,
                    otimesMulDepthFuel C.gates (t.2 + 1) t.2 ≤ S'.mulDepth ∧
                    otimesDepthFuel C.gates (t.2 + 1) t.2 ≤ S'.depth := by
                  intro t ht
                  have hlt := C.wf hcg t ht
                  exact ih t.2 hlt (by omega) S' ((hch t ht).symm ▸ hsub_ch)
                dsimp only
                refine ⟨list_foldr_max_le terms _ S'.mulDepth fun t ht => (hle t ht).1, ?_⟩
                exact Nat.succ_le_succ
                  (list_foldr_max_le terms _ S'.depth fun t ht => (hle t ht).2)
            | mul p l r =>
                rcases C.wf hcg with ⟨hl, hr⟩
                rcases hT.mul_step k p l r hcg with ⟨⟨L, R, hLR⟩, htl, htr⟩
                rw [hsub] at hLR; injection hLR with hU; subst hU
                have hsubL : S.subtree? (typeOf k ++ [.mulLeft]) = some L := by
                  rw [OtimesShape.subtree?_append, hsub]; simp [OtimesShape.subtree?]
                have hsubR : S.subtree? (typeOf k ++ [.mulRight]) = some R := by
                  rw [OtimesShape.subtree?_append, hsub]; simp [OtimesShape.subtree?]
                have ihl := ih l hl (by omega) L (htl.symm ▸ hsubL)
                have ihr := ih r hr (by omega) R (htr.symm ▸ hsubR)
                dsimp only [OtimesShape.mulDepth, OtimesShape.depth]
                exact ⟨Nat.succ_le_succ (max_le_max ihl.1 ihr.1),
                  Nat.succ_le_succ (max_le_max ihl.2 ihr.2)⟩
  have hres := haux C.out C.out_lt S (by rw [hT.out_pos]; simp [OtimesShape.subtree?])
  exact hres

private def collectAllOtimesPos : ParseShape → List TreePos
  | .leaf => [[]]
  | .sum c => [] :: (collectAllOtimesPos c).map (.sumChild :: ·)
  | .mul l r =>
      [] :: ((collectAllOtimesPos l).map (.mulLeft :: ·) ++
        (collectAllOtimesPos r).map (.mulRight :: ·))

private theorem length_collectAllOtimesPos : ∀ S : ParseShape,
    (collectAllOtimesPos S).length = parseShapeNumNodes S
  | .leaf => rfl
  | .sum c => by
      simp [collectAllOtimesPos, parseShapeNumNodes, length_collectAllOtimesPos c]
      omega
  | .mul l r => by
      simp only [collectAllOtimesPos, List.length_cons, List.length_append, List.length_map,
        parseShapeNumNodes, length_collectAllOtimesPos l, length_collectAllOtimesPos r]
      omega

private theorem mem_collectAllOtimesPos : ∀ (S : ParseShape) (p : TreePos),
    S.ValidPos p → p ∈ collectAllOtimesPos S
  | .leaf, [], _ => by simp [collectAllOtimesPos]
  | .leaf, _ :: _, h => by simp [ParseShape.ValidPos, ParseShape.subtree?] at h
  | .sum _, [], _ => by simp [collectAllOtimesPos]
  | .sum c, .sumChild :: r, h => by
      simp only [collectAllOtimesPos, List.mem_cons, List.mem_map]; right
      exact ⟨r, mem_collectAllOtimesPos c r h, rfl⟩
  | .sum _, .mulLeft :: _, h => by simp [ParseShape.ValidPos, ParseShape.subtree?] at h
  | .sum _, .mulRight :: _, h => by simp [ParseShape.ValidPos, ParseShape.subtree?] at h
  | .mul _ _, [], _ => by simp [collectAllOtimesPos]
  | .mul l _, .mulLeft :: r, h => by
      simp only [collectAllOtimesPos, List.mem_cons, List.mem_append, List.mem_map]; right; left
      exact ⟨r, mem_collectAllOtimesPos l r h, rfl⟩
  | .mul _ r, .mulRight :: rest, h => by
      simp only [collectAllOtimesPos, List.mem_cons, List.mem_append, List.mem_map]; right; right
      exact ⟨rest, mem_collectAllOtimesPos r rest h, rfl⟩
  | .mul _ _, .sumChild :: _, h => by simp [ParseShape.ValidPos, ParseShape.subtree?] at h

/-- Every canonical `TypedUPT` circuit of shape `S` and preimage-width `w` has at most
`S.numNodes * w` gates. -/
theorem TypedUPT.size_le_numNodes_mul {F : Type*} {n : Nat}
    {C : UPTCircuit F n} {S : ParseShape} {typeOf : Nat → TreePos} {w : Nat}
    (hT : TypedUPT C S typeOf w) :
    C.size ≤ parseShapeNumNodes S * w := by
  classical
  have hsub : Finset.range C.gates.length ⊆
      (collectAllOtimesPos S).toFinset.biUnion fun pos =>
        (Finset.range C.gates.length).filter (fun g => typeOf g = pos) := by
    intro g hg
    rw [Finset.mem_biUnion]
    have hlt : g < C.gates.length := Finset.mem_range.mp hg
    exact ⟨typeOf g, List.mem_toFinset.mpr (mem_collectAllOtimesPos S (typeOf g)
      (hT.gate_validPos g hlt)), Finset.mem_filter.mpr ⟨hg, rfl⟩⟩
  calc C.size = (Finset.range C.gates.length).card := by simp [UPTCircuit.size]
    _ ≤ ((collectAllOtimesPos S).toFinset.biUnion fun pos =>
          (Finset.range C.gates.length).filter (fun g => typeOf g = pos)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ _pos ∈ (collectAllOtimesPos S).toFinset, w :=
        le_trans Finset.card_biUnion_le
          (Finset.sum_le_sum fun pos _ => hT.width_bound pos)
    _ = (collectAllOtimesPos S).toFinset.card * w := by simp
    _ ≤ (collectAllOtimesPos S).length * w :=
        Nat.mul_le_mul_right w (List.toFinset_card_le _)
    _ = parseShapeNumNodes S * w := by rw [length_collectAllOtimesPos]

/-! ## Section 2: Strict Heavy-Child Splitters and Degree-1 Leaf Extraction -/

private theorem xProd_zero_ncConst_right {F : Type*} [CommSemiring F] {n : Nat}
    (f : NCPoly F n) (c : F) :
    xProd 0 f (ncConst c) = c • f := by
  rw [xProd_zero_eq_mul]
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ ih₁ ih₂ => rw [add_mul, smul_add, ih₁, ih₂]
  | single u a =>
      change ncMonomial (FreeMonoid.toList u) a * ncMonomial [] c =
        c • ncMonomial (FreeMonoid.toList u) a
      rw [ncMonomial_mul_ncMonomial, List.append_nil, mul_comm a c]
      simp [ncMonomial, MonoidAlgebra.smul_single]

private theorem TypedUPT.width_pos {F : Type*} {n : Nat}
    {C : UPTCircuit F n} {T : ParseShape} {typeOf : Nat → TreePos} {w : Nat}
    (hT : TypedUPT C T typeOf w) : 1 ≤ w := by
  have hmem : C.out ∈ (Finset.range C.gates.length).filter (fun g => typeOf g = []) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr C.out_lt, hT.out_pos⟩
  exact le_trans (Finset.card_pos.mpr ⟨C.out, hmem⟩) (hT.width_bound [])

private theorem TypedUPT.isMul_at_mul_pos {F : Type*} {n : Nat}
    {C : UPTCircuit F n} {T : ParseShape} {typeOf : Nat → TreePos} {w : Nat}
    (hT : TypedUPT C T typeOf w) {g : Nat} (hg : g < C.gates.length)
    {L R : ParseShape} (hLR : T.subtree? (typeOf g) = some (.mul L R)) :
    ∃ l r, C.gates[g]? = some (.mul l r) := by
  cases hcg : C.gates[g]? with
  | none => exact absurd hg (by simp [List.getElem?_eq_none_iff.mp hcg])
  | some gate =>
      cases gate with
      | var i =>
          have h := hT.var_leaf g i hcg
          rw [hLR] at h; cases h
      | sum terms =>
          rcases hT.sum_step g terms hcg with ⟨⟨S, hS⟩, _⟩
          rw [hLR] at hS; cases hS
      | mul l r => exact ⟨l, r, rfl⟩

/-- Follow `.sumChild` edges from a degree-`1` position to its unique `.leaf` position. -/
def ParseShape.leafPosAux (acc : TreePos) : ParseShape → TreePos
  | .leaf => acc
  | .sum c => ParseShape.leafPosAux (acc ++ [.sumChild]) c
  | .mul _ _ => acc

private theorem ParseShape.leafPosAux_spec (T : ParseShape) :
    ∀ (S : ParseShape) (acc : TreePos),
      T.subtree? acc = some S → S.leafCount = 1 →
      let p := ParseShape.leafPosAux acc S
      acc <+: p ∧ T.ValidPos p ∧ T.subtree? p = some .leaf ∧ T.leftLeaves p = T.leftLeaves acc
  | .leaf, acc, hsub, _ =>
      ⟨List.prefix_refl _, by simp [ParseShape.ValidPos, ParseShape.leafPosAux, hsub], hsub, rfl⟩
  | .sum c, acc, hsub, hc => by
      have hsub' : T.subtree? (acc ++ [.sumChild]) = some c := by
        rw [ParseShape.subtree?_append, hsub]; simp [ParseShape.subtree?]
      have hrec := ParseShape.leafPosAux_spec T c (acc ++ [.sumChild]) hsub' hc
      rcases hrec with ⟨hp, hv, hsl, hll⟩
      refine ⟨(List.prefix_append _ _).trans hp, hv, hsl, ?_⟩
      dsimp only [ParseShape.leafPosAux]
      rw [hll, T.leftLeaves_sumChild]
  | .mul l r, acc, _, hc => by
      exfalso; have hl := l.leafCount_pos; have hr := r.leafCount_pos
      simp [ParseShape.leafCount] at hc; omega

/-- Unique leaf position reachable by `.sumChild` steps from a degree-`1` position `pos_u`. -/
def ParseShape.leafPosOfDegOne (T : ParseShape) (pos_u : TreePos) : TreePos :=
  match T.subtree? pos_u with
  | some S => ParseShape.leafPosAux pos_u S
  | none => pos_u

private theorem ParseShape.leafPosOfDegOne_spec (T : ParseShape) (pos_u : TreePos)
    (hvp : T.ValidPos pos_u) (hdeg : T.degAt pos_u = 1) :
    let pos_leaf := ParseShape.leafPosOfDegOne T pos_u
    pos_u <+: pos_leaf ∧ T.ValidPos pos_leaf ∧ T.subtree? pos_leaf = some .leaf ∧
      T.leftLeaves pos_leaf = T.leftLeaves pos_u := by
  unfold ParseShape.leafPosOfDegOne
  cases hsub : T.subtree? pos_u with
  | none => simp [ParseShape.ValidPos, hsub] at hvp
  | some S =>
      have hc : S.leafCount = 1 := by simpa [ParseShape.degAt, hsub] using hdeg
      exact ParseShape.leafPosAux_spec T S pos_u hsub hc

/-- Heavy-child walk inside `S` starting at `acc` until reaching a `.mul L R` node with
`2 * L.leafCount ≤ d_u` and `2 * R.leafCount ≤ d_u`. -/
def findNodeSplitAux (d_u : Nat) (acc : TreePos) : ParseShape → TreePos
  | .leaf => acc
  | .sum c => findNodeSplitAux d_u (acc ++ [.sumChild]) c
  | .mul l r =>
      if 2 * l.leafCount > d_u then findNodeSplitAux d_u (acc ++ [.mulLeft]) l
      else if 2 * r.leafCount > d_u then findNodeSplitAux d_u (acc ++ [.mulRight]) r
      else acc

private theorem findNodeSplitAux_spec (T : ParseShape) (d_u : Nat) (hd : 2 ≤ d_u) :
    ∀ (S : ParseShape) (acc : TreePos),
      T.subtree? acc = some S → 2 * S.leafCount > d_u →
      let m := findNodeSplitAux d_u acc S
      acc <+: m ∧ T.ValidPos m ∧
        ∃ L R, T.subtree? m = some (.mul L R) ∧
          2 * (L.leafCount + R.leafCount) > d_u ∧
          2 * L.leafCount ≤ d_u ∧ 2 * R.leafCount ≤ d_u
  | .leaf, _, _, hgt => by simp [ParseShape.leafCount] at hgt; omega
  | .sum c, acc, hsub, hgt => by
      have hsub' : T.subtree? (acc ++ [.sumChild]) = some c := by
        rw [ParseShape.subtree?_append, hsub]; simp [ParseShape.subtree?]
      have hrec := findNodeSplitAux_spec T d_u hd c (acc ++ [.sumChild]) hsub' hgt
      rcases hrec with ⟨hp, hv, L, R, hLR, h1, h2, h3⟩
      exact ⟨(List.prefix_append _ _).trans hp, hv, L, R, hLR, h1, h2, h3⟩
  | .mul l r, acc, hsub, hgt => by
      dsimp only [findNodeSplitAux]
      split_ifs with hl hr
      · have hsub' : T.subtree? (acc ++ [.mulLeft]) = some l := by
          rw [ParseShape.subtree?_append, hsub]; simp [ParseShape.subtree?]
        rcases findNodeSplitAux_spec T d_u hd l (acc ++ [.mulLeft]) hsub' hl with
          ⟨hp, hv, L, R, hLR, h1, h2, h3⟩
        exact ⟨(List.prefix_append _ _).trans hp, hv, L, R, hLR, h1, h2, h3⟩
      · have hsub' : T.subtree? (acc ++ [.mulRight]) = some r := by
          rw [ParseShape.subtree?_append, hsub]; simp [ParseShape.subtree?]
        rcases findNodeSplitAux_spec T d_u hd r (acc ++ [.mulRight]) hsub' hr with
          ⟨hp, hv, L, R, hLR, h1, h2, h3⟩
        exact ⟨(List.prefix_append _ _).trans hp, hv, L, R, hLR, h1, h2, h3⟩
      · exact ⟨List.prefix_refl _, by simp [ParseShape.ValidPos, hsub], l, r, hsub, hgt,
          by omega, by omega⟩

/-- Heavy-child frontier position for evaluating `[u]` when `2 ≤ T.degAt pos_u`. -/
def findNodeSplit (T : ParseShape) (pos_u : TreePos) : TreePos :=
  match T.subtree? pos_u with
  | some S => findNodeSplitAux (T.degAt pos_u) pos_u S
  | none => pos_u

/-- Specification of `findNodeSplit`: produces a `.mul L R` descendant `pos_m` of `pos_u` with
`2 * (L.leafCount + R.leafCount) > T.degAt pos_u` and `L.leafCount, R.leafCount ≤ T.degAt pos_u / 2`. -/
theorem findNodeSplit_spec (T : ParseShape) (pos_u : TreePos)
    (hvp : T.ValidPos pos_u) (hd : 2 ≤ T.degAt pos_u) :
    let m := findNodeSplit T pos_u
    pos_u <+: m ∧ T.ValidPos m ∧
      ∃ L R, T.subtree? m = some (.mul L R) ∧
        2 * (L.leafCount + R.leafCount) > T.degAt pos_u ∧
        2 * L.leafCount ≤ T.degAt pos_u ∧ 2 * R.leafCount ≤ T.degAt pos_u := by
  unfold findNodeSplit
  cases hsub : T.subtree? pos_u with
  | none => simp [ParseShape.ValidPos, hsub] at hvp
  | some S =>
      have hgt : 2 * S.leafCount > T.degAt pos_u := by
        simp only [ParseShape.degAt, hsub] at hd ⊢; omega
      exact findNodeSplitAux_spec T (T.degAt pos_u) hd S pos_u hsub hgt

/-- Path-walk frontier finder along `suf` (`acc ++ suf = pos_v`) stopping at the last node with
`2 * leafCount > thresh`. -/
def findQuotSplitAux (thresh : Nat) (acc : TreePos) : ParseShape → TreePos → TreePos
  | .sum c, .sumChild :: rest =>
      findQuotSplitAux thresh (acc ++ [.sumChild]) c rest
  | .mul l _, .mulLeft :: rest =>
      if 2 * l.leafCount > thresh then findQuotSplitAux thresh (acc ++ [.mulLeft]) l rest
      else acc
  | .mul _ r, .mulRight :: rest =>
      if 2 * r.leafCount > thresh then findQuotSplitAux thresh (acc ++ [.mulRight]) r rest
      else acc
  | _, _ => acc

private theorem findQuotSplitAux_spec (T : ParseShape) (d_u d_v : Nat) :
    ∀ (S : ParseShape) (acc suf : TreePos),
      T.subtree? acc = some S →
      S.ValidPos suf →
      S.degAt suf = d_v →
      S.leafCount ≤ d_u →
      2 * S.leafCount > d_u + d_v →
      let m := findQuotSplitAux (d_u + d_v) acc S suf
      acc <+: m ∧ T.ValidPos m ∧
        ∃ L R, T.subtree? m = some (.mul L R) ∧
          2 * (L.leafCount + R.leafCount) > d_u + d_v ∧
          ((m ++ [.mulLeft] <+: acc ++ suf ∧ 2 * L.leafCount ≤ d_u + d_v) ∨
           (m ++ [.mulRight] <+: acc ++ suf ∧ 2 * R.leafCount ≤ d_u + d_v))
  | S, acc, [], hsub, _, hdeg, hle, hgt => by
      exfalso
      have heq : S.leafCount = d_v := by
        cases S <;> simpa [ParseShape.degAt, ParseShape.subtree?] using hdeg
      omega
  | .leaf, acc, _ :: _, _, hv, _, _, _ => by
      simp [ParseShape.ValidPos, ParseShape.subtree?] at hv
  | .sum c, acc, d :: rest, hsub, hv, hdeg, hle, hgt => by
      cases d with
      | mulLeft | mulRight => simp [ParseShape.ValidPos, ParseShape.subtree?] at hv
      | sumChild =>
          dsimp only [findQuotSplitAux]
          have hsub' : T.subtree? (acc ++ [.sumChild]) = some c := by
            rw [ParseShape.subtree?_append, hsub]; simp [ParseShape.subtree?]
          have hrec := findQuotSplitAux_spec T d_u d_v c (acc ++ [.sumChild]) rest
            hsub' hv hdeg hle hgt
          rcases hrec with ⟨hp, hvm, L, R, hLR, h1, hdir⟩
          refine ⟨(List.prefix_append _ _).trans hp, hvm, L, R, hLR, h1, ?_⟩
          simpa [List.append_assoc] using hdir
  | .mul l r, acc, d :: rest, hsub, hv, hdeg, hle, hgt => by
      cases d with
      | sumChild => simp [ParseShape.ValidPos, ParseShape.subtree?] at hv
      | mulLeft =>
          dsimp only [findQuotSplitAux]
          split_ifs with hl
          · have hsub' : T.subtree? (acc ++ [.mulLeft]) = some l := by
              rw [ParseShape.subtree?_append, hsub]; simp [ParseShape.subtree?]
            have hle' : l.leafCount ≤ d_u := by
              have := r.leafCount_pos; simp [ParseShape.leafCount] at hle; omega
            have hrec := findQuotSplitAux_spec T d_u d_v l (acc ++ [.mulLeft]) rest
              hsub' hv hdeg hle' hl
            rcases hrec with ⟨hp, hvm, L, R, hLR, h1, hdir⟩
            refine ⟨(List.prefix_append _ _).trans hp, hvm, L, R, hLR, h1, ?_⟩
            simpa [List.append_assoc] using hdir
          · refine ⟨List.prefix_refl _, by simp [ParseShape.ValidPos, hsub], l, r, hsub, hgt, ?_⟩
            left; exact ⟨⟨rest, by simp [List.append_assoc]⟩, by omega⟩
      | mulRight =>
          dsimp only [findQuotSplitAux]
          split_ifs with hr
          · have hsub' : T.subtree? (acc ++ [.mulRight]) = some r := by
              rw [ParseShape.subtree?_append, hsub]; simp [ParseShape.subtree?]
            have hle' : r.leafCount ≤ d_u := by
              have := l.leafCount_pos; simp [ParseShape.leafCount] at hle; omega
            have hrec := findQuotSplitAux_spec T d_u d_v r (acc ++ [.mulRight]) rest
              hsub' hv hdeg hle' hr
            rcases hrec with ⟨hp, hvm, L, R, hLR, h1, hdir⟩
            refine ⟨(List.prefix_append _ _).trans hp, hvm, L, R, hLR, h1, ?_⟩
            simpa [List.append_assoc] using hdir
          · refine ⟨List.prefix_refl _, by simp [ParseShape.ValidPos, hsub], l, r, hsub, hgt, ?_⟩
            right; exact ⟨⟨rest, by simp [List.append_assoc]⟩, by omega⟩

/-- Path-walk frontier position for evaluating `[u : v]` when `pos_u <+: pos_v` and
`T.degAt pos_v < T.degAt pos_u`. -/
def findQuotSplit (T : ParseShape) (pos_u pos_v : TreePos) : TreePos :=
  match T.subtree? pos_u with
  | some S => findQuotSplitAux (T.degAt pos_u + T.degAt pos_v) pos_u S (pos_v.drop pos_u.length)
  | none => pos_u

/-- Specification of `findQuotSplit`: produces a `.mul L R` node `pos_m` along `pos_u -> pos_v`
with `2 * (L.leafCount + R.leafCount) > T.degAt pos_u + T.degAt pos_v` and child toward `pos_v`
of degree `≤ (T.degAt pos_u + T.degAt pos_v) / 2`. -/
theorem findQuotSplit_spec (T : ParseShape) (pos_u pos_v : TreePos)
    (hvu : T.ValidPos pos_u) (hvv : T.ValidPos pos_v)
    (hpref : pos_u <+: pos_v) (hlt : T.degAt pos_v < T.degAt pos_u) :
    let m := findQuotSplit T pos_u pos_v
    pos_u <+: m ∧ m <+: pos_v ∧ T.ValidPos m ∧
      ∃ L R, T.subtree? m = some (.mul L R) ∧
        2 * (L.leafCount + R.leafCount) > T.degAt pos_u + T.degAt pos_v ∧
        ((m ++ [.mulLeft] <+: pos_v ∧ 2 * L.leafCount ≤ T.degAt pos_u + T.degAt pos_v) ∨
         (m ++ [.mulRight] <+: pos_v ∧ 2 * R.leafCount ≤ T.degAt pos_u + T.degAt pos_v)) := by
  unfold findQuotSplit
  cases hsub : T.subtree? pos_u with
  | none => simp [ParseShape.ValidPos, hsub] at hvu
  | some S =>
      rcases hpref with ⟨suf, hsuf⟩
      have hdrop : pos_v.drop pos_u.length = suf := by rw [← hsuf, List.drop_left]
      have hvp' : S.ValidPos suf := by
        unfold ParseShape.ValidPos at hvv ⊢
        rw [← hsuf, ParseShape.subtree?_append, hsub] at hvv; exact hvv
      have hdegv : S.degAt suf = T.degAt pos_v := by
        rw [← hsuf, ParseShape.degAt, ParseShape.degAt, ParseShape.subtree?_append, hsub]
        simp
      have hle : S.leafCount ≤ T.degAt pos_u := by simp [ParseShape.degAt, hsub]
      have hgt : 2 * S.leafCount > T.degAt pos_u + T.degAt pos_v := by
        simp only [ParseShape.degAt, hsub] at hlt ⊢; omega
      rw [hdrop]
      have hres := findQuotSplitAux_spec T (T.degAt pos_u) (T.degAt pos_v) S pos_u suf
        hsub hvp' hdegv hle hgt
      rcases hres with ⟨hpm, hvm, L, R, hLR, h1, hdir⟩
      have hmv : findQuotSplitAux (T.degAt pos_u + T.degAt pos_v) pos_u S suf <+: pos_v := by
        rcases hdir with ⟨hl, _⟩ | ⟨hr, _⟩
        · exact (List.prefix_append _ _).trans (hsuf ▸ hl)
        · exact (List.prefix_append _ _).trans (hsuf ▸ hr)
      exact ⟨hpm, hmv, hvm, L, R, hLR, h1, by rcases hdir with ⟨hch, h2⟩ | ⟨hch, h2⟩ <;>
        [left; right] <;> exact ⟨hsuf ▸ hch, h2⟩⟩

/-! ## Section 3: Self-Contained `OtimesFrag` Circuit Combinators -/

private def shiftOtimesGate {F : Type*} {n : Nat} (off : Nat) :
    OtimesGate F n → OtimesGate F n
  | .var v => .var v
  | .sum terms => .sum (terms.map fun (c, ch) => (c, ch + off))
  | .mul p l r => .mul p (l + off) (r + off)

private theorem shiftOtimesGate_validBelow {F : Type*} {n : Nat} (off : Nat)
    {i : Nat} {g : OtimesGate F n} (hwf : g.ValidBelow i) :
    (shiftOtimesGate off g).ValidBelow (i + off) := by
  cases g with
  | var _ => trivial
  | sum terms =>
      intro t ht
      simp only [List.mem_map] at ht
      rcases ht with ⟨⟨c, ch⟩, hm, rfl⟩
      exact Nat.add_lt_add_right (hwf _ hm) off
  | mul p l r =>
      exact ⟨Nat.add_lt_add_right hwf.1 off, Nat.add_lt_add_right hwf.2 off⟩

private theorem otimesEvalFuel_shift_append {F : Type*} [Semiring F] {n : Nat}
    (pre subGates : List (OtimesGate F n))
    (hwf : ∀ {i : Nat} {g : OtimesGate F n}, subGates[i]? = some g → g.ValidBelow i) :
    ∀ k f₁ f₂, k < subGates.length → k < f₁ → k < f₂ →
      otimesEvalFuel (pre ++ subGates.map (shiftOtimesGate pre.length)) f₁ (pre.length + k) =
        otimesEvalFuel subGates f₂ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro f₁ f₂ hk hf₁ hf₂
      cases f₁ with
      | zero => omega
      | succ m₁ =>
          cases f₂ with
          | zero => omega
          | succ m₂ =>
              have hget : (pre ++ subGates.map (shiftOtimesGate pre.length))[pre.length + k]? =
                  (subGates[k]?).map (shiftOtimesGate pre.length) := by
                rw [List.getElem?_append_right (by omega)]
                simp [List.getElem?_map]
              simp only [otimesEvalFuel, hget]
              cases hg : subGates[k]? with
              | none => rfl
              | some gate =>
                  cases gate with
                  | var _ => rfl
                  | sum terms =>
                      simp only [Option.map_some, shiftOtimesGate]
                      rw [List.map_map]
                      congr 1; refine List.map_congr_left fun t ht => ?_
                      have hlt := hwf hg t ht
                      dsimp only [Function.comp_def]
                      have hrec := ih t.2 hlt m₁ m₂ (by omega) (by omega) (by omega)
                      rw [Nat.add_comm t.2 pre.length, hrec]
                  | mul p l r =>
                      rcases hwf hg with ⟨hl, hr⟩
                      simp only [Option.map_some, shiftOtimesGate]
                      have ihl := ih l hl m₁ m₂ (by omega) (by omega) (by omega)
                      have ihr := ih r hr m₁ m₂ (by omega) (by omega) (by omega)
                      rw [Nat.add_comm l pre.length, Nat.add_comm r pre.length, ihl, ihr]

/-- Modular multi-output `UPT ⊗`-circuit fragment carrying exact shape, typing, width,
fan-in, and algebraic evaluation invariants. -/
structure OtimesFrag (F : Type*) [Semiring F] (n : Nat) (Key : Type)
    (maxW maxFanIn : Nat) : Type _ where
  -- Topologically sorted gate list.
  gates : List (OtimesGate F n)
  -- Every gate references strictly earlier gates.
  wf : ∀ {i : Nat} {g : OtimesGate F n}, gates[i]? = some g → g.ValidBelow i
  -- Underlying `OtimesShape` of all output gates.
  shape : OtimesShape
  -- Well-formedness of `shape`.
  shape_wf : shape.WF
  -- Position map assigning each gate to a node of `shape`.
  typeOf : Nat → TreePos
  -- Every gate index is validly positioned in `shape.toParseShape`.
  gate_validPos : ∀ g < gates.length, shape.toParseShape.ValidPos (typeOf g)
  -- Variable gates sit only at leaf positions.
  var_leaf : ∀ g v, gates[g]? = some (.var v) → shape.subtree? (typeOf g) = some .leaf
  -- Sum gates sit at `.sum` positions and wire to `.sumChild`.
  sum_step : ∀ g terms, gates[g]? = some (.sum terms) →
    (∃ S', shape.subtree? (typeOf g) = some (.sum S')) ∧
    ∀ t ∈ terms, typeOf t.2 = typeOf g ++ [.sumChild]
  -- Multiplication gates sit at `.mul` positions and wire to `.mulLeft`/`.mulRight`.
  mul_step : ∀ g p l r, gates[g]? = some (.mul p l r) →
    (∃ L R, shape.subtree? (typeOf g) = some (.mul p L R)) ∧
    typeOf l = typeOf g ++ [.mulLeft] ∧ typeOf r = typeOf g ++ [.mulRight]
  -- At most `maxW` gates occupy any position in `shape`.
  width_bound : ∀ pos : TreePos,
    (Finset.range gates.length |>.filter (fun g => typeOf g = pos)).card ≤ maxW
  -- Every sum gate has fan-in at most `maxFanIn`.
  fanin_bound : ∀ (g : Nat) (terms : List (F × Nat)),
    gates[g]? = some (OtimesGate.sum terms) → terms.length ≤ maxFanIn
  -- Active output keys.
  keys : List Key
  -- Output gate index for each key.
  outIdx : Key → Nat
  -- Output gate index is in bounds for every active key.
  out_lt : ∀ k ∈ keys, outIdx k < gates.length
  -- Every output gate is typed at the root `[]`.
  out_pos : ∀ k ∈ keys, typeOf (outIdx k) = []
  -- Target non-commutative polynomial per key.
  val : Key → NCPoly F n
  -- Correctness of every output gate evaluation.
  eval_ok : ∀ k ∈ keys, otimesEvalFuel gates (outIdx k + 1) (outIdx k) = val k

/-- Leaf fragment (`shape = .leaf`) allocating `.var` gates for `leaves : List (Key × Fin n)`. -/
noncomputable def mkLeafFrag {F : Type*} [Semiring F] {n : Nat} {Key : Type} [DecidableEq Key]
    {maxW maxFanIn : Nat} (leaves : List (Key × Fin n))
    (hlen : leaves.length ≤ maxW) :
    OtimesFrag F n Key maxW maxFanIn where
  gates := leaves.map fun p => .var p.2
  wf := by
    intro i g hg
    simp only [List.getElem?_map] at hg
    cases hp : leaves[i]? with
    | none => simp [hp] at hg
    | some p => rw [hp] at hg; simp at hg; subst hg; trivial
  shape := .leaf
  shape_wf := trivial
  typeOf := fun _ => []
  gate_validPos := fun _ _ => by
    simp [OtimesShape.toParseShape, ParseShape.ValidPos, ParseShape.subtree?]
  var_leaf := fun _ _ _ => rfl
  sum_step := fun g terms hg => by
    simp only [List.getElem?_map] at hg
    cases hp : leaves[g]? with
    | none => simp [hp] at hg
    | some p => rw [hp] at hg; simp at hg
  mul_step := fun g p l r hg => by
    simp only [List.getElem?_map] at hg
    cases hp : leaves[g]? with
    | none => simp [hp] at hg
    | some q => rw [hp] at hg; simp at hg
  width_bound := fun pos => by
    by_cases hp : pos = []
    · subst hp; simp only [List.length_map]
      exact le_trans (Finset.card_filter_le _ _) (by simp [hlen])
    · rw [Finset.filter_eq_empty_iff.mpr (fun _ _ => Ne.symm hp), Finset.card_empty]
      exact Nat.zero_le _
  fanin_bound := fun g terms hg => by
    simp only [List.getElem?_map] at hg
    cases hp : leaves[g]? with
    | none => simp [hp] at hg
    | some p => rw [hp] at hg; simp at hg
  keys := leaves.map Prod.fst
  outIdx := fun k => (leaves.map Prod.fst).idxOf k
  out_lt := fun k hk => by
    simp only [List.length_map]; simpa using List.idxOf_lt_length_of_mem hk
  out_pos := fun _ _ => rfl
  val := fun k =>
    match leaves[(leaves.map Prod.fst).idxOf k]? with
    | some p => ncVar F p.2
    | none => 0
  eval_ok := fun k hk => by
    have hlt : (leaves.map Prod.fst).idxOf k < leaves.length := by
      simpa using List.idxOf_lt_length_of_mem hk
    have hgate : (leaves.map fun p => OtimesGate.var (F := F) p.2)[(leaves.map Prod.fst).idxOf k]? =
        some (.var leaves[(leaves.map Prod.fst).idxOf k].2) := by
      rw [List.getElem?_map, List.getElem?_eq_getElem hlt]; rfl
    conv_lhs => unfold otimesEvalFuel
    rw [hgate, List.getElem?_eq_getElem hlt]

private theorem mkLeafFrag_val {F : Type*} [Semiring F] {n : Nat}
    {Key : Type} [DecidableEq Key] {maxW maxFanIn : Nat}
    (leaves : List (Key × Fin n)) (hnodup : (leaves.map Prod.fst).Nodup)
    (hlen : leaves.length ≤ maxW) {k : Key} {v : Fin n} (hmem : (k, v) ∈ leaves) :
    (mkLeafFrag (F := F) (maxW := maxW) (maxFanIn := maxFanIn) leaves hlen).val k =
      ncVar F v := by
  rcases List.mem_iff_getElem.mp hmem with ⟨i, hi, hiv⟩
  have hki : (leaves.map Prod.fst)[i]'(by simp [hi]) = k := by simp [hiv]
  have hidx : (leaves.map Prod.fst).idxOf k = i := by
    rw [← hki]; exact List.Nodup.idxOf_getElem hnodup i (by simp [hi])
  dsimp only [mkLeafFrag]
  rw [hidx, List.getElem?_eq_getElem hi, hiv]

/-- Prepend a layer of `.sum` gates (`shape = .sum sub.shape`) over `sub`, shifting `sub`'s
internal positions under `.sumChild :: _`. -/
noncomputable def prependSumFrag {F : Type*} [Semiring F] {n : Nat}
    {Key SubKey : Type} [DecidableEq Key] {maxW maxFanIn : Nat}
    (sub : OtimesFrag F n SubKey maxW maxFanIn)
    (rows : List (Key × List (F × SubKey)))
    (hlen : rows.length ≤ maxW)
    (hrows : ∀ r ∈ rows, r.2.length ≤ maxFanIn ∧ ∀ x ∈ r.2, x.2 ∈ sub.keys) :
    OtimesFrag F n Key maxW maxFanIn where
  gates := sub.gates ++ rows.map fun r => .sum (r.2.map fun (c, sk) => (c, sub.outIdx sk))
  wf := by
    intro i g hg
    by_cases hi : i < sub.gates.length
    · rw [List.getElem?_append_left hi] at hg; exact sub.wf hg
    · rw [List.getElem?_append_right (by omega), List.getElem?_map] at hg
      cases hr : rows[i - sub.gates.length]? with
      | none => simp [hr] at hg
      | some row =>
          rw [hr] at hg; simp only [Option.map_some, Option.some.injEq] at hg; subst hg
          intro t ht; simp only [List.mem_map] at ht
          rcases ht with ⟨⟨c, sk⟩, hmem, rfl⟩
          have hsk := (hrows row (List.mem_of_getElem? hr)).2 (c, sk) hmem
          exact lt_of_lt_of_le (sub.out_lt sk hsk) (by omega)
  shape := .sum sub.shape
  shape_wf := sub.shape_wf
  typeOf := fun g => if g < sub.gates.length then .sumChild :: sub.typeOf g else []
  gate_validPos := fun g hg => by
    by_cases hlt : g < sub.gates.length
    · simp only [hlt, ↓reduceIte, OtimesShape.toParseShape, ParseShape.ValidPos,
        ParseShape.subtree?]
      exact sub.gate_validPos g hlt
    · simp only [hlt, ↓reduceIte, OtimesShape.toParseShape, ParseShape.ValidPos,
        ParseShape.subtree?, Option.isSome_some]
  var_leaf := fun g v hg => by
    by_cases hlt : g < sub.gates.length
    · rw [List.getElem?_append_left hlt] at hg
      simp only [hlt, ↓reduceIte, OtimesShape.subtree?]
      exact sub.var_leaf g v hg
    · rw [List.getElem?_append_right (by omega), List.getElem?_map] at hg
      cases hr : rows[g - sub.gates.length]? with
      | none => simp [hr] at hg
      | some row => rw [hr] at hg; simp at hg
  sum_step := fun g terms hg => by
    by_cases hlt : g < sub.gates.length
    · rw [List.getElem?_append_left hlt] at hg
      rcases sub.sum_step g terms hg with ⟨⟨S', hS'⟩, hch⟩
      simp only [hlt, ↓reduceIte, OtimesShape.subtree?, List.cons_append]
      refine ⟨⟨S', hS'⟩, fun t ht => ?_⟩
      have ht_lt : t.2 < g := sub.wf hg t ht
      have ht_sub : t.2 < sub.gates.length := by omega
      simp only [ht_sub, ↓reduceIte, hch t ht]
    · rw [List.getElem?_append_right (by omega), List.getElem?_map] at hg
      cases hr : rows[g - sub.gates.length]? with
      | none => simp [hr] at hg
      | some row =>
          rw [hr] at hg; simp only [Option.map_some, Option.some.injEq, OtimesGate.sum.injEq] at hg
          subst hg
          simp only [hlt, ↓reduceIte, OtimesShape.subtree?, List.nil_append]
          refine ⟨⟨sub.shape, rfl⟩, fun t ht => ?_⟩
          simp only [List.mem_map] at ht
          rcases ht with ⟨⟨c, sk⟩, hmem, rfl⟩
          have hsk := (hrows row (List.mem_of_getElem? hr)).2 (c, sk) hmem
          simp only [sub.out_lt sk hsk, ↓reduceIte, sub.out_pos sk hsk]
  mul_step := fun g p l r hg => by
    by_cases hlt : g < sub.gates.length
    · rw [List.getElem?_append_left hlt] at hg
      rcases sub.mul_step g p l r hg with ⟨⟨L, R, hLR⟩, hl, hr⟩
      have hl_lt := (sub.wf hg).1
      have hr_lt := (sub.wf hg).2
      simp only [hlt, show l < sub.gates.length by omega,
        show r < sub.gates.length by omega, ↓reduceIte, OtimesShape.subtree?, List.cons_append]
      exact ⟨⟨L, R, hLR⟩, congrArg (.sumChild :: ·) hl, congrArg (.sumChild :: ·) hr⟩
    · rw [List.getElem?_append_right (by omega), List.getElem?_map] at hg
      cases hrow : rows[g - sub.gates.length]? with
      | none => simp [hrow] at hg
      | some row => rw [hrow] at hg; simp at hg
  width_bound := fun pos => by
    cases pos with
    | nil =>
        have hsub : (Finset.range (sub.gates.length + rows.length)).filter
            (fun g => (if g < sub.gates.length then TreeDir.sumChild :: sub.typeOf g else []) =
              []) ⊆
            (Finset.range rows.length).image (sub.gates.length + ·) := by
          intro g hg
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image] at hg ⊢
          by_cases hlt : g < sub.gates.length
          · simp [hlt] at hg
          · exact ⟨g - sub.gates.length, by omega, by omega⟩
        simp only [List.length_append, List.length_map]
        exact le_trans (Finset.card_le_card hsub)
          (le_trans Finset.card_image_le (by simpa using hlen))
    | cons d rest =>
        cases d with
        | sumChild =>
            have hsub : (Finset.range (sub.gates.length + rows.length)).filter
                (fun g => (if g < sub.gates.length then TreeDir.sumChild :: sub.typeOf g else []) =
                  TreeDir.sumChild :: rest) ⊆
                (Finset.range sub.gates.length).filter (fun g => sub.typeOf g = rest) := by
              intro g hg
              simp only [Finset.mem_filter, Finset.mem_range] at hg ⊢
              by_cases hlt : g < sub.gates.length
              · simp only [hlt, ↓reduceIte, List.cons.injEq, true_and] at hg
                exact ⟨hlt, hg.2⟩
              · simp [hlt] at hg
            simp only [List.length_append, List.length_map]
            exact le_trans (Finset.card_le_card hsub) (sub.width_bound rest)
        | mulLeft =>
            have hemp : (Finset.range (sub.gates.length + rows.length)).filter
                (fun g => (if g < sub.gates.length then TreeDir.sumChild :: sub.typeOf g else []) =
                  TreeDir.mulLeft :: rest) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro g _ h; by_cases hlt : g < sub.gates.length <;> simp [hlt] at h
            simp only [List.length_append, List.length_map, hemp, Finset.card_empty]
            exact Nat.zero_le _
        | mulRight =>
            have hemp : (Finset.range (sub.gates.length + rows.length)).filter
                (fun g => (if g < sub.gates.length then TreeDir.sumChild :: sub.typeOf g else []) =
                  TreeDir.mulRight :: rest) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro g _ h; by_cases hlt : g < sub.gates.length <;> simp [hlt] at h
            simp only [List.length_append, List.length_map, hemp, Finset.card_empty]
            exact Nat.zero_le _
  fanin_bound := fun g terms hg => by
    by_cases hlt : g < sub.gates.length
    · rw [List.getElem?_append_left hlt] at hg; exact sub.fanin_bound g terms hg
    · rw [List.getElem?_append_right (by omega), List.getElem?_map] at hg
      cases hr : rows[g - sub.gates.length]? with
      | none => simp [hr] at hg
      | some row =>
          rw [hr] at hg; simp only [Option.map_some, Option.some.injEq, OtimesGate.sum.injEq] at hg
          subst hg; simp [(hrows row (List.mem_of_getElem? hr)).1]
  keys := rows.map Prod.fst
  outIdx := fun k => sub.gates.length + (rows.map Prod.fst).idxOf k
  out_lt := fun k hk => by
    have hlt : (rows.map Prod.fst).idxOf k < rows.length := by
      simpa using List.idxOf_lt_length_of_mem hk
    simp only [List.length_append, List.length_map]; omega
  out_pos := fun k hk => by
    have hnot : ¬ (sub.gates.length + (rows.map Prod.fst).idxOf k < sub.gates.length) := by omega
    simp [hnot]
  val := fun k =>
    match rows[(rows.map Prod.fst).idxOf k]? with
    | some row => (row.2.map fun (c, sk) => c • sub.val sk).sum
    | none => 0
  eval_ok := fun k hk => by
    have hlt : (rows.map Prod.fst).idxOf k < rows.length := by
      simpa using List.idxOf_lt_length_of_mem hk
    have hgate : (sub.gates ++ rows.map fun r => OtimesGate.sum
        (r.2.map fun (c, sk) => (c, sub.outIdx sk)))[sub.gates.length +
        (rows.map Prod.fst).idxOf k]? =
        some (.sum (rows[(rows.map Prod.fst).idxOf k].2.map fun (c, sk) =>
          (c, sub.outIdx sk))) := by
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        List.getElem?_map, List.getElem?_eq_getElem hlt]; rfl
    conv_lhs => unfold otimesEvalFuel
    rw [hgate, List.getElem?_eq_getElem hlt]
    dsimp only; rw [List.map_map]; congr 1
    refine List.map_congr_left fun x hx => ?_
    rcases x with ⟨c, sk⟩; dsimp only [Function.comp_def]
    have hsk := (hrows rows[(rows.map Prod.fst).idxOf k] (List.getElem_mem hlt)).2 (c, sk) hx
    have hst := (otimesFuel_stable sub.gates
      (rows.map fun r => .sum (r.2.map fun (c, sk) => (c, sub.outIdx sk))) sub.wf
      (sub.outIdx sk) (sub.gates.length + (rows.map Prod.fst).idxOf k) (sub.outIdx sk + 1)
      (sub.out_lt sk hsk) (lt_of_lt_of_le (sub.out_lt sk hsk) (by omega)) (by omega)).1
    rw [hst, sub.eval_ok sk hsk]

private theorem prependSumFrag_val {F : Type*} [Semiring F] {n : Nat}
    {Key SubKey : Type} [DecidableEq Key] {maxW maxFanIn : Nat}
    (sub : OtimesFrag F n SubKey maxW maxFanIn)
    (rows : List (Key × List (F × SubKey))) (hnodup : (rows.map Prod.fst).Nodup)
    (hlen : rows.length ≤ maxW)
    (hrows : ∀ r ∈ rows, r.2.length ≤ maxFanIn ∧ ∀ x ∈ r.2, x.2 ∈ sub.keys)
    {k : Key} {terms : List (F × SubKey)} (hmem : (k, terms) ∈ rows) :
    (prependSumFrag sub rows hlen hrows).val k = (terms.map fun (c, sk) => c • sub.val sk).sum := by
  rcases List.mem_iff_getElem.mp hmem with ⟨i, hi, hiv⟩
  have hki : (rows.map Prod.fst)[i]'(by simp [hi]) = k := by simp [hiv]
  have hidx : (rows.map Prod.fst).idxOf k = i := by
    rw [← hki]; exact List.Nodup.idxOf_getElem hnodup i (by simp [hi])
  dsimp only [prependSumFrag]
  rw [hidx, List.getElem?_eq_getElem hi, hiv]

/-- Binary `×_p`-product fragment combining `subL` (at `.mulLeft :: _`) and `subR`
(at `.mulRight :: _`) according to `triples : List (Key × KeyL × KeyR)`. -/
noncomputable def mkMulFrag {F : Type*} [Semiring F] {n : Nat}
    {Key KeyL KeyR : Type} [DecidableEq Key] {maxW maxFanIn : Nat}
    (p : Nat) (subL : OtimesFrag F n KeyL maxW maxFanIn)
    (subR : OtimesFrag F n KeyR maxW maxFanIn) (hp : p ≤ subR.shape.leafCount)
    (triples : List (Key × KeyL × KeyR))
    (hlen : triples.length ≤ maxW)
    (htr : ∀ tr ∈ triples, tr.2.1 ∈ subL.keys ∧ tr.2.2 ∈ subR.keys) :
    OtimesFrag F n Key maxW maxFanIn where
  gates := subL.gates ++ subR.gates.map (shiftOtimesGate subL.gates.length) ++
    triples.map fun (_, kl, kr) => .mul p (subL.outIdx kl) (subL.gates.length + subR.outIdx kr)
  wf := by
    intro i g hg
    by_cases hiL : i < subL.gates.length
    · rw [List.append_assoc, List.getElem?_append_left hiL] at hg; exact subL.wf hg
    · by_cases hiR : i < subL.gates.length + subR.gates.length
      · rw [List.getElem?_append_left (by simp [hiR]),
          List.getElem?_append_right (by omega), List.getElem?_map] at hg
        cases hrg : subR.gates[i - subL.gates.length]? with
        | none => simp [hrg] at hg
        | some rg =>
            rw [hrg] at hg; simp only [Option.map_some, Option.some.injEq] at hg; subst hg
            have hwfR := shiftOtimesGate_validBelow subL.gates.length (subR.wf hrg)
            rwa [Nat.sub_add_cancel (by omega)] at hwfR
      · rw [List.getElem?_append_right (by simp; omega), List.getElem?_map] at hg
        simp only [List.length_append, List.length_map] at hg
        cases ht : triples[i - (subL.gates.length + subR.gates.length)]? with
        | none => simp [ht] at hg
        | some tr =>
            rcases tr with ⟨k, kl, kr⟩
            rw [ht] at hg; simp only [Option.map_some, Option.some.injEq] at hg; subst hg
            have hm := htr (k, kl, kr) (List.mem_of_getElem? ht)
            have hkl_lt : subL.outIdx kl < subL.gates.length := subL.out_lt kl hm.1
            have hkr_lt : subR.outIdx kr < subR.gates.length := subR.out_lt kr hm.2
            exact ⟨by omega, by omega⟩
  shape := .mul p subL.shape subR.shape
  shape_wf := ⟨hp, subL.shape_wf, subR.shape_wf⟩
  typeOf := fun g =>
    if g < subL.gates.length then .mulLeft :: subL.typeOf g
    else if g < subL.gates.length + subR.gates.length then
      .mulRight :: subR.typeOf (g - subL.gates.length)
    else []
  gate_validPos := fun g hg => by
    by_cases hiL : g < subL.gates.length
    · simp only [hiL, ↓reduceIte, OtimesShape.toParseShape, ParseShape.ValidPos,
        ParseShape.subtree?]
      exact subL.gate_validPos g hiL
    · by_cases hiR : g < subL.gates.length + subR.gates.length
      · simp only [hiL, hiR, ↓reduceIte, OtimesShape.toParseShape, ParseShape.ValidPos,
          ParseShape.subtree?]
        exact subR.gate_validPos (g - subL.gates.length) (by omega)
      · simp only [hiL, hiR, ↓reduceIte, OtimesShape.toParseShape, ParseShape.ValidPos,
          ParseShape.subtree?, Option.isSome_some]
  var_leaf := fun g v hg => by
    by_cases hiL : g < subL.gates.length
    · rw [List.append_assoc, List.getElem?_append_left hiL] at hg
      simp only [hiL, ↓reduceIte, OtimesShape.subtree?]
      exact subL.var_leaf g v hg
    · by_cases hiR : g < subL.gates.length + subR.gates.length
      · rw [List.getElem?_append_left (by simp [hiR]),
          List.getElem?_append_right (by omega), List.getElem?_map] at hg
        cases hrg : subR.gates[g - subL.gates.length]? with
        | none => simp [hrg] at hg
        | some rg =>
            rw [hrg] at hg; simp only [Option.map_some, Option.some.injEq] at hg
            cases rg with
            | var v' =>
                simp only [shiftOtimesGate, OtimesGate.var.injEq] at hg; subst hg
                simp only [hiL, hiR, ↓reduceIte, OtimesShape.subtree?]
                exact subR.var_leaf _ v' hrg
            | sum _ | mul _ _ _ => simp [shiftOtimesGate] at hg
      · rw [List.getElem?_append_right (by simp; omega), List.getElem?_map] at hg
        simp only [List.length_append, List.length_map] at hg
        cases ht : triples[g - (subL.gates.length + subR.gates.length)]? with
        | none => simp [ht] at hg
        | some tr => rw [ht] at hg; simp at hg
  sum_step := fun g terms hg => by
    by_cases hiL : g < subL.gates.length
    · rw [List.append_assoc, List.getElem?_append_left hiL] at hg
      rcases subL.sum_step g terms hg with ⟨⟨S', hS'⟩, hch⟩
      simp only [hiL, ↓reduceIte, OtimesShape.subtree?, List.cons_append]
      refine ⟨⟨S', hS'⟩, fun t ht => ?_⟩
      have ht_lt : t.2 < g := subL.wf hg t ht
      have hts : t.2 < subL.gates.length := by omega
      simp only [hts, ↓reduceIte, hch t ht]
    · by_cases hiR : g < subL.gates.length + subR.gates.length
      · rw [List.getElem?_append_left (by simp [hiR]),
          List.getElem?_append_right (by omega), List.getElem?_map] at hg
        cases hrg : subR.gates[g - subL.gates.length]? with
        | none => simp [hrg] at hg
        | some rg =>
            rw [hrg] at hg; simp only [Option.map_some, Option.some.injEq] at hg
            cases rg with
            | var _ | mul _ _ _ => simp [shiftOtimesGate] at hg
            | sum termsR =>
                simp only [shiftOtimesGate, OtimesGate.sum.injEq] at hg; subst hg
                rcases subR.sum_step _ termsR hrg with ⟨⟨S', hS'⟩, hch⟩
                simp only [hiL, hiR, ↓reduceIte, OtimesShape.subtree?, List.cons_append]
                refine ⟨⟨S', hS'⟩, fun t ht => ?_⟩
                simp only [List.mem_map] at ht; rcases ht with ⟨⟨c, ch⟩, hcm, rfl⟩
                have hlt_ch := subR.wf hrg (c, ch) hcm
                have hnotL : ¬ (ch + subL.gates.length < subL.gates.length) := by omega
                have hltR : ch + subL.gates.length < subL.gates.length + subR.gates.length := by
                  omega
                simp only [hnotL, hltR, ↓reduceIte, Nat.add_sub_cancel, hch (c, ch) hcm]
      · rw [List.getElem?_append_right (by simp; omega), List.getElem?_map] at hg
        simp only [List.length_append, List.length_map] at hg
        cases ht : triples[g - (subL.gates.length + subR.gates.length)]? with
        | none => simp [ht] at hg
        | some tr => rw [ht] at hg; simp at hg
  mul_step := fun g p' l r hg => by
    by_cases hiL : g < subL.gates.length
    · rw [List.append_assoc, List.getElem?_append_left hiL] at hg
      rcases subL.mul_step g p' l r hg with ⟨⟨L, R, hLR⟩, hl, hr⟩
      rcases subL.wf hg with ⟨hl_lt, hr_lt⟩
      have hl_s : l < subL.gates.length := by omega
      have hr_s : r < subL.gates.length := by omega
      simp only [hiL, hl_s, hr_s, ↓reduceIte, OtimesShape.subtree?, List.cons_append,
        List.cons.injEq, true_and]
      exact ⟨⟨L, R, hLR⟩, hl, hr⟩
    · by_cases hiR : g < subL.gates.length + subR.gates.length
      · rw [List.getElem?_append_left (by simp [hiR]),
          List.getElem?_append_right (by omega), List.getElem?_map] at hg
        cases hrg : subR.gates[g - subL.gates.length]? with
        | none => simp [hrg] at hg
        | some rg =>
            rw [hrg] at hg; simp only [Option.map_some, Option.some.injEq] at hg
            cases rg with
            | var _ | sum _ => simp [shiftOtimesGate] at hg
            | mul pR lR rR =>
                simp only [shiftOtimesGate, OtimesGate.mul.injEq] at hg
                rcases hg with ⟨rfl, rfl, rfl⟩
                rcases subR.mul_step _ pR lR rR hrg with ⟨⟨L, R, hLR⟩, hl, hr⟩
                rcases subR.wf hrg with ⟨hlR, hrR⟩
                have hnl : ¬ (lR + subL.gates.length < subL.gates.length) := by omega
                have hnr : ¬ (rR + subL.gates.length < subL.gates.length) := by omega
                have hrl : lR + subL.gates.length < subL.gates.length + subR.gates.length := by
                  omega
                have hrr : rR + subL.gates.length < subL.gates.length + subR.gates.length := by
                  omega
                simp only [hiL, hiR, hnl, hnr, hrl, hrr, ↓reduceIte, Nat.add_sub_cancel,
                  OtimesShape.subtree?, List.cons_append, List.cons.injEq, true_and]
                exact ⟨⟨L, R, hLR⟩, hl, hr⟩
      · rw [List.getElem?_append_right (by simp; omega), List.getElem?_map] at hg
        simp only [List.length_append, List.length_map] at hg
        cases ht : triples[g - (subL.gates.length + subR.gates.length)]? with
        | none => simp [ht] at hg
        | some tr =>
            rw [ht] at hg; simp only [Option.map_some, Option.some.injEq, OtimesGate.mul.injEq] at hg
            rcases hg with ⟨rfl, rfl, rfl⟩
            have hm := htr tr (List.mem_of_getElem? ht)
            have hnR : ¬ (subL.gates.length + subR.outIdx tr.2.2 < subL.gates.length) := by omega
            have hltR : subL.gates.length + subR.outIdx tr.2.2 <
                subL.gates.length + subR.gates.length := by
              have := subR.out_lt _ hm.2; omega
            simp only [hiL, hiR, subL.out_lt _ hm.1, hnR, hltR, ↓reduceIte,
              Nat.add_sub_cancel_left, OtimesShape.subtree?, List.nil_append]
            exact ⟨⟨subL.shape, subR.shape, rfl⟩,
              congrArg (.mulLeft :: ·) (subL.out_pos _ hm.1),
              congrArg (.mulRight :: ·) (subR.out_pos _ hm.2)⟩
  width_bound := fun pos => by
    cases pos with
    | nil =>
        have hsub : (Finset.range (subL.gates.length + subR.gates.length + triples.length)).filter
            (fun g => (if g < subL.gates.length then TreeDir.mulLeft :: subL.typeOf g
              else if g < subL.gates.length + subR.gates.length then
                TreeDir.mulRight :: subR.typeOf (g - subL.gates.length)
              else []) = []) ⊆
            (Finset.range triples.length).image ((subL.gates.length + subR.gates.length) + ·) := by
          intro g hg
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image] at hg ⊢
          by_cases hiL : g < subL.gates.length
          · simp [hiL] at hg
          · by_cases hiR : g < subL.gates.length + subR.gates.length
            · simp [hiL, hiR] at hg
            · exact ⟨g - (subL.gates.length + subR.gates.length), by omega, by omega⟩
        simp only [List.length_append, List.length_map]
        exact le_trans (Finset.card_le_card hsub)
          (le_trans Finset.card_image_le (by simpa using hlen))
    | cons d rest =>
        cases d with
        | sumChild =>
            have hemp : (Finset.range (subL.gates.length + subR.gates.length + triples.length)).filter
                (fun g => (if g < subL.gates.length then TreeDir.mulLeft :: subL.typeOf g
                  else if g < subL.gates.length + subR.gates.length then
                    TreeDir.mulRight :: subR.typeOf (g - subL.gates.length)
                  else []) = TreeDir.sumChild :: rest) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro g _ h
              by_cases hiL : g < subL.gates.length
              · simp [hiL] at h
              · by_cases hiR : g < subL.gates.length + subR.gates.length <;> simp [hiL, hiR] at h
            simp only [List.length_append, List.length_map, hemp, Finset.card_empty]
            exact Nat.zero_le _
        | mulLeft =>
            have hsub : (Finset.range (subL.gates.length + subR.gates.length + triples.length)).filter
                (fun g => (if g < subL.gates.length then TreeDir.mulLeft :: subL.typeOf g
                  else if g < subL.gates.length + subR.gates.length then
                    TreeDir.mulRight :: subR.typeOf (g - subL.gates.length)
                  else []) = TreeDir.mulLeft :: rest) ⊆
                (Finset.range subL.gates.length).filter (fun g => subL.typeOf g = rest) := by
              intro g hg
              simp only [Finset.mem_filter, Finset.mem_range] at hg ⊢
              by_cases hiL : g < subL.gates.length
              · simp only [hiL, ↓reduceIte, List.cons.injEq, true_and] at hg
                exact ⟨hiL, hg.2⟩
              · by_cases hiR : g < subL.gates.length + subR.gates.length <;> simp [hiL, hiR] at hg
            simp only [List.length_append, List.length_map]
            exact le_trans (Finset.card_le_card hsub) (subL.width_bound rest)
        | mulRight =>
            have hsub : (Finset.range (subL.gates.length + subR.gates.length + triples.length)).filter
                (fun g => (if g < subL.gates.length then TreeDir.mulLeft :: subL.typeOf g
                  else if g < subL.gates.length + subR.gates.length then
                    TreeDir.mulRight :: subR.typeOf (g - subL.gates.length)
                  else []) = TreeDir.mulRight :: rest) ⊆
                ((Finset.range subR.gates.length).filter (fun g => subR.typeOf g = rest)).image
                  (subL.gates.length + ·) := by
              intro g hg
              simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image] at hg ⊢
              by_cases hiL : g < subL.gates.length
              · simp [hiL] at hg
              · by_cases hiR : g < subL.gates.length + subR.gates.length
                · simp only [hiL, hiR, ↓reduceIte, List.cons.injEq, true_and] at hg
                  exact ⟨g - subL.gates.length, ⟨by omega, hg.2⟩, by omega⟩
                · simp [hiL, hiR] at hg
            simp only [List.length_append, List.length_map]
            exact le_trans (Finset.card_le_card hsub)
              (le_trans Finset.card_image_le (subR.width_bound rest))
  fanin_bound := fun g terms hg => by
    by_cases hiL : g < subL.gates.length
    · rw [List.append_assoc, List.getElem?_append_left hiL] at hg; exact subL.fanin_bound g terms hg
    · by_cases hiR : g < subL.gates.length + subR.gates.length
      · rw [List.getElem?_append_left (by simp [hiR]),
          List.getElem?_append_right (by omega), List.getElem?_map] at hg
        cases hrg : subR.gates[g - subL.gates.length]? with
        | none => simp [hrg] at hg
        | some rg =>
            rw [hrg] at hg; simp only [Option.map_some, Option.some.injEq] at hg
            cases rg with
            | var _ | mul _ _ _ => simp [shiftOtimesGate] at hg
            | sum termsR =>
                simp only [shiftOtimesGate, OtimesGate.sum.injEq] at hg; subst hg
                simpa using subR.fanin_bound _ termsR hrg
      · rw [List.getElem?_append_right (by simp; omega), List.getElem?_map] at hg
        simp only [List.length_append, List.length_map] at hg
        cases ht : triples[g - (subL.gates.length + subR.gates.length)]? with
        | none => simp [ht] at hg
        | some tr => rw [ht] at hg; simp at hg
  keys := triples.map Prod.fst
  outIdx := fun k => (subL.gates.length + subR.gates.length) + (triples.map Prod.fst).idxOf k
  out_lt := fun k hk => by
    have hlt : (triples.map Prod.fst).idxOf k < triples.length := by
      simpa using List.idxOf_lt_length_of_mem hk
    simp only [List.length_append, List.length_map]; omega
  out_pos := fun k hk => by
    have h1 : ¬ (subL.gates.length + subR.gates.length + (triples.map Prod.fst).idxOf k <
        subL.gates.length) := by omega
    have h2 : ¬ (subL.gates.length + subR.gates.length + (triples.map Prod.fst).idxOf k <
        subL.gates.length + subR.gates.length) := by omega
    simp [h1, h2]
  val := fun k =>
    match triples[(triples.map Prod.fst).idxOf k]? with
    | some tr => xProd p (subL.val tr.2.1) (subR.val tr.2.2)
    | none => 0
  eval_ok := fun k hk => by
    have hlt : (triples.map Prod.fst).idxOf k < triples.length := by
      simpa using List.idxOf_lt_length_of_mem hk
    have hm := htr triples[(triples.map Prod.fst).idxOf k] (List.getElem_mem hlt)
    set kl := triples[(triples.map Prod.fst).idxOf k].2.1
    set kr := triples[(triples.map Prod.fst).idxOf k].2.2
    have hgate : (subL.gates ++ subR.gates.map (shiftOtimesGate subL.gates.length) ++
        triples.map fun (_, kl, kr) => OtimesGate.mul (F := F) p (subL.outIdx kl)
          (subL.gates.length + subR.outIdx kr))[subL.gates.length + subR.gates.length +
        (triples.map Prod.fst).idxOf k]? =
        some (.mul p (subL.outIdx kl) (subL.gates.length + subR.outIdx kr)) := by
      rw [List.getElem?_append_right (by simp)]
      simp only [List.length_append, List.length_map, Nat.add_sub_cancel_left,
        List.getElem?_map, List.getElem?_eq_getElem hlt]; rfl
    conv_lhs => unfold otimesEvalFuel
    rw [hgate, List.getElem?_eq_getElem hlt]; dsimp only
    have hL_st := (otimesFuel_stable subL.gates
      (subR.gates.map (shiftOtimesGate subL.gates.length) ++
        triples.map fun (_, kl, kr) => .mul p (subL.outIdx kl)
          (subL.gates.length + subR.outIdx kr)) subL.wf
      (subL.outIdx kl) (subL.gates.length + subR.gates.length + (triples.map Prod.fst).idxOf k)
      (subL.outIdx kl + 1) (subL.out_lt kl hm.1)
      (lt_of_lt_of_le (subL.out_lt kl hm.1) (by omega)) (by omega)).1
    rw [← List.append_assoc] at hL_st
    have hR_pre := otimesFuel_stable (subL.gates ++ subR.gates.map (shiftOtimesGate subL.gates.length))
      (triples.map fun (_, kl, kr) => OtimesGate.mul (F := F) p (subL.outIdx kl)
        (subL.gates.length + subR.outIdx kr))
      (by
        intro i g hg
        by_cases hiL : i < subL.gates.length
        · rw [List.getElem?_append_left hiL] at hg; exact subL.wf hg
        · rw [List.getElem?_append_right (by omega), List.getElem?_map] at hg
          cases hrg : subR.gates[i - subL.gates.length]? with
          | none => simp [hrg] at hg
          | some rg =>
              rw [hrg] at hg; simp only [Option.map_some, Option.some.injEq] at hg; subst hg
              have hwfR := shiftOtimesGate_validBelow subL.gates.length (subR.wf hrg)
              rwa [Nat.sub_add_cancel (by omega)] at hwfR)
      (subL.gates.length + subR.outIdx kr)
      (subL.gates.length + subR.gates.length + (triples.map Prod.fst).idxOf k)
      (subL.gates.length + subR.outIdx kr + 1)
      (by simp only [List.length_append, List.length_map]; have := subR.out_lt kr hm.2; omega)
      (by have := subR.out_lt kr hm.2; omega) (by omega)
    have hR_sh := otimesEvalFuel_shift_append subL.gates subR.gates subR.wf
      (subR.outIdx kr) (subL.gates.length + subR.outIdx kr + 1) (subR.outIdx kr + 1)
      (subR.out_lt kr hm.2) (by omega) (by omega)
    rw [hL_st, hR_pre.1, hR_sh, subL.eval_ok kl hm.1, subR.eval_ok kr hm.2]

private theorem mkMulFrag_val {F : Type*} [Semiring F] {n : Nat}
    {Key KeyL KeyR : Type} [DecidableEq Key] {maxW maxFanIn : Nat}
    (p : Nat) (subL : OtimesFrag F n KeyL maxW maxFanIn)
    (subR : OtimesFrag F n KeyR maxW maxFanIn) (hp : p ≤ subR.shape.leafCount)
    (triples : List (Key × KeyL × KeyR)) (hnodup : (triples.map Prod.fst).Nodup)
    (hlen : triples.length ≤ maxW)
    (htr : ∀ tr ∈ triples, tr.2.1 ∈ subL.keys ∧ tr.2.2 ∈ subR.keys)
    {k : Key} {kl : KeyL} {kr : KeyR} (hmem : (k, kl, kr) ∈ triples) :
    (mkMulFrag p subL subR hp triples hlen htr).val k = xProd p (subL.val kl) (subR.val kr) := by
  rcases List.mem_iff_getElem.mp hmem with ⟨i, hi, hiv⟩
  have hki : (triples.map Prod.fst)[i]'(by simp [hi]) = k := by simp [hiv]
  have hidx : (triples.map Prod.fst).idxOf k = i := by
    rw [← hki]; exact List.Nodup.idxOf_getElem hnodup i (by simp [hi])
  dsimp only [mkMulFrag]
  rw [hidx, List.getElem?_eq_getElem hi, hiv]

/-! ## Section 4: Coupled Depth Reduction (`Lemma 3.2`), `Theorem 1.4`, and `Corollary 3.7` -/

/-- Convert an `OtimesFrag` and an active key `k ∈ frag.keys` into a standalone
`UPTOtimesCircuit F n`. -/
noncomputable def OtimesFrag.toCircuit {F : Type*} [Semiring F] {n : Nat}
    {Key : Type} {maxW maxFanIn : Nat}
    (frag : OtimesFrag F n Key maxW maxFanIn) (k : Key) (hk : k ∈ frag.keys) :
    UPTOtimesCircuit F n where
  gates := frag.gates
  out := frag.outIdx k
  out_lt := frag.out_lt k hk
  wf := frag.wf

/-- `OtimesFrag.toCircuit` satisfies `TypedOtimesUPT` with shape `frag.shape` and width
`maxW`. -/
theorem OtimesFrag.toTypedOtimesUPT {F : Type*} [Semiring F] {n : Nat}
    {Key : Type} {maxW maxFanIn : Nat}
    (frag : OtimesFrag F n Key maxW maxFanIn) (k : Key) (hk : k ∈ frag.keys) :
    TypedOtimesUPT (frag.toCircuit k hk) frag.shape frag.typeOf maxW where
  out_pos := frag.out_pos k hk
  gate_validPos := frag.gate_validPos
  var_leaf := frag.var_leaf
  sum_step := frag.sum_step
  mul_step := frag.mul_step
  width_bound := frag.width_bound

/-- `OtimesFrag.toCircuit` evaluates to `frag.val k`. -/
theorem OtimesFrag.toCircuit_evalPoly {F : Type*} [Semiring F] {n : Nat}
    {Key : Type} {maxW maxFanIn : Nat}
    (frag : OtimesFrag F n Key maxW maxFanIn) (k : Key) (hk : k ∈ frag.keys) :
    (frag.toCircuit k hk).evalPoly = frag.val k :=
  frag.eval_ok k hk

/-- Every sum gate in `OtimesFrag.toCircuit` has fan-in at most `maxFanIn`. -/
theorem OtimesFrag.toCircuit_fanin {F : Type*} [Semiring F] {n : Nat}
    {Key : Type} {maxW maxFanIn : Nat}
    (frag : OtimesFrag F n Key maxW maxFanIn) (k : Key) (hk : k ∈ frag.keys) :
    ∀ (g : Nat) (terms : List (F × Nat)),
      (frag.toCircuit k hk).gates[g]? = some (OtimesGate.sum terms) → terms.length ≤ maxFanIn :=
  frag.fanin_bound

private theorem ncConst_mul_eq_smul {F : Type*} [Semiring F] {n : Nat}
    (c : F) (f : NCPoly F n) :
    (ncConst c : NCPoly F n) * f = c • f := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ ih₁ ih₂ => rw [mul_add, smul_add, ih₁, ih₂]
  | single u a =>
      change ncMonomial [] c * ncMonomial (FreeMonoid.toList u) a =
        c • ncMonomial (FreeMonoid.toList u) a
      rw [ncMonomial_mul_ncMonomial, List.nil_append]
      simp [ncMonomial, MonoidAlgebra.smul_single]

private theorem mul_ncConst_eq_smul {F : Type*} [CommSemiring F] {n : Nat}
    (f : NCPoly F n) (c : F) :
    f * (ncConst c : NCPoly F n) = c • f := by
  rw [← xProd_zero_eq_mul, xProd_zero_ncConst_right]

private theorem nat_log2_succ_le_of_two_mul_le {a b : Nat} (ha : 1 ≤ a) (hab : 2 * a ≤ b) :
    Nat.log 2 a + 1 ≤ Nat.log 2 b := by
  have h1 : Nat.log 2 a + 1 = Nat.log 2 (2 * a) := by
    rw [Nat.mul_comm 2 a, Nat.log_mul_base (by decide) (by omega)]
  rw [h1]
  exact Nat.log_mono_right hab

private theorem prefix_dir_exclusive' {p₁ p₂ : TreePos} {d₁ d₂ : TreeDir} (hne : d₁ ≠ d₂) :
    ¬ (p₁ ++ [d₁] <+: p₂ ∧ p₁ ++ [d₂] <+: p₂) := by
  rintro ⟨⟨s₁, h₁⟩, ⟨s₂, h₂⟩⟩
  have h1' : p₁ ++ ([d₁] ++ s₁) = p₂ := by simpa [List.append_assoc] using h₁
  have h2' : p₁ ++ ([d₂] ++ s₂) = p₂ := by simpa [List.append_assoc] using h₂
  have h := List.append_cancel_left (h1'.trans h2'.symm)
  cases h; exact hne rfl

private theorem nodup_flatMap_of_inj {α β : Type*} (L : List α) (f : α → List β)
    (hL : L.Nodup) (hf : ∀ a ∈ L, (f a).Nodup)
    (hdisj : ∀ a₁ ∈ L, ∀ a₂ ∈ L, a₁ ≠ a₂ → ∀ b ∈ f a₁, b ∉ f a₂) :
    (L.flatMap f).Nodup := by
  induction L with
  | nil => simp
  | cons a as ih =>
      simp only [List.flatMap_cons, List.nodup_append]
      rw [List.nodup_cons] at hL
      refine ⟨hf a List.mem_cons_self, ih hL.2 (fun x hx => hf x (List.mem_cons_of_mem _ hx))
        (fun x hx y hy hne => hdisj x (List.mem_cons_of_mem _ hx) y
          (List.mem_cons_of_mem _ hy) hne), ?_⟩
      intro b₁ hb₁ b₂ hb₂ heq
      subst heq
      rw [List.mem_flatMap] at hb₂
      rcases hb₂ with ⟨a', ha', hb'⟩
      have hne : a ≠ a' := fun heq => hL.1 (heq ▸ ha')
      exact hdisj a List.mem_cons_self a' (List.mem_cons_of_mem _ ha') hne b₁ hb₁ hb'

private theorem nat_pow_mono_width {w : Nat} (hw : 1 ≤ w) : w ≤ w ^ 3 := by
  have h1 : w ≤ w * w := Nat.le_mul_of_pos_right w hw
  have h2 : w * w ≤ w * w * w := Nat.le_mul_of_pos_right (w * w) hw
  simpa [pow_succ, pow_zero, Nat.mul_assoc] using le_trans h1 h2

private theorem nat_sq_le_cube {w : Nat} (hw : 1 ≤ w) : w ^ 2 ≤ w ^ 3 := by
  rw [Nat.pow_succ]
  exact Nat.le_mul_of_pos_right (w ^ 2) hw

private theorem TypedUPT.isVar_at_leaf_pos {F : Type*} {n : Nat}
    {C : UPTCircuit F n} {T : ParseShape} {typeOf : Nat → TreePos} {w : Nat}
    (hT : TypedUPT C T typeOf w) {g : Nat} (hg : g < C.gates.length)
    (hleaf : T.subtree? (typeOf g) = some .leaf) :
    ∃ v, C.gates[g]? = some (.var v) := by
  cases hcg : C.gates[g]? with
  | none => exact absurd hg (by simp [List.getElem?_eq_none_iff.mp hcg])
  | some gate =>
      cases gate with
      | var v => exact ⟨v, rfl⟩
      | sum terms =>
          rcases hT.sum_step g terms hcg with ⟨⟨S, hS⟩, _⟩
          rw [hleaf] at hS; cases hS
      | mul l r =>
          rcases hT.mul_step g l r hcg with ⟨⟨L, R, hLR⟩, _⟩
          rw [hleaf] at hLR; cases hLR

private def gatesAtPos {F : Type*} {n : Nat} (C : UPTCircuit F n)
    (typeOf : Nat → TreePos) (pos : TreePos) : List Nat :=
  (List.range C.gates.length).filter (fun g => typeOf g = pos)

private theorem gatesAtPos_nodup {F : Type*} {n : Nat} (C : UPTCircuit F n)
    (typeOf : Nat → TreePos) (pos : TreePos) :
    (gatesAtPos C typeOf pos).Nodup :=
  List.Nodup.filter _ List.nodup_range

private theorem mem_gatesAtPos {F : Type*} {n : Nat} (C : UPTCircuit F n)
    (typeOf : Nat → TreePos) (pos : TreePos) {g : Nat} :
    g ∈ gatesAtPos C typeOf pos ↔ g < C.gates.length ∧ typeOf g = pos := by
  simp [gatesAtPos, List.mem_filter, List.mem_range]

private theorem gatesAtPos_toFinset {F : Type*} {n : Nat} (C : UPTCircuit F n)
    (typeOf : Nat → TreePos) (pos : TreePos) :
    (gatesAtPos C typeOf pos).toFinset =
      (Finset.range C.gates.length).filter (fun g => typeOf g = pos) := by
  ext g
  simp [mem_gatesAtPos]

private theorem gatesAtPos_length_le {F : Type*} {n : Nat}
    {C : UPTCircuit F n} {T : ParseShape} {typeOf : Nat → TreePos} {w : Nat}
    (hT : TypedUPT C T typeOf w) (pos : TreePos) :
    (gatesAtPos C typeOf pos).length ≤ w := by
  rw [← List.toFinset_card_of_nodup (gatesAtPos_nodup C typeOf pos), gatesAtPos_toFinset]
  exact hT.width_bound pos

private theorem gatesAtPos_sum_eq {F : Type*} [Semiring F] {n : Nat}
    (C : UPTCircuit F n) (typeOf : Nat → TreePos) (pos : TreePos)
    (f : Nat → NCPoly F n) :
    ∑ g ∈ (Finset.range C.gates.length).filter (fun g => typeOf g = pos), f g =
      ((gatesAtPos C typeOf pos).map f).sum := by
  rw [← gatesAtPos_toFinset C typeOf pos,
    List.sum_toFinset _ (gatesAtPos_nodup C typeOf pos)]

private def quotPairsAtPos {F : Type*} {n : Nat} (C : UPTCircuit F n)
    (typeOf : Nat → TreePos) (pos_u pos_v : TreePos) : List (Nat × Nat) :=
  (gatesAtPos C typeOf pos_u).flatMap fun u =>
    (gatesAtPos C typeOf pos_v).map fun v => (u, v)

private theorem mem_quotPairsAtPos {F : Type*} {n : Nat} (C : UPTCircuit F n)
    (typeOf : Nat → TreePos) (pos_u pos_v : TreePos) {p : Nat × Nat} :
    p ∈ quotPairsAtPos C typeOf pos_u pos_v ↔
      p.1 ∈ gatesAtPos C typeOf pos_u ∧ p.2 ∈ gatesAtPos C typeOf pos_v := by
  simp only [quotPairsAtPos, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩; exact ⟨hu, hv⟩
  · rintro ⟨h1, h2⟩; exact ⟨p.1, h1, p.2, h2, rfl⟩

private theorem quotPairsAtPos_nodup {F : Type*} {n : Nat} (C : UPTCircuit F n)
    (typeOf : Nat → TreePos) (pos_u pos_v : TreePos) :
    (quotPairsAtPos C typeOf pos_u pos_v).Nodup := by
  unfold quotPairsAtPos
  refine nodup_flatMap_of_inj _ _ (gatesAtPos_nodup C typeOf pos_u)
    (fun u _ => (gatesAtPos_nodup C typeOf pos_v).map fun a b hab => by simpa using hab) ?_
  intro u₁ _ u₂ _ hne p hp₁ hp₂
  simp only [List.mem_map] at hp₁ hp₂
  rcases hp₁ with ⟨v₁, _, rfl⟩
  rcases hp₂ with ⟨v₂, _, h⟩
  injection h with h1 _
  exact hne h1.symm

private theorem length_flatMap_le_mul {α β : Type*} (L : List α) (f : α → List β) (k : Nat)
    (hf : ∀ a ∈ L, (f a).length ≤ k) :
    (L.flatMap f).length ≤ L.length * k := by
  induction L with
  | nil => simp
  | cons a as ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have ha : (f a).length ≤ k := hf a List.mem_cons_self
      have iha : (as.flatMap f).length ≤ as.length * k :=
        ih fun x hx => hf x (List.mem_cons_of_mem _ hx)
      nlinarith

private theorem quotPairsAtPos_length_le {F : Type*} {n : Nat}
    {C : UPTCircuit F n} {T : ParseShape} {typeOf : Nat → TreePos} {w : Nat}
    (hT : TypedUPT C T typeOf w) (pos_u pos_v : TreePos) :
    (quotPairsAtPos C typeOf pos_u pos_v).length ≤ w ^ 2 := by
  unfold quotPairsAtPos
  have hlen := length_flatMap_le_mul (gatesAtPos C typeOf pos_u)
    (fun u => (gatesAtPos C typeOf pos_v).map fun v => (u, v)) w
    (fun _ _ => by simp [gatesAtPos_length_le hT pos_v])
  exact le_trans hlen (by
    have hu := gatesAtPos_length_le hT pos_u
    simpa [pow_two] using Nat.mul_le_mul_right w hu)

private def tripleKeys (L₁ L₂ L₃ : List Nat) : List (Nat × Nat × Nat) :=
  L₁.flatMap fun a => L₂.flatMap fun b => L₃.map fun c => (a, b, c)

private theorem mem_tripleKeys (L₁ L₂ L₃ : List Nat) {t : Nat × Nat × Nat} :
    t ∈ tripleKeys L₁ L₂ L₃ ↔ t.1 ∈ L₁ ∧ t.2.1 ∈ L₂ ∧ t.2.2 ∈ L₃ := by
  simp only [tripleKeys, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, rfl⟩; exact ⟨ha, hb, hc⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨t.1, h1, t.2.1, h2, t.2.2, h3, rfl⟩

private theorem tripleKeys_nodup {L₁ L₂ L₃ : List Nat}
    (h1 : L₁.Nodup) (h2 : L₂.Nodup) (h3 : L₃.Nodup) :
    (tripleKeys L₁ L₂ L₃).Nodup := by
  unfold tripleKeys
  refine nodup_flatMap_of_inj _ _ h1 (fun a _ => ?_) ?_
  · refine nodup_flatMap_of_inj _ _ h2 (fun b _ => h3.map fun x y hxy => by simpa using hxy) ?_
    intro b₁ _ b₂ _ hne t ht₁ ht₂
    simp only [List.mem_map] at ht₁ ht₂
    rcases ht₁ with ⟨c₁, _, rfl⟩; rcases ht₂ with ⟨c₂, _, h⟩
    injection h with _ hrest; injection hrest with hb _; exact hne hb.symm
  · intro a₁ _ a₂ _ hne t ht₁ ht₂
    simp only [List.mem_flatMap, List.mem_map] at ht₁ ht₂
    rcases ht₁ with ⟨b₁, _, c₁, _, rfl⟩; rcases ht₂ with ⟨b₂, _, c₂, _, h⟩
    injection h with ha _; exact hne ha.symm

private theorem tripleKeys_length_le {L₁ L₂ L₃ : List Nat} {w : Nat}
    (h1 : L₁.length ≤ w) (h2 : L₂.length ≤ w) (h3 : L₃.length ≤ w) :
    (tripleKeys L₁ L₂ L₃).length ≤ w ^ 3 := by
  unfold tripleKeys
  have h123 := length_flatMap_le_mul L₁ (fun a => L₂.flatMap fun b => L₃.map fun c => (a, b, c))
    (w * w) (fun a _ => by
      have h23 := length_flatMap_le_mul L₂ (fun b => L₃.map fun c => (a, b, c)) w
        (fun _ _ => by simp [h3])
      exact le_trans h23 (Nat.mul_le_mul_right w h2))
  exact le_trans h123 (by
    have := Nat.mul_le_mul_right (w * w) h1
    simpa [pow_succ, pow_two, Nat.mul_assoc] using this)

private def extractLeafVars {F : Type*} {n : Nat} (C : UPTCircuit F n) :
    List Nat → List (Nat × Fin n)
  | [] => []
  | g :: gs =>
      match C.gates[g]? with
      | some (.var v) => (g, v) :: extractLeafVars C gs
      | _ => extractLeafVars C gs

private theorem extractLeafVars_map_fst {F : Type*} {n : Nat} (C : UPTCircuit F n) :
    ∀ (gs : List Nat), (∀ g ∈ gs, ∃ v, C.gates[g]? = some (.var v)) →
      (extractLeafVars C gs).map Prod.fst = gs
  | [], _ => rfl
  | g :: gs, h => by
      rcases h g List.mem_cons_self with ⟨v, hv⟩
      simp only [extractLeafVars, hv, List.map_cons]
      congr 1
      exact extractLeafVars_map_fst C gs fun x hx => h x (List.mem_cons_of_mem _ hx)

private theorem extractLeafVars_mem {F : Type*} {n : Nat} (C : UPTCircuit F n) :
    ∀ (gs : List Nat) {g : Nat} {v : Fin n},
      (g, v) ∈ extractLeafVars C gs → g ∈ gs ∧ C.gates[g]? = some (.var v)
  | [], _, _, h => by simp [extractLeafVars] at h
  | x :: xs, g, v, h => by
      dsimp only [extractLeafVars] at h
      cases hx : C.gates[x]? with
      | none => rw [hx] at h; rcases extractLeafVars_mem C xs h with ⟨h1, h2⟩; exact ⟨.tail _ h1, h2⟩
      | some gate =>
          cases gate with
          | var v' =>
              rw [hx] at h
              rcases List.mem_cons.mp h with heq | hmem
              · injection heq with hg hv; subst hg; subst hv; exact ⟨.head _, hx⟩
              · rcases extractLeafVars_mem C xs hmem with ⟨h1, h2⟩; exact ⟨.tail _ h1, h2⟩
          | sum _ | mul _ _ =>
              rw [hx] at h; rcases extractLeafVars_mem C xs h with ⟨h1, h2⟩; exact ⟨.tail _ h1, h2⟩

private def mulChildLeft {F : Type*} {n : Nat} (C : UPTCircuit F n) (m : Nat) : Nat :=
  match C.gates[m]? with | some (.mul l _) => l | _ => 0

private def mulChildRight {F : Type*} {n : Nat} (C : UPTCircuit F n) (m : Nat) : Nat :=
  match C.gates[m]? with | some (.mul _ r) => r | _ => 0

private theorem mulChild_spec {F : Type*} {n : Nat}
    {C : UPTCircuit F n} {T : ParseShape} {typeOf : Nat → TreePos} {w : Nat}
    (hT : TypedUPT C T typeOf w) {m : Nat} (hm : m < C.gates.length)
    {L R : ParseShape} (hLR : T.subtree? (typeOf m) = some (.mul L R)) :
    C.gates[m]? = some (.mul (mulChildLeft C m) (mulChildRight C m)) ∧
    mulChildLeft C m < m ∧ mulChildRight C m < m ∧
    typeOf (mulChildLeft C m) = typeOf m ++ [.mulLeft] ∧
    typeOf (mulChildRight C m) = typeOf m ++ [.mulRight] := by
  rcases TypedUPT.isMul_at_mul_pos hT hm hLR with ⟨l, r, hgm⟩
  have hml : mulChildLeft C m = l := by simp [mulChildLeft, hgm]
  have hmr : mulChildRight C m = r := by simp [mulChildRight, hgm]
  rw [hml, hmr]
  rcases C.wf hgm with ⟨hl, hr⟩
  rcases (hT.mul_step m l r hgm).2 with ⟨htl, htr⟩
  exact ⟨hgm, hl, hr, htl, htr⟩

private theorem evalU_deg_one {F : Type*} [CommSemiring F] {n : Nat}
    {C : UPTCircuit F n} {T : ParseShape} {typeOf : Nat → TreePos} {w : Nat}
    (hT : TypedUPT C T typeOf w) {pos_u : TreePos}
    (hvp : T.ValidPos pos_u) (hdeg : T.degAt pos_u = 1) :
    ∃ frag : OtimesFrag F n Nat (w ^ 3) w,
      frag.shape.leafCount = 1 ∧
      frag.shape.mulDepth = 0 ∧
      frag.shape.depth = 1 ∧
      frag.shape.numNodes = 2 ∧
      frag.keys = gatesAtPos C typeOf pos_u ∧
      ∀ u ∈ gatesAtPos C typeOf pos_u, frag.val u = C.evalGate u := by
  have hw := nat_pow_mono_width (TypedUPT.width_pos hT)
  rcases ParseShape.leafPosOfDegOne_spec T pos_u hvp hdeg with ⟨hpref, hv_leaf, hsub_leaf, hll_eq⟩
  set pos_leaf := ParseShape.leafPosOfDegOne T pos_u
  have hvars : ∀ g ∈ gatesAtPos C typeOf pos_leaf, ∃ v, C.gates[g]? = some (.var v) := by
    intro g hg
    rcases (mem_gatesAtPos C typeOf pos_leaf).mp hg with ⟨hg_lt, hg_pos⟩
    exact TypedUPT.isVar_at_leaf_pos hT hg_lt (hg_pos.symm ▸ hsub_leaf)
  let leaves := extractLeafVars C (gatesAtPos C typeOf pos_leaf)
  have hkeys0 : leaves.map Prod.fst = gatesAtPos C typeOf pos_leaf :=
    extractLeafVars_map_fst C _ hvars
  have hlen0 : leaves.length ≤ w ^ 3 := by
    have hl : leaves.length = (gatesAtPos C typeOf pos_leaf).length := by
      rw [← List.length_map Prod.fst, hkeys0]
    exact le_trans (hl ▸ gatesAtPos_length_le hT pos_leaf) hw
  let sub0 : OtimesFrag F n Nat (w ^ 3) w := mkLeafFrag leaves hlen0
  have hnodup0 : (leaves.map Prod.fst).Nodup := by
    rw [hkeys0]; exact gatesAtPos_nodup C typeOf pos_leaf
  let rows : List (Nat × List (F × Nat)) :=
    (gatesAtPos C typeOf pos_u).map fun u =>
      (u, (gatesAtPos C typeOf pos_leaf).map fun g => (scalarQuot C typeOf u g, g))
  have hlen1 : rows.length ≤ w ^ 3 := by
    simpa [rows] using le_trans (gatesAtPos_length_le hT pos_u) hw
  have hrows1 : ∀ r ∈ rows, r.2.length ≤ w ∧ ∀ x ∈ r.2, x.2 ∈ sub0.keys := by
    intro r hr
    simp only [rows, List.mem_map] at hr
    rcases hr with ⟨u, _, rfl⟩
    refine ⟨by simpa using gatesAtPos_length_le hT pos_leaf, fun x hx => ?_⟩
    simp only [List.mem_map] at hx
    rcases hx with ⟨g, hg, rfl⟩
    simpa [sub0, mkLeafFrag, hkeys0] using hg
  let frag := prependSumFrag sub0 rows hlen1 hrows1
  have hnodup1 : (rows.map Prod.fst).Nodup := by
    have : rows.map Prod.fst = gatesAtPos C typeOf pos_u := by
      simp [rows, Function.comp_def]
    rw [this]; exact gatesAtPos_nodup C typeOf pos_u
  refine ⟨frag, rfl, rfl, rfl, rfl, by simp [frag, prependSumFrag, rows, Function.comp_def],
    fun u hu => ?_⟩
  have hmem_row : (u, (gatesAtPos C typeOf pos_leaf).map fun g =>
      (scalarQuot C typeOf u g, g)) ∈ rows :=
    List.mem_map.mpr ⟨u, hu, rfl⟩
  rw [prependSumFrag_val sub0 rows hnodup1 hlen1 hrows1 hmem_row]
  rcases (mem_gatesAtPos C typeOf pos_u).mp hu with ⟨hu_lt, hu_pos⟩
  have h33 := claim33_gate hT u hu_lt pos_leaf hv_leaf (hu_pos.symm ▸ hpref)
  rw [hu_pos, hll_eq, Nat.sub_self] at h33
  rw [h33, gatesAtPos_sum_eq C typeOf pos_leaf]
  dsimp only; rw [List.map_map]; congr 1
  refine List.map_congr_left fun g hg => ?_
  dsimp only [Function.comp_def]
  rcases (mem_gatesAtPos C typeOf pos_leaf).mp hg with ⟨hg_lt, hg_pos⟩
  have hdeg_g : T.degAt (typeOf g) = 1 := by simp [ParseShape.degAt, hg_pos, hsub_leaf, ParseShape.leafCount]
  have hdeg_u : T.degAt (typeOf u) = 1 := by simp [hu_pos, hdeg]
  rw [gateQuot_eq_ncConst_of_deg_le hT u hu_lt g hg_lt (by omega), xProd_zero_ncConst_right]
  rcases hvars g hg with ⟨v, hv⟩
  have hmem_lv : (g, v) ∈ leaves := by
    have hg_mem : g ∈ leaves.map Prod.fst := by rw [hkeys0]; exact hg
    rcases List.mem_map.mp hg_mem with ⟨⟨g', v'⟩, hm, heq⟩
    dsimp only at heq; subst heq
    have hv' := (extractLeafVars_mem C _ hm).2
    rw [hv] at hv'; injection hv' with hve; cases hve; exact hm
  rw [mkLeafFrag_val leaves hnodup0 hlen0 hmem_lv, C.evalGate_eq hg_lt, hv]

private theorem evalQ_deg_one {F : Type*} [CommSemiring F] {n : Nat}
    {C : UPTCircuit F n} {T : ParseShape} {typeOf : Nat → TreePos} {w : Nat}
    (hT : TypedUPT C T typeOf w) {pos_u pos_v : TreePos}
    (hvu : T.ValidPos pos_u) (hvv : T.ValidPos pos_v)
    (hpref : pos_u <+: pos_v) (hk : T.degAt pos_u - T.degAt pos_v = 1) :
    ∃ frag : OtimesFrag F n (Nat × Nat) (w ^ 3) w,
      frag.shape.leafCount = 1 ∧
      frag.shape.mulDepth = 0 ∧
      frag.shape.depth = 2 ∧
      frag.shape.numNodes = 3 ∧
      frag.keys = quotPairsAtPos C typeOf pos_u pos_v ∧
      ∀ p ∈ quotPairsAtPos C typeOf pos_u pos_v, frag.val p = gateQuot C typeOf p.1 p.2 := by
  have hdu_gt : T.degAt pos_v < T.degAt pos_u := by omega
  rcases findQuotSplit_spec T pos_u pos_v hvu hvv hpref hdu_gt with
    ⟨hpm, hmv, hvm, L, R, hLR, h2m, hdir⟩
  set pos_m := findQuotSplit T pos_u pos_v
  have hdm_le : T.degAt pos_m ≤ T.degAt pos_u := by
    rcases hpm with ⟨suf, hsuf⟩
    have hm := T.leftLeaves_mono_and_bound pos_u suf (hsuf ▸ hvm)
    rw [hsuf] at hm; omega
  have hdm_eq : T.degAt pos_m = L.leafCount + R.leafCount := by
    simp [ParseShape.degAt, hLR, ParseShape.leafCount]
  have hll_um : T.leftLeaves pos_m - T.leftLeaves pos_u = 0 := by
    have h0 := T.leftOffset_le_degDiff hpm hvm
    have hl_le : T.degAt pos_u ≤ T.degAt pos_m := by
      have : 2 * T.degAt pos_m > T.degAt pos_u + T.degAt pos_v := by omega
      omega
    omega
  have hdeg_um : T.degAt pos_u = T.degAt pos_m := by
    have : 2 * T.degAt pos_m > T.degAt pos_u + T.degAt pos_v := by omega
    omega
  rcases hdir with ⟨hL_pref, h2L⟩ | ⟨hR_pref, h2R⟩
  · have hL_valid : T.ValidPos (pos_m ++ [.mulLeft]) := by
      unfold ParseShape.ValidPos; rw [ParseShape.subtree?_append, hLR]; simp [ParseShape.subtree?]
    have hR_valid : T.ValidPos (pos_m ++ [.mulRight]) := by
      unfold ParseShape.ValidPos; rw [ParseShape.subtree?_append, hLR]; simp [ParseShape.subtree?]
    have hdeg_L : T.degAt (pos_m ++ [.mulLeft]) = L.leafCount := by
      rw [ParseShape.degAt, ParseShape.subtree?_append, hLR]; simp [ParseShape.subtree?]
    have hdeg_R : T.degAt (pos_m ++ [.mulRight]) = R.leafCount := by
      rw [ParseShape.degAt, ParseShape.subtree?_append, hLR]; simp [ParseShape.subtree?]
    have hdv_le_L : T.degAt pos_v ≤ L.leafCount := by
      rcases hL_pref with ⟨suf, hsuf⟩
      have hm := T.leftLeaves_mono_and_bound (pos_m ++ [.mulLeft]) suf (hsuf ▸ hvv)
      rw [hsuf, hdeg_L] at hm; omega
    have hR_one : R.leafCount = 1 := by have := R.leafCount_pos; omega
    have hL_eq_dv : L.leafCount = T.degAt pos_v := by omega
    rcases evalU_deg_one hT hR_valid (hdeg_R.trans hR_one) with
      ⟨sub1, hl1, hmd1, hd1, hnn1, hkeys1, hval1⟩
    let rows : List ((Nat × Nat) × List (F × Nat)) :=
      (quotPairsAtPos C typeOf pos_u pos_v).map fun (u, v) =>
        ((u, v), (gatesAtPos C typeOf pos_m).map fun m =>
          (scalarQuot C typeOf u m * scalarQuot C typeOf (mulChildLeft C m) v,
           mulChildRight C m))
    have hlen2 : rows.length ≤ w ^ 3 := by
      simpa [rows] using le_trans (quotPairsAtPos_length_le hT pos_u pos_v)
        (nat_sq_le_cube (TypedUPT.width_pos hT))
    have hrows2 : ∀ r ∈ rows, r.2.length ≤ w ∧ ∀ x ∈ r.2, x.2 ∈ sub1.keys := by
      intro r hr
      simp only [rows, List.mem_map] at hr
      rcases hr with ⟨⟨u, v⟩, _, rfl⟩
      refine ⟨by simpa using gatesAtPos_length_le hT pos_m, fun x hx => ?_⟩
      simp only [List.mem_map] at hx
      rcases hx with ⟨m, hm, rfl⟩
      rcases (mem_gatesAtPos C typeOf pos_m).mp hm with ⟨hm_lt, hm_pos⟩
      have hmc := mulChild_spec hT hm_lt (hm_pos.symm ▸ hLR)
      rw [hkeys1, mem_gatesAtPos]
      exact ⟨by omega, hmc.2.2.2.2.trans (by rw [hm_pos])⟩
    let frag := prependSumFrag sub1 rows hlen2 hrows2
    have hnodup2 : (rows.map Prod.fst).Nodup := by
      have : rows.map Prod.fst = quotPairsAtPos C typeOf pos_u pos_v := by
        simp [rows, List.map_map, Function.comp_def]
      rw [this]; exact quotPairsAtPos_nodup C typeOf pos_u pos_v
    refine ⟨frag, by simp [frag, prependSumFrag, OtimesShape.leafCount, hl1],
      by simp [frag, prependSumFrag, OtimesShape.mulDepth, hmd1],
      by simp [frag, prependSumFrag, OtimesShape.depth, hd1],
      by simp [frag, prependSumFrag, OtimesShape.numNodes, hnn1],
      by simp [frag, prependSumFrag, rows, List.map_map, Function.comp_def], fun p hp => ?_⟩
    rcases p with ⟨u, v⟩
    have hmem_row : ((u, v), (gatesAtPos C typeOf pos_m).map fun m =>
        (scalarQuot C typeOf u m * scalarQuot C typeOf (mulChildLeft C m) v,
         mulChildRight C m)) ∈ rows :=
      List.mem_map.mpr ⟨(u, v), hp, rfl⟩
    rw [prependSumFrag_val sub1 rows hnodup2 hlen2 hrows2 hmem_row]
    rcases (mem_quotPairsAtPos C typeOf pos_u pos_v).mp hp with ⟨hu, hv⟩
    rcases (mem_gatesAtPos C typeOf pos_u).mp hu with ⟨hu_lt, hu_pos⟩
    rcases (mem_gatesAtPos C typeOf pos_v).mp hv with ⟨hv_lt, hv_pos⟩
    have h33 := claim33_quot hT u hu_lt v hv_lt pos_m hvm (hu_pos.symm ▸ hpm) (hv_pos.symm ▸ hmv)
    rw [hu_pos, hll_um] at h33
    rw [h33, gatesAtPos_sum_eq C typeOf pos_m]
    dsimp only; rw [List.map_map]; congr 1
    refine List.map_congr_left fun m hm => ?_
    dsimp only [Function.comp_def]
    rcases (mem_gatesAtPos C typeOf pos_m).mp hm with ⟨hm_lt, hm_pos⟩
    have hmc := mulChild_spec hT hm_lt (hm_pos.symm ▸ hLR)
    have hmr_mem : mulChildRight C m ∈ gatesAtPos C typeOf (pos_m ++ [.mulRight]) :=
      (mem_gatesAtPos C typeOf _).mpr ⟨by omega, hmc.2.2.2.2.trans (by rw [hm_pos])⟩
    rw [hval1 _ hmr_mem]
    have hq_um : gateQuot C typeOf u m = ncConst (scalarQuot C typeOf u m) :=
      gateQuot_eq_ncConst_of_deg_le hT u hu_lt m hm_lt (by rw [hu_pos, hm_pos, hdeg_um])
    have hne_mv : m ≠ v := fun heq => by
      rw [heq, hv_pos] at hm_pos; rw [← hm_pos] at hdeg_um; omega
    have hml_pref : typeOf (mulChildLeft C m) <+: typeOf v := by
      rw [hmc.2.2.2.1, hm_pos, hv_pos]; exact hL_pref
    have hq_mv : gateQuot C typeOf m v =
        scalarQuot C typeOf (mulChildLeft C m) v • C.evalGate (mulChildRight C m) := by
      have hm_pref : typeOf m <+: typeOf v := by rw [hm_pos, hv_pos]; exact hmv
      rw [gateQuot_eq C typeOf hm_lt v, ite_eq_right hne_mv,
        ite_eq_right (not_not.mpr hm_pref), hmc.1]
      dsimp only
      rw [ite_eq_left hml_pref]
      have hdeg_ml : T.degAt (typeOf (mulChildLeft C m)) ≤ T.degAt (typeOf v) :=
        le_of_eq (by rw [hmc.2.2.2.1, hm_pos, hv_pos, hdeg_L, hL_eq_dv])
      rw [gateQuot_eq_ncConst_of_deg_le hT _ (by omega) v hv_lt hdeg_ml, ncConst_mul_eq_smul]
    rw [hq_um, xProd_zero_ncConst_right, hq_mv, smul_smul, mul_comm (scalarQuot C typeOf u m)]

  · have hL_valid : T.ValidPos (pos_m ++ [.mulLeft]) := by
      unfold ParseShape.ValidPos; rw [ParseShape.subtree?_append, hLR]; simp [ParseShape.subtree?]
    have hR_valid : T.ValidPos (pos_m ++ [.mulRight]) := by
      unfold ParseShape.ValidPos; rw [ParseShape.subtree?_append, hLR]; simp [ParseShape.subtree?]
    have hdeg_L : T.degAt (pos_m ++ [.mulLeft]) = L.leafCount := by
      rw [ParseShape.degAt, ParseShape.subtree?_append, hLR]; simp [ParseShape.subtree?]
    have hdeg_R : T.degAt (pos_m ++ [.mulRight]) = R.leafCount := by
      rw [ParseShape.degAt, ParseShape.subtree?_append, hLR]; simp [ParseShape.subtree?]
    have hdv_le_R : T.degAt pos_v ≤ R.leafCount := by
      rcases hR_pref with ⟨suf, hsuf⟩
      have hm := T.leftLeaves_mono_and_bound (pos_m ++ [.mulRight]) suf (hsuf ▸ hvv)
      rw [hsuf, hdeg_R] at hm; omega
    have hL_one : L.leafCount = 1 := by have := L.leafCount_pos; omega
    have hR_eq_dv : R.leafCount = T.degAt pos_v := by omega
    rcases evalU_deg_one hT hL_valid (hdeg_L.trans hL_one) with
      ⟨sub1, hl1, hmd1, hd1, hnn1, hkeys1, hval1⟩
    let rows : List ((Nat × Nat) × List (F × Nat)) :=
      (quotPairsAtPos C typeOf pos_u pos_v).map fun (u, v) =>
        ((u, v), (gatesAtPos C typeOf pos_m).map fun m =>
          (scalarQuot C typeOf u m * scalarQuot C typeOf (mulChildRight C m) v,
           mulChildLeft C m))
    have hlen2 : rows.length ≤ w ^ 3 := by
      simpa [rows] using le_trans (quotPairsAtPos_length_le hT pos_u pos_v)
        (nat_sq_le_cube (TypedUPT.width_pos hT))
    have hrows2 : ∀ r ∈ rows, r.2.length ≤ w ∧ ∀ x ∈ r.2, x.2 ∈ sub1.keys := by
      intro r hr
      simp only [rows, List.mem_map] at hr
      rcases hr with ⟨⟨u, v⟩, _, rfl⟩
      refine ⟨by simpa using gatesAtPos_length_le hT pos_m, fun x hx => ?_⟩
      simp only [List.mem_map] at hx
      rcases hx with ⟨m, hm, rfl⟩
      rcases (mem_gatesAtPos C typeOf pos_m).mp hm with ⟨hm_lt, hm_pos⟩
      have hmc := mulChild_spec hT hm_lt (hm_pos.symm ▸ hLR)
      rw [hkeys1, mem_gatesAtPos]
      exact ⟨by omega, hmc.2.2.2.1.trans (by rw [hm_pos])⟩
    let frag := prependSumFrag sub1 rows hlen2 hrows2
    have hnodup2 : (rows.map Prod.fst).Nodup := by
      have : rows.map Prod.fst = quotPairsAtPos C typeOf pos_u pos_v := by
        simp [rows, List.map_map, Function.comp_def]
      rw [this]; exact quotPairsAtPos_nodup C typeOf pos_u pos_v
    refine ⟨frag, by simp [frag, prependSumFrag, OtimesShape.leafCount, hl1],
      by simp [frag, prependSumFrag, OtimesShape.mulDepth, hmd1],
      by simp [frag, prependSumFrag, OtimesShape.depth, hd1],
      by simp [frag, prependSumFrag, OtimesShape.numNodes, hnn1],
      by simp [frag, prependSumFrag, rows, List.map_map, Function.comp_def], fun p hp => ?_⟩
    rcases p with ⟨u, v⟩
    have hmem_row : ((u, v), (gatesAtPos C typeOf pos_m).map fun m =>
        (scalarQuot C typeOf u m * scalarQuot C typeOf (mulChildRight C m) v,
         mulChildLeft C m)) ∈ rows :=
      List.mem_map.mpr ⟨(u, v), hp, rfl⟩
    rw [prependSumFrag_val sub1 rows hnodup2 hlen2 hrows2 hmem_row]
    rcases (mem_quotPairsAtPos C typeOf pos_u pos_v).mp hp with ⟨hu, hv⟩
    rcases (mem_gatesAtPos C typeOf pos_u).mp hu with ⟨hu_lt, hu_pos⟩
    rcases (mem_gatesAtPos C typeOf pos_v).mp hv with ⟨hv_lt, hv_pos⟩
    have h33 := claim33_quot hT u hu_lt v hv_lt pos_m hvm (hu_pos.symm ▸ hpm) (hv_pos.symm ▸ hmv)
    rw [hu_pos, hll_um] at h33
    rw [h33, gatesAtPos_sum_eq C typeOf pos_m]
    dsimp only; rw [List.map_map]; congr 1
    refine List.map_congr_left fun m hm => ?_
    dsimp only [Function.comp_def]
    rcases (mem_gatesAtPos C typeOf pos_m).mp hm with ⟨hm_lt, hm_pos⟩
    have hmc := mulChild_spec hT hm_lt (hm_pos.symm ▸ hLR)
    have hml_mem : mulChildLeft C m ∈ gatesAtPos C typeOf (pos_m ++ [.mulLeft]) :=
      (mem_gatesAtPos C typeOf _).mpr ⟨by omega, hmc.2.2.2.1.trans (by rw [hm_pos])⟩
    rw [hval1 _ hml_mem]
    have hq_um : gateQuot C typeOf u m = ncConst (scalarQuot C typeOf u m) :=
      gateQuot_eq_ncConst_of_deg_le hT u hu_lt m hm_lt (by rw [hu_pos, hm_pos, hdeg_um])
    have hne_mv : m ≠ v := fun heq => by
      rw [heq, hv_pos] at hm_pos; rw [← hm_pos] at hdeg_um; omega
    have hmr_pref : typeOf (mulChildRight C m) <+: typeOf v := by
      rw [hmc.2.2.2.2, hm_pos, hv_pos]; exact hR_pref
    have hnpl : ¬ (typeOf (mulChildLeft C m) <+: typeOf v) := by
      intro hpl; rw [hmc.2.2.2.1, hm_pos, hv_pos] at hpl
      exact prefix_dir_exclusive' (by decide) ⟨hpl, hR_pref⟩
    have hq_mv : gateQuot C typeOf m v =
        scalarQuot C typeOf (mulChildRight C m) v • C.evalGate (mulChildLeft C m) := by
      have hm_pref : typeOf m <+: typeOf v := by rw [hm_pos, hv_pos]; exact hmv
      rw [gateQuot_eq C typeOf hm_lt v, ite_eq_right hne_mv,
        ite_eq_right (not_not.mpr hm_pref), hmc.1]
      dsimp only
      rw [ite_eq_right hnpl]
      have hdeg_mr : T.degAt (typeOf (mulChildRight C m)) ≤ T.degAt (typeOf v) :=
        le_of_eq (by rw [hmc.2.2.2.2, hm_pos, hv_pos, hdeg_R, hR_eq_dv])
      rw [gateQuot_eq_ncConst_of_deg_le hT _ (by omega) v hv_lt hdeg_mr, mul_ncConst_eq_smul]
    rw [hq_um, xProd_zero_ncConst_right, hq_mv, smul_smul, mul_comm (scalarQuot C typeOf u m)]

private def DepthRedSpec {F : Type*} [CommSemiring F] {nVars : Nat}
    (C : UPTCircuit F nVars) (T : ParseShape) (typeOf : Nat → TreePos) (w : Nat)
    (n : Nat) : Prop :=
  (∀ pos_u : TreePos, T.ValidPos pos_u → T.degAt pos_u ≤ n →
    ∃ frag : OtimesFrag F nVars Nat (w ^ 3) w,
      frag.shape.leafCount = T.degAt pos_u ∧
      frag.shape.mulDepth ≤ 4 * Nat.log 2 (T.degAt pos_u) ∧
      frag.shape.depth ≤ 5 * Nat.log 2 (T.degAt pos_u) + 1 ∧
      frag.shape.numNodes ≤ 5 * T.degAt pos_u - 2 ∧
      frag.keys = gatesAtPos C typeOf pos_u ∧
      ∀ u ∈ gatesAtPos C typeOf pos_u, frag.val u = C.evalGate u) ∧
  (∀ pos_u pos_v : TreePos, T.ValidPos pos_u → T.ValidPos pos_v →
    pos_u <+: pos_v → T.degAt pos_v < T.degAt pos_u →
    T.degAt pos_u - T.degAt pos_v ≤ n →
    ∃ frag : OtimesFrag F nVars (Nat × Nat) (w ^ 3) w,
      frag.shape.leafCount = T.degAt pos_u - T.degAt pos_v ∧
      frag.shape.mulDepth ≤ 4 * Nat.log 2 (T.degAt pos_u - T.degAt pos_v) + 2 ∧
      frag.shape.depth ≤ 5 * Nat.log 2 (T.degAt pos_u - T.degAt pos_v) + 4 ∧
      frag.shape.numNodes ≤ 5 * (T.degAt pos_u - T.degAt pos_v) - 1 ∧
      frag.keys = quotPairsAtPos C typeOf pos_u pos_v ∧
      ∀ p ∈ quotPairsAtPos C typeOf pos_u pos_v, frag.val p = gateQuot C typeOf p.1 p.2)

private theorem evalU_step {F : Type*} [CommSemiring F] {nVars : Nat}
    {C : UPTCircuit F nVars} {T : ParseShape} {typeOf : Nat → TreePos} {w : Nat}
    (hT : TypedUPT C T typeOf w) {n : Nat}
    (ih : ∀ m < n, DepthRedSpec C T typeOf w m)
    (pos_u : TreePos) (hvp : T.ValidPos pos_u) (hle : T.degAt pos_u ≤ n) :
    ∃ frag : OtimesFrag F nVars Nat (w ^ 3) w,
      frag.shape.leafCount = T.degAt pos_u ∧
      frag.shape.mulDepth ≤ 4 * Nat.log 2 (T.degAt pos_u) ∧
      frag.shape.depth ≤ 5 * Nat.log 2 (T.degAt pos_u) + 1 ∧
      frag.shape.numNodes ≤ 5 * T.degAt pos_u - 2 ∧
      frag.keys = gatesAtPos C typeOf pos_u ∧
      ∀ u ∈ gatesAtPos C typeOf pos_u, frag.val u = C.evalGate u := by
  have hdu_pos := T.degAt_pos hvp
  by_cases hd1 : T.degAt pos_u = 1
  · rcases evalU_deg_one hT hvp hd1 with ⟨frag, hl, hmd, hd, hnn, hkeys, hval⟩
    exact ⟨frag, by omega, by rw [hd1, Nat.log_one_right]; omega,
      by rw [hd1, Nat.log_one_right]; omega, by omega, hkeys, hval⟩
  · have hd2 : 2 ≤ T.degAt pos_u := by omega
    rcases findNodeSplit_spec T pos_u hvp hd2 with ⟨hpm, hvm, L, R, hLR, h2m, h2L, h2R⟩
    set pos_m := findNodeSplit T pos_u
    have hL_valid : T.ValidPos (pos_m ++ [.mulLeft]) := by
      unfold ParseShape.ValidPos; rw [ParseShape.subtree?_append, hLR]; simp [ParseShape.subtree?]
    have hR_valid : T.ValidPos (pos_m ++ [.mulRight]) := by
      unfold ParseShape.ValidPos; rw [ParseShape.subtree?_append, hLR]; simp [ParseShape.subtree?]
    have hdeg_L : T.degAt (pos_m ++ [.mulLeft]) = L.leafCount := by
      rw [ParseShape.degAt, ParseShape.subtree?_append, hLR]; simp [ParseShape.subtree?]
    have hdeg_R : T.degAt (pos_m ++ [.mulRight]) = R.leafCount := by
      rw [ParseShape.degAt, ParseShape.subtree?_append, hLR]; simp [ParseShape.subtree?]
    have hdm_eq : T.degAt pos_m = L.leafCount + R.leafCount := by
      simp [ParseShape.degAt, hLR, ParseShape.leafCount]
    have hdm_le : T.degAt pos_m ≤ T.degAt pos_u := by
      rcases hpm with ⟨suf, hsuf⟩
      have hm := T.leftLeaves_mono_and_bound pos_u suf (hsuf ▸ hvm)
      rw [hsuf] at hm; omega
    have hdL_lt : L.leafCount < T.degAt pos_u := by omega
    have hdR_lt : R.leafCount < T.degAt pos_u := by omega
    have hlogL := nat_log2_succ_le_of_two_mul_le L.leafCount_pos h2L
    have hlogR := nat_log2_succ_le_of_two_mul_le R.leafCount_pos h2R
    rcases (ih L.leafCount (by omega)).1 (pos_m ++ [.mulLeft]) hL_valid (by rw [hdeg_L]) with
      ⟨fragL, hlL, hmdL, hdL, hnnL, hkeysL, hvalL⟩
    rcases (ih R.leafCount (by omega)).1 (pos_m ++ [.mulRight]) hR_valid (by rw [hdeg_R]) with
      ⟨fragR, hlR, hmdR, hdR, hnnR, hkeysR, hvalR⟩
    rw [hdeg_L] at hlL hmdL hdL hnnL
    rw [hdeg_R] at hlR hmdR hdR hnnR
    have hw := nat_pow_mono_width (TypedUPT.width_pos hT)
    let triplesM : List (Nat × Nat × Nat) :=
      (gatesAtPos C typeOf pos_m).map fun m => (m, mulChildLeft C m, mulChildRight C m)
    have hlenM : triplesM.length ≤ w ^ 3 := by
      simpa [triplesM] using le_trans (gatesAtPos_length_le hT pos_m) hw
    have htrM : ∀ tr ∈ triplesM, tr.2.1 ∈ fragL.keys ∧ tr.2.2 ∈ fragR.keys := by
      intro tr htr
      simp only [triplesM, List.mem_map] at htr
      rcases htr with ⟨m, hm, rfl⟩
      rcases (mem_gatesAtPos C typeOf pos_m).mp hm with ⟨hm_lt, hm_pos⟩
      have hmc := mulChild_spec hT hm_lt (hm_pos.symm ▸ hLR)
      rw [hkeysL, hkeysR, mem_gatesAtPos, mem_gatesAtPos]
      dsimp only
      exact ⟨⟨by omega, hmc.2.2.2.1.trans (by rw [hm_pos])⟩,
        ⟨by omega, hmc.2.2.2.2.trans (by rw [hm_pos])⟩⟩
    let fragM := mkMulFrag 0 fragL fragR (Nat.zero_le _) triplesM hlenM htrM
    have hnodupM : (triplesM.map Prod.fst).Nodup := by
      have : triplesM.map Prod.fst = gatesAtPos C typeOf pos_m := by
        simp [triplesM, Function.comp_def]
      rw [this]; exact gatesAtPos_nodup C typeOf pos_m
    have hvalM : ∀ m ∈ gatesAtPos C typeOf pos_m, fragM.val m = C.evalGate m := by
      intro m hm
      have hmem : (m, mulChildLeft C m, mulChildRight C m) ∈ triplesM :=
        List.mem_map.mpr ⟨m, hm, rfl⟩
      rw [mkMulFrag_val 0 fragL fragR (Nat.zero_le _) triplesM hnodupM hlenM htrM hmem]
      rcases (mem_gatesAtPos C typeOf pos_m).mp hm with ⟨hm_lt, hm_pos⟩
      have hmc := mulChild_spec hT hm_lt (hm_pos.symm ▸ hLR)
      have hml : mulChildLeft C m ∈ gatesAtPos C typeOf (pos_m ++ [.mulLeft]) :=
        (mem_gatesAtPos C typeOf _).mpr ⟨by omega, hmc.2.2.2.1.trans (by rw [hm_pos])⟩
      have hmr : mulChildRight C m ∈ gatesAtPos C typeOf (pos_m ++ [.mulRight]) :=
        (mem_gatesAtPos C typeOf _).mpr ⟨by omega, hmc.2.2.2.2.trans (by rw [hm_pos])⟩
      rw [hvalL _ hml, hvalR _ hmr, xProd_zero_eq_mul, C.evalGate_eq hm_lt, hmc.1]
    have hkeysM : fragM.keys = gatesAtPos C typeOf pos_m := by
      simp [fragM, mkMulFrag, triplesM, Function.comp_def]
    have hlM : fragM.shape.leafCount = T.degAt pos_m := by
      simp [fragM, mkMulFrag, OtimesShape.leafCount, hlL, hlR, hdm_eq]
    have hmdM : fragM.shape.mulDepth + 3 ≤ 4 * Nat.log 2 (T.degAt pos_u) := by
      change max fragL.shape.mulDepth fragR.shape.mulDepth + 1 + 3 ≤ _; omega
    have hdM : fragM.shape.depth + 3 ≤ 5 * Nat.log 2 (T.degAt pos_u) := by
      change max fragL.shape.depth fragR.shape.depth + 1 + 3 ≤ _; omega
    have hnnM : fragM.shape.numNodes ≤ 5 * T.degAt pos_m - 3 := by
      have := L.leafCount_pos; have := R.leafCount_pos
      change 1 + fragL.shape.numNodes + fragR.shape.numNodes ≤ _; omega
    by_cases hdm_eq_du : T.degAt pos_m = T.degAt pos_u
    · have hll_um : T.leftLeaves pos_m - T.leftLeaves pos_u = 0 := by
        have h0 := T.leftOffset_le_degDiff hpm hvm; omega
      let rows : List (Nat × List (F × Nat)) :=
        (gatesAtPos C typeOf pos_u).map fun u =>
          (u, (gatesAtPos C typeOf pos_m).map fun m => (scalarQuot C typeOf u m, m))
      have hlen1 : rows.length ≤ w ^ 3 := by
        simpa [rows] using le_trans (gatesAtPos_length_le hT pos_u) hw
      have hrows1 : ∀ r ∈ rows, r.2.length ≤ w ∧ ∀ x ∈ r.2, x.2 ∈ fragM.keys := by
        intro r hr
        simp only [rows, List.mem_map] at hr
        rcases hr with ⟨u, _, rfl⟩
        refine ⟨by simpa using gatesAtPos_length_le hT pos_m, fun x hx => ?_⟩
        simp only [List.mem_map] at hx
        rcases hx with ⟨m, hm, rfl⟩
        rw [hkeysM]; exact hm
      let frag := prependSumFrag fragM rows hlen1 hrows1
      have hnodup1 : (rows.map Prod.fst).Nodup := by
        have : rows.map Prod.fst = gatesAtPos C typeOf pos_u := by
          simp [rows, Function.comp_def]
        rw [this]; exact gatesAtPos_nodup C typeOf pos_u
      refine ⟨frag, by simpa [frag, prependSumFrag, OtimesShape.leafCount, hlM] using hdm_eq_du,
        by simp only [frag, prependSumFrag, OtimesShape.mulDepth]; omega,
        by simp only [frag, prependSumFrag, OtimesShape.depth]; omega,
        by simp only [frag, prependSumFrag, OtimesShape.numNodes]; omega,
        by simp [frag, prependSumFrag, rows, Function.comp_def], fun u hu => ?_⟩
      have hmem_row : (u, (gatesAtPos C typeOf pos_m).map fun m =>
          (scalarQuot C typeOf u m, m)) ∈ rows :=
        List.mem_map.mpr ⟨u, hu, rfl⟩
      rw [prependSumFrag_val fragM rows hnodup1 hlen1 hrows1 hmem_row]
      rcases (mem_gatesAtPos C typeOf pos_u).mp hu with ⟨hu_lt, hu_pos⟩
      have h33 := claim33_gate hT u hu_lt pos_m hvm (hu_pos.symm ▸ hpm)
      rw [hu_pos, hll_um] at h33
      rw [h33, gatesAtPos_sum_eq C typeOf pos_m]
      dsimp only; rw [List.map_map]; congr 1
      refine List.map_congr_left fun m hm => ?_
      dsimp only [Function.comp_def]
      rcases (mem_gatesAtPos C typeOf pos_m).mp hm with ⟨hm_lt, hm_pos⟩
      rw [hvalM m hm, gateQuot_eq_ncConst_of_deg_le hT u hu_lt m hm_lt
        (le_of_eq (by rw [hu_pos, hm_pos, hdm_eq_du])), xProd_zero_ncConst_right]
    · have hk_pos : 1 ≤ T.degAt pos_u - T.degAt pos_m := by omega
      have h2k_le : 2 * (T.degAt pos_u - T.degAt pos_m) ≤ T.degAt pos_u := by omega
      have hk_lt : T.degAt pos_u - T.degAt pos_m < T.degAt pos_u := by omega
      have hlogQ := nat_log2_succ_le_of_two_mul_le hk_pos h2k_le
      rcases (ih (T.degAt pos_u - T.degAt pos_m) (by omega)).2 pos_u pos_m hvp hvm hpm
        (by omega) (le_refl _) with ⟨fragQ, hlQ, hmdQ, hdQ, hnnQ, hkeysQ, hvalQ⟩
      set p_um := T.leftLeaves pos_m - T.leftLeaves pos_u
      have hp_le : p_um ≤ fragQ.shape.leafCount := by
        rw [hlQ]; exact T.leftOffset_le_degDiff hpm hvm
      let triplesT : List ((Nat × Nat) × Nat × (Nat × Nat)) :=
        (quotPairsAtPos C typeOf pos_u pos_m).map fun (u, m) => ((u, m), m, (u, m))
      have hlenT : triplesT.length ≤ w ^ 3 := by
        simpa [triplesT] using le_trans (quotPairsAtPos_length_le hT pos_u pos_m)
          (nat_sq_le_cube (TypedUPT.width_pos hT))
      have htrT : ∀ tr ∈ triplesT, tr.2.1 ∈ fragM.keys ∧ tr.2.2 ∈ fragQ.keys := by
        intro tr htr
        simp only [triplesT, List.mem_map] at htr
        rcases htr with ⟨⟨u, m⟩, hum, rfl⟩
        rw [hkeysM, hkeysQ]
        exact ⟨((mem_quotPairsAtPos C typeOf pos_u pos_m).mp hum).2, hum⟩
      let fragT := mkMulFrag p_um fragM fragQ hp_le triplesT hlenT htrT
      have hnodupT : (triplesT.map Prod.fst).Nodup := by
        have : triplesT.map Prod.fst = quotPairsAtPos C typeOf pos_u pos_m := by
          simp [triplesT, Function.comp_def]
        rw [this]; exact quotPairsAtPos_nodup C typeOf pos_u pos_m
      let rows : List (Nat × List (F × (Nat × Nat))) :=
        (gatesAtPos C typeOf pos_u).map fun u =>
          (u, (gatesAtPos C typeOf pos_m).map fun m => ((1 : F), (u, m)))
      have hlen1 : rows.length ≤ w ^ 3 := by
        simpa [rows] using le_trans (gatesAtPos_length_le hT pos_u) hw
      have hrows1 : ∀ r ∈ rows, r.2.length ≤ w ∧ ∀ x ∈ r.2, x.2 ∈ fragT.keys := by
        intro r hr
        simp only [rows, List.mem_map] at hr
        rcases hr with ⟨u, hu, rfl⟩
        refine ⟨by simpa using gatesAtPos_length_le hT pos_m, fun x hx => ?_⟩
        simp only [List.mem_map] at hx
        rcases hx with ⟨m, hm, rfl⟩
        simp only [fragT, mkMulFrag, triplesT, List.map_map, Function.comp_def]
        simpa using (mem_quotPairsAtPos C typeOf pos_u pos_m).mpr ⟨hu, hm⟩
      let frag := prependSumFrag fragT rows hlen1 hrows1
      have hnodup1 : (rows.map Prod.fst).Nodup := by
        have : rows.map Prod.fst = gatesAtPos C typeOf pos_u := by
          simp [rows, Function.comp_def]
        rw [this]; exact gatesAtPos_nodup C typeOf pos_u
      refine ⟨frag,
        by simp only [frag, prependSumFrag, fragT, mkMulFrag, OtimesShape.leafCount, hlM, hlQ]; omega,
        by simp only [frag, prependSumFrag, fragT, mkMulFrag, OtimesShape.mulDepth]; omega,
        by simp only [frag, prependSumFrag, fragT, mkMulFrag, OtimesShape.depth]; omega,
        by simp only [frag, prependSumFrag, fragT, mkMulFrag, OtimesShape.numNodes]; omega,
        by simp [frag, prependSumFrag, rows, Function.comp_def], fun u hu => ?_⟩
      have hmem_row : (u, (gatesAtPos C typeOf pos_m).map fun m => ((1 : F), (u, m))) ∈ rows :=
        List.mem_map.mpr ⟨u, hu, rfl⟩
      rw [prependSumFrag_val fragT rows hnodup1 hlen1 hrows1 hmem_row]
      rcases (mem_gatesAtPos C typeOf pos_u).mp hu with ⟨hu_lt, hu_pos⟩
      have h33 := claim33_gate hT u hu_lt pos_m hvm (hu_pos.symm ▸ hpm)
      rw [hu_pos] at h33
      rw [h33, gatesAtPos_sum_eq C typeOf pos_m]
      dsimp only; rw [List.map_map]; congr 1
      refine List.map_congr_left fun m hm => ?_
      dsimp only [Function.comp_def]
      have hum : (u, m) ∈ quotPairsAtPos C typeOf pos_u pos_m :=
        (mem_quotPairsAtPos C typeOf pos_u pos_m).mpr ⟨hu, hm⟩
      have hmemT : ((u, m), m, (u, m)) ∈ triplesT := List.mem_map.mpr ⟨(u, m), hum, rfl⟩
      rw [one_smul, mkMulFrag_val p_um fragM fragQ hp_le triplesT hnodupT hlenT htrT hmemT,
        hvalM m hm, hvalQ (u, m) hum]

private theorem evalQ_combine_mid {F : Type*} [CommSemiring F] {nVars : Nat}
    {C : UPTCircuit F nVars} {T : ParseShape} {typeOf : Nat → TreePos} {w : Nat}
    (hT : TypedUPT C T typeOf w) {n : Nat} (ih : ∀ m < n, DepthRedSpec C T typeOf w m)
    {pos_u pos_v pos_m : TreePos}
    (hvu : T.ValidPos pos_u) (hvv : T.ValidPos pos_v)
    (hpm : pos_u <+: pos_m) (hmv : pos_m <+: pos_v) (hvm : T.ValidPos pos_m)
    (hk2 : 2 ≤ T.degAt pos_u - T.degAt pos_v) (hkn : T.degAt pos_u - T.degAt pos_v ≤ n)
    (hmv_pos : 1 ≤ T.degAt pos_m - T.degAt pos_v)
    (h2k_um : 2 * (T.degAt pos_u - T.degAt pos_m) ≤ T.degAt pos_u - T.degAt pos_v)
    (fragM : OtimesFrag F nVars (Nat × Nat) (w ^ 3) w)
    (hlM : fragM.shape.leafCount = T.degAt pos_m - T.degAt pos_v)
    (hmdM : fragM.shape.mulDepth ≤ 4 * Nat.log 2 (T.degAt pos_u - T.degAt pos_v) + 1)
    (hdM : fragM.shape.depth ≤ 5 * Nat.log 2 (T.degAt pos_u - T.degAt pos_v) + 2)
    (hnnM : fragM.shape.numNodes ≤ 5 * (T.degAt pos_m - T.degAt pos_v) - 2)
    (hkeysM : fragM.keys = quotPairsAtPos C typeOf pos_m pos_v)
    (hvalM : ∀ mv ∈ quotPairsAtPos C typeOf pos_m pos_v,
      fragM.val mv = gateQuot C typeOf mv.1 mv.2) :
    ∃ frag : OtimesFrag F nVars (Nat × Nat) (w ^ 3) w,
      frag.shape.leafCount = T.degAt pos_u - T.degAt pos_v ∧
      frag.shape.mulDepth ≤ 4 * Nat.log 2 (T.degAt pos_u - T.degAt pos_v) + 2 ∧
      frag.shape.depth ≤ 5 * Nat.log 2 (T.degAt pos_u - T.degAt pos_v) + 4 ∧
      frag.shape.numNodes ≤ 5 * (T.degAt pos_u - T.degAt pos_v) - 1 ∧
      frag.keys = quotPairsAtPos C typeOf pos_u pos_v ∧
      ∀ p ∈ quotPairsAtPos C typeOf pos_u pos_v, frag.val p = gateQuot C typeOf p.1 p.2 := by
  have hdm_le : T.degAt pos_m ≤ T.degAt pos_u := by
    rcases hpm with ⟨suf, hsuf⟩
    have hm := T.leftLeaves_mono_and_bound pos_u suf (hsuf ▸ hvm); rw [hsuf] at hm; omega
  have hdv_le_m : T.degAt pos_v ≤ T.degAt pos_m := by
    rcases hmv with ⟨suf, hsuf⟩
    have hm := T.leftLeaves_mono_and_bound pos_m suf (hsuf ▸ hvv); rw [hsuf] at hm; omega
  set k := T.degAt pos_u - T.degAt pos_v
  set k_um := T.degAt pos_u - T.degAt pos_m
  have hnodup_uv := quotPairsAtPos_nodup C typeOf pos_u pos_v
  have hlen_uv := le_trans (quotPairsAtPos_length_le hT pos_u pos_v)
    (nat_sq_le_cube (TypedUPT.width_pos hT))
  by_cases hk_um_z : k_um = 0
  · have hdeg_um : T.degAt pos_u = T.degAt pos_m := by omega
    have hll_um : T.leftLeaves pos_m - T.leftLeaves pos_u = 0 := by
      have h0 := T.leftOffset_le_degDiff hpm hvm; omega
    let rows : List ((Nat × Nat) × List (F × (Nat × Nat))) :=
      (quotPairsAtPos C typeOf pos_u pos_v).map fun (u, v) =>
        ((u, v), (gatesAtPos C typeOf pos_m).map fun m => (scalarQuot C typeOf u m, (m, v)))
    have hlen1 : rows.length ≤ w ^ 3 := by simpa [rows] using hlen_uv
    have hrows1 : ∀ r ∈ rows, r.2.length ≤ w ∧ ∀ x ∈ r.2, x.2 ∈ fragM.keys := by
      intro r hr; simp only [rows, List.mem_map] at hr; rcases hr with ⟨⟨u, v⟩, huv, rfl⟩
      refine ⟨by simpa using gatesAtPos_length_le hT pos_m, fun x hx => ?_⟩
      simp only [List.mem_map] at hx; rcases hx with ⟨m, hm, rfl⟩; dsimp only; rw [hkeysM]
      exact (mem_quotPairsAtPos C typeOf pos_m pos_v).mpr
        ⟨hm, ((mem_quotPairsAtPos C typeOf pos_u pos_v).mp huv).2⟩
    let frag := prependSumFrag fragM rows hlen1 hrows1
    have hnodup1 : (rows.map Prod.fst).Nodup := by simpa [rows, Function.comp_def] using hnodup_uv
    refine ⟨frag, by simp only [frag, prependSumFrag, OtimesShape.leafCount, hlM]; omega,
      by simp only [frag, prependSumFrag, OtimesShape.mulDepth]; omega,
      by simp only [frag, prependSumFrag, OtimesShape.depth]; omega,
      by simp only [frag, prependSumFrag, OtimesShape.numNodes]; omega,
      by simp [frag, prependSumFrag, rows, List.map_map, Function.comp_def], fun p hp => ?_⟩
    rcases p with ⟨u, v⟩
    have hmem_row : ((u, v), (gatesAtPos C typeOf pos_m).map fun m =>
        (scalarQuot C typeOf u m, (m, v))) ∈ rows := List.mem_map.mpr ⟨(u, v), hp, rfl⟩
    rw [prependSumFrag_val fragM rows hnodup1 hlen1 hrows1 hmem_row]
    rcases (mem_quotPairsAtPos C typeOf pos_u pos_v).mp hp with ⟨hu, hv⟩; dsimp only at hu hv
    rcases (mem_gatesAtPos C typeOf pos_u).mp hu with ⟨hu_lt, hu_pos⟩
    rcases (mem_gatesAtPos C typeOf pos_v).mp hv with ⟨hv_lt, hv_pos⟩
    have h33 := claim33_quot hT u hu_lt v hv_lt pos_m hvm (hu_pos.symm ▸ hpm) (hv_pos.symm ▸ hmv)
    rw [hu_pos, hll_um] at h33
    rw [h33, gatesAtPos_sum_eq C typeOf pos_m]; dsimp only; rw [List.map_map]; congr 1
    refine List.map_congr_left fun m hm => ?_; dsimp only [Function.comp_def]
    rcases (mem_gatesAtPos C typeOf pos_m).mp hm with ⟨hm_lt, hm_pos⟩
    rw [hvalM (m, v) ((mem_quotPairsAtPos C typeOf pos_m pos_v).mpr ⟨hm, hv⟩),
      gateQuot_eq_ncConst_of_deg_le hT u hu_lt m hm_lt
        (le_of_eq (by rw [hu_pos, hm_pos, hdeg_um])), xProd_zero_ncConst_right]
  · have hk_um_pos : 1 ≤ k_um := by omega
    have hlog_um := nat_log2_succ_le_of_two_mul_le hk_um_pos h2k_um
    rcases (ih k_um (by omega)).2 pos_u pos_m hvu hvm hpm (by omega) (le_refl _) with
      ⟨fragQ, hlQ, hmdQ, hdQ, hnnQ, hkeysQ, hvalQ⟩
    change fragQ.shape.mulDepth ≤ 4 * Nat.log 2 k_um + 2 at hmdQ
    change fragQ.shape.depth ≤ 5 * Nat.log 2 k_um + 4 at hdQ
    change fragM.shape.mulDepth ≤ 4 * Nat.log 2 k + 1 at hmdM
    change fragM.shape.depth ≤ 5 * Nat.log 2 k + 2 at hdM
    set p_um := T.leftLeaves pos_m - T.leftLeaves pos_u
    have hp_le : p_um ≤ fragQ.shape.leafCount := by rw [hlQ]; exact T.leftOffset_le_degDiff hpm hvm
    let umv := tripleKeys (gatesAtPos C typeOf pos_u) (gatesAtPos C typeOf pos_m)
      (gatesAtPos C typeOf pos_v)
    let triplesT : List ((Nat × Nat × Nat) × (Nat × Nat) × (Nat × Nat)) :=
      umv.map fun (u, m, v) => ((u, m, v), (m, v), (u, m))
    have hlenT : triplesT.length ≤ w ^ 3 := by
      simpa [triplesT, umv] using tripleKeys_length_le (gatesAtPos_length_le hT pos_u)
        (gatesAtPos_length_le hT pos_m) (gatesAtPos_length_le hT pos_v)
    have htrT : ∀ tr ∈ triplesT, tr.2.1 ∈ fragM.keys ∧ tr.2.2 ∈ fragQ.keys := by
      intro tr htr; simp only [triplesT, List.mem_map] at htr; rcases htr with ⟨⟨u, m, v⟩, hmem, rfl⟩
      rcases (mem_tripleKeys _ _ _).mp hmem with ⟨hu, hm, hv⟩; rw [hkeysM, hkeysQ]; dsimp only
      exact ⟨(mem_quotPairsAtPos C typeOf pos_m pos_v).mpr ⟨hm, hv⟩,
        (mem_quotPairsAtPos C typeOf pos_u pos_m).mpr ⟨hu, hm⟩⟩
    let fragT := mkMulFrag p_um fragM fragQ hp_le triplesT hlenT htrT
    have hnodupT : (triplesT.map Prod.fst).Nodup := by
      simpa [triplesT, Function.comp_def, umv] using tripleKeys_nodup
        (gatesAtPos_nodup C typeOf pos_u) (gatesAtPos_nodup C typeOf pos_m)
        (gatesAtPos_nodup C typeOf pos_v)
    let rows : List ((Nat × Nat) × List (F × (Nat × Nat × Nat))) := (quotPairsAtPos C typeOf pos_u
      pos_v).map fun (u, v) => ((u, v), (gatesAtPos C typeOf pos_m).map fun m => ((1 : F), (u, m, v)))
    have hlen1 : rows.length ≤ w ^ 3 := by simpa [rows] using hlen_uv
    have hrows1 : ∀ r ∈ rows, r.2.length ≤ w ∧ ∀ x ∈ r.2, x.2 ∈ fragT.keys := by
      intro r hr; simp only [rows, List.mem_map] at hr; rcases hr with ⟨⟨u, v⟩, huv, rfl⟩
      refine ⟨by simpa using gatesAtPos_length_le hT pos_m, fun x hx => ?_⟩
      simp only [List.mem_map] at hx; rcases hx with ⟨m, hm, rfl⟩
      rcases (mem_quotPairsAtPos C typeOf pos_u pos_v).mp huv with ⟨hu, hv⟩; dsimp only at hu hv
      simp only [fragT, mkMulFrag, triplesT, List.map_map, Function.comp_def]
      simpa using (mem_tripleKeys _ _ _).mpr ⟨hu, hm, hv⟩
    let frag := prependSumFrag fragT rows hlen1 hrows1
    have hnodup1 : (rows.map Prod.fst).Nodup := by simpa [rows, Function.comp_def] using hnodup_uv
    refine ⟨frag, by simp only [frag, prependSumFrag, fragT, mkMulFrag, OtimesShape.leafCount, hlM, hlQ]; omega,
      by show frag.shape.mulDepth ≤ 4 * Nat.log 2 k + 2
         simp only [frag, prependSumFrag, fragT, mkMulFrag, OtimesShape.mulDepth]; omega,
      by show frag.shape.depth ≤ 5 * Nat.log 2 k + 4
         simp only [frag, prependSumFrag, fragT, mkMulFrag, OtimesShape.depth]; omega,
      by simp only [frag, prependSumFrag, fragT, mkMulFrag, OtimesShape.numNodes]; omega,
      by simp [frag, prependSumFrag, rows, List.map_map, Function.comp_def], fun p hp => ?_⟩
    rcases p with ⟨u, v⟩
    have hmem_row : ((u, v), (gatesAtPos C typeOf pos_m).map fun m => ((1 : F), (u, m, v))) ∈ rows :=
      List.mem_map.mpr ⟨(u, v), hp, rfl⟩
    rw [prependSumFrag_val fragT rows hnodup1 hlen1 hrows1 hmem_row]
    rcases (mem_quotPairsAtPos C typeOf pos_u pos_v).mp hp with ⟨hu, hv⟩; dsimp only at hu hv
    rcases (mem_gatesAtPos C typeOf pos_u).mp hu with ⟨hu_lt, hu_pos⟩
    rcases (mem_gatesAtPos C typeOf pos_v).mp hv with ⟨hv_lt, hv_pos⟩
    have h33 := claim33_quot hT u hu_lt v hv_lt pos_m hvm (hu_pos.symm ▸ hpm) (hv_pos.symm ▸ hmv)
    rw [hu_pos] at h33; rw [h33, gatesAtPos_sum_eq C typeOf pos_m]; dsimp only; rw [List.map_map]; congr 1
    refine List.map_congr_left fun m hm => ?_; dsimp only [Function.comp_def]
    have hmemT : ((u, m, v), (m, v), (u, m)) ∈ triplesT :=
      List.mem_map.mpr ⟨(u, m, v), (mem_tripleKeys _ _ _).mpr ⟨hu, hm, hv⟩, rfl⟩
    rw [one_smul, mkMulFrag_val p_um fragM fragQ hp_le triplesT hnodupT hlenT htrT hmemT,
      hvalM (m, v) ((mem_quotPairsAtPos C typeOf pos_m pos_v).mpr ⟨hm, hv⟩),
      hvalQ (u, m) ((mem_quotPairsAtPos C typeOf pos_u pos_m).mpr ⟨hu, hm⟩)]

private theorem evalQ_step_left {F : Type*} [CommSemiring F] {nVars : Nat}
    {C : UPTCircuit F nVars} {T : ParseShape} {typeOf : Nat → TreePos} {w : Nat}
    (hT : TypedUPT C T typeOf w) {n : Nat}
    (ih : ∀ m < n, DepthRedSpec C T typeOf w m)
    (hU_n : ∀ pos_u : TreePos, T.ValidPos pos_u → T.degAt pos_u ≤ n →
      ∃ frag : OtimesFrag F nVars Nat (w ^ 3) w,
        frag.shape.leafCount = T.degAt pos_u ∧
        frag.shape.mulDepth ≤ 4 * Nat.log 2 (T.degAt pos_u) ∧
        frag.shape.depth ≤ 5 * Nat.log 2 (T.degAt pos_u) + 1 ∧
        frag.shape.numNodes ≤ 5 * T.degAt pos_u - 2 ∧
        frag.keys = gatesAtPos C typeOf pos_u ∧
        ∀ u ∈ gatesAtPos C typeOf pos_u, frag.val u = C.evalGate u)
    {pos_u pos_v pos_m : TreePos} {L R : ParseShape}
    (hvu : T.ValidPos pos_u) (hvv : T.ValidPos pos_v)
    (hpm : pos_u <+: pos_m) (hmv : pos_m <+: pos_v) (hvm : T.ValidPos pos_m)
    (hLR : T.subtree? pos_m = some (.mul L R))
    (h2m : 2 * (L.leafCount + R.leafCount) > T.degAt pos_u + T.degAt pos_v)
    (hL_pref : pos_m ++ [.mulLeft] <+: pos_v)
    (h2L : 2 * L.leafCount ≤ T.degAt pos_u + T.degAt pos_v)
    (hk2 : 2 ≤ T.degAt pos_u - T.degAt pos_v)
    (hkn : T.degAt pos_u - T.degAt pos_v ≤ n) :
    ∃ frag : OtimesFrag F nVars (Nat × Nat) (w ^ 3) w,
      frag.shape.leafCount = T.degAt pos_u - T.degAt pos_v ∧
      frag.shape.mulDepth ≤ 4 * Nat.log 2 (T.degAt pos_u - T.degAt pos_v) + 2 ∧
      frag.shape.depth ≤ 5 * Nat.log 2 (T.degAt pos_u - T.degAt pos_v) + 4 ∧
      frag.shape.numNodes ≤ 5 * (T.degAt pos_u - T.degAt pos_v) - 1 ∧
      frag.keys = quotPairsAtPos C typeOf pos_u pos_v ∧
      ∀ p ∈ quotPairsAtPos C typeOf pos_u pos_v, frag.val p = gateQuot C typeOf p.1 p.2 := by
  have hL_valid : T.ValidPos (pos_m ++ [.mulLeft]) := by
    unfold ParseShape.ValidPos; rw [ParseShape.subtree?_append, hLR]; simp [ParseShape.subtree?]
  have hR_valid : T.ValidPos (pos_m ++ [.mulRight]) := by
    unfold ParseShape.ValidPos; rw [ParseShape.subtree?_append, hLR]; simp [ParseShape.subtree?]
  have hdeg_L : T.degAt (pos_m ++ [.mulLeft]) = L.leafCount := by
    rw [ParseShape.degAt, ParseShape.subtree?_append, hLR]; simp [ParseShape.subtree?]
  have hdeg_R : T.degAt (pos_m ++ [.mulRight]) = R.leafCount := by
    rw [ParseShape.degAt, ParseShape.subtree?_append, hLR]; simp [ParseShape.subtree?]
  have hdm_eq : T.degAt pos_m = L.leafCount + R.leafCount := by simp [ParseShape.degAt, hLR, ParseShape.leafCount]
  have hdm_le : T.degAt pos_m ≤ T.degAt pos_u := by
    rcases hpm with ⟨suf, hsuf⟩
    have hm := T.leftLeaves_mono_and_bound pos_u suf (hsuf ▸ hvm)
    rw [hsuf] at hm; omega
  have hdv_le_L : T.degAt pos_v ≤ L.leafCount := by
    rcases hL_pref with ⟨suf, hsuf⟩
    have hm := T.leftLeaves_mono_and_bound (pos_m ++ [.mulLeft]) suf (hsuf ▸ hvv)
    rw [hsuf, hdeg_L] at hm; omega
  set k := T.degAt pos_u - T.degAt pos_v
  set k_um := T.degAt pos_u - T.degAt pos_m
  set k_mv := L.leafCount - T.degAt pos_v
  have hk_split : k = k_um + k_mv + R.leafCount := by omega
  have hR_pos := R.leafCount_pos
  rcases hU_n (pos_m ++ [.mulRight]) hR_valid (by rw [hdeg_R]; omega) with
    ⟨fragR, hlR, hmdR, hdR, hnnR, hkeysR, hvalR⟩
  rw [hdeg_R] at hlR hmdR hdR hnnR
  have hlogR : Nat.log 2 R.leafCount ≤ Nat.log 2 k := Nat.log_mono_right (by omega)
  have hnodup_uv := quotPairsAtPos_nodup C typeOf pos_u pos_v
  have hlen_uv := le_trans (quotPairsAtPos_length_le hT pos_u pos_v)
    (nat_sq_le_cube (TypedUPT.width_pos hT))
  by_cases hk_mv_z : k_mv = 0
  · have hL_eq_dv : L.leafCount = T.degAt pos_v := by omega
    by_cases hk_um_z : k_um = 0
    · have hdeg_um : T.degAt pos_u = T.degAt pos_m := by omega
      have hll_um : T.leftLeaves pos_m - T.leftLeaves pos_u = 0 := by
        have h0 := T.leftOffset_le_degDiff hpm hvm; omega
      let rows : List ((Nat × Nat) × List (F × Nat)) :=
        (quotPairsAtPos C typeOf pos_u pos_v).map fun (u, v) =>
          ((u, v), (gatesAtPos C typeOf pos_m).map fun m =>
            (scalarQuot C typeOf u m * scalarQuot C typeOf (mulChildLeft C m) v,
             mulChildRight C m))
      have hlen1 : rows.length ≤ w ^ 3 := by simpa [rows] using hlen_uv
      have hrows1 : ∀ r ∈ rows, r.2.length ≤ w ∧ ∀ x ∈ r.2, x.2 ∈ fragR.keys := by
        intro r hr
        simp only [rows, List.mem_map] at hr
        rcases hr with ⟨⟨u, v⟩, _, rfl⟩
        refine ⟨by simpa using gatesAtPos_length_le hT pos_m, fun x hx => ?_⟩
        simp only [List.mem_map] at hx
        rcases hx with ⟨m, hm, rfl⟩
        rcases (mem_gatesAtPos C typeOf pos_m).mp hm with ⟨hm_lt, hm_pos⟩
        have hmc := mulChild_spec hT hm_lt (hm_pos.symm ▸ hLR)
        rw [hkeysR, mem_gatesAtPos]
        exact ⟨by omega, hmc.2.2.2.2.trans (by rw [hm_pos])⟩
      let frag := prependSumFrag fragR rows hlen1 hrows1
      have hnodup1 : (rows.map Prod.fst).Nodup := by
        have : rows.map Prod.fst = quotPairsAtPos C typeOf pos_u pos_v := by
          simp [rows, List.map_map, Function.comp_def]
        rw [this]; exact hnodup_uv
      refine ⟨frag, by simp only [frag, prependSumFrag, OtimesShape.leafCount, hlR]; omega,
        by simp only [frag, prependSumFrag, OtimesShape.mulDepth]; omega,
        by simp only [frag, prependSumFrag, OtimesShape.depth]; omega,
        by simp only [frag, prependSumFrag, OtimesShape.numNodes]; omega,
        by simp [frag, prependSumFrag, rows, List.map_map, Function.comp_def], fun p hp => ?_⟩
      rcases p with ⟨u, v⟩
      have hmem_row : ((u, v), (gatesAtPos C typeOf pos_m).map fun m =>
          (scalarQuot C typeOf u m * scalarQuot C typeOf (mulChildLeft C m) v,
           mulChildRight C m)) ∈ rows := List.mem_map.mpr ⟨(u, v), hp, rfl⟩
      rw [prependSumFrag_val fragR rows hnodup1 hlen1 hrows1 hmem_row]
      rcases (mem_quotPairsAtPos C typeOf pos_u pos_v).mp hp with ⟨hu, hv⟩
      rcases (mem_gatesAtPos C typeOf pos_u).mp hu with ⟨hu_lt, hu_pos⟩
      rcases (mem_gatesAtPos C typeOf pos_v).mp hv with ⟨hv_lt, hv_pos⟩
      have h33 := claim33_quot hT u hu_lt v hv_lt pos_m hvm (hu_pos.symm ▸ hpm) (hv_pos.symm ▸ hmv)
      rw [hu_pos, hll_um] at h33
      rw [h33, gatesAtPos_sum_eq C typeOf pos_m]
      dsimp only; rw [List.map_map]; congr 1
      refine List.map_congr_left fun m hm => ?_
      dsimp only [Function.comp_def]
      rcases (mem_gatesAtPos C typeOf pos_m).mp hm with ⟨hm_lt, hm_pos⟩
      have hmc := mulChild_spec hT hm_lt (hm_pos.symm ▸ hLR)
      have hmr_mem : mulChildRight C m ∈ gatesAtPos C typeOf (pos_m ++ [.mulRight]) :=
        (mem_gatesAtPos C typeOf _).mpr ⟨by omega, hmc.2.2.2.2.trans (by rw [hm_pos])⟩
      rw [hvalR _ hmr_mem]
      have hq_um : gateQuot C typeOf u m = ncConst (scalarQuot C typeOf u m) :=
        gateQuot_eq_ncConst_of_deg_le hT u hu_lt m hm_lt (by rw [hu_pos, hm_pos, hdeg_um])
      have hne_mv : m ≠ v := fun heq => by
        rw [heq, hv_pos] at hm_pos; rw [← hm_pos] at hdeg_um; omega
      have hml_pref : typeOf (mulChildLeft C m) <+: typeOf v := by
        rw [hmc.2.2.2.1, hm_pos, hv_pos]; exact hL_pref
      have hq_mv : gateQuot C typeOf m v =
          scalarQuot C typeOf (mulChildLeft C m) v • C.evalGate (mulChildRight C m) := by
        have hm_pref : typeOf m <+: typeOf v := by rw [hm_pos, hv_pos]; exact hmv
        rw [gateQuot_eq C typeOf hm_lt v, ite_eq_right hne_mv,
          ite_eq_right (not_not.mpr hm_pref), hmc.1]
        dsimp only; rw [ite_eq_left hml_pref]
        have hdeg_ml : T.degAt (typeOf (mulChildLeft C m)) ≤ T.degAt (typeOf v) :=
          le_of_eq (by rw [hmc.2.2.2.1, hm_pos, hv_pos, hdeg_L, hL_eq_dv])
        rw [gateQuot_eq_ncConst_of_deg_le hT _ (by omega) v hv_lt hdeg_ml, ncConst_mul_eq_smul]
      rw [hq_um, xProd_zero_ncConst_right, hq_mv, smul_smul, mul_comm (scalarQuot C typeOf u m)]
    · have hk_um_pos : 1 ≤ k_um := by omega
      have h2k_um : 2 * k_um ≤ k := by omega
      have hlog_um := nat_log2_succ_le_of_two_mul_le hk_um_pos h2k_um
      rcases (ih k_um (by omega)).2 pos_u pos_m hvu hvm hpm (by omega) (le_refl _) with
        ⟨fragQ, hlQ, hmdQ, hdQ, hnnQ, hkeysQ, hvalQ⟩
      change fragQ.shape.mulDepth ≤ 4 * Nat.log 2 k_um + 2 at hmdQ
      change fragQ.shape.depth ≤ 5 * Nat.log 2 k_um + 4 at hdQ
      set p_um := T.leftLeaves pos_m - T.leftLeaves pos_u
      have hp_le : p_um ≤ fragQ.shape.leafCount := by rw [hlQ]; exact T.leftOffset_le_degDiff hpm hvm
      let triplesM : List ((Nat × Nat) × Nat × (Nat × Nat)) :=
        (quotPairsAtPos C typeOf pos_u pos_m).map fun (u, m) => ((u, m), mulChildRight C m, (u, m))
      have hlenM : triplesM.length ≤ w ^ 3 := by
        simpa [triplesM] using le_trans (quotPairsAtPos_length_le hT pos_u pos_m)
          (nat_sq_le_cube (TypedUPT.width_pos hT))
      have htrM : ∀ tr ∈ triplesM, tr.2.1 ∈ fragR.keys ∧ tr.2.2 ∈ fragQ.keys := by
        intro tr htr; simp only [triplesM, List.mem_map] at htr
        rcases htr with ⟨⟨u, m⟩, hum, rfl⟩
        have hm := ((mem_quotPairsAtPos C typeOf pos_u pos_m).mp hum).2
        dsimp only at hm
        rcases (mem_gatesAtPos C typeOf pos_m).mp hm with ⟨hm_lt, hm_pos⟩
        have hmc := mulChild_spec hT hm_lt (hm_pos.symm ▸ hLR)
        rw [hkeysR, hkeysQ]; dsimp only
        exact ⟨(mem_gatesAtPos C typeOf _).mpr ⟨by omega, hmc.2.2.2.2.trans (by rw [hm_pos])⟩, hum⟩
      let fragM := mkMulFrag p_um fragR fragQ hp_le triplesM hlenM htrM
      have hnodupM : (triplesM.map Prod.fst).Nodup := by
        simpa [triplesM, Function.comp_def] using quotPairsAtPos_nodup C typeOf pos_u pos_m
      let rows : List ((Nat × Nat) × List (F × (Nat × Nat))) :=
        (quotPairsAtPos C typeOf pos_u pos_v).map fun (u, v) =>
          ((u, v), (gatesAtPos C typeOf pos_m).map fun m =>
            (scalarQuot C typeOf (mulChildLeft C m) v, (u, m)))
      have hlen1 : rows.length ≤ w ^ 3 := by simpa [rows] using hlen_uv
      have hrows1 : ∀ r ∈ rows, r.2.length ≤ w ∧ ∀ x ∈ r.2, x.2 ∈ fragM.keys := by
        intro r hr; simp only [rows, List.mem_map] at hr; rcases hr with ⟨⟨u, v⟩, huv, rfl⟩
        refine ⟨by simpa using gatesAtPos_length_le hT pos_m, fun x hx => ?_⟩
        simp only [List.mem_map] at hx; rcases hx with ⟨m, hm, rfl⟩
        rcases (mem_quotPairsAtPos C typeOf pos_u pos_v).mp huv with ⟨hu, _⟩; dsimp only at hu
        simp only [fragM, mkMulFrag, triplesM, List.map_map, Function.comp_def]
        simpa using (mem_quotPairsAtPos C typeOf pos_u pos_m).mpr ⟨hu, hm⟩
      let frag := prependSumFrag fragM rows hlen1 hrows1
      have hnodup1 : (rows.map Prod.fst).Nodup := by simpa [rows, Function.comp_def] using hnodup_uv
      refine ⟨frag,
        by simp only [frag, prependSumFrag, fragM, mkMulFrag, OtimesShape.leafCount, hlR, hlQ]; omega,
        by show frag.shape.mulDepth ≤ 4 * Nat.log 2 k + 2
           simp only [frag, prependSumFrag, fragM, mkMulFrag, OtimesShape.mulDepth]; omega,
        by show frag.shape.depth ≤ 5 * Nat.log 2 k + 4
           simp only [frag, prependSumFrag, fragM, mkMulFrag, OtimesShape.depth]; omega,
        by simp only [frag, prependSumFrag, fragM, mkMulFrag, OtimesShape.numNodes]; omega,
        by simp [frag, prependSumFrag, rows, List.map_map, Function.comp_def], fun p hp => ?_⟩
      rcases p with ⟨u, v⟩
      have hmem_row : ((u, v), (gatesAtPos C typeOf pos_m).map fun m =>
          (scalarQuot C typeOf (mulChildLeft C m) v, (u, m))) ∈ rows :=
        List.mem_map.mpr ⟨(u, v), hp, rfl⟩
      rw [prependSumFrag_val fragM rows hnodup1 hlen1 hrows1 hmem_row]
      rcases (mem_quotPairsAtPos C typeOf pos_u pos_v).mp hp with ⟨hu, hv⟩
      rcases (mem_gatesAtPos C typeOf pos_u).mp hu with ⟨hu_lt, hu_pos⟩
      rcases (mem_gatesAtPos C typeOf pos_v).mp hv with ⟨hv_lt, hv_pos⟩
      have h33 := claim33_quot hT u hu_lt v hv_lt pos_m hvm (hu_pos.symm ▸ hpm) (hv_pos.symm ▸ hmv)
      rw [hu_pos] at h33
      rw [h33, gatesAtPos_sum_eq C typeOf pos_m]
      dsimp only; rw [List.map_map]; congr 1
      refine List.map_congr_left fun m hm => ?_
      dsimp only [Function.comp_def]
      have hum : (u, m) ∈ quotPairsAtPos C typeOf pos_u pos_m :=
        (mem_quotPairsAtPos C typeOf pos_u pos_m).mpr ⟨hu, hm⟩
      have hmemM : ((u, m), mulChildRight C m, (u, m)) ∈ triplesM :=
        List.mem_map.mpr ⟨(u, m), hum, rfl⟩
      rw [mkMulFrag_val p_um fragR fragQ hp_le triplesM hnodupM hlenM htrM hmemM]
      rcases (mem_gatesAtPos C typeOf pos_m).mp hm with ⟨hm_lt, hm_pos⟩
      have hmc := mulChild_spec hT hm_lt (hm_pos.symm ▸ hLR)
      have hmr_mem : mulChildRight C m ∈ gatesAtPos C typeOf (pos_m ++ [.mulRight]) :=
        (mem_gatesAtPos C typeOf _).mpr ⟨by omega, hmc.2.2.2.2.trans (by rw [hm_pos])⟩
      rw [hvalR _ hmr_mem, hvalQ (u, m) hum]
      have hne_mv : m ≠ v := fun heq => by
        rw [heq, hv_pos] at hm_pos
        have : T.degAt pos_m = T.degAt pos_v := by rw [hm_pos]
        omega
      have hml_pref : typeOf (mulChildLeft C m) <+: typeOf v := by
        rw [hmc.2.2.2.1, hm_pos, hv_pos]; exact hL_pref
      have hq_mv : gateQuot C typeOf m v =
          scalarQuot C typeOf (mulChildLeft C m) v • C.evalGate (mulChildRight C m) := by
        have hm_pref : typeOf m <+: typeOf v := by rw [hm_pos, hv_pos]; exact hmv
        rw [gateQuot_eq C typeOf hm_lt v, ite_eq_right hne_mv,
          ite_eq_right (not_not.mpr hm_pref), hmc.1]
        dsimp only; rw [ite_eq_left hml_pref]
        have hdeg_ml : T.degAt (typeOf (mulChildLeft C m)) ≤ T.degAt (typeOf v) :=
          le_of_eq (by rw [hmc.2.2.2.1, hm_pos, hv_pos, hdeg_L, hL_eq_dv])
        rw [gateQuot_eq_ncConst_of_deg_le hT _ (by omega) v hv_lt hdeg_ml, ncConst_mul_eq_smul]
      rw [hq_mv, xProd_smul_left]
  · have hk_mv_pos : 1 ≤ k_mv := by omega
    have h2k_mv : 2 * k_mv ≤ k := by omega
    have hlog_mv := nat_log2_succ_le_of_two_mul_le hk_mv_pos h2k_mv
    rcases (ih k_mv (by omega)).2 (pos_m ++ [.mulLeft]) pos_v hL_valid hvv hL_pref
      (by rw [hdeg_L]; omega) (by rw [hdeg_L]) with
      ⟨fragL, hlL, hmdL, hdL, hnnL, hkeysL, hvalL⟩
    rw [hdeg_L] at hlL hmdL hdL hnnL
    change fragL.shape.mulDepth ≤ 4 * Nat.log 2 k_mv + 2 at hmdL
    change fragL.shape.depth ≤ 5 * Nat.log 2 k_mv + 4 at hdL
    let triplesM : List ((Nat × Nat) × (Nat × Nat) × Nat) :=
      (quotPairsAtPos C typeOf pos_m pos_v).map fun (m, v) =>
        ((m, v), (mulChildLeft C m, v), mulChildRight C m)
    have hlenM : triplesM.length ≤ w ^ 3 := by
      simpa [triplesM] using le_trans (quotPairsAtPos_length_le hT pos_m pos_v)
        (nat_sq_le_cube (TypedUPT.width_pos hT))
    have htrM : ∀ tr ∈ triplesM, tr.2.1 ∈ fragL.keys ∧ tr.2.2 ∈ fragR.keys := by
      intro tr htr; simp only [triplesM, List.mem_map] at htr
      rcases htr with ⟨⟨m, v⟩, hmv', rfl⟩
      rcases (mem_quotPairsAtPos C typeOf pos_m pos_v).mp hmv' with ⟨hm, hv⟩
      dsimp only at hm hv
      rcases (mem_gatesAtPos C typeOf pos_m).mp hm with ⟨hm_lt, hm_pos⟩
      have hmc := mulChild_spec hT hm_lt (hm_pos.symm ▸ hLR)
      rw [hkeysL, hkeysR]; dsimp only
      exact ⟨(mem_quotPairsAtPos C typeOf _ _).mpr
          ⟨(mem_gatesAtPos C typeOf _).mpr ⟨by omega, hmc.2.2.2.1.trans (by rw [hm_pos])⟩, hv⟩,
        (mem_gatesAtPos C typeOf _).mpr ⟨by omega, hmc.2.2.2.2.trans (by rw [hm_pos])⟩⟩
    let fragM := mkMulFrag 0 fragL fragR (Nat.zero_le _) triplesM hlenM htrM
    have hnodupM : (triplesM.map Prod.fst).Nodup := by
      simpa [triplesM, Function.comp_def] using quotPairsAtPos_nodup C typeOf pos_m pos_v
    have hvalM : ∀ mv ∈ quotPairsAtPos C typeOf pos_m pos_v,
        fragM.val mv = gateQuot C typeOf mv.1 mv.2 := by
      intro mv hmv'; rcases mv with ⟨m, v⟩
      have hmemM : ((m, v), (mulChildLeft C m, v), mulChildRight C m) ∈ triplesM :=
        List.mem_map.mpr ⟨(m, v), hmv', rfl⟩
      rw [mkMulFrag_val 0 fragL fragR (Nat.zero_le _) triplesM hnodupM hlenM htrM hmemM]
      rcases (mem_quotPairsAtPos C typeOf pos_m pos_v).mp hmv' with ⟨hm, hv⟩
      dsimp only at hm hv
      rcases (mem_gatesAtPos C typeOf pos_m).mp hm with ⟨hm_lt, hm_pos⟩
      rcases (mem_gatesAtPos C typeOf pos_v).mp hv with ⟨hv_lt, hv_pos⟩
      have hmc := mulChild_spec hT hm_lt (hm_pos.symm ▸ hLR)
      have hml_mem : (mulChildLeft C m, v) ∈ quotPairsAtPos C typeOf (pos_m ++ [.mulLeft]) pos_v :=
        (mem_quotPairsAtPos C typeOf _ _).mpr
          ⟨(mem_gatesAtPos C typeOf _).mpr ⟨by omega, hmc.2.2.2.1.trans (by rw [hm_pos])⟩, hv⟩
      have hmr_mem : mulChildRight C m ∈ gatesAtPos C typeOf (pos_m ++ [.mulRight]) :=
        (mem_gatesAtPos C typeOf _).mpr ⟨by omega, hmc.2.2.2.2.trans (by rw [hm_pos])⟩
      rw [hvalL _ hml_mem, hvalR _ hmr_mem, xProd_zero_eq_mul]
      have hne_mv : m ≠ v := fun heq => by
        rw [heq, hv_pos] at hm_pos; have : T.degAt pos_m = T.degAt pos_v := by rw [hm_pos]
        omega
      have hml_pref : typeOf (mulChildLeft C m) <+: typeOf v := by
        rw [hmc.2.2.2.1, hm_pos, hv_pos]; exact hL_pref
      have hm_pref : typeOf m <+: typeOf v := by rw [hm_pos, hv_pos]; exact hmv
      rw [gateQuot_eq C typeOf hm_lt v, ite_eq_right hne_mv,
        ite_eq_right (not_not.mpr hm_pref), hmc.1]
      dsimp only; rw [ite_eq_left hml_pref]
    have hkeysM : fragM.keys = quotPairsAtPos C typeOf pos_m pos_v := by
      simp [fragM, mkMulFrag, triplesM, Function.comp_def]
    exact evalQ_combine_mid hT ih hvu hvv hpm hmv hvm hk2 hkn (by omega) (by omega) fragM
      (by simp only [fragM, mkMulFrag, OtimesShape.leafCount, hlL, hlR]; omega)
      (by show fragM.shape.mulDepth ≤ 4 * Nat.log 2 k + 1
          simp only [fragM, mkMulFrag, OtimesShape.mulDepth]; omega)
      (by show fragM.shape.depth ≤ 5 * Nat.log 2 k + 2
          simp only [fragM, mkMulFrag, OtimesShape.depth]; omega)
      (by simp only [fragM, mkMulFrag, OtimesShape.numNodes]; omega) hkeysM hvalM

private theorem evalQ_step_right {F : Type*} [CommSemiring F] {nVars : Nat}
    {C : UPTCircuit F nVars} {T : ParseShape} {typeOf : Nat → TreePos} {w : Nat}
    (hT : TypedUPT C T typeOf w) {n : Nat}
    (ih : ∀ m < n, DepthRedSpec C T typeOf w m)
    (hU_n : ∀ pos_u : TreePos, T.ValidPos pos_u → T.degAt pos_u ≤ n →
      ∃ frag : OtimesFrag F nVars Nat (w ^ 3) w,
        frag.shape.leafCount = T.degAt pos_u ∧
        frag.shape.mulDepth ≤ 4 * Nat.log 2 (T.degAt pos_u) ∧
        frag.shape.depth ≤ 5 * Nat.log 2 (T.degAt pos_u) + 1 ∧
        frag.shape.numNodes ≤ 5 * T.degAt pos_u - 2 ∧
        frag.keys = gatesAtPos C typeOf pos_u ∧
        ∀ u ∈ gatesAtPos C typeOf pos_u, frag.val u = C.evalGate u)
    {pos_u pos_v pos_m : TreePos} {L R : ParseShape}
    (hvu : T.ValidPos pos_u) (hvv : T.ValidPos pos_v)
    (hpm : pos_u <+: pos_m) (hmv : pos_m <+: pos_v) (hvm : T.ValidPos pos_m)
    (hLR : T.subtree? pos_m = some (.mul L R))
    (h2m : 2 * (L.leafCount + R.leafCount) > T.degAt pos_u + T.degAt pos_v)
    (hR_pref : pos_m ++ [.mulRight] <+: pos_v)
    (h2R : 2 * R.leafCount ≤ T.degAt pos_u + T.degAt pos_v)
    (hk2 : 2 ≤ T.degAt pos_u - T.degAt pos_v)
    (hkn : T.degAt pos_u - T.degAt pos_v ≤ n) :
    ∃ frag : OtimesFrag F nVars (Nat × Nat) (w ^ 3) w,
      frag.shape.leafCount = T.degAt pos_u - T.degAt pos_v ∧
      frag.shape.mulDepth ≤ 4 * Nat.log 2 (T.degAt pos_u - T.degAt pos_v) + 2 ∧
      frag.shape.depth ≤ 5 * Nat.log 2 (T.degAt pos_u - T.degAt pos_v) + 4 ∧
      frag.shape.numNodes ≤ 5 * (T.degAt pos_u - T.degAt pos_v) - 1 ∧
      frag.keys = quotPairsAtPos C typeOf pos_u pos_v ∧
      ∀ p ∈ quotPairsAtPos C typeOf pos_u pos_v, frag.val p = gateQuot C typeOf p.1 p.2 := by
  have hL_valid : T.ValidPos (pos_m ++ [.mulLeft]) := by
    unfold ParseShape.ValidPos; rw [ParseShape.subtree?_append, hLR]; simp [ParseShape.subtree?]
  have hR_valid : T.ValidPos (pos_m ++ [.mulRight]) := by
    unfold ParseShape.ValidPos; rw [ParseShape.subtree?_append, hLR]; simp [ParseShape.subtree?]
  have hdeg_L : T.degAt (pos_m ++ [.mulLeft]) = L.leafCount := by
    rw [ParseShape.degAt, ParseShape.subtree?_append, hLR]; simp [ParseShape.subtree?]
  have hdeg_R : T.degAt (pos_m ++ [.mulRight]) = R.leafCount := by
    rw [ParseShape.degAt, ParseShape.subtree?_append, hLR]; simp [ParseShape.subtree?]
  have hdm_eq : T.degAt pos_m = L.leafCount + R.leafCount := by simp [ParseShape.degAt, hLR, ParseShape.leafCount]
  have hdm_le : T.degAt pos_m ≤ T.degAt pos_u := by
    rcases hpm with ⟨suf, hsuf⟩
    have hm := T.leftLeaves_mono_and_bound pos_u suf (hsuf ▸ hvm)
    rw [hsuf] at hm; omega
  have hdv_le_R : T.degAt pos_v ≤ R.leafCount := by
    rcases hR_pref with ⟨suf, hsuf⟩
    have hm := T.leftLeaves_mono_and_bound (pos_m ++ [.mulRight]) suf (hsuf ▸ hvv)
    rw [hsuf, hdeg_R] at hm; omega
  set k := T.degAt pos_u - T.degAt pos_v
  set k_um := T.degAt pos_u - T.degAt pos_m
  set k_mv := R.leafCount - T.degAt pos_v
  have hk_split : k = k_um + k_mv + L.leafCount := by omega
  have hL_pos := L.leafCount_pos
  rcases hU_n (pos_m ++ [.mulLeft]) hL_valid (by rw [hdeg_L]; omega) with
    ⟨fragL, hlL, hmdL, hdL, hnnL, hkeysL, hvalL⟩
  rw [hdeg_L] at hlL hmdL hdL hnnL
  have hlogL : Nat.log 2 L.leafCount ≤ Nat.log 2 k := Nat.log_mono_right (by omega)
  have hnodup_uv := quotPairsAtPos_nodup C typeOf pos_u pos_v
  have hlen_uv := le_trans (quotPairsAtPos_length_le hT pos_u pos_v)
    (nat_sq_le_cube (TypedUPT.width_pos hT))
  by_cases hk_mv_z : k_mv = 0
  · have hR_eq_dv : R.leafCount = T.degAt pos_v := by omega
    by_cases hk_um_z : k_um = 0
    · have hdeg_um : T.degAt pos_u = T.degAt pos_m := by omega
      have hll_um : T.leftLeaves pos_m - T.leftLeaves pos_u = 0 := by
        have h0 := T.leftOffset_le_degDiff hpm hvm; omega
      let rows : List ((Nat × Nat) × List (F × Nat)) :=
        (quotPairsAtPos C typeOf pos_u pos_v).map fun (u, v) =>
          ((u, v), (gatesAtPos C typeOf pos_m).map fun m =>
            (scalarQuot C typeOf u m * scalarQuot C typeOf (mulChildRight C m) v,
             mulChildLeft C m))
      have hlen1 : rows.length ≤ w ^ 3 := by simpa [rows] using hlen_uv
      have hrows1 : ∀ r ∈ rows, r.2.length ≤ w ∧ ∀ x ∈ r.2, x.2 ∈ fragL.keys := by
        intro r hr
        simp only [rows, List.mem_map] at hr
        rcases hr with ⟨⟨u, v⟩, _, rfl⟩
        refine ⟨by simpa using gatesAtPos_length_le hT pos_m, fun x hx => ?_⟩
        simp only [List.mem_map] at hx
        rcases hx with ⟨m, hm, rfl⟩
        rcases (mem_gatesAtPos C typeOf pos_m).mp hm with ⟨hm_lt, hm_pos⟩
        have hmc := mulChild_spec hT hm_lt (hm_pos.symm ▸ hLR)
        rw [hkeysL, mem_gatesAtPos]
        exact ⟨by omega, hmc.2.2.2.1.trans (by rw [hm_pos])⟩
      let frag := prependSumFrag fragL rows hlen1 hrows1
      have hnodup1 : (rows.map Prod.fst).Nodup := by
        have : rows.map Prod.fst = quotPairsAtPos C typeOf pos_u pos_v := by
          simp [rows, List.map_map, Function.comp_def]
        rw [this]; exact hnodup_uv
      refine ⟨frag, by simp only [frag, prependSumFrag, OtimesShape.leafCount, hlL]; omega,
        by simp only [frag, prependSumFrag, OtimesShape.mulDepth]; omega,
        by simp only [frag, prependSumFrag, OtimesShape.depth]; omega,
        by simp only [frag, prependSumFrag, OtimesShape.numNodes]; omega,
        by simp [frag, prependSumFrag, rows, List.map_map, Function.comp_def], fun p hp => ?_⟩
      rcases p with ⟨u, v⟩
      have hmem_row : ((u, v), (gatesAtPos C typeOf pos_m).map fun m =>
          (scalarQuot C typeOf u m * scalarQuot C typeOf (mulChildRight C m) v,
           mulChildLeft C m)) ∈ rows := List.mem_map.mpr ⟨(u, v), hp, rfl⟩
      rw [prependSumFrag_val fragL rows hnodup1 hlen1 hrows1 hmem_row]
      rcases (mem_quotPairsAtPos C typeOf pos_u pos_v).mp hp with ⟨hu, hv⟩
      rcases (mem_gatesAtPos C typeOf pos_u).mp hu with ⟨hu_lt, hu_pos⟩
      rcases (mem_gatesAtPos C typeOf pos_v).mp hv with ⟨hv_lt, hv_pos⟩
      have h33 := claim33_quot hT u hu_lt v hv_lt pos_m hvm (hu_pos.symm ▸ hpm) (hv_pos.symm ▸ hmv)
      rw [hu_pos, hll_um] at h33
      rw [h33, gatesAtPos_sum_eq C typeOf pos_m]
      dsimp only; rw [List.map_map]; congr 1
      refine List.map_congr_left fun m hm => ?_
      dsimp only [Function.comp_def]
      rcases (mem_gatesAtPos C typeOf pos_m).mp hm with ⟨hm_lt, hm_pos⟩
      have hmc := mulChild_spec hT hm_lt (hm_pos.symm ▸ hLR)
      have hml_mem : mulChildLeft C m ∈ gatesAtPos C typeOf (pos_m ++ [.mulLeft]) :=
        (mem_gatesAtPos C typeOf _).mpr ⟨by omega, hmc.2.2.2.1.trans (by rw [hm_pos])⟩
      rw [hvalL _ hml_mem]
      have hq_um : gateQuot C typeOf u m = ncConst (scalarQuot C typeOf u m) :=
        gateQuot_eq_ncConst_of_deg_le hT u hu_lt m hm_lt (by rw [hu_pos, hm_pos, hdeg_um])
      have hne_mv : m ≠ v := fun heq => by
        rw [heq, hv_pos] at hm_pos; rw [← hm_pos] at hdeg_um; omega
      have hmr_pref : typeOf (mulChildRight C m) <+: typeOf v := by
        rw [hmc.2.2.2.2, hm_pos, hv_pos]; exact hR_pref
      have hnpl : ¬ (typeOf (mulChildLeft C m) <+: typeOf v) := by
        intro hpl; rw [hmc.2.2.2.1, hm_pos, hv_pos] at hpl
        exact prefix_dir_exclusive' (by decide) ⟨hpl, hR_pref⟩
      have hq_mv : gateQuot C typeOf m v =
          scalarQuot C typeOf (mulChildRight C m) v • C.evalGate (mulChildLeft C m) := by
        have hm_pref : typeOf m <+: typeOf v := by rw [hm_pos, hv_pos]; exact hmv
        rw [gateQuot_eq C typeOf hm_lt v, ite_eq_right hne_mv,
          ite_eq_right (not_not.mpr hm_pref), hmc.1]
        dsimp only; rw [ite_eq_right hnpl]
        have hdeg_mr : T.degAt (typeOf (mulChildRight C m)) ≤ T.degAt (typeOf v) :=
          le_of_eq (by rw [hmc.2.2.2.2, hm_pos, hv_pos, hdeg_R, hR_eq_dv])
        rw [gateQuot_eq_ncConst_of_deg_le hT _ (by omega) v hv_lt hdeg_mr, mul_ncConst_eq_smul]
      rw [hq_um, xProd_zero_ncConst_right, hq_mv, smul_smul, mul_comm (scalarQuot C typeOf u m)]
    · have hk_um_pos : 1 ≤ k_um := by omega
      have h2k_um : 2 * k_um ≤ k := by omega
      have hlog_um := nat_log2_succ_le_of_two_mul_le hk_um_pos h2k_um
      rcases (ih k_um (by omega)).2 pos_u pos_m hvu hvm hpm (by omega) (le_refl _) with
        ⟨fragQ, hlQ, hmdQ, hdQ, hnnQ, hkeysQ, hvalQ⟩
      change fragQ.shape.mulDepth ≤ 4 * Nat.log 2 k_um + 2 at hmdQ
      change fragQ.shape.depth ≤ 5 * Nat.log 2 k_um + 4 at hdQ
      set p_um := T.leftLeaves pos_m - T.leftLeaves pos_u
      have hp_le : p_um ≤ fragQ.shape.leafCount := by rw [hlQ]; exact T.leftOffset_le_degDiff hpm hvm
      let triplesM : List ((Nat × Nat) × Nat × (Nat × Nat)) :=
        (quotPairsAtPos C typeOf pos_u pos_m).map fun (u, m) => ((u, m), mulChildLeft C m, (u, m))
      have hlenM : triplesM.length ≤ w ^ 3 := by
        simpa [triplesM] using le_trans (quotPairsAtPos_length_le hT pos_u pos_m)
          (nat_sq_le_cube (TypedUPT.width_pos hT))
      have htrM : ∀ tr ∈ triplesM, tr.2.1 ∈ fragL.keys ∧ tr.2.2 ∈ fragQ.keys := by
        intro tr htr; simp only [triplesM, List.mem_map] at htr
        rcases htr with ⟨⟨u, m⟩, hum, rfl⟩
        have hm := ((mem_quotPairsAtPos C typeOf pos_u pos_m).mp hum).2
        dsimp only at hm
        rcases (mem_gatesAtPos C typeOf pos_m).mp hm with ⟨hm_lt, hm_pos⟩
        have hmc := mulChild_spec hT hm_lt (hm_pos.symm ▸ hLR)
        rw [hkeysL, hkeysQ]; dsimp only
        exact ⟨(mem_gatesAtPos C typeOf _).mpr ⟨by omega, hmc.2.2.2.1.trans (by rw [hm_pos])⟩, hum⟩
      let fragM := mkMulFrag p_um fragL fragQ hp_le triplesM hlenM htrM
      have hnodupM : (triplesM.map Prod.fst).Nodup := by
        simpa [triplesM, Function.comp_def] using quotPairsAtPos_nodup C typeOf pos_u pos_m
      let rows : List ((Nat × Nat) × List (F × (Nat × Nat))) :=
        (quotPairsAtPos C typeOf pos_u pos_v).map fun (u, v) =>
          ((u, v), (gatesAtPos C typeOf pos_m).map fun m =>
            (scalarQuot C typeOf (mulChildRight C m) v, (u, m)))
      have hlen1 : rows.length ≤ w ^ 3 := by simpa [rows] using hlen_uv
      have hrows1 : ∀ r ∈ rows, r.2.length ≤ w ∧ ∀ x ∈ r.2, x.2 ∈ fragM.keys := by
        intro r hr; simp only [rows, List.mem_map] at hr; rcases hr with ⟨⟨u, v⟩, huv, rfl⟩
        refine ⟨by simpa using gatesAtPos_length_le hT pos_m, fun x hx => ?_⟩
        simp only [List.mem_map] at hx; rcases hx with ⟨m, hm, rfl⟩
        rcases (mem_quotPairsAtPos C typeOf pos_u pos_v).mp huv with ⟨hu, _⟩; dsimp only at hu
        simp only [fragM, mkMulFrag, triplesM, List.map_map, Function.comp_def]
        simpa using (mem_quotPairsAtPos C typeOf pos_u pos_m).mpr ⟨hu, hm⟩
      let frag := prependSumFrag fragM rows hlen1 hrows1
      have hnodup1 : (rows.map Prod.fst).Nodup := by simpa [rows, Function.comp_def] using hnodup_uv
      refine ⟨frag,
        by simp only [frag, prependSumFrag, fragM, mkMulFrag, OtimesShape.leafCount, hlL, hlQ]; omega,
        by show frag.shape.mulDepth ≤ 4 * Nat.log 2 k + 2
           simp only [frag, prependSumFrag, fragM, mkMulFrag, OtimesShape.mulDepth]; omega,
        by show frag.shape.depth ≤ 5 * Nat.log 2 k + 4
           simp only [frag, prependSumFrag, fragM, mkMulFrag, OtimesShape.depth]; omega,
        by simp only [frag, prependSumFrag, fragM, mkMulFrag, OtimesShape.numNodes]; omega,
        by simp [frag, prependSumFrag, rows, List.map_map, Function.comp_def], fun p hp => ?_⟩
      rcases p with ⟨u, v⟩
      have hmem_row : ((u, v), (gatesAtPos C typeOf pos_m).map fun m =>
          (scalarQuot C typeOf (mulChildRight C m) v, (u, m))) ∈ rows :=
        List.mem_map.mpr ⟨(u, v), hp, rfl⟩
      rw [prependSumFrag_val fragM rows hnodup1 hlen1 hrows1 hmem_row]
      rcases (mem_quotPairsAtPos C typeOf pos_u pos_v).mp hp with ⟨hu, hv⟩
      rcases (mem_gatesAtPos C typeOf pos_u).mp hu with ⟨hu_lt, hu_pos⟩
      rcases (mem_gatesAtPos C typeOf pos_v).mp hv with ⟨hv_lt, hv_pos⟩
      have h33 := claim33_quot hT u hu_lt v hv_lt pos_m hvm (hu_pos.symm ▸ hpm) (hv_pos.symm ▸ hmv)
      rw [hu_pos] at h33
      rw [h33, gatesAtPos_sum_eq C typeOf pos_m]
      dsimp only; rw [List.map_map]; congr 1
      refine List.map_congr_left fun m hm => ?_
      dsimp only [Function.comp_def]
      have hum : (u, m) ∈ quotPairsAtPos C typeOf pos_u pos_m :=
        (mem_quotPairsAtPos C typeOf pos_u pos_m).mpr ⟨hu, hm⟩
      have hmemM : ((u, m), mulChildLeft C m, (u, m)) ∈ triplesM :=
        List.mem_map.mpr ⟨(u, m), hum, rfl⟩
      rw [mkMulFrag_val p_um fragL fragQ hp_le triplesM hnodupM hlenM htrM hmemM]
      rcases (mem_gatesAtPos C typeOf pos_m).mp hm with ⟨hm_lt, hm_pos⟩
      have hmc := mulChild_spec hT hm_lt (hm_pos.symm ▸ hLR)
      have hml_mem : mulChildLeft C m ∈ gatesAtPos C typeOf (pos_m ++ [.mulLeft]) :=
        (mem_gatesAtPos C typeOf _).mpr ⟨by omega, hmc.2.2.2.1.trans (by rw [hm_pos])⟩
      rw [hvalL _ hml_mem, hvalQ (u, m) hum]
      have hne_mv : m ≠ v := fun heq => by
        rw [heq, hv_pos] at hm_pos; have : T.degAt pos_m = T.degAt pos_v := by rw [hm_pos]
        omega
      have hnpl : ¬ (typeOf (mulChildLeft C m) <+: typeOf v) := fun hpl => by
        rw [hmc.2.2.2.1, hm_pos, hv_pos] at hpl; exact prefix_dir_exclusive' (by decide) ⟨hpl, hR_pref⟩
      have hq_mv : gateQuot C typeOf m v =
          scalarQuot C typeOf (mulChildRight C m) v • C.evalGate (mulChildLeft C m) := by
        have hm_pref : typeOf m <+: typeOf v := by rw [hm_pos, hv_pos]; exact hmv
        rw [gateQuot_eq C typeOf hm_lt v, ite_eq_right hne_mv,
          ite_eq_right (not_not.mpr hm_pref), hmc.1]
        dsimp only; rw [ite_eq_right hnpl]
        have hdeg_mr : T.degAt (typeOf (mulChildRight C m)) ≤ T.degAt (typeOf v) :=
          le_of_eq (by rw [hmc.2.2.2.2, hm_pos, hv_pos, hdeg_R, hR_eq_dv])
        rw [gateQuot_eq_ncConst_of_deg_le hT _ (by omega) v hv_lt hdeg_mr, mul_ncConst_eq_smul]
      rw [hq_mv, xProd_smul_left]
  · have hk_mv_pos : 1 ≤ k_mv := by omega
    have h2k_mv : 2 * k_mv ≤ k := by omega
    have hlog_mv := nat_log2_succ_le_of_two_mul_le hk_mv_pos h2k_mv
    rcases (ih k_mv (by omega)).2 (pos_m ++ [.mulRight]) pos_v hR_valid hvv hR_pref
      (by rw [hdeg_R]; omega) (by rw [hdeg_R]) with
      ⟨fragR, hlR, hmdR, hdR, hnnR, hkeysR, hvalR⟩
    rw [hdeg_R] at hlR hmdR hdR hnnR
    change fragR.shape.mulDepth ≤ 4 * Nat.log 2 k_mv + 2 at hmdR
    change fragR.shape.depth ≤ 5 * Nat.log 2 k_mv + 4 at hdR
    let triplesM : List ((Nat × Nat) × Nat × (Nat × Nat)) :=
      (quotPairsAtPos C typeOf pos_m pos_v).map fun (m, v) =>
        ((m, v), mulChildLeft C m, (mulChildRight C m, v))
    have hlenM : triplesM.length ≤ w ^ 3 := by
      simpa [triplesM] using le_trans (quotPairsAtPos_length_le hT pos_m pos_v)
        (nat_sq_le_cube (TypedUPT.width_pos hT))
    have htrM : ∀ tr ∈ triplesM, tr.2.1 ∈ fragL.keys ∧ tr.2.2 ∈ fragR.keys := by
      intro tr htr; simp only [triplesM, List.mem_map] at htr
      rcases htr with ⟨⟨m, v⟩, hmv', rfl⟩
      rcases (mem_quotPairsAtPos C typeOf pos_m pos_v).mp hmv' with ⟨hm, hv⟩
      dsimp only at hm hv
      rcases (mem_gatesAtPos C typeOf pos_m).mp hm with ⟨hm_lt, hm_pos⟩
      have hmc := mulChild_spec hT hm_lt (hm_pos.symm ▸ hLR)
      rw [hkeysL, hkeysR]; dsimp only
      exact ⟨(mem_gatesAtPos C typeOf _).mpr ⟨by omega, hmc.2.2.2.1.trans (by rw [hm_pos])⟩,
        (mem_quotPairsAtPos C typeOf _ _).mpr
          ⟨(mem_gatesAtPos C typeOf _).mpr ⟨by omega, hmc.2.2.2.2.trans (by rw [hm_pos])⟩, hv⟩⟩
    let fragM := mkMulFrag 0 fragL fragR (Nat.zero_le _) triplesM hlenM htrM
    have hnodupM : (triplesM.map Prod.fst).Nodup := by
      simpa [triplesM, Function.comp_def] using quotPairsAtPos_nodup C typeOf pos_m pos_v
    have hvalM : ∀ mv ∈ quotPairsAtPos C typeOf pos_m pos_v,
        fragM.val mv = gateQuot C typeOf mv.1 mv.2 := by
      intro mv hmv'; rcases mv with ⟨m, v⟩
      have hmemM : ((m, v), mulChildLeft C m, (mulChildRight C m, v)) ∈ triplesM :=
        List.mem_map.mpr ⟨(m, v), hmv', rfl⟩
      rw [mkMulFrag_val 0 fragL fragR (Nat.zero_le _) triplesM hnodupM hlenM htrM hmemM]
      rcases (mem_quotPairsAtPos C typeOf pos_m pos_v).mp hmv' with ⟨hm, hv⟩
      dsimp only at hm hv
      rcases (mem_gatesAtPos C typeOf pos_m).mp hm with ⟨hm_lt, hm_pos⟩
      rcases (mem_gatesAtPos C typeOf pos_v).mp hv with ⟨hv_lt, hv_pos⟩
      have hmc := mulChild_spec hT hm_lt (hm_pos.symm ▸ hLR)
      have hml_mem : mulChildLeft C m ∈ gatesAtPos C typeOf (pos_m ++ [.mulLeft]) :=
        (mem_gatesAtPos C typeOf _).mpr ⟨by omega, hmc.2.2.2.1.trans (by rw [hm_pos])⟩
      have hmr_mem : (mulChildRight C m, v) ∈
          quotPairsAtPos C typeOf (pos_m ++ [.mulRight]) pos_v :=
        (mem_quotPairsAtPos C typeOf _ _).mpr
          ⟨(mem_gatesAtPos C typeOf _).mpr ⟨by omega, hmc.2.2.2.2.trans (by rw [hm_pos])⟩, hv⟩
      rw [hvalL _ hml_mem, hvalR _ hmr_mem, xProd_zero_eq_mul]
      have hne_mv : m ≠ v := fun heq => by
        rw [heq, hv_pos] at hm_pos; have : T.degAt pos_m = T.degAt pos_v := by rw [hm_pos]
        omega
      have hnpl : ¬ (typeOf (mulChildLeft C m) <+: typeOf v) := by
        intro hpl; rw [hmc.2.2.2.1, hm_pos, hv_pos] at hpl
        exact prefix_dir_exclusive' (by decide) ⟨hpl, hR_pref⟩
      have hm_pref : typeOf m <+: typeOf v := by rw [hm_pos, hv_pos]; exact hmv
      rw [gateQuot_eq C typeOf hm_lt v, ite_eq_right hne_mv,
        ite_eq_right (not_not.mpr hm_pref), hmc.1]
      dsimp only; rw [ite_eq_right hnpl]
    have hkeysM : fragM.keys = quotPairsAtPos C typeOf pos_m pos_v := by
      simp [fragM, mkMulFrag, triplesM, Function.comp_def]
    exact evalQ_combine_mid hT ih hvu hvv hpm hmv hvm hk2 hkn (by omega) (by omega) fragM
      (by simp only [fragM, mkMulFrag, OtimesShape.leafCount, hlL, hlR]; omega)
      (by show fragM.shape.mulDepth ≤ 4 * Nat.log 2 k + 1
          simp only [fragM, mkMulFrag, OtimesShape.mulDepth]; omega)
      (by show fragM.shape.depth ≤ 5 * Nat.log 2 k + 2
          simp only [fragM, mkMulFrag, OtimesShape.depth]; omega)
      (by simp only [fragM, mkMulFrag, OtimesShape.numNodes]; omega) hkeysM hvalM

private theorem depthRedSpec_all {F : Type*} [CommSemiring F] {nVars : Nat}
    (C : UPTCircuit F nVars) (T : ParseShape) (typeOf : Nat → TreePos) (w : Nat)
    (hT : TypedUPT C T typeOf w) : ∀ n, DepthRedSpec C T typeOf w n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h m ih =>
      have hU : ∀ pos_u : TreePos, T.ValidPos pos_u → T.degAt pos_u ≤ m → _ :=
        fun pos_u hvp hle => evalU_step hT ih pos_u hvp hle
      refine ⟨hU, fun pos_u pos_v hvu hvv hpref hlt hle => ?_⟩
      by_cases hk1 : T.degAt pos_u - T.degAt pos_v = 1
      · rcases evalQ_deg_one hT hvu hvv hpref hk1 with ⟨frag, hl, hmd, hd, hnn, hkeys, hval⟩
        exact ⟨frag, by omega, by rw [hk1, Nat.log_one_right]; omega,
          by rw [hk1, Nat.log_one_right]; omega, by omega, hkeys, hval⟩
      · have hk2 : 2 ≤ T.degAt pos_u - T.degAt pos_v := by omega
        rcases findQuotSplit_spec T pos_u pos_v hvu hvv hpref hlt with
          ⟨hpm, hmv, hvm, L, R, hLR, h2m, hdir⟩
        rcases hdir with ⟨hL_pref, h2L⟩ | ⟨hR_pref, h2R⟩
        · exact evalQ_step_left hT ih hU hvu hvv hpm hmv hvm hLR h2m hL_pref h2L hk2 hle
        · exact evalQ_step_right hT ih hU hvu hvv hpm hmv hvm hLR h2m hR_pref h2R hk2 hle

/-- **`Lemma 3.2` (Depth Reduction to `UPT ⊗`-Circuits):**
Every canonical `UPT` circuit `C` of parse-tree shape `T` (`d = T.leafCount`) and preimage-width
`w` is equivalent to a well-formed canonical `UPT ⊗`-circuit `C'` of preimage-width `≤ w^3`,
multiplicative depth `≤ 4 * Nat.log 2 d`, total depth `≤ 5 * Nat.log 2 d + 1`, size
`≤ 5 * d * w^3`, and sum fan-in `≤ w`. -/
theorem lemma32_depth_red_to_otimes {F : Type*} [CommSemiring F] {n : Nat}
    (C : UPTCircuit F n) (T : ParseShape) (typeOf : Nat → TreePos) (w : Nat)
    (hT : TypedUPT C T typeOf w) :
    ∃ (C' : UPTOtimesCircuit F n) (S : OtimesShape) (typeOf' : Nat → TreePos),
      S.WF ∧ S.leafCount = T.leafCount ∧
      TypedOtimesUPT C' S typeOf' (w ^ 3) ∧
      C'.evalPoly = C.evalPoly ∧
      C'.mulDepth ≤ 4 * Nat.log 2 T.leafCount ∧
      C'.depth ≤ 5 * Nat.log 2 T.leafCount + 1 ∧
      C'.size ≤ 5 * T.leafCount * w ^ 3 ∧
      (∀ (i : Nat) (terms : List (F × Nat)),
        C'.gates[i]? = some (OtimesGate.sum terms) → terms.length ≤ w) := by
  have hvp_root : T.ValidPos [] := by simp [ParseShape.ValidPos, ParseShape.subtree?]
  have hdeg_root : T.degAt [] = T.leafCount := by simp [ParseShape.degAt, ParseShape.subtree?]
  rcases (depthRedSpec_all C T typeOf w hT T.leafCount).1 [] hvp_root (by rw [hdeg_root]) with
    ⟨frag, hl, hmd, hd, hnn, hkeys, hval⟩
  rw [hdeg_root] at hl hmd hd hnn
  have hout_mem : C.out ∈ frag.keys := by rw [hkeys, mem_gatesAtPos]; exact ⟨C.out_lt, hT.out_pos⟩
  let C' := frag.toCircuit C.out hout_mem
  have hT' := frag.toTypedOtimesUPT C.out hout_mem
  have hdep := hT'.depth_le_shape
  have hU_can := UPTOtimesCircuit.toUPTCircuit_typedUPT hT'
  have hsz_upt := TypedUPT.size_le_numNodes_mul hU_can
  rw [C'.toUPTCircuit_size, OtimesShape.numNodes_toParseShape] at hsz_upt
  have hd_pos := T.leafCount_pos
  refine ⟨C', frag.shape, frag.typeOf, frag.shape_wf, hl, hT', ?_,
    le_trans hdep.1 hmd, le_trans hdep.2 hd,
    le_trans hsz_upt (Nat.mul_le_mul_right (w ^ 3) (by omega)), frag.toCircuit_fanin C.out hout_mem⟩
  change C'.evalPoly = C.evalGate C.out
  rw [frag.toCircuit_evalPoly C.out hout_mem,
    hval C.out ((mem_gatesAtPos C typeOf []).mpr ⟨C.out_lt, hT.out_pos⟩)]

/-- **`Theorem 1.4` (`shuffling-theorem`):**
Every `UPT` circuit `C` of parse-tree shape `T` (`d = T.leafCount`) and preimage-width `w` (with
at least one valid parse tree) admits a permutation `σ : Equiv.Perm (Fin d)` and a canonical
`UPT` circuit `C'` computing `Δ_σ(C.evalPoly)` of preimage-width `≤ w^3`, multiplicative depth
`≤ 4 * Nat.log 2 d`, total depth `≤ 5 * Nat.log 2 d + 1` (hence `≤ 6 * Nat.log 2 d + 1`), size
`≤ 5 * d * w^3`, and sum fan-in `≤ w`. -/
theorem theorem14_upt_depth_reduction {F : Type*} [CommSemiring F] {n : Nat}
    (C : UPTCircuit F n) (T : ParseShape) (w : Nat)
    (hUPT : IsUPT C T w) (hout : ∃ pt, ValidPT C C.out pt) :
    ∃ (σ : Equiv.Perm (Fin T.leafCount)) (C' : UPTCircuit F n)
      (S : ParseShape) (typeOf' : Nat → TreePos),
      S.leafCount = T.leafCount ∧
      TypedUPT C' S typeOf' (w ^ 3) ∧
      C'.evalPoly = shufflePoly σ C.evalPoly ∧
      uptMulDepth C' ≤ 4 * Nat.log 2 T.leafCount ∧
      uptDepth C' ≤ 5 * Nat.log 2 T.leafCount + 1 ∧
      uptDepth C' ≤ 6 * Nat.log 2 T.leafCount + 1 ∧
      C'.size ≤ 5 * T.leafCount * w ^ 3 ∧
      (∀ (i : Nat) (terms : List (F × Nat)),
        C'.gates[i]? = some (UPTGate.sum terms) → terms.length ≤ w) := by
  rcases lemma27_canonical_wlog C T w hUPT hout with ⟨C_can, typeOf_can, hT_can, hev_can⟩
  rcases lemma32_depth_red_to_otimes C_can T typeOf_can w hT_can with
    ⟨C_ox, S_ox, typeOf', hSwf, hSlc, hTox, hev_ox, hmd_ox, hd_ox, hsz_ox, hfan_ox⟩
  let τ : Equiv.Perm (Fin S_ox.leafCount) := S_ox.shapePerm hSwf
  let e : Fin S_ox.leafCount ≃ Fin T.leafCount := finCongr hSlc
  let σ : Equiv.Perm (Fin T.leafCount) := e.symm.trans (τ.trans e)
  have hev_sh := lemma36_otimes_to_shuffling C_ox S_ox hSwf typeOf' (w ^ 3) hTox
  have hsh_eq : shufflePoly σ C.evalPoly = C_ox.toUPTCircuit.evalPoly := by
    rw [hev_sh, hev_ox, hev_can]
    apply ncCoeff_ext; intro wd
    rw [ncCoeff_shufflePoly, ncCoeff_shufflePoly]
    congr 1
    by_cases hwd : wd.length = T.leafCount
    · have hwd' : wd.length = S_ox.leafCount := hwd.trans hSlc.symm
      unfold shuffleWord; split
      · refine List.ext_getElem (by simp [hSlc]) (fun i hi1 hi2 => ?_)
        have hinv : σ⁻¹ ⟨i, by simpa using hi1⟩ = e (τ⁻¹ (e.symm ⟨i, by simpa using hi1⟩)) := by
          rw [Equiv.Perm.inv_eq_iff_eq]; dsimp [σ]; simp
        have hk : (σ⁻¹ ⟨i, by simpa using hi1⟩).val = (τ⁻¹ ⟨i, by simpa using hi2⟩).val := by
          rw [hinv]; exact congrArg (fun x : Fin S_ox.leafCount => (τ⁻¹ x).val) (Fin.ext rfl)
        simp only [List.getElem_ofFn, hk, τ]
      · exact absurd hwd ‹_›
    · have hwd' : ¬ (wd.length = S_ox.leafCount) := fun h => hwd (h.trans hSlc)
      unfold shuffleWord; split
      · exact absurd ‹_› hwd
      · rfl
  have hfan_upt : ∀ (i : Nat) (terms : List (F × Nat)),
      C_ox.toUPTCircuit.gates[i]? = some (UPTGate.sum terms) → terms.length ≤ w := by
    intro i terms hg; simp only [UPTOtimesCircuit.toUPTCircuit, List.getElem?_map] at hg
    cases hcg : C_ox.gates[i]? with
    | none => simp [hcg] at hg
    | some og =>
        rw [hcg] at hg; cases og <;> simp [eraseOtimesGate] at hg
        subst hg; exact hfan_ox i _ hcg
  refine ⟨σ, C_ox.toUPTCircuit, S_ox.toParseShape, typeOf', by simpa using hSlc,
    UPTOtimesCircuit.toUPTCircuit_typedUPT hTox, hsh_eq.symm,
    by rw [UPTOtimesCircuit.toUPTCircuit_mulDepth]; exact hmd_ox,
    by rw [UPTOtimesCircuit.toUPTCircuit_depth]; exact hd_ox,
    by rw [UPTOtimesCircuit.toUPTCircuit_depth]; omega,
    by rw [UPTOtimesCircuit.toUPTCircuit_size]; exact hsz_ox, hfan_upt⟩

end PNP.SaptharishiT18UPTDepthReductionCore
