/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.NearMaxCircuitAndLinearBounds
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Lattice.Fold

/-!
# KS '25 De Morgan Short-Circuit Error Model, DAG-Protocols, and `Theorem 3.4(1)`

This module develops the circuit, Karchmer–Wigderson search, DAG-protocol, rectangular-correctness,
and short-circuit / feedback-channel error models of Yael Tauman Kalai and Raghuvansh R. Saxena,
*Polynomial Size, Short-Circuit Resilient Circuits for `NC`* (*16th Innovations in Theoretical
Computer Science Conference (ITCS 2025)*, LIPIcs Vol. 325, Art. 90, pp. 90:1–90:18,
`https://doi.org/10.4230/LIPIcs.ITCS.2025.90`; full version *ECCC* `TR25-013`,
`https://eccc.weizmann.ac.il/report/2025/013/`), corresponding to Sections 3.1–3.3 of the paper,
and proves `Theorem 3.4(1)` together with a double-rail compiler from unate `B2Circuit`s (`IsU2`)
into De Morgan `KSCircuit`s.

## Main Contents

1. **De Morgan Circuits & Short-Circuit Error Model `E_Θ(C)` (`Sections 3.1 & 3.3`):**
   - Defines `KSInput n`, `KSLit n`, `KSGateKind n`, and finite topologically ranked De Morgan
     circuits `KSCircuit n` (`V_∧`, `V_∨`, and input literals `x_i, ¬x_i`).
   - Defines exact circuit size `KSCircuit.size` (`‖C‖`), exact input-to-output longest-path depth
     `KSCircuit.depth` (matching explicit directed paths `KSCircuit.IsInputToOutPath`), standard
     evaluation `KSCircuit.eval` (`Equation (1)`), and short-circuit faulty evaluation
     `KSCircuit.evalErr` (`Equation (2)`).
   - Proves directional monotonicity of De Morgan short-circuit errors (`evalErrGate_orPart_le`,
     `evalErrGate_andPart_ge`): short-circuiting `∧`-gates never decreases wire values (`0 → 1`
     only), and short-circuiting `∨`-gates never increases wire values (`1 → 0` only).
   - Formalizes rectangular circuit error sets and the per-path threshold family `InETheta C Θ`
     (`E_Θ(C)`), together with `ComputesDespiteETheta C f Θ`.
2. **Search Problems, `KW_f`, DAG-Protocols, and Rectangular Correctness (`Sections 3.1 & 3.2`):**
   - Defines `SearchProblem X Y O`, the Karchmer–Wigderson search problem `KWGame f`, and finite
     topologically ranked `DagProtocol X Y O` (`V_A ∪ V_B ∪ V_O`, `rt`, message maps, leaf labels).
   - Defines combinatorial rectangle projections (`rectA`, `rectB`, `rectClosure`), protocol vertex
     rectangles `DagProtocol.rect` (`Definition 3.1`), `Observation 3.2` (`observation_3_2_alice`,
     `observation_3_2_bob`), `DagProtocol.RectangularCorrect` (`Definition 3.3`), and proves that
     rectangular correctness implies standard execution correctness (`rectangularCorrect_implies_solves`).
3. **Feedback-Channel DAG-Protocol Error Model `Ξ_Θ(Π)` & `Theorem 3.4(1)` (`Sections 3.2 & 3.3`):**
   - Formalizes `DagErrorA Π`, `DagErrorB Π`, the corrupted protocol `Π.withError` (`Π_Ξ`,
     `Equation (3)`), `InXiThetaA Π Θ` and `InXiThetaB Π Θ` (`Ξ_Θ(Π)`), and
     `DagProtocol.RectangularCorrectDespiteTheta`.
   - **`Theorem 3.4(1)` (`ks25_theorem_3_4_part1`):** Every De Morgan circuit `C` computing `f`
     compiles to a `DagProtocol` of identical size (`Π.size = C.size`), identical depth
     (`Π.depth = C.depth`), and bounded out-degree (`Π.maxOutDeg ≤ C.maxFanIn`) that solves
     `KWGame f` with rectangular correctness.
4. **Unate `B2Circuit` (`IsU2`) to De Morgan `KSCircuit` Bridge (`Section 4`):**
   - Compiles any well-formed unate `NearMaxCircuitAndLinearBounds.B2Circuit` (`IsU2`, i.e.
     `B_2 \ {XOR, XNOR}`) on `n ≥ 1` inputs into an equivalent fan-in-`≤ 2` `KSCircuit n` of size
     `2 * n + 2 * C.size + 1` via exact De Morgan double-rail synthesis.

## References

- Yael Tauman Kalai and Raghuvansh R. Saxena (2025), *Polynomial Size, Short-Circuit Resilient
  Circuits for `NC`*, *ITCS 2025*, LIPIcs Vol. 325, Art. 90, pp. 90:1–90:18
  (`https://doi.org/10.4230/LIPIcs.ITCS.2025.90`; *ECCC* `TR25-013`).
- Alexander A. Razborov (1995), *Unprovability of lower bounds on circuit size in certain fragments
  of bounded arithmetic*, *Izvestiya: Mathematics* 59(1):205–227.
- Dmitry Sokolov (2017), *Dag-like communication and its applications*, *CSR 2017*, LNCS Vol. 10304,
  pp. 294–307.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PNP.KS25CircuitDagBridgeCore

open Classical
open PNP.NearMaxCircuitAndLinearBounds

/-! ## Section 1: Boolean Inputs, Literals, and De Morgan Circuits (`Section 3.1`) -/

/-- `n`-bit Boolean assignment `{0, 1}^n` represented as `Fin n → Bool`. -/
abbrev KSInput (n : Nat) : Type := Fin n → Bool

/-- Convert a `Word` (`List Bool`) to `KSInput n` via zero-padded bit lookup. -/
def wordToKSInput (n : Nat) (w : Word) : KSInput n :=
  fun i => PNP.OracleCircuit.lookup w i.val

/-- Convert `KSInput n` to a `Word` (`List Bool`) of exact length `n`. -/
def ksInputToWord (n : Nat) (x : KSInput n) : Word :=
  List.ofFn x

/-- `ksInputToWord n x` always has exact length `n`. -/
@[simp] theorem ksInputToWord_length (n : Nat) (x : KSInput n) :
    (ksInputToWord n x).length = n := by
  simp [ksInputToWord]

/-- Converting `x : KSInput n` to a `Word` and back recovers `x`. -/
@[simp] theorem wordToKSInput_ksInputToWord (n : Nat) (x : KSInput n) :
    wordToKSInput n (ksInputToWord n x) = x := by
  funext i
  simp [wordToKSInput, ksInputToWord, PNP.OracleCircuit.lookup]

/-- Converting an `n`-bit `Word` `w` (`w.length = n`) to `KSInput n` and back recovers `w`. -/
theorem ksInputToWord_wordToKSInput {n : Nat} {w : Word} (hw : w.length = n) :
    ksInputToWord n (wordToKSInput n w) = w := by
  refine List.ext_getElem (by simp [hw]) fun i hi1 hi2 => ?_
  simp [ksInputToWord, wordToKSInput, PNP.OracleCircuit.lookup, List.getElem?_eq_getElem hi2]

/-- An input literal `x_i` (`neg = false`) or `¬x_i` (`neg = true`) on `n` Boolean variables. -/
structure KSLit (n : Nat) where
  var : Fin n
  neg : Bool
  deriving DecidableEq, Repr

/-- Evaluate a literal `l : KSLit n` on assignment `x : KSInput n`. -/
def KSLit.eval {n : Nat} (l : KSLit n) (x : KSInput n) : Bool :=
  xor (x l.var) l.neg

/-- Node label of a De Morgan circuit: input literal, `∧`-gate (`V_∧`), or `∨`-gate (`V_∨`). -/
inductive KSGateKind (n : Nat) where
  | lit (l : KSLit n)
  | andGate
  | orGate
  deriving DecidableEq, Repr

/-- Predicate testing whether a `KSGateKind` is an input literal source gate. -/
def KSGateKind.isLit {n : Nat} : KSGateKind n → Bool
  | .lit _ => true
  | .andGate => false
  | .orGate => false

/-- Predicate testing whether a `KSGateKind` is an `∧`-gate (`V_∧`). -/
def KSGateKind.isAnd {n : Nat} : KSGateKind n → Bool
  | .andGate => true
  | _ => false

/-- Predicate testing whether a `KSGateKind` is an `∨`-gate (`V_∨`). -/
def KSGateKind.isOr {n : Nat} : KSGateKind n → Bool
  | .orGate => true
  | _ => false

/-- Finite De Morgan Boolean circuit with negations only at input gates (`Section 3.1`).
Edges `(u, v) ∈ edges` point upwards from child `u` to parent gate `v`, ordered by `rank`. -/
structure KSCircuit (n : Nat) (V : Type) [Fintype V] [DecidableEq V] where
  edges : Finset (V × V)
  kind : V → KSGateKind n
  out : V
  rank : V → Nat
  strict_dag : ∀ {u v : V}, (u, v) ∈ edges → rank u < rank v
  lit_no_in : ∀ {u v : V}, (u, v) ∈ edges → (kind v).isLit = false
  gate_has_in : ∀ v : V, (kind v).isLit = false → ∃ u : V, (u, v) ∈ edges

/-- Circuit size `‖C‖`, defined as the total number of nodes `|V|` in `C` (`Section 3.1`). -/
def KSCircuit.size {n : Nat} {V : Type} [Fintype V] [DecidableEq V] (_C : KSCircuit n V) : Nat :=
  Fintype.card V

/-- Every `KSCircuit` has positive size `1 ≤ C.size` because `C.out` inhabits `V`. -/
theorem KSCircuit.size_pos {n : Nat} {V : Type} [Fintype V] [DecidableEq V] (C : KSCircuit n V) : 1 ≤ C.size :=
  Fintype.card_pos_iff.mpr ⟨C.out⟩

/-- Set of in-neighbors `{u ∈ V | (u, v) ∈ C.edges}` feeding into gate `v`. -/
def KSCircuit.inNeighbors {n : Nat} {V : Type} [Fintype V] [DecidableEq V] (C : KSCircuit n V) (v : V) : Finset V :=
  Finset.univ.filter fun u => (u, v) ∈ C.edges

/-- Membership in `C.inNeighbors v` coincides with `(u, v) ∈ C.edges`. -/
@[simp] theorem KSCircuit.mem_inNeighbors {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    (C : KSCircuit n V) {u v : V} :
    u ∈ C.inNeighbors v ↔ (u, v) ∈ C.edges := by
  simp [KSCircuit.inNeighbors]

/-- Maximum fan-in across all vertices of `C`. -/
def KSCircuit.maxFanIn {n : Nat} {V : Type} [Fintype V] [DecidableEq V] (C : KSCircuit n V) : Nat :=
  Finset.univ.sup fun v => (C.inNeighbors v).card

/-- Every vertex `v` in `C` has in-degree at most `C.maxFanIn`. -/
theorem KSCircuit.fanIn_le_maxFanIn {n : Nat} {V : Type} [Fintype V] [DecidableEq V] (C : KSCircuit n V) (v : V) :
    (C.inNeighbors v).card ≤ C.maxFanIn :=
  Finset.le_sup (f := fun w => (C.inNeighbors w).card) (Finset.mem_univ v)

/-- Every internal (`∧` or `∨`) gate has a non-empty `inNeighbors` finset. -/
theorem KSCircuit.inNeighbors_nonempty_of_not_lit {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    (C : KSCircuit n V) {v : V}
    (hv : (C.kind v).isLit = false) : (C.inNeighbors v).Nonempty := by
  obtain ⟨u, hu⟩ := C.gate_has_in v hv
  exact ⟨u, (C.mem_inNeighbors).mpr hu⟩

/-- Input literal gates have empty `inNeighbors`. -/
theorem KSCircuit.inNeighbors_eq_empty_of_isLit {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    (C : KSCircuit n V) {v : V}
    (hv : (C.kind v).isLit = true) : C.inNeighbors v = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro u hu
  have hnl := C.lit_no_in ((C.mem_inNeighbors).mp hu)
  rw [hv] at hnl
  exact Bool.noConfusion hnl

/-- Longest directed path length ending at gate `v` in `C`. -/
def KSCircuit.heightTo {n : Nat} {V : Type} [Fintype V] [DecidableEq V] (C : KSCircuit n V) (v : V) : Nat :=
  (C.inNeighbors v).attach.sup fun u =>
    have _ : C.rank u.1 < C.rank v := C.strict_dag ((C.mem_inNeighbors).mp u.2)
    C.heightTo u.1 + 1
termination_by C.rank v

/-- Circuit depth of `C` (`Section 3.1`): longest path length from an input gate to `C.out`. -/
def KSCircuit.depth {n : Nat} {V : Type} [Fintype V] [DecidableEq V] (C : KSCircuit n V) : Nat :=
  C.heightTo C.out

/-- Input literal gates have height `0`. -/
theorem KSCircuit.heightTo_of_isLit {n : Nat} {V : Type} [Fintype V] [DecidableEq V] (C : KSCircuit n V) {v : V}
    (hv : (C.kind v).isLit = true) : C.heightTo v = 0 := by
  rw [KSCircuit.heightTo]
  simp [C.inNeighbors_eq_empty_of_isLit hv]

/-- Along any edge `(u, v) ∈ C.edges`, `C.heightTo u + 1 ≤ C.heightTo v`. -/
theorem KSCircuit.heightTo_add_one_le {n : Nat} {V : Type} [Fintype V] [DecidableEq V] (C : KSCircuit n V) {u v : V}
    (huv : (u, v) ∈ C.edges) : C.heightTo u + 1 ≤ C.heightTo v := by
  conv_rhs => rw [KSCircuit.heightTo]
  have hu : u ∈ C.inNeighbors v := (C.mem_inNeighbors).mpr huv
  exact Finset.le_sup (f := fun w : {x // x ∈ C.inNeighbors v} => C.heightTo w.1 + 1)
    (Finset.mem_attach _ ⟨u, hu⟩)

/-- Predicate asserting that a non-empty vertex list forms a directed path in `C`. -/
def KSCircuit.IsChain {n : Nat} {V : Type} [Fintype V] [DecidableEq V] (C : KSCircuit n V) : List V → Prop
  | [] => False
  | [_] => True
  | u :: v :: rest => (u, v) ∈ C.edges ∧ C.IsChain (v :: rest)

/-- Concatenating two directed chains `p₁` and `p₂` along an edge `(p₁.getLast, p₂.head)` yields a
directed chain. -/
theorem KSCircuit.isChain_append_cons {n : Nat} {V : Type} [Fintype V] [DecidableEq V] (C : KSCircuit n V) :
    ∀ (p₁ : List V) (hne : p₁ ≠ []) (v : V) (rest : List V),
      C.IsChain p₁ → (p₁.getLast hne, v) ∈ C.edges → C.IsChain (v :: rest) →
      C.IsChain (p₁ ++ v :: rest)
  | [], hne, _, _, _, _, _ => absurd rfl hne
  | [_], _, _, _, _, huv, hv => ⟨huv, hv⟩
  | _ :: w :: tl, _, v, rest, ⟨huw, htl⟩, hlast, hv =>
      ⟨huw, C.isChain_append_cons (w :: tl) (List.cons_ne_nil _ _) v rest htl hlast hv⟩

/-- Predicate asserting that `p` is an input-to-output path in `C` (starting at a literal gate and
ending at `C.out`). -/
def KSCircuit.IsInputToOutPath {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    (C : KSCircuit n V) (p : List V) : Prop :=
  ∃ hne : p ≠ [],
    C.IsChain p ∧
    (C.kind (p.head hne)).isLit = true ∧
    p.getLast hne = C.out

/-- Along any directed chain `p` in `C`,
`C.heightTo (p.head hne) + (p.length - 1) ≤ C.heightTo (p.getLast hne)`. -/
theorem KSCircuit.heightTo_head_add_length_le_last {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    (C : KSCircuit n V) :
    ∀ (p : List V) (hne : p ≠ []), C.IsChain p →
      C.heightTo (p.head hne) + (p.length - 1) ≤ C.heightTo (p.getLast hne)
  | [], hne, _ => absurd rfl hne
  | [_], _, _ => by simp
  | u :: v :: rest, _, ⟨huv, hrest⟩ => by
      have ih := C.heightTo_head_add_length_le_last (v :: rest) (List.cons_ne_nil _ _) hrest
      have hstep := C.heightTo_add_one_le huv
      simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil v rest),
        List.length_cons, Nat.add_sub_cancel] at ih ⊢
      omega

/-- Every directed chain `p` in `C` ending at `v` has edge-length `p.length - 1 ≤ C.heightTo v`. -/
theorem KSCircuit.chain_length_sub_one_le_heightTo {n : Nat} {V : Type} [Fintype V] [DecidableEq V] (C : KSCircuit n V)
    (p : List V) (hne : p ≠ []) (hp : C.IsChain p) :
    p.length - 1 ≤ C.heightTo (p.getLast hne) :=
  Nat.le_trans (Nat.le_add_left _ _) (C.heightTo_head_add_length_le_last p hne hp)

/-- Every input-to-output path `p` in `C` has edge-length `p.length - 1 ≤ C.depth`. -/
theorem KSCircuit.inputToOutPath_length_le_depth {n : Nat} {V : Type} [Fintype V] [DecidableEq V] (C : KSCircuit n V)
    {p : List V} (hp : C.IsInputToOutPath p) :
    p.length - 1 ≤ C.depth := by
  rcases hp with ⟨hne, hch, _, hlast⟩
  have h := C.chain_length_sub_one_le_heightTo p hne hch
  rw [hlast] at h
  exact h

/-- For every vertex `v : V`, there exists a directed chain from a literal gate to `v` attaining
exact edge-length `C.heightTo v`. -/
theorem KSCircuit.exists_inputChain_attaining_heightTo {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    (C : KSCircuit n V) (v : V) :
    ∃ (p : List V) (hne : p ≠ []),
      C.IsChain p ∧
      (C.kind (p.head hne)).isLit = true ∧
      p.getLast hne = v ∧
      p.length - 1 = C.heightTo v := by
  by_cases hlit : (C.kind v).isLit = true
  · refine ⟨[v], List.cons_ne_nil _ _, trivial, hlit, rfl, ?_⟩
    simp [C.heightTo_of_isLit hlit]
  · have hnl : (C.kind v).isLit = false := Bool.eq_false_iff.mpr hlit
    have hne_in := C.inNeighbors_nonempty_of_not_lit hnl
    have hne_att : (C.inNeighbors v).attach.Nonempty := Finset.attach_nonempty_iff.mpr hne_in
    obtain ⟨u, _, hu_sup⟩ := Finset.exists_mem_eq_sup (C.inNeighbors v).attach hne_att
      (fun w => C.heightTo w.1 + 1)
    have huv : (u.1, v) ∈ C.edges := (C.mem_inNeighbors).mp u.2
    have _ : C.rank u.1 < C.rank v := C.strict_dag huv
    obtain ⟨p, hp_ne, hp_ch, hp_head, hp_last, hp_len⟩ :=
      C.exists_inputChain_attaining_heightTo u.1
    have hpv_ne : p ++ [v] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    refine ⟨p ++ [v], hpv_ne, ?_, ?_, ?_, ?_⟩
    · exact C.isChain_append_cons p hp_ne v [] hp_ch (by rw [hp_last]; exact huv) trivial
    · rw [List.head_append_of_ne_nil hp_ne]
      exact hp_head
    · simp
    · have hlen_pos : 1 ≤ p.length := List.length_pos_iff_ne_nil.mpr hp_ne
      conv_rhs => rw [KSCircuit.heightTo]
      rw [hu_sup, List.length_append, List.length_singleton]
      omega
termination_by C.rank v

/-- There exists an input-to-output path in `C` of exact edge-length `C.depth`. -/
theorem KSCircuit.exists_inputToOutPath_eq_depth {n : Nat} {V : Type} [Fintype V] [DecidableEq V] (C : KSCircuit n V) :
    ∃ p : List V, C.IsInputToOutPath p ∧ p.length - 1 = C.depth := by
  obtain ⟨p, hne, hch, hhead, hlast, hlen⟩ := C.exists_inputChain_attaining_heightTo C.out
  exact ⟨p, ⟨hne, hch, hhead, hlast⟩, hlen⟩

/-- Standard inductive gate evaluation `f_{C, v}(x)` (`Equation (1)` of KS '25). -/
noncomputable def KSCircuit.evalGate {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    (C : KSCircuit n V) (v : V) (x : KSInput n) :
    Bool :=
  let childVal : {u // u ∈ C.inNeighbors v} → Bool := fun u =>
    have _ : C.rank u.1 < C.rank v := C.strict_dag ((C.mem_inNeighbors).mp u.2)
    C.evalGate u.1 x
  match C.kind v with
  | .lit l => l.eval x
  | .orGate => decide (∃ u : {u // u ∈ C.inNeighbors v}, childVal u = true)
  | .andGate => decide (∀ u : {u // u ∈ C.inNeighbors v}, childVal u = true)
termination_by C.rank v

/-- Standard circuit output `f_C(x) = f_{C, out}(x)` (`Section 3.1`). -/
noncomputable def KSCircuit.eval {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    (C : KSCircuit n V) (x : KSInput n) : Bool :=
  C.evalGate C.out x

/-- `C` computes the Boolean function `f : KSInput n → Bool`. -/
def KSCircuit.Computes {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    (C : KSCircuit n V) (f : KSInput n → Bool) : Prop :=
  ∀ x : KSInput n, C.eval x = f x

/-- Evaluation unfolding for a literal gate `v` (`C.kind v = .lit l`). -/
theorem KSCircuit.evalGate_lit {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    (C : KSCircuit n V) {v : V} {l : KSLit n}
    (hv : C.kind v = .lit l) (x : KSInput n) :
    C.evalGate v x = l.eval x := by
  rw [KSCircuit.evalGate]
  simp [hv]

/-- Evaluation characterization for an `∨`-gate (`C.kind v = .orGate`). -/
theorem KSCircuit.evalGate_or_eq_true {n : Nat} {V : Type} [Fintype V] [DecidableEq V] (C : KSCircuit n V) {v : V}
    (hv : C.kind v = .orGate) (x : KSInput n) :
    C.evalGate v x = true ↔ ∃ u : V, (u, v) ∈ C.edges ∧ C.evalGate u x = true := by
  rw [KSCircuit.evalGate]
  simp only [hv, decide_eq_true_eq, Subtype.exists, KSCircuit.mem_inNeighbors]
  exact ⟨fun ⟨u, hu, hval⟩ => ⟨u, hu, hval⟩, fun ⟨u, hu, hval⟩ => ⟨u, hu, hval⟩⟩

/-- Evaluation characterization for an `∧`-gate (`C.kind v = .andGate`). -/
theorem KSCircuit.evalGate_and_eq_true {n : Nat} {V : Type} [Fintype V] [DecidableEq V] (C : KSCircuit n V) {v : V}
    (hv : C.kind v = .andGate) (x : KSInput n) :
    C.evalGate v x = true ↔ ∀ u : V, (u, v) ∈ C.edges → C.evalGate u x = true := by
  rw [KSCircuit.evalGate]
  simp only [hv, decide_eq_true_eq, Subtype.forall, KSCircuit.mem_inNeighbors]

/-- False-evaluation characterization for an `∧`-gate (`C.kind v = .andGate`). -/
theorem KSCircuit.evalGate_and_eq_false {n : Nat} {V : Type} [Fintype V] [DecidableEq V] (C : KSCircuit n V) {v : V}
    (hv : C.kind v = .andGate) (x : KSInput n) :
    C.evalGate v x = false ↔ ∃ u : V, (u, v) ∈ C.edges ∧ C.evalGate u x = false := by
  rw [Bool.eq_false_iff, Ne, C.evalGate_and_eq_true hv]
  push Not
  simp only [Bool.not_eq_true]

/-! ## Section 2: Short-Circuit Error Model `E_Θ(C)` (`Section 3.3`) -/

/-- A short-circuit error pattern `e : V → V ∪ {*}` for `C` (`Section 3.3`): maps each gate `v`
either to `none` (`*`, uncorrupted) or to `some u` for an in-neighbor `(u, v) ∈ C.edges`.
Since literal gates have no incoming edges, `e.err v = none` automatically on all literal gates. -/
structure KSErrorPattern {n : Nat} {V : Type} [Fintype V] [DecidableEq V] (C : KSCircuit n V) where
  err : V → Option V
  valid : ∀ (v u : V), err v = some u → (u, v) ∈ C.edges

/-- Extensionality for `KSErrorPattern C`. -/
@[ext] theorem KSErrorPattern.ext {n : Nat} {V : Type} [Fintype V] [DecidableEq V] {C : KSCircuit n V}
    {e₁ e₂ : KSErrorPattern C} (h : ∀ v, e₁.err v = e₂.err v) : e₁ = e₂ := by
  cases e₁
  cases e₂
  simp only [mk.injEq]
  exact funext h

/-- The trivial error-free pattern `*` mapping every gate to `none`. -/
def KSErrorPattern.noError {n : Nat} {V : Type} [Fintype V] [DecidableEq V] (C : KSCircuit n V) : KSErrorPattern C where
  err := fun _ => none
  valid := fun _ _ h => nomatch h

/-- Restriction `(e_∨, *_∧)` keeping only short-circuit errors on `V_∨` gates. -/
def KSErrorPattern.orPart {n : Nat} {V : Type} [Fintype V] [DecidableEq V] {C : KSCircuit n V} (e : KSErrorPattern C) :
    KSErrorPattern C where
  err := fun v => if (C.kind v).isOr then e.err v else none
  valid := fun v u h => by
    split at h
    · exact e.valid v u h
    · exact nomatch h

/-- Restriction `(*_∨, e_∧)` keeping only short-circuit errors on `V_∧` gates. -/
def KSErrorPattern.andPart {n : Nat} {V : Type} [Fintype V] [DecidableEq V] {C : KSCircuit n V} (e : KSErrorPattern C) :
    KSErrorPattern C where
  err := fun v => if (C.kind v).isAnd then e.err v else none
  valid := fun v u h => by
    split at h
    · exact e.valid v u h
    · exact nomatch h

/-- Recombine separate `V_∨` and `V_∧` error patterns `(e_∨, e_∧)` into a single `KSErrorPattern`. -/
def KSErrorPattern.combine {n : Nat} {V : Type} [Fintype V] [DecidableEq V] {C : KSCircuit n V}
    (eOr eAnd : KSErrorPattern C) : KSErrorPattern C where
  err := fun v =>
    match C.kind v with
    | .orGate => eOr.err v
    | .andGate => eAnd.err v
    | .lit _ => none
  valid := fun v u h => by
    cases hk : C.kind v <;> simp [hk] at h
    · exact eAnd.valid v u h
    · exact eOr.valid v u h

/-- Every `KSErrorPattern` decomposes as `combine e.orPart e.andPart`. -/
@[simp] theorem KSErrorPattern.combine_orPart_andPart {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    {C : KSCircuit n V}
    (e : KSErrorPattern C) : KSErrorPattern.combine e.orPart e.andPart = e := by
  ext v
  simp only [KSErrorPattern.combine, KSErrorPattern.orPart, KSErrorPattern.andPart]
  cases hk : C.kind v
  · cases he : e.err v with
    | none => rfl
    | some u =>
        have hnl := C.lit_no_in (e.valid v u he)
        simp [hk, KSGateKind.isLit] at hnl
  · simp [KSGateKind.isAnd]
  · simp [KSGateKind.isOr]

/-- Faulty gate evaluation `f_{C, e, v}(x)` in the presence of short-circuit errors `e`
(`Equation (2)` of KS '25). -/
noncomputable def KSCircuit.evalErrGate {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    (C : KSCircuit n V) (e : KSErrorPattern C)
    (v : V) (x : KSInput n) : Bool :=
  match he : e.err v with
  | some u =>
      have _ : C.rank u < C.rank v := C.strict_dag (e.valid v u he)
      C.evalErrGate e u x
  | none =>
      let childVal : {u // u ∈ C.inNeighbors v} → Bool := fun u =>
        have _ : C.rank u.1 < C.rank v := C.strict_dag ((C.mem_inNeighbors).mp u.2)
        C.evalErrGate e u.1 x
      match C.kind v with
      | .lit l => l.eval x
      | .orGate => decide (∃ u : {u // u ∈ C.inNeighbors v}, childVal u = true)
      | .andGate => decide (∀ u : {u // u ∈ C.inNeighbors v}, childVal u = true)
termination_by C.rank v

/-- Faulty circuit output `f_{C, e}(x) = f_{C, e, out}(x)` (`Section 3.3`). -/
noncomputable def KSCircuit.evalErr {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    (C : KSCircuit n V) (e : KSErrorPattern C)
    (x : KSInput n) : Bool :=
  C.evalErrGate e C.out x

/-- Under `noError`, faulty gate evaluation agrees identically with standard gate evaluation. -/
theorem KSCircuit.evalErrGate_noError {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    (C : KSCircuit n V) (v : V) (x : KSInput n) :
    C.evalErrGate (KSErrorPattern.noError C) v x = C.evalGate v x := by
  have hch : ∀ u : V, (u, v) ∈ C.edges →
      C.evalErrGate (KSErrorPattern.noError C) u x = C.evalGate u x := fun u huv => by
    have _ : C.rank u < C.rank v := C.strict_dag huv
    exact C.evalErrGate_noError u x
  conv_lhs => rw [KSCircuit.evalErrGate]
  conv_rhs => rw [KSCircuit.evalGate]
  split
  · next u he => exact nomatch he
  · rcases hk : C.kind v with l | _ | _
    · rfl
    · rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq, Subtype.forall, KSCircuit.mem_inNeighbors]
      exact ⟨fun h u hu => (hch u hu) ▸ h u hu, fun h u hu => (hch u hu).symm ▸ h u hu⟩
    · rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq, Subtype.exists, KSCircuit.mem_inNeighbors]
      exact ⟨fun ⟨u, hu, hv'⟩ => ⟨u, hu, (hch u hu) ▸ hv'⟩,
             fun ⟨u, hu, hv'⟩ => ⟨u, hu, (hch u hu).symm ▸ hv'⟩⟩
termination_by C.rank v

/-- Under `noError`, faulty circuit evaluation agrees with standard circuit evaluation. -/
@[simp] theorem KSCircuit.evalErr_noError {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    (C : KSCircuit n V) (x : KSInput n) :
    C.evalErr (KSErrorPattern.noError C) x = C.eval x :=
  C.evalErrGate_noError C.out x

/-- Unfolding `evalErrGate` when `e.err v = some u`. -/
theorem KSCircuit.evalErrGate_of_some {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    (C : KSCircuit n V) (e : KSErrorPattern C)
    {v u : V} (he : e.err v = some u) (x : KSInput n) :
    C.evalErrGate e v x = C.evalErrGate e u x := by
  conv_lhs => rw [KSCircuit.evalErrGate]
  split
  · next u' he' =>
      rw [he] at he'
      injection he' with hu
      subst hu
      rfl
  · next he' =>
      rw [he] at he'
      exact nomatch he'

/-- Unfolding `evalErrGate` on a literal gate `C.kind v = .lit l`. -/
theorem KSCircuit.evalErrGate_lit {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    (C : KSCircuit n V) (e : KSErrorPattern C)
    {v : V} {l : KSLit n} (hv : C.kind v = .lit l) (x : KSInput n) :
    C.evalErrGate e v x = l.eval x := by
  have hnone : e.err v = none := by
    cases he : e.err v with
    | none => rfl
    | some u =>
        have hnl := C.lit_no_in (e.valid v u he)
        simp [hv, KSGateKind.isLit] at hnl
  rw [KSCircuit.evalErrGate]
  split
  · next u he' => rw [hnone] at he'; exact nomatch he'
  · simp [hv]

/-- Unfolding `evalErrGate` on an uncorrupted `∨`-gate (`e.err v = none`). -/
theorem KSCircuit.evalErrGate_or_of_none {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    (C : KSCircuit n V) (e : KSErrorPattern C)
    {v : V} (hv : C.kind v = .orGate) (he : e.err v = none) (x : KSInput n) :
    C.evalErrGate e v x = true ↔ ∃ u : V, (u, v) ∈ C.edges ∧ C.evalErrGate e u x = true := by
  conv_lhs => rw [KSCircuit.evalErrGate]
  split
  · next u he' => rw [he] at he'; exact nomatch he'
  · simp only [hv, decide_eq_true_eq, Subtype.exists, KSCircuit.mem_inNeighbors]
    exact ⟨fun ⟨u, hu, hval⟩ => ⟨u, hu, hval⟩, fun ⟨u, hu, hval⟩ => ⟨u, hu, hval⟩⟩

/-- Unfolding `evalErrGate` on an uncorrupted `∧`-gate (`e.err v = none`). -/
theorem KSCircuit.evalErrGate_and_of_none {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    (C : KSCircuit n V) (e : KSErrorPattern C)
    {v : V} (hv : C.kind v = .andGate) (he : e.err v = none) (x : KSInput n) :
    C.evalErrGate e v x = true ↔ ∀ u : V, (u, v) ∈ C.edges → C.evalErrGate e u x = true := by
  conv_lhs => rw [KSCircuit.evalErrGate]
  split
  · next u he' => rw [he] at he'; exact nomatch he'
  · simp only [hv, decide_eq_true_eq, Subtype.forall, KSCircuit.mem_inNeighbors]

/-- **De Morgan Short-Circuit Monotonicity (`V_∧` errors never change `1` to `0`):**
As used in the proof of `Theorem 3.5` (Pages 18–19), adding `V_∧` short-circuit errors onto
`(e_∨, *_∧)` can never flip a wire's value from `true` (`1`) to `false` (`0`). -/
theorem KSCircuit.evalErrGate_orPart_le {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    (C : KSCircuit n V) (e : KSErrorPattern C)
    (v : V) (x : KSInput n) :
    C.evalErrGate e.orPart v x = true → C.evalErrGate e v x = true := by
  rcases hk : C.kind v with l | _ | _
  · rw [C.evalErrGate_lit e.orPart hk, C.evalErrGate_lit e hk]
    exact id
  · have hor : e.orPart.err v = none := by simp [KSErrorPattern.orPart, hk, KSGateKind.isOr]
    rw [C.evalErrGate_and_of_none e.orPart hk hor]
    intro hall
    cases he : e.err v with
    | some u =>
        have huv : (u, v) ∈ C.edges := e.valid v u he
        have _ : C.rank u < C.rank v := C.strict_dag huv
        rw [C.evalErrGate_of_some e he]
        exact C.evalErrGate_orPart_le e u x (hall u huv)
    | none =>
        rw [C.evalErrGate_and_of_none e hk he]
        intro u huv
        have _ : C.rank u < C.rank v := C.strict_dag huv
        exact C.evalErrGate_orPart_le e u x (hall u huv)
  · have hor : e.orPart.err v = e.err v := by simp [KSErrorPattern.orPart, hk, KSGateKind.isOr]
    cases he : e.err v with
    | some u =>
        have _ : C.rank u < C.rank v := C.strict_dag (e.valid v u he)
        rw [C.evalErrGate_of_some e.orPart (hor.trans he), C.evalErrGate_of_some e he]
        exact C.evalErrGate_orPart_le e u x
    | none =>
        rw [C.evalErrGate_or_of_none e.orPart hk (hor.trans he),
          C.evalErrGate_or_of_none e hk he]
        rintro ⟨u, huv, hu⟩
        have _ : C.rank u < C.rank v := C.strict_dag huv
        exact ⟨u, huv, C.evalErrGate_orPart_le e u x hu⟩
termination_by C.rank v

/-- **De Morgan Short-Circuit Monotonicity (`V_∨` errors never change `0` to `1`):**
Dual to `evalErrGate_orPart_le`: adding `V_∨` short-circuit errors onto `(*_∨, e_∧)` can never flip
a wire's value from `false` (`0`) to `true` (`1`). -/
theorem KSCircuit.evalErrGate_andPart_ge {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    (C : KSCircuit n V) (e : KSErrorPattern C)
    (v : V) (x : KSInput n) :
    C.evalErrGate e.andPart v x = false → C.evalErrGate e v x = false := by
  rcases hk : C.kind v with l | _ | _
  · rw [C.evalErrGate_lit e.andPart hk, C.evalErrGate_lit e hk]
    exact id
  · have hand : e.andPart.err v = e.err v := by
      simp [KSErrorPattern.andPart, hk, KSGateKind.isAnd]
    cases he : e.err v with
    | some u =>
        have _ : C.rank u < C.rank v := C.strict_dag (e.valid v u he)
        rw [C.evalErrGate_of_some e.andPart (hand.trans he), C.evalErrGate_of_some e he]
        exact C.evalErrGate_andPart_ge e u x
    | none =>
        simp only [Bool.eq_false_iff, Ne, C.evalErrGate_and_of_none e.andPart hk (hand.trans he),
          C.evalErrGate_and_of_none e hk he]
        intro hnot hall
        apply hnot
        intro u huv
        have _ : C.rank u < C.rank v := C.strict_dag huv
        by_contra hnu
        have hfu : C.evalErrGate e.andPart u x = false := Bool.eq_false_iff.mpr hnu
        have hfe : C.evalErrGate e u x = false := C.evalErrGate_andPart_ge e u x hfu
        rw [hall u huv] at hfe
        exact Bool.noConfusion hfe
  · have hand : e.andPart.err v = none := by simp [KSErrorPattern.andPart, hk, KSGateKind.isAnd]
    simp only [Bool.eq_false_iff, Ne, C.evalErrGate_or_of_none e.andPart hk hand]
    intro hnone_true
    have hall_false : ∀ u : V, (u, v) ∈ C.edges → C.evalErrGate e.andPart u x = false := by
      intro u huv
      by_contra htru
      exact hnone_true ⟨u, huv, Bool.not_eq_false _ |>.mp (fun hf => by simp [hf] at htru)⟩
    cases he : e.err v with
    | some u =>
        have huv : (u, v) ∈ C.edges := e.valid v u he
        have _ : C.rank u < C.rank v := C.strict_dag huv
        rw [C.evalErrGate_of_some e he]
        rw [C.evalErrGate_andPart_ge e u x (hall_false u huv)]
        decide
    | none =>
        rw [C.evalErrGate_or_of_none e hk he]
        rintro ⟨u, huv, hu⟩
        have _ : C.rank u < C.rank v := C.strict_dag huv
        have hfe := C.evalErrGate_andPart_ge e u x (hall_false u huv)
        rw [hu] at hfe
        exact Bool.noConfusion hfe
termination_by C.rank v

/-- Number of short-circuited `∨`-gates along a vertex list `p` in `C`. -/
def KSCircuit.countOrErrors {n : Nat} {V : Type} [Fintype V] [DecidableEq V] (C : KSCircuit n V) (e : KSErrorPattern C)
    (p : List V) : Nat :=
  p.countP fun v => (C.kind v).isOr && (e.err v).isSome

/-- Number of short-circuited `∧`-gates along a vertex list `p` in `C`. -/
def KSCircuit.countAndErrors {n : Nat} {V : Type} [Fintype V] [DecidableEq V] (C : KSCircuit n V) (e : KSErrorPattern C)
    (p : List V) : Nat :=
  p.countP fun v => (C.kind v).isAnd && (e.err v).isSome

/-- The threshold short-circuit error family `E_Θ(C)` (`Section 3.3`): on every input-to-output path
in `C`, at most `Θ` `∨`-gates are short-circuited and at most `Θ` `∧`-gates are short-circuited. -/
def KSCircuit.InETheta {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    (C : KSCircuit n V) (Θ : Nat) (e : KSErrorPattern C) : Prop :=
  ∀ p : List V, C.IsInputToOutPath p →
    C.countOrErrors e p ≤ Θ ∧ C.countAndErrors e p ≤ Θ

/-- `noError` belongs to `E_Θ(C)` for every `Θ ≥ 0`. -/
theorem KSCircuit.noError_inETheta {n : Nat} {V : Type} [Fintype V] [DecidableEq V] (C : KSCircuit n V) (Θ : Nat) :
    C.InETheta Θ (KSErrorPattern.noError C) := by
  intro p _
  have hor : C.countOrErrors (KSErrorPattern.noError C) p = 0 := by
    simp [KSCircuit.countOrErrors, KSErrorPattern.noError]
  have hand : C.countAndErrors (KSErrorPattern.noError C) p = 0 := by
    simp [KSCircuit.countAndErrors, KSErrorPattern.noError]
  omega

/-- Rectangularity of `E_Θ(C)`: `combine e₁ e₂ ∈ E_Θ(C)` iff `e₁.orPart ∈ E_Θ(C)` and
`e₂.andPart ∈ E_Θ(C)`. -/
theorem KSCircuit.inETheta_combine_iff {n : Nat} {V : Type} [Fintype V] [DecidableEq V] (C : KSCircuit n V) (Θ : Nat)
    (e₁ e₂ : KSErrorPattern C) :
    C.InETheta Θ (KSErrorPattern.combine e₁ e₂) ↔
      C.InETheta Θ e₁.orPart ∧ C.InETheta Θ e₂.andPart := by
  have hor_eq : ∀ p, C.countOrErrors (KSErrorPattern.combine e₁ e₂) p =
      C.countOrErrors e₁.orPart p := fun p => by
    unfold KSCircuit.countOrErrors
    congr 1; funext v
    cases hk : C.kind v <;> simp [KSErrorPattern.combine, KSErrorPattern.orPart, hk,
      KSGateKind.isOr]
  have hand_eq : ∀ p, C.countAndErrors (KSErrorPattern.combine e₁ e₂) p =
      C.countAndErrors e₂.andPart p := fun p => by
    unfold KSCircuit.countAndErrors
    congr 1; funext v
    cases hk : C.kind v <;> simp [KSErrorPattern.combine, KSErrorPattern.andPart, hk,
      KSGateKind.isAnd]
  have hor_zero : ∀ p, C.countAndErrors e₁.orPart p = 0 := fun p => by
    unfold KSCircuit.countAndErrors
    rw [List.countP_eq_zero]
    intro v _
    cases hk : C.kind v <;> simp [KSErrorPattern.orPart, hk, KSGateKind.isOr, KSGateKind.isAnd]
  have hand_zero : ∀ p, C.countOrErrors e₂.andPart p = 0 := fun p => by
    unfold KSCircuit.countOrErrors
    rw [List.countP_eq_zero]
    intro v _
    cases hk : C.kind v <;> simp [KSErrorPattern.andPart, hk, KSGateKind.isOr, KSGateKind.isAnd]
  constructor
  · intro h
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · have ⟨h1, _⟩ := h p hp
      rw [hor_eq] at h1
      exact ⟨h1, by rw [hor_zero]; exact Nat.zero_le _⟩
    · have ⟨_, h2⟩ := h p hp
      rw [hand_eq] at h2
      exact ⟨by rw [hand_zero]; exact Nat.zero_le _, h2⟩
  · rintro ⟨h1, h2⟩ p hp
    rw [hor_eq, hand_eq]
    exact ⟨(h1 p hp).1, (h2 p hp).2⟩

/-- `C` computes `f` despite `E_Θ(C)` (`Section 3.3`): for every `e ∈ E_Θ(C)` and every `x`,
`f_{C, e}(x) = f(x)`. -/
def KSCircuit.ComputesDespiteETheta {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    (C : KSCircuit n V) (f : KSInput n → Bool)
    (Θ : Nat) : Prop :=
  ∀ e : KSErrorPattern C, C.InETheta Θ e → ∀ x : KSInput n, C.evalErr e x = f x

/-- Computing `f` despite `E_Θ(C)` implies standard error-free computation of `f`. -/
theorem KSCircuit.computes_of_computesDespiteETheta {n : Nat} {V : Type} [Fintype V] [DecidableEq V] {C : KSCircuit n V}
    {f : KSInput n → Bool} {Θ : Nat} (h : C.ComputesDespiteETheta f Θ) :
    C.Computes f := fun x => by
  rw [← C.evalErr_noError x]
  exact h (KSErrorPattern.noError C) (C.noError_inETheta Θ) x


/-! ## Section 3: Search Problems, `KW_f`, DAG-Protocols, Rectangles, and `Ξ_Θ(Π)` -/

/-- Two-party search problem `S ⊆ X × Y × O` (`Section 3.1`). -/
abbrev SearchProblem (X Y O : Type) : Type := X → Y → O → Prop

/-- Alice's `1`-inputs `f⁻¹(1)` in the Karchmer–Wigderson search problem `KW_f`. -/
abbrev KWInputOne {n : Nat} (f : KSInput n → Bool) : Type :=
  {x : KSInput n // f x = true}

/-- Bob's `0`-inputs `f⁻¹(0)` in the Karchmer–Wigderson search problem `KW_f`. -/
abbrev KWInputZero {n : Nat} (f : KSInput n → Bool) : Type :=
  {y : KSInput n // f y = false}

/-- The Karchmer–Wigderson search problem `KW_f ⊆ f⁻¹(1) × f⁻¹(0) × [n]` (`Section 3.1`):
given `x ∈ f⁻¹(1)` and `y ∈ f⁻¹(0)`, find an index `i : Fin n` such that `x_i ≠ y_i`. -/
def KWGame {n : Nat} (f : KSInput n → Bool) :
    SearchProblem (KWInputOne f) (KWInputZero f) (Fin n) :=
  fun x y i => x.1 i ≠ y.1 i

/-- Vertex partition label in a DAG-protocol (`V_A ∪ V_B ∪ V_O`, `Section 3.1`). -/
inductive DagNodeKind (O : Type) where
  | alice
  | bob
  | out (o : O)
  deriving DecidableEq, Repr

/-- Predicate testing whether a `DagNodeKind` belongs to `V_A`. -/
def DagNodeKind.isAlice {O : Type} : DagNodeKind O → Bool
  | .alice => true
  | _ => false

/-- Predicate testing whether a `DagNodeKind` belongs to `V_B`. -/
def DagNodeKind.isBob {O : Type} : DagNodeKind O → Bool
  | .bob => true
  | _ => false

/-- Predicate testing whether a `DagNodeKind` is an output sink in `V_O`. -/
def DagNodeKind.isOut {O : Type} : DagNodeKind O → Bool
  | .out _ => true
  | _ => false

/-- Finite DAG-protocol `Π = (G = (V_A ∪ V_B ∪ V_O, E), rt, {h_v}, {o_v})` (`Section 3.1`).
Edges `(u, v) ∈ edges` point downwards from `rt` toward output leaves `V_O`, ordered by `rank`. -/
structure DagProtocol (X Y O V : Type) [Fintype V] [DecidableEq V] where
  edges : Finset (V × V)
  kind : V → DagNodeKind O
  rt : V
  msgA : V → X → V
  msgB : V → Y → V
  rank : V → Nat
  strict_dag : ∀ {u v : V}, (u, v) ∈ edges → rank u < rank v
  out_no_out : ∀ {u v : V} {o : O}, kind u = .out o → (u, v) ∉ edges
  nonOut_has_out : ∀ v : V, (kind v).isOut = false → ∃ w : V, (v, w) ∈ edges
  msgA_mem : ∀ {v : V} (x : X), kind v = .alice → (v, msgA v x) ∈ edges
  msgB_mem : ∀ {v : V} (y : Y), kind v = .bob → (v, msgB v y) ∈ edges

/-- Size `‖Π‖ = |V|` of a DAG-protocol (`Section 3.1`). -/
def DagProtocol.size {X Y O V : Type} [Fintype V] [DecidableEq V] (_P : DagProtocol X Y O V) :
    Nat :=
  Fintype.card V

/-- Every `DagProtocol` has positive size `1 ≤ Π.size` since `Π.rt` inhabits `Π.V`. -/
theorem DagProtocol.size_pos {X Y O V : Type} [Fintype V] [DecidableEq V] (P : DagProtocol X Y O V) : 1 ≤ P.size :=
  Fintype.card_pos_iff.mpr ⟨P.rt⟩

/-- Out-neighbors `{w ∈ V | (v, w) ∈ Π.edges}` of vertex `v` in `Π`. -/
def DagProtocol.outNeighbors {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) (v : V) : Finset V :=
  Finset.univ.filter fun w => (v, w) ∈ P.edges

/-- In-neighbors `{u ∈ V | (u, v) ∈ Π.edges}` of vertex `v` in `Π`. -/
def DagProtocol.inNeighbors {X Y O V : Type} [Fintype V] [DecidableEq V] (P : DagProtocol X Y O V) (v : V) : Finset V :=
  Finset.univ.filter fun u => (u, v) ∈ P.edges

/-- Membership in `Π.outNeighbors v` coincides with `(v, w) ∈ Π.edges`. -/
@[simp] theorem DagProtocol.mem_outNeighbors {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) {v w : V} :
    w ∈ P.outNeighbors v ↔ (v, w) ∈ P.edges := by
  simp [DagProtocol.outNeighbors]

/-- Membership in `Π.inNeighbors v` coincides with `(u, v) ∈ Π.edges`. -/
@[simp] theorem DagProtocol.mem_inNeighbors {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) {u v : V} :
    u ∈ P.inNeighbors v ↔ (u, v) ∈ P.edges := by
  simp [DagProtocol.inNeighbors]

/-- Maximum out-degree across all vertices of `Π`. -/
def DagProtocol.maxOutDeg {X Y O V : Type} [Fintype V] [DecidableEq V] (P : DagProtocol X Y O V) : Nat :=
  Finset.univ.sup fun v => (P.outNeighbors v).card

/-- Every vertex `v` in `Π` has out-degree at most `Π.maxOutDeg`. -/
theorem DagProtocol.outDeg_le_maxOutDeg {X Y O V : Type} [Fintype V] [DecidableEq V] (P : DagProtocol X Y O V) (v : V) :
    (P.outNeighbors v).card ≤ P.maxOutDeg :=
  Finset.le_sup (f := fun w => (P.outNeighbors w).card) (Finset.mem_univ v)

/-- Maximum topological rank across all vertices of `Π`. -/
def DagProtocol.maxRank {X Y O V : Type} [Fintype V] [DecidableEq V] (P : DagProtocol X Y O V) : Nat :=
  Finset.univ.sup P.rank

/-- Every vertex rank is bounded above by `Π.maxRank`. -/
theorem DagProtocol.rank_le_maxRank {X Y O V : Type} [Fintype V] [DecidableEq V] (P : DagProtocol X Y O V) (v : V) :
    P.rank v ≤ P.maxRank :=
  Finset.le_sup (f := P.rank) (Finset.mem_univ v)

/-- Every directed edge `(u, v) ∈ Π.edges` strictly decreases `Π.maxRank - Π.rank ·`. -/
theorem DagProtocol.maxRank_sub_lt {X Y O V : Type} [Fintype V] [DecidableEq V] (P : DagProtocol X Y O V) {u v : V}
    (huv : (u, v) ∈ P.edges) :
    P.maxRank - P.rank v < P.maxRank - P.rank u := by
  have h1 : P.rank u < P.rank v := P.strict_dag huv
  have h2 : P.rank v ≤ P.maxRank := P.rank_le_maxRank v
  omega

/-- Unified message function `h_v(x, y)` (`Section 3.1`): depends only on `x` when `v ∈ V_A` and
only on `y` when `v ∈ V_B`. -/
def DagProtocol.msg {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) (v : V) (x : X) (y : Y) : V :=
  match P.kind v with
  | .alice => P.msgA v x
  | .bob => P.msgB v y
  | .out _ => v

/-- For any non-output vertex `v`, `(v, Π.msg v x y) ∈ Π.edges`. -/
theorem DagProtocol.msg_mem_edges {X Y O V : Type} [Fintype V] [DecidableEq V] (P : DagProtocol X Y O V) {v : V}
    (hv : (P.kind v).isOut = false) (x : X) (y : Y) :
    (v, P.msg v x y) ∈ P.edges := by
  unfold DagProtocol.msg
  cases hk : P.kind v with
  | alice => exact P.msgA_mem x hk
  | bob => exact P.msgB_mem y hk
  | out o => simp [hk, DagNodeKind.isOut] at hv

/-- Output vertices have empty `outNeighbors`. -/
theorem DagProtocol.outNeighbors_eq_empty_of_out {X Y O V : Type} [Fintype V] [DecidableEq V] (P : DagProtocol X Y O V)
    {v : V} {o : O} (hv : P.kind v = .out o) :
    P.outNeighbors v = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro w hw
  exact P.out_no_out hv ((P.mem_outNeighbors).mp hw)

/-- Longest directed path length starting at vertex `v` in `Π`. -/
def DagProtocol.heightFrom {X Y O V : Type} [Fintype V] [DecidableEq V] (P : DagProtocol X Y O V) (v : V) : Nat :=
  (P.outNeighbors v).attach.sup fun w =>
    have _ : P.maxRank - P.rank w.1 < P.maxRank - P.rank v :=
      P.maxRank_sub_lt ((P.mem_outNeighbors).mp w.2)
    P.heightFrom w.1 + 1
termination_by P.maxRank - P.rank v

/-- Protocol depth (`Section 3.1`): length of the longest directed path in `Π` starting from `rt`. -/
def DagProtocol.depth {X Y O V : Type} [Fintype V] [DecidableEq V] (P : DagProtocol X Y O V) : Nat :=
  P.heightFrom P.rt

/-- Output leaves in `V_O` have `heightFrom = 0`. -/
theorem DagProtocol.heightFrom_of_out {X Y O V : Type} [Fintype V] [DecidableEq V] (P : DagProtocol X Y O V)
    {v : V} {o : O} (hv : P.kind v = .out o) :
    P.heightFrom v = 0 := by
  rw [DagProtocol.heightFrom]
  simp [P.outNeighbors_eq_empty_of_out hv]

/-- Along any edge `(u, v) ∈ Π.edges`, `Π.heightFrom v + 1 ≤ Π.heightFrom u`. -/
theorem DagProtocol.heightFrom_add_one_le {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) {u v : V}
    (huv : (u, v) ∈ P.edges) : P.heightFrom v + 1 ≤ P.heightFrom u := by
  conv_rhs => rw [DagProtocol.heightFrom]
  have hv : v ∈ P.outNeighbors u := (P.mem_outNeighbors).mpr huv
  exact Finset.le_sup (f := fun w : {x // x ∈ P.outNeighbors u} => P.heightFrom w.1 + 1)
    (Finset.mem_attach _ ⟨v, hv⟩)

/-- Predicate asserting that a non-empty vertex list forms a directed path in `Π`. -/
def DagProtocol.IsChain {X Y O V : Type} [Fintype V] [DecidableEq V] (P : DagProtocol X Y O V) : List V → Prop
  | [] => False
  | [_] => True
  | u :: v :: rest => (u, v) ∈ P.edges ∧ P.IsChain (v :: rest)

/-- Predicate asserting that `p` is a directed path in `Π` starting at `rt` and ending in `V_O`. -/
def DagProtocol.IsRootToOutPath {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) (p : List V) : Prop :=
  ∃ hne : p ≠ [],
    P.IsChain p ∧
    p.head hne = P.rt ∧
    (P.kind (p.getLast hne)).isOut = true

/-- Along any directed chain `p` in `Π`,
`Π.heightFrom (p.getLast hne) + (p.length - 1) ≤ Π.heightFrom (p.head hne)`. -/
theorem DagProtocol.heightFrom_last_add_length_le_head {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) :
    ∀ (p : List V) (hne : p ≠ []), P.IsChain p →
      P.heightFrom (p.getLast hne) + (p.length - 1) ≤ P.heightFrom (p.head hne)
  | [], hne, _ => absurd rfl hne
  | [_], _, _ => by simp
  | u :: v :: rest, _, ⟨huv, hrest⟩ => by
      have ih := P.heightFrom_last_add_length_le_head (v :: rest) (List.cons_ne_nil _ _) hrest
      have hstep := P.heightFrom_add_one_le huv
      simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil v rest),
        List.length_cons, Nat.add_sub_cancel] at ih ⊢
      omega

/-- Every directed chain `p` in `Π` starting from `rt` has edge-length `p.length - 1 ≤ Π.depth`. -/
theorem DagProtocol.chain_from_rt_length_le_depth {X Y O V : Type} [Fintype V] [DecidableEq V] (P : DagProtocol X Y O V)
    {p : List V} (hne : p ≠ []) (hp : P.IsChain p) (hrt : p.head hne = P.rt) :
    p.length - 1 ≤ P.depth := by
  have h := P.heightFrom_last_add_length_le_head p hne hp
  rw [hrt] at h
  exact Nat.le_trans (Nat.le_add_left _ _) h

/-- Execution of `Π` starting from vertex `v` on inputs `(x, y)` (`Section 3.1`). -/
def DagProtocol.execFrom {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) (v : V) (x : X) (y : Y) : O :=
  match hk : P.kind v with
  | .out o => o
  | .alice =>
      have _ : P.maxRank - P.rank (P.msgA v x) < P.maxRank - P.rank v :=
        P.maxRank_sub_lt (P.msgA_mem x hk)
      P.execFrom (P.msgA v x) x y
  | .bob =>
      have _ : P.maxRank - P.rank (P.msgB v y) < P.maxRank - P.rank v :=
        P.maxRank_sub_lt (P.msgB_mem y hk)
      P.execFrom (P.msgB v y) x y
termination_by P.maxRank - P.rank v

/-- Execution output `Π(x, y)` starting from `Π.rt` (`Section 3.1`). -/
def DagProtocol.exec {X Y O V : Type} [Fintype V] [DecidableEq V] (P : DagProtocol X Y O V) (x : X) (y : Y) : O :=
  P.execFrom P.rt x y

/-- Standard protocol correctness: `Π` solves `S` iff `∀ x y, S x y (Π(x, y))`. -/
def DagProtocol.Solves {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) (S : SearchProblem X Y O) : Prop :=
  ∀ (x : X) (y : Y), S x y (P.exec x y)

/-- Left projection `R_A ⊆ X` of a subset `R ⊆ X × Y` (`Section 3.2`). -/
def rectA {X Y : Type} (R : Set (X × Y)) : Set X :=
  {x : X | ∃ y : Y, (x, y) ∈ R}

/-- Right projection `R_B ⊆ Y` of a subset `R ⊆ X × Y` (`Section 3.2`). -/
def rectB {X Y : Type} (R : Set (X × Y)) : Set Y :=
  {y : Y | ∃ x : X, (x, y) ∈ R}

/-- Smallest combinatorial rectangle `R_A × R_B ⊆ X × Y` containing `S` (`Definition 3.1`). -/
def rectClosure {X Y : Type} (S : Set (X × Y)) : Set (X × Y) :=
  {p : X × Y | p.1 ∈ rectA S ∧ p.2 ∈ rectB S}

/-- `rectClosure S` always contains `S`. -/
theorem subset_rectClosure {X Y : Type} (S : Set (X × Y)) : S ⊆ rectClosure S :=
  fun p hp => ⟨⟨p.2, hp⟩, ⟨p.1, hp⟩⟩

/-- Left projection of `rectClosure S` when `S` is non-empty or empty: `x ∈ rectA (rectClosure S)`
implies `x ∈ rectA S`. -/
theorem rectA_rectClosure_subset {X Y : Type} (S : Set (X × Y)) :
    rectA (rectClosure S) ⊆ rectA S := by
  rintro x ⟨_, hx, _⟩
  exact hx

/-- Right projection of `rectClosure S`: `y ∈ rectB (rectClosure S)` implies `y ∈ rectB S`. -/
theorem rectB_rectClosure_subset {X Y : Type} (S : Set (X × Y)) :
    rectB (rectClosure S) ⊆ rectB S := by
  rintro y ⟨_, _, hy⟩
  exact hy

/-- Combinatorial rectangle characterization of `rectClosure S`. -/
theorem mem_rectClosure_iff_proj {X Y : Type} (S : Set (X × Y)) (x : X) (y : Y) :
    (x, y) ∈ rectClosure S ↔ x ∈ rectA (rectClosure S) ∧ y ∈ rectB (rectClosure S) := by
  constructor
  · intro h
    exact ⟨⟨y, h⟩, ⟨x, h⟩⟩
  · rintro ⟨⟨y', hx, _⟩, ⟨x', _, hy⟩⟩
    exact ⟨hx, hy⟩

/-- Combinatorial rectangle `R_v ⊆ X × Y` associated with vertex `v` (`Definition 3.1`). -/
def DagProtocol.rect {X Y O V : Type} [Fintype V] [DecidableEq V] (P : DagProtocol X Y O V) (v : V) : Set (X × Y) :=
  if v = P.rt then
    Set.univ
  else
    rectClosure {p : X × Y | ∃ u : {u // u ∈ P.inNeighbors v},
      have _ : P.rank u.1 < P.rank v := P.strict_dag ((P.mem_inNeighbors).mp u.2)
      p ∈ P.rect u.1 ∧ P.msg u.1 p.1 p.2 = v}
termination_by P.rank v

/-- At the root `rt`, `R_{rt} = X × Y` (`Definition 3.1`). -/
@[simp] theorem DagProtocol.rect_rt {X Y O V : Type} [Fintype V] [DecidableEq V] (P : DagProtocol X Y O V) :
    P.rect P.rt = Set.univ := by
  rw [DagProtocol.rect]
  simp

/-- Every `Π.rect v` is a combinatorial rectangle: `(x, y) ∈ R_v ↔ x ∈ (R_v)_A ∧ y ∈ (R_v)_B`. -/
theorem DagProtocol.mem_rect_iff_proj {X Y O V : Type} [Fintype V] [DecidableEq V] (P : DagProtocol X Y O V)
    (v : V) (x : X) (y : Y) :
    (x, y) ∈ P.rect v ↔ x ∈ rectA (P.rect v) ∧ y ∈ rectB (P.rect v) := by
  rw [DagProtocol.rect]
  split
  · constructor
    · intro _; exact ⟨⟨y, trivial⟩, ⟨x, trivial⟩⟩
    · intro _; trivial
  · exact mem_rectClosure_iff_proj _ x y

/-- Direct transition membership: if `(u, v) ∈ Π.edges`, `(x, y) ∈ R_u`, and `h_u(x, y) = v`,
then `(x, y) ∈ R_v`. -/
theorem DagProtocol.step_mem_rect {X Y O V : Type} [Fintype V] [DecidableEq V] (P : DagProtocol X Y O V)
    {u v : V} (huv : (u, v) ∈ P.edges) {x : X} {y : Y}
    (hmem : (x, y) ∈ P.rect u) (hmsg : P.msg u x y = v) :
    (x, y) ∈ P.rect v := by
  by_cases hrt : v = P.rt
  · subst hrt; simp
  · have hdef : P.rect v = rectClosure {p : X × Y | ∃ u' : {w // w ∈ P.inNeighbors v},
        p ∈ P.rect u'.1 ∧ P.msg u'.1 p.1 p.2 = v} := by
      rw [DagProtocol.rect]
      simp [hrt]
    rw [hdef]
    apply subset_rectClosure
    exact ⟨⟨u, (P.mem_inNeighbors).mpr huv⟩, hmem, hmsg⟩

/-- **`Observation 3.2` (Alice projection):**
For every `v ≠ rt` and every `x ∈ (R_v)_A`, there exist `u` with `(u, v) ∈ Π.edges` and `y ∈ Y`
such that `(x, y) ∈ R_u` and `h_u(x, y) = v`. -/
theorem DagProtocol.observation_3_2_alice {X Y O V : Type} [Fintype V] [DecidableEq V] (P : DagProtocol X Y O V)
    {v : V} (hv : v ≠ P.rt) {x : X} (hx : x ∈ rectA (P.rect v)) :
    ∃ (u : V) (y : Y), (u, v) ∈ P.edges ∧ (x, y) ∈ P.rect u ∧ P.msg u x y = v := by
  have hdef : P.rect v = rectClosure {p : X × Y | ∃ u' : {w // w ∈ P.inNeighbors v},
      p ∈ P.rect u'.1 ∧ P.msg u'.1 p.1 p.2 = v} := by
    rw [DagProtocol.rect]
    simp [hv]
  rw [hdef] at hx
  obtain ⟨y, ⟨u, hu⟩, hmem, hmsg⟩ := rectA_rectClosure_subset _ hx
  exact ⟨u, y, (P.mem_inNeighbors).mp hu, hmem, hmsg⟩

/-- **`Observation 3.2` (Bob projection):**
For every `v ≠ rt` and every `y ∈ (R_v)_B`, there exist `u` with `(u, v) ∈ Π.edges` and `x ∈ X`
such that `(x, y) ∈ R_u` and `h_u(x, y) = v`. -/
theorem DagProtocol.observation_3_2_bob {X Y O V : Type} [Fintype V] [DecidableEq V] (P : DagProtocol X Y O V)
    {v : V} (hv : v ≠ P.rt) {y : Y} (hy : y ∈ rectB (P.rect v)) :
    ∃ (u : V) (x : X), (u, v) ∈ P.edges ∧ (x, y) ∈ P.rect u ∧ P.msg u x y = v := by
  have hdef : P.rect v = rectClosure {p : X × Y | ∃ u' : {w // w ∈ P.inNeighbors v},
      p ∈ P.rect u'.1 ∧ P.msg u'.1 p.1 p.2 = v} := by
    rw [DagProtocol.rect]
    simp [hv]
  rw [hdef] at hy
  obtain ⟨x, ⟨u, hu⟩, hmem, hmsg⟩ := rectB_rectClosure_subset _ hy
  exact ⟨u, x, (P.mem_inNeighbors).mp hu, hmem, hmsg⟩

/-- **`Definition 3.3` (Rectangular Correctness):**
`Π` solves `S` with rectangular correctness iff for every output leaf `v ∈ V_O` (`kind v = .out o`)
and every `(x, y) ∈ R_v`, `S x y o` holds. -/
def DagProtocol.RectangularCorrect {X Y O V : Type} [Fintype V] [DecidableEq V] (P : DagProtocol X Y O V)
    (S : SearchProblem X Y O) : Prop :=
  ∀ (v : V) (o : O), P.kind v = .out o → ∀ {x : X} {y : Y}, (x, y) ∈ P.rect v → S x y o

/-- Rectangular correctness along `execFrom`: if `(x, y) ∈ R_v` and `Π` is rectangularly correct for
`S`, then `S x y (Π.execFrom v x y)` holds. -/
theorem DagProtocol.rectangularCorrect_execFrom {X Y O V : Type} [Fintype V] [DecidableEq V] {P : DagProtocol X Y O V}
    {S : SearchProblem X Y O} (hrc : P.RectangularCorrect S)
    (v : V) {x : X} {y : Y} (hmem : (x, y) ∈ P.rect v) :
    S x y (P.execFrom v x y) := by
  rw [DagProtocol.execFrom]
  split
  · next o hk => exact hrc v o hk hmem
  · next hk =>
      have hedg : (v, P.msgA v x) ∈ P.edges := P.msgA_mem x hk
      have _ : P.maxRank - P.rank (P.msgA v x) < P.maxRank - P.rank v := P.maxRank_sub_lt hedg
      have hmsg : P.msg v x y = P.msgA v x := by simp [DagProtocol.msg, hk]
      exact P.rectangularCorrect_execFrom hrc (P.msgA v x) (P.step_mem_rect hedg hmem hmsg)
  · next hk =>
      have hedg : (v, P.msgB v y) ∈ P.edges := P.msgB_mem y hk
      have _ : P.maxRank - P.rank (P.msgB v y) < P.maxRank - P.rank v := P.maxRank_sub_lt hedg
      have hmsg : P.msg v x y = P.msgB v y := by simp [DagProtocol.msg, hk]
      exact P.rectangularCorrect_execFrom hrc (P.msgB v y) (P.step_mem_rect hedg hmem hmsg)
termination_by P.maxRank - P.rank v

/-- Rectangular correctness implies standard execution correctness (`Π.Solves S`). -/
theorem DagProtocol.rectangularCorrect_implies_solves {X Y O V : Type} [Fintype V] [DecidableEq V]
    {P : DagProtocol X Y O V}
    {S : SearchProblem X Y O} (hrc : P.RectangularCorrect S) :
    P.Solves S := fun x y => by
  have hrt : (x, y) ∈ P.rect P.rt := by simp
  exact P.rectangularCorrect_execFrom hrc P.rt hrt

/-- Alice-side protocol error pattern `ξ_A : V_A → V ∪ {*}` (`Section 3.3`). -/
structure DagErrorA {X Y O V : Type} [Fintype V] [DecidableEq V] (P : DagProtocol X Y O V) where
  err : V → Option V
  valid : ∀ (v w : V), err v = some w → P.kind v = .alice ∧ (v, w) ∈ P.edges

/-- Extensionality for `DagErrorA Π`. -/
@[ext] theorem DagErrorA.ext {X Y O V : Type} [Fintype V] [DecidableEq V] {P : DagProtocol X Y O V}
    {ξ₁ ξ₂ : DagErrorA P} (h : ∀ v, ξ₁.err v = ξ₂.err v) : ξ₁ = ξ₂ := by
  cases ξ₁; cases ξ₂; simp only [mk.injEq]; exact funext h

/-- Error-free Alice pattern `*_A`. -/
def DagErrorA.noError {X Y O V : Type} [Fintype V] [DecidableEq V] (P : DagProtocol X Y O V) : DagErrorA P where
  err := fun _ => none
  valid := fun _ _ h => nomatch h

/-- Bob-side protocol error pattern `ξ_B : V_B → V ∪ {*}` (`Section 3.3`). -/
structure DagErrorB {X Y O V : Type} [Fintype V] [DecidableEq V] (P : DagProtocol X Y O V) where
  err : V → Option V
  valid : ∀ (v w : V), err v = some w → P.kind v = .bob ∧ (v, w) ∈ P.edges

/-- Extensionality for `DagErrorB Π`. -/
@[ext] theorem DagErrorB.ext {X Y O V : Type} [Fintype V] [DecidableEq V] {P : DagProtocol X Y O V}
    {ξ₁ ξ₂ : DagErrorB P} (h : ∀ v, ξ₁.err v = ξ₂.err v) : ξ₁ = ξ₂ := by
  cases ξ₁; cases ξ₂; simp only [mk.injEq]; exact funext h

/-- Error-free Bob pattern `*_B`. -/
def DagErrorB.noError {X Y O V : Type} [Fintype V] [DecidableEq V] (P : DagProtocol X Y O V) : DagErrorB P where
  err := fun _ => none
  valid := fun _ _ h => nomatch h

/-- Corrupted DAG-protocol `Π_Ξ` over input sets `(X × Ξ_A, Y × Ξ_B)` (`Equation (3)`). -/
def DagProtocol.withError {X Y O V : Type} [Fintype V] [DecidableEq V] (P : DagProtocol X Y O V)
    (ΞA : Set (DagErrorA P)) (ΞB : Set (DagErrorB P)) :
    DagProtocol (X × ΞA) (Y × ΞB) O V where
  edges := P.edges
  kind := P.kind
  rt := P.rt
  msgA := fun v ⟨x, ξA⟩ =>
    match ξA.1.err v with
    | some w => w
    | none => P.msgA v x
  msgB := fun v ⟨y, ξB⟩ =>
    match ξB.1.err v with
    | some w => w
    | none => P.msgB v y
  rank := P.rank
  strict_dag := P.strict_dag
  out_no_out := P.out_no_out
  nonOut_has_out := P.nonOut_has_out
  msgA_mem := fun ⟨x, ξA⟩ hk => by
    dsimp
    cases he : ξA.1.err _ with
    | some w => exact (ξA.1.valid _ w he).2
    | none => exact P.msgA_mem x hk
  msgB_mem := fun ⟨y, ξB⟩ hk => by
    dsimp
    cases he : ξB.1.err _ with
    | some w => exact (ξB.1.valid _ w he).2
    | none => exact P.msgB_mem y hk

/-- Lifted search problem `S_Ξ ⊆ (X × Ξ_A) × (Y × Ξ_B) × O` (`Section 3.3`). -/
def SearchProblem.withError {X Y O V : Type} [Fintype V] [DecidableEq V] {P : DagProtocol X Y O V}
    (S : SearchProblem X Y O) (ΞA : Set (DagErrorA P)) (ΞB : Set (DagErrorB P)) :
    SearchProblem (X × ΞA) (Y × ΞB) O :=
  fun xξ yξ o => S xξ.1 yξ.1 o

/-- `Π` solves `S` with rectangular correctness despite `Ξ = Ξ_A × Ξ_B` (`Section 3.3`). -/
def DagProtocol.RectangularCorrectDespite {X Y O V : Type} [Fintype V] [DecidableEq V] (P : DagProtocol X Y O V)
    (S : SearchProblem X Y O) (ΞA : Set (DagErrorA P)) (ΞB : Set (DagErrorB P)) : Prop :=
  (P.withError ΞA ΞB).RectangularCorrect (S.withError ΞA ΞB)

/-- Number of corrupted `V_A` vertices along a path `p` in `Π`. -/
def DagProtocol.countErrorsA {X Y O V : Type} [Fintype V] [DecidableEq V] (P : DagProtocol X Y O V) (ξA : DagErrorA P)
    (p : List V) : Nat :=
  p.countP fun v => (P.kind v).isAlice && (ξA.err v).isSome

/-- Number of corrupted `V_B` vertices along a path `p` in `Π`. -/
def DagProtocol.countErrorsB {X Y O V : Type} [Fintype V] [DecidableEq V] (P : DagProtocol X Y O V) (ξB : DagErrorB P)
    (p : List V) : Nat :=
  p.countP fun v => (P.kind v).isBob && (ξB.err v).isSome

/-- Alice projection `(Ξ_Θ(Π))_A` of the threshold protocol error set `Ξ_Θ(Π)` (`Section 3.3`):
at most `Θ` nodes `v ∈ V_A` on any root-to-`V_O` path in `Π` satisfy `ξ_A(v) ≠ *`. -/
def DagProtocol.XiThetaA {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) (Θ : Nat) : Set (DagErrorA P) :=
  {ξA : DagErrorA P | ∀ p : List V, P.IsRootToOutPath p → P.countErrorsA ξA p ≤ Θ}

/-- Bob projection `(Ξ_Θ(Π))_B` of the threshold protocol error set `Ξ_Θ(Π)` (`Section 3.3`):
at most `Θ` nodes `v ∈ V_B` on any root-to-`V_O` path in `Π` satisfy `ξ_B(v) ≠ *`. -/
def DagProtocol.XiThetaB {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) (Θ : Nat) : Set (DagErrorB P) :=
  {ξB : DagErrorB P | ∀ p : List V, P.IsRootToOutPath p → P.countErrorsB ξB p ≤ Θ}

/-- `*_A` always belongs to `(Ξ_Θ(Π))_A`. -/
theorem DagProtocol.noError_mem_xiThetaA {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) (Θ : Nat) :
    DagErrorA.noError P ∈ P.XiThetaA Θ := by
  intro p _
  have h : P.countErrorsA (DagErrorA.noError P) p = 0 := by
    simp [DagProtocol.countErrorsA, DagErrorA.noError]
  omega

/-- `*_B` always belongs to `(Ξ_Θ(Π))_B`. -/
theorem DagProtocol.noError_mem_xiThetaB {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) (Θ : Nat) :
    DagErrorB.noError P ∈ P.XiThetaB Θ := by
  intro p _
  have h : P.countErrorsB (DagErrorB.noError P) p = 0 := by
    simp [DagProtocol.countErrorsB, DagErrorB.noError]
  omega

/-- Shorthand `Π_Θ = Π_{Ξ_Θ(Π)}` (`Section 3.3`). -/
def DagProtocol.withTheta {X Y O V : Type} [Fintype V] [DecidableEq V] (P : DagProtocol X Y O V) (Θ : Nat) :
    DagProtocol (X × P.XiThetaA Θ) (Y × P.XiThetaB Θ) O V :=
  P.withError (P.XiThetaA Θ) (P.XiThetaB Θ)

/-- `Π` solves `S` with rectangular correctness despite `Ξ_Θ(Π)` (`Section 3.3`). -/
def DagProtocol.RectangularCorrectDespiteTheta {X Y O V : Type} [Fintype V] [DecidableEq V] (P : DagProtocol X Y O V)
    (S : SearchProblem X Y O) (Θ : Nat) : Prop :=
  P.RectangularCorrectDespite S (P.XiThetaA Θ) (P.XiThetaB Θ)

/-- At `Θ = 0` (or any `Θ`), rectangular correctness despite `Ξ_Θ(Π)` implies error-free
rectangular correctness (`Π.RectangularCorrect S`). -/
theorem DagProtocol.rectangularCorrect_of_despiteTheta {X Y O V : Type} [Fintype V] [DecidableEq V]
    {P : DagProtocol X Y O V}
    {S : SearchProblem X Y O} {Θ : Nat} (h : P.RectangularCorrectDespiteTheta S Θ) :
    P.RectangularCorrect S := by
  let zA : P.XiThetaA Θ := ⟨DagErrorA.noError P, P.noError_mem_xiThetaA Θ⟩
  let zB : P.XiThetaB Θ := ⟨DagErrorB.noError P, P.noError_mem_xiThetaB Θ⟩
  have hrect_sub : ∀ v : V, ∀ {x : X} {y : Y},
      (x, y) ∈ P.rect v → ((x, zA), (y, zB)) ∈ (P.withTheta Θ).rect v := by
    intro v
    induction h_rk : P.rank v using Nat.strong_induction_on generalizing v with
    | h k ih =>
      intro x y hxy
      by_cases hrt : v = P.rt
      · subst hrt
        show ((x, zA), (y, zB)) ∈ (P.withTheta Θ).rect (P.withTheta Θ).rt
        simp
      · rw [P.mem_rect_iff_proj] at hxy
        obtain ⟨u₁, y₁, hu₁v, hmem₁, hmsg₁⟩ := P.observation_3_2_alice hrt hxy.1
        obtain ⟨u₂, x₂, hu₂v, hmem₂, hmsg₂⟩ := P.observation_3_2_bob hrt hxy.2
        have hr₁ : P.rank u₁ < k := h_rk ▸ P.strict_dag hu₁v
        have hr₂ : P.rank u₂ < k := h_rk ▸ P.strict_dag hu₂v
        have hi₁ := ih (P.rank u₁) hr₁ u₁ rfl hmem₁
        have hi₂ := ih (P.rank u₂) hr₂ u₂ rfl hmem₂
        have hm₁ : (P.withTheta Θ).msg u₁ (x, zA) (y₁, zB) = v := by
          unfold DagProtocol.withTheta DagProtocol.withError DagProtocol.msg at *
          cases hk₁ : P.kind u₁ <;> simp [hk₁, zA, zB, DagErrorA.noError, DagErrorB.noError] at hmsg₁ ⊢
          · exact hmsg₁
          · exact hmsg₁
          · exact absurd hu₁v (P.out_no_out hk₁)
        have hm₂ : (P.withTheta Θ).msg u₂ (x₂, zA) (y, zB) = v := by
          unfold DagProtocol.withTheta DagProtocol.withError DagProtocol.msg at *
          cases hk₂ : P.kind u₂ <;> simp [hk₂, zA, zB, DagErrorA.noError, DagErrorB.noError] at hmsg₂ ⊢
          · exact hmsg₂
          · exact hmsg₂
          · exact absurd hu₂v (P.out_no_out hk₂)
        have hs₁ := (P.withTheta Θ).step_mem_rect (v := v) hu₁v hi₁ hm₁
        have hs₂ := (P.withTheta Θ).step_mem_rect (v := v) hu₂v hi₂ hm₂
        exact ((P.withTheta Θ).mem_rect_iff_proj v (x, zA) (y, zB)).mpr
          ⟨⟨(y₁, zB), hs₁⟩, ⟨(x₂, zA), hs₂⟩⟩
  intro v o hv x y hxy
  exact h v o hv (hrect_sub v hxy)

/-! ## Section 4: `Theorem 3.4(1)` (`KSCircuit → DagProtocol`) and Unate `B2Circuit` Bridge -/

/-- Maximum topological rank across all gates of `C`. -/
def KSCircuit.maxRank {n : Nat} {V : Type} [Fintype V] [DecidableEq V] (C : KSCircuit n V) : Nat :=
  Finset.univ.sup C.rank

/-- Every gate's rank is bounded by `C.maxRank`. -/
theorem KSCircuit.rank_le_maxRank {n : Nat} {V : Type} [Fintype V] [DecidableEq V] (C : KSCircuit n V) (v : V) :
    C.rank v ≤ C.maxRank :=
  Finset.le_sup (f := C.rank) (Finset.mem_univ v)

/-- Alice's canonical message choice at an `∨`-gate `v` in `Theorem 3.4(1)`: picks an in-neighbor
`u` of `v` in `C` with `f_{C, u}(x) = 1` whenever one exists, or an arbitrary in-neighbor otherwise. -/
noncomputable def circuitMsgA {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    (C : KSCircuit n V) {f : KSInput n → Bool}
    (v : V) (x : KWInputOne f) : V :=
  if hv : (C.kind v).isLit = false then
    if h1 : ∃ u : V, (u, v) ∈ C.edges ∧ C.evalGate u x.1 = true then
      Classical.choose h1
    else
      Classical.choose (C.gate_has_in v hv)
  else
    v

/-- Bob's canonical message choice at an `∧`-gate `v` in `Theorem 3.4(1)`: picks an in-neighbor
`u` of `v` in `C` with `f_{C, u}(y) = 0` whenever one exists, or an arbitrary in-neighbor otherwise. -/
noncomputable def circuitMsgB {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    (C : KSCircuit n V) {f : KSInput n → Bool}
    (v : V) (y : KWInputZero f) : V :=
  if hv : (C.kind v).isLit = false then
    if h0 : ∃ u : V, (u, v) ∈ C.edges ∧ C.evalGate u y.1 = false then
      Classical.choose h0
    else
      Classical.choose (C.gate_has_in v hv)
  else
    v

/-- Reversed-DAG protocol `Π` compiled from a De Morgan circuit `C` (`Theorem 3.4(1)`). -/
noncomputable def circuitToDag {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    (C : KSCircuit n V) (f : KSInput n → Bool) :
    DagProtocol (KWInputOne f) (KWInputZero f) (Fin n) V where
  edges := C.edges.map ⟨Prod.swap, Prod.swap_injective⟩
  kind := fun v =>
    match C.kind v with
    | .orGate => .alice
    | .andGate => .bob
    | .lit l => .out l.var
  rt := C.out
  msgA := circuitMsgA C
  msgB := circuitMsgB C
  rank := fun v => C.maxRank - C.rank v
  strict_dag := fun {u v} huv => by
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Prod.exists, Prod.swap_prod_mk,
      Prod.mk.injEq] at huv
    rcases huv with ⟨a, b, hab, rfl, rfl⟩
    have h1 : C.rank a < C.rank b := C.strict_dag hab
    have h2 : C.rank b ≤ C.maxRank := C.rank_le_maxRank b
    omega
  out_no_out := fun {u v o} hk huv => by
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Prod.exists, Prod.swap_prod_mk,
      Prod.mk.injEq] at huv
    rcases huv with ⟨a, b, hab, rfl, rfl⟩
    have hnl := C.lit_no_in hab
    cases hck : C.kind b <;> simp [hck] at hk
    simp [hck, KSGateKind.isLit] at hnl
  nonOut_has_out := fun v hv => by
    have hnl : (C.kind v).isLit = false := by
      cases hck : C.kind v <;> simp [hck, DagNodeKind.isOut, KSGateKind.isLit] at hv ⊢
    obtain ⟨u, huv⟩ := C.gate_has_in v hnl
    refine ⟨u, ?_⟩
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Prod.exists, Prod.swap_prod_mk]
    exact ⟨u, v, huv, rfl⟩
  msgA_mem := fun {v} x hk => by
    have hnl : (C.kind v).isLit = false := by
      cases hck : C.kind v <;> simp [hck] at hk
      rfl
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Prod.exists, Prod.swap_prod_mk]
    refine ⟨circuitMsgA C v x, v, ?_, rfl⟩
    unfold circuitMsgA
    simp only [hnl, ↓reduceDIte]
    split
    · next h1 => exact (Classical.choose_spec h1).1
    · exact Classical.choose_spec (C.gate_has_in v hnl)
  msgB_mem := fun {v} y hk => by
    have hnl : (C.kind v).isLit = false := by
      cases hck : C.kind v <;> simp [hck] at hk
      rfl
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Prod.exists, Prod.swap_prod_mk]
    refine ⟨circuitMsgB C v y, v, ?_, rfl⟩
    unfold circuitMsgB
    simp only [hnl, ↓reduceDIte]
    split
    · next h0 => exact (Classical.choose_spec h0).1
    · exact Classical.choose_spec (C.gate_has_in v hnl)

/-- Out-neighbors in `circuitToDag C f` coincide with in-neighbors in `C`. -/
theorem circuitToDag_outNeighbors {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    (C : KSCircuit n V) (f : KSInput n → Bool) (v : V) :
    (circuitToDag C f).outNeighbors v = C.inNeighbors v := by
  ext u
  rw [(circuitToDag C f).mem_outNeighbors, C.mem_inNeighbors]
  dsimp [circuitToDag]
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Prod.exists, Prod.swap_prod_mk,
    Prod.mk.injEq]
  exact ⟨fun ⟨a, b, hab, h1, h2⟩ => h1 ▸ h2 ▸ hab, fun h => ⟨u, v, h, rfl, rfl⟩⟩

/-- At every node `v`, `heightFrom` in `circuitToDag C f` equals `heightTo` in `C`. -/
theorem circuitToDag_heightFrom_eq_heightTo {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    (C : KSCircuit n V) (f : KSInput n → Bool)
    (v : V) :
    (circuitToDag C f).heightFrom v = C.heightTo v := by
  have hch : ∀ u : V, (u, v) ∈ C.edges →
      (circuitToDag C f).heightFrom u = C.heightTo u := fun u huv => by
    have _ : C.rank u < C.rank v := C.strict_dag huv
    exact circuitToDag_heightFrom_eq_heightTo C f u
  have hlhs : (circuitToDag C f).heightFrom v =
      ((circuitToDag C f).outNeighbors v).attach.sup
        (fun w => (circuitToDag C f).heightFrom w.1 + 1) := by
    rw [DagProtocol.heightFrom]
  have hrhs : C.heightTo v =
      (C.inNeighbors v).attach.sup (fun u => C.heightTo u.1 + 1) := by
    rw [KSCircuit.heightTo]
  rw [hlhs, hrhs]
  have hout : (circuitToDag C f).outNeighbors v = C.inNeighbors v :=
    circuitToDag_outNeighbors C f v
  apply le_antisymm
  · apply Finset.sup_le
    rintro ⟨u, hu⟩ _
    have hu' : u ∈ C.inNeighbors v := hout ▸ hu
    have huv : (u, v) ∈ C.edges := (C.mem_inNeighbors).mp hu'
    rw [hch u huv]
    exact Finset.le_sup (f := fun w : {x // x ∈ C.inNeighbors v} => C.heightTo w.1 + 1)
      (Finset.mem_attach _ ⟨u, hu'⟩)
  · apply Finset.sup_le
    rintro ⟨u, hu⟩ _
    have hu' : u ∈ (circuitToDag C f).outNeighbors v := hout.symm ▸ hu
    have huv : (u, v) ∈ C.edges := (C.mem_inNeighbors).mp hu
    rw [← hch u huv]
    exact Finset.le_sup
      (f := fun w : {x // x ∈ (circuitToDag C f).outNeighbors v} =>
        (circuitToDag C f).heightFrom w.1 + 1)
      (Finset.mem_attach _ ⟨u, hu'⟩)
termination_by C.rank v

/-- Inductive invariant of `Theorem 3.4(1)` (Page 15 of KS '25): for every gate `v` and every pair
`(x, y) ∈ R_v`, `f_{C, v}(x) = 1` and `f_{C, v}(y) = 0`. -/
theorem circuitToDag_rect_invariant {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    {C : KSCircuit n V} {f : KSInput n → Bool}
    (hcomp : C.Computes f) (v : V) :
    ∀ {x : KWInputOne f} {y : KWInputZero f},
      (x, y) ∈ (circuitToDag C f).rect v →
        C.evalGate v x.1 = true ∧ C.evalGate v y.1 = false := by
  induction hr : (circuitToDag C f).rank v using Nat.strong_induction_on generalizing v with
  | h k ih =>
    intro x y hxy
    by_cases hrt : v = C.out
    · subst hrt
      have hx : C.evalGate C.out x.1 = true := by
        change C.eval x.1 = true
        rw [hcomp x.1]
        exact x.2
      have hy : C.evalGate C.out y.1 = false := by
        change C.eval y.1 = false
        rw [hcomp y.1]
        exact y.2
      exact ⟨hx, hy⟩
    · have hrt' : v ≠ (circuitToDag C f).rt := hrt
      have hproj := ((circuitToDag C f).mem_rect_iff_proj v x y).mp hxy
      obtain ⟨u₁, y₁, hu₁v, hmem₁, hmsg₁⟩ :=
        (circuitToDag C f).observation_3_2_alice hrt' hproj.1
      obtain ⟨u₂, x₂, hu₂v, hmem₂, hmsg₂⟩ :=
        (circuitToDag C f).observation_3_2_bob hrt' hproj.2
      have hk₁ : (circuitToDag C f).rank u₁ < k := hr ▸ (circuitToDag C f).strict_dag hu₁v
      have hk₂ : (circuitToDag C f).rank u₂ < k := hr ▸ (circuitToDag C f).strict_dag hu₂v
      have ⟨hu₁_true, _⟩ := ih ((circuitToDag C f).rank u₁) hk₁ u₁ rfl hmem₁
      have ⟨_, hu₂_false⟩ := ih ((circuitToDag C f).rank u₂) hk₂ u₂ rfl hmem₂
      have hvu₁ : (v, u₁) ∈ C.edges := by
        have hm : (u₁, v) ∈ C.edges.map ⟨Prod.swap, Prod.swap_injective⟩ := hu₁v
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Prod.exists, Prod.swap_prod_mk,
          Prod.mk.injEq] at hm
        rcases hm with ⟨a, b, hab, rfl, rfl⟩
        exact hab
      have hvu₂ : (v, u₂) ∈ C.edges := by
        have hm : (u₂, v) ∈ C.edges.map ⟨Prod.swap, Prod.swap_injective⟩ := hu₂v
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Prod.exists, Prod.swap_prod_mk,
          Prod.mk.injEq] at hm
        rcases hm with ⟨a, b, hab, rfl, rfl⟩
        exact hab
      constructor
      · rcases hcu₁ : C.kind u₁ with l | _ | _
        · have hnl := C.lit_no_in hvu₁
          simp [hcu₁, KSGateKind.isLit] at hnl
        · exact (C.evalGate_and_eq_true hcu₁ x.1).mp hu₁_true v hvu₁
        · have hex : ∃ w : V, (w, u₁) ∈ C.edges ∧ C.evalGate w x.1 = true :=
            (C.evalGate_or_eq_true hcu₁ x.1).mp hu₁_true
          have hnl : (C.kind u₁).isLit = false := by simp [hcu₁, KSGateKind.isLit]
          have hm : circuitMsgA C u₁ x = v := by
            simpa [circuitToDag, DagProtocol.msg, hcu₁] using hmsg₁
          unfold circuitMsgA at hm
          simp only [hnl, hex, ↓reduceDIte] at hm
          rw [← hm]
          exact (Classical.choose_spec hex).2
      · rcases hcu₂ : C.kind u₂ with l | _ | _
        · have hnl := C.lit_no_in hvu₂
          simp [hcu₂, KSGateKind.isLit] at hnl
        · have hex : ∃ w : V, (w, u₂) ∈ C.edges ∧ C.evalGate w y.1 = false :=
            (C.evalGate_and_eq_false hcu₂ y.1).mp hu₂_false
          have hnl : (C.kind u₂).isLit = false := by simp [hcu₂, KSGateKind.isLit]
          have hm : circuitMsgB C u₂ y = v := by
            simpa [circuitToDag, DagProtocol.msg, hcu₂] using hmsg₂
          unfold circuitMsgB at hm
          simp only [hnl, hex, ↓reduceDIte] at hm
          rw [← hm]
          exact (Classical.choose_spec hex).2
        · by_contra hv_not_false
          have hv_true : C.evalGate v y.1 = true :=
            Bool.not_eq_false _ |>.mp (fun hf => by simp [hf] at hv_not_false)
          have hu₂_true : C.evalGate u₂ y.1 = true :=
            (C.evalGate_or_eq_true hcu₂ y.1).mpr ⟨v, hvu₂, hv_true⟩
          rw [hu₂_false] at hu₂_true
          exact Bool.noConfusion hu₂_true

/-- **`Theorem 3.4(1)` (`ks25_theorem_3_4_part1`, Razborov 1995 / Sokolov 2017 / KS '25 Sec. 3.2):**
For every De Morgan circuit `C : KSCircuit n` computing `f : KSInput n → Bool`, the reversed
protocol `Π = circuitToDag C f` has identical size (`Π.size = C.size`), identical depth
(`Π.depth = C.depth`), maximum out-degree `Π.maxOutDeg = C.maxFanIn`, and solves `KWGame f` with
rectangular correctness. -/
theorem ks25_theorem_3_4_part1 {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    (C : KSCircuit n V) {f : KSInput n → Bool}
    (hcomp : C.Computes f) :
    let P := circuitToDag C f
    P.size = C.size ∧
    P.depth = C.depth ∧
    P.maxOutDeg = C.maxFanIn ∧
    P.RectangularCorrect (KWGame f) := by
  dsimp
  refine ⟨rfl, circuitToDag_heightFrom_eq_heightTo C f C.out, ?_, ?_⟩
  · unfold DagProtocol.maxOutDeg KSCircuit.maxFanIn
    congr 1; funext v
    exact congrArg Finset.card (circuitToDag_outNeighbors C f v)
  · intro v i hk x y hxy
    have ⟨hx_true, hy_false⟩ := circuitToDag_rect_invariant hcomp v hxy
    have hk' : (match C.kind v with
        | .orGate => DagNodeKind.alice
        | .andGate => DagNodeKind.bob
        | .lit l => DagNodeKind.out l.var) = DagNodeKind.out i := hk
    rcases hcv : C.kind v with l | _ | _
    · rw [hcv] at hk'
      injection hk' with hi
      subst hi
      rw [C.evalGate_lit hcv] at hx_true hy_false
      unfold KSLit.eval at hx_true hy_false
      intro heq
      rw [heq] at hx_true
      rw [hx_true] at hy_false
      exact Bool.noConfusion hy_false
    · rw [hcv] at hk'; exact nomatch hk'
    · rw [hcv] at hk'; exact nomatch hk'

/-! ### Unate `B2Circuit` (`IsU2`) Double-Rail Synthesis into De Morgan `KSCircuit` -/

/-- Vertex type for double-rail De Morgan synthesis of an `n`-input, `m`-gate `B2Circuit`:
`inl (i, neg)` for literal `x_i ⊕ neg`, `inr (inl (k, neg))` for gate `k` rail `neg`, and
`inr (inr ())` for the dedicated output gate. -/
abbrev DoubleRailV (n m : Nat) : Type :=
  (Fin n × Bool) ⊕ (Fin m × Bool) ⊕ Unit

/-- Map a `B2Circuit` wire index `w < n + m` and rail polarity `neg : Bool` to `DoubleRailV n m`. -/
def wireToDoubleRail {n m : Nat} (hn : 0 < n) (w : Nat) (neg : Bool) : DoubleRailV n m :=
  if hw : w < n then
    Sum.inl (⟨w, hw⟩, neg)
  else if hwm : w - n < m then
    Sum.inr (Sum.inl (⟨w - n, hwm⟩, neg))
  else
    Sum.inl (⟨0, hn⟩, neg)

/-- Exact De Morgan 2-wire recipe `(isOr, leftWire, rightWire)` for any unate binary Boolean
operation `op : B2Op` (`op.isU2 = true`), given positive/negative rail pairs `(lPos, lNeg)`,
`(rPos, rNeg)`, and `(x0Pos, x0Neg)`. -/
def u2OpRecipe {V : Type} (op : B2Op) (lPos lNeg rPos rNeg x0Pos x0Neg : V) :
    Bool × V × V :=
  match op.f00, op.f01, op.f10, op.f11 with
  | false, false, false, false => (false, x0Pos, x0Neg)
  | true,  true,  true,  true  => (true,  x0Pos, x0Neg)
  | false, false, false, true  => (false, lPos,  rPos)
  | false, false, true,  false => (false, lPos,  rNeg)
  | false, true,  false, false => (false, lNeg,  rPos)
  | true,  false, false, false => (false, lNeg,  rNeg)
  | false, false, true,  true  => (false, lPos,  lPos)
  | true,  true,  false, false => (false, lNeg,  lNeg)
  | false, true,  false, true  => (false, rPos,  rPos)
  | true,  false, true,  false => (false, rNeg,  rNeg)
  | false, true,  true,  true  => (true,  lPos,  rPos)
  | true,  false, true,  true  => (true,  lPos,  rNeg)
  | true,  true,  false, true  => (true,  lNeg,  rPos)
  | true,  true,  true,  false => (true,  lNeg,  rNeg)
  | _,     _,     _,     _     => (false, lPos,  rPos)

/-- Truth-table soundness of `u2OpRecipe` across all `14` unate binary Boolean operations in `U_2`. -/
theorem u2OpRecipe_eval_eq {V : Type} {op : B2Op} (hu2 : op.isU2 = true)
    (val : V → Bool) (lPos lNeg rPos rNeg x0Pos x0Neg : V)
    (a b x0 : Bool)
    (hlP : val lPos = a) (hlN : val lNeg = !a)
    (hrP : val rPos = b) (hrN : val rNeg = !b)
    (hxP : val x0Pos = x0) (hxN : val x0Neg = !x0) :
    let r := u2OpRecipe op lPos lNeg rPos rNeg x0Pos x0Neg
    (if r.1 then (val r.2.1 || val r.2.2) else (val r.2.1 && val r.2.2)) = op.eval a b := by
  rcases op with ⟨f00, f01, f10, f11⟩
  dsimp [u2OpRecipe]
  revert hu2
  cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;> intro hu2
  all_goals
    try (simp [B2Op.isU2, B2Op.xorOp, B2Op.xnorOp] at hu2)
    try (rw [hlP])
    try (rw [hlN])
    try (rw [hrP])
    try (rw [hrN])
    try (rw [hxP, hxN])
    try (cases a <;> cases b <;> cases x0 <;> rfl)

/-- Negating the output of a unate `B2Op` preserves `isU2 = true`. -/
theorem B2Op.negOut_isU2 {op : B2Op} (h : op.isU2 = true) : op.negOut.isU2 = true := by
  rcases op with ⟨a, b, c, d⟩
  revert h
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Recipe `(isOr, child1, child2)` for each internal gate in `DoubleRailV n C.gates.length`. -/
def b2DoubleRailGateSpec (C : B2Circuit) (hn : 0 < C.varCount) :
    (Fin C.gates.length × Bool) ⊕ Unit →
      Bool × DoubleRailV C.varCount C.gates.length × DoubleRailV C.varCount C.gates.length
  | Sum.inl (k, neg) =>
      let g := C.gates[k.val]
      let op := if neg then g.op.negOut else g.op
      u2OpRecipe op
        (wireToDoubleRail hn g.lhs false) (wireToDoubleRail hn g.lhs true)
        (wireToDoubleRail hn g.rhs false) (wireToDoubleRail hn g.rhs true)
        (Sum.inl (⟨0, hn⟩, false)) (Sum.inl (⟨0, hn⟩, true))
  | Sum.inr () =>
      match C.out with
      | .const false => (false, Sum.inl (⟨0, hn⟩, false), Sum.inl (⟨0, hn⟩, true))
      | .const true  => (true,  Sum.inl (⟨0, hn⟩, false), Sum.inl (⟨0, hn⟩, true))
      | .wire idx neg =>
          let w := wireToDoubleRail (m := C.gates.length) hn idx neg
          (false, w, w)

/-- Compile a well-formed unate `B2Circuit` (`IsU2`, `0 < C.varCount`) into an equivalent fan-in-`≤ 2`
De Morgan `KSCircuit C.varCount` of exact size `2 * C.varCount + 2 * C.size + 1`. -/
def b2CircuitU2ToKSCircuit (C : B2Circuit) (hn : 0 < C.varCount) (hwf : C.WellFormed) :
    KSCircuit C.varCount (DoubleRailV C.varCount C.gates.length) where
  edges :=
    (Finset.univ : Finset ((Fin C.gates.length × Bool) ⊕ Unit)).biUnion fun node =>
      let spec := b2DoubleRailGateSpec C hn node
      {(spec.2.1, Sum.inr node), (spec.2.2, Sum.inr node)}
  kind := fun
    | Sum.inl (i, neg) => .lit ⟨i, neg⟩
    | Sum.inr node => if (b2DoubleRailGateSpec C hn node).1 then .orGate else .andGate
  out := Sum.inr (Sum.inr ())
  rank := fun
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl (k, _)) => k.val + 1
    | Sum.inr (Sum.inr ()) => C.gates.length + 1
  strict_dag := fun {u v} huv => by
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq] at huv
    rcases huv with ⟨node, hpair⟩
    have hwire_rank : ∀ (w : Nat) (neg : Bool) (bound : Nat),
        w < C.varCount + bound → bound ≤ C.gates.length →
        (match wireToDoubleRail (m := C.gates.length) hn w neg with
         | Sum.inl _ => 0
         | Sum.inr (Sum.inl (k, _)) => k.val + 1
         | Sum.inr (Sum.inr ()) => C.gates.length + 1) < bound + 1 := by
      intro w neg bound hwb hble
      by_cases hw : w < C.varCount
      · simp only [wireToDoubleRail, hw, ↓reduceDIte]
        exact Nat.zero_lt_succ _
      · have hlt_b : w - C.varCount < bound := by omega
        have hwm : w - C.varCount < C.gates.length := Nat.lt_of_lt_of_le hlt_b hble
        simp only [wireToDoubleRail, hw, hwm, ↓reduceDIte]
        exact Nat.succ_lt_succ hlt_b
    rcases node with ⟨k, neg⟩ | ⟨⟩
    · have ⟨hlhs, hrhs⟩ := hwf.2 k
      dsimp [b2DoubleRailGateSpec] at hpair
      set op := if neg then C.gates[k.val].op.negOut else C.gates[k.val].op
      have hcand : ∀ c : DoubleRailV C.varCount C.gates.length,
          (c = wireToDoubleRail hn C.gates[k.val].lhs false ∨
           c = wireToDoubleRail hn C.gates[k.val].lhs true ∨
           c = wireToDoubleRail hn C.gates[k.val].rhs false ∨
           c = wireToDoubleRail hn C.gates[k.val].rhs true ∨
           c = Sum.inl (⟨0, hn⟩, false) ∨
           c = Sum.inl (⟨0, hn⟩, true)) →
          (match c with
           | Sum.inl _ => 0
           | Sum.inr (Sum.inl (j, _)) => j.val + 1
           | Sum.inr (Sum.inr ()) => C.gates.length + 1) < k.val + 1 := by
        intro c hc
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hwire_rank _ _ k.val hlhs (Nat.le_of_lt k.isLt)
        · exact hwire_rank _ _ k.val hlhs (Nat.le_of_lt k.isLt)
        · exact hwire_rank _ _ k.val hrhs (Nat.le_of_lt k.isLt)
        · exact hwire_rank _ _ k.val hrhs (Nat.le_of_lt k.isLt)
        · exact Nat.zero_lt_succ _
        · exact Nat.zero_lt_succ _
      have hmem2 : ∀ (b1 b2 b3 b4 : Bool),
          let r := u2OpRecipe (V := DoubleRailV C.varCount C.gates.length) ⟨b1, b2, b3, b4⟩
            (wireToDoubleRail hn C.gates[k.val].lhs false)
            (wireToDoubleRail hn C.gates[k.val].lhs true)
            (wireToDoubleRail hn C.gates[k.val].rhs false)
            (wireToDoubleRail hn C.gates[k.val].rhs true)
            (Sum.inl (⟨0, hn⟩, false)) (Sum.inl (⟨0, hn⟩, true))
          (r.2.1 = wireToDoubleRail hn C.gates[k.val].lhs false ∨
           r.2.1 = wireToDoubleRail hn C.gates[k.val].lhs true ∨
           r.2.1 = wireToDoubleRail hn C.gates[k.val].rhs false ∨
           r.2.1 = wireToDoubleRail hn C.gates[k.val].rhs true ∨
           r.2.1 = Sum.inl (⟨0, hn⟩, false) ∨
           r.2.1 = Sum.inl (⟨0, hn⟩, true)) ∧
          (r.2.2 = wireToDoubleRail hn C.gates[k.val].lhs false ∨
           r.2.2 = wireToDoubleRail hn C.gates[k.val].lhs true ∨
           r.2.2 = wireToDoubleRail hn C.gates[k.val].rhs false ∨
           r.2.2 = wireToDoubleRail hn C.gates[k.val].rhs true ∨
           r.2.2 = Sum.inl (⟨0, hn⟩, false) ∨
           r.2.2 = Sum.inl (⟨0, hn⟩, true)) := by
        intro b1 b2 b3 b4
        cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> simp [u2OpRecipe]
      rcases op with ⟨b1, b2, b3, b4⟩
      have ⟨hc1, hc2⟩ := hmem2 b1 b2 b3 b4
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hcand _ hc1
      · exact hcand _ hc2
    · have hout_valid := hwf.1
      dsimp [b2DoubleRailGateSpec] at hpair
      cases hco : C.out with
      | const b =>
          rw [hco] at hpair
          cases b <;> rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact Nat.zero_lt_succ _
      | wire idx neg =>
          rw [hco] at hpair hout_valid
          simp only [B2Out.valid, decide_eq_true_eq] at hout_valid
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hwire_rank idx neg C.gates.length hout_valid (Nat.le_refl _)
          · exact hwire_rank idx neg C.gates.length hout_valid (Nat.le_refl _)
  lit_no_in := fun {u v} huv => by
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq] at huv
    rcases huv with ⟨node, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;>
      · dsimp
        split <;> rfl
  gate_has_in := fun v hv => by
    cases v with
    | inl p => simp [KSGateKind.isLit] at hv
    | inr node =>
        refine ⟨(b2DoubleRailGateSpec C hn node).2.1, ?_⟩
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        exact ⟨node, Or.inl rfl⟩

/-- `b2CircuitU2ToKSCircuit C hn hwf` has exact size `2 * C.varCount + 2 * C.size + 1` and maximum
fan-in at most `2`. -/
theorem b2CircuitU2ToKSCircuit_size_and_fanIn (C : B2Circuit) (hn : 0 < C.varCount)
    (hwf : C.WellFormed) :
    (b2CircuitU2ToKSCircuit C hn hwf).size = 2 * C.varCount + 2 * C.size + 1 ∧
    (b2CircuitU2ToKSCircuit C hn hwf).maxFanIn ≤ 2 := by
  constructor
  · simp only [KSCircuit.size, b2CircuitU2ToKSCircuit, DoubleRailV, B2Circuit.size,
      Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_unit]
    omega
  · unfold KSCircuit.maxFanIn
    apply Finset.sup_le
    intro v _
    cases v with
    | inl p =>
        have hlit : ((b2CircuitU2ToKSCircuit C hn hwf).kind (Sum.inl p)).isLit = true := rfl
        rw [(b2CircuitU2ToKSCircuit C hn hwf).inNeighbors_eq_empty_of_isLit hlit]
        simp
    | inr node =>
        let spec := b2DoubleRailGateSpec C hn node
        have hsub : (b2CircuitU2ToKSCircuit C hn hwf).inNeighbors (Sum.inr node) ⊆
            {spec.2.1, spec.2.2} := by
          intro u hu
          rw [KSCircuit.mem_inNeighbors] at hu
          simp only [b2CircuitU2ToKSCircuit, Finset.mem_biUnion, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Sum.inr.injEq] at hu
          rcases hu with ⟨node', ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        exact Nat.le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)

/-- Helper lemma: `evalB2Gates` prefix lookup for `k` gates (`idx < n + k`). -/
theorem lookup_evalB2Gates_take {gs : List B2Gate} {vals : Word} {k : Nat}
    (hk : k ≤ gs.length) {idx : Nat} (hidx : idx < vals.length + k) :
    PNP.OracleCircuit.lookup (evalB2Gates gs vals) idx =
      PNP.OracleCircuit.lookup (evalB2Gates (gs.take k) vals) idx := by
  conv_lhs => rw [← List.take_append_drop k gs, evalB2Gates_append]
  rw [evalB2Gates_prefix (gs.drop k) (evalB2Gates (gs.take k) vals)]
  rw [evalB2Gates_length, List.length_take_of_le hk]
  exact hidx

/-- Semantic equivalence of `b2CircuitU2ToKSCircuit`: for every well-formed unate `B2Circuit`
(`C.IsU2`) on `n = C.varCount ≥ 1` variables and every input `x : KSInput C.varCount`,
`(b2CircuitU2ToKSCircuit C hn hwf).eval x = C.eval (ksInputToWord C.varCount x)`. -/
theorem b2CircuitU2ToKSCircuit_eval_eq (C : B2Circuit) (hn : 0 < C.varCount)
    (hwf : C.WellFormed) (hu2 : C.IsU2) (x : KSInput C.varCount) :
    (b2CircuitU2ToKSCircuit C hn hwf).eval x = C.eval (ksInputToWord C.varCount x) := by
  let KC := b2CircuitU2ToKSCircuit C hn hwf
  let w0 := padInput C.varCount (ksInputToWord C.varCount x)
  have hw0_eq : w0 = ksInputToWord C.varCount x := padInput_eq_self (ksInputToWord_length _ x)
  let vals := evalB2Gates C.gates w0
  have hvals_len : vals.length = C.varCount + C.gates.length := by
    simp [vals, evalB2Gates_length, w0, padInput_length]
  have hin_rail : ∀ (i : Fin C.varCount) (neg : Bool),
      KC.evalGate (Sum.inl (i, neg)) x = xor (PNP.OracleCircuit.lookup vals i.val) neg := by
    intro i neg
    have hlit : KC.kind (Sum.inl (i, neg)) = .lit ⟨i, neg⟩ := rfl
    rw [KC.evalGate_lit hlit]
    have hpre : PNP.OracleCircuit.lookup vals i.val = PNP.OracleCircuit.lookup w0 i.val :=
      evalB2Gates_prefix C.gates w0 (by rw [padInput_length]; exact i.isLt)
    rw [hpre, hw0_eq]
    have hlk : PNP.OracleCircuit.lookup (ksInputToWord C.varCount x) i.val = x i := by
      change wordToKSInput C.varCount (ksInputToWord C.varCount x) i = x i
      rw [wordToKSInput_ksInputToWord]
    rw [hlk]
    rfl
  have hspec_eval : ∀ (node : (Fin C.gates.length × Bool) ⊕ Unit),
      let s := b2DoubleRailGateSpec C hn node
      KC.evalGate (Sum.inr node : DoubleRailV C.varCount C.gates.length) x =
        (if s.1 then (KC.evalGate s.2.1 x || KC.evalGate s.2.2 x)
         else (KC.evalGate s.2.1 x && KC.evalGate s.2.2 x)) := by
    intro node s
    have hmem_iff : ∀ u : DoubleRailV C.varCount C.gates.length,
        (u, (Sum.inr node : DoubleRailV C.varCount C.gates.length)) ∈ KC.edges ↔
          u = s.2.1 ∨ u = s.2.2 := by
      intro u
      simp only [KC, b2CircuitU2ToKSCircuit, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Sum.inr.injEq]
      constructor
      · rintro ⟨node', ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨node, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨node, Or.inr ⟨rfl, rfl⟩⟩
    cases hs1 : s.1
    · have hk : KC.kind (Sum.inr node : DoubleRailV C.varCount C.gates.length) = .andGate := by
        show (if (b2DoubleRailGateSpec C hn node).1 then KSGateKind.orGate else .andGate) = .andGate
        change (if s.1 then KSGateKind.orGate else .andGate) = .andGate
        simp [hs1]
      rw [Bool.eq_iff_iff, KC.evalGate_and_eq_true hk]
      simp only [hs1, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true]
      exact ⟨fun h => ⟨h s.2.1 ((hmem_iff s.2.1).mpr (Or.inl rfl)),
                       h s.2.2 ((hmem_iff s.2.2).mpr (Or.inr rfl))⟩,
             fun ⟨h1, h2⟩ u hu => ((hmem_iff u).mp hu).elim (fun h => h ▸ h1) (fun h => h ▸ h2)⟩
    · have hk : KC.kind (Sum.inr node : DoubleRailV C.varCount C.gates.length) = .orGate := by
        show (if (b2DoubleRailGateSpec C hn node).1 then KSGateKind.orGate else .andGate) = .orGate
        change (if s.1 then KSGateKind.orGate else .andGate) = .orGate
        simp [hs1]
      rw [Bool.eq_iff_iff, KC.evalGate_or_eq_true hk]
      simp only [hs1, ↓reduceIte, Bool.or_eq_true]
      exact ⟨fun ⟨u, hu, hv⟩ =>
               ((hmem_iff u).mp hu).elim (fun h => Or.inl (h ▸ hv)) (fun h => Or.inr (h ▸ hv)),
             fun h => h.elim (fun h1 => ⟨s.2.1, (hmem_iff s.2.1).mpr (Or.inl rfl), h1⟩)
                             (fun h2 => ⟨s.2.2, (hmem_iff s.2.2).mpr (Or.inr rfl), h2⟩)⟩
  have hgate_step : ∀ (k : Nat) (hk : k < C.gates.length),
      PNP.OracleCircuit.lookup vals (C.varCount + k) =
        C.gates[k].op.eval
          (PNP.OracleCircuit.lookup vals C.gates[k].lhs)
          (PNP.OracleCircuit.lookup vals C.gates[k].rhs) := by
    intro k hk
    have hsplit : C.gates.take (k + 1) = C.gates.take k ++ [C.gates[k]] := List.take_succ_eq_append_getElem hk
    have h1 := lookup_evalB2Gates_take (gs := C.gates) (vals := w0) (Nat.succ_le_of_lt hk)
      (idx := C.varCount + k) (by rw [padInput_length]; omega)
    change PNP.OracleCircuit.lookup vals (C.varCount + k) = _ at h1
    rw [h1, hsplit, evalB2Gates_append]
    dsimp only [evalB2Gates]
    have hlen_k : (evalB2Gates (C.gates.take k) w0).length = C.varCount + k := by
      rw [evalB2Gates_length, padInput_length, List.length_take_of_le (Nat.le_of_lt hk)]
    rw [lookup_append_singleton_eq hlen_k]
    have ⟨hlhs, hrhs⟩ := hwf.2 ⟨k, hk⟩
    have hl_eq := lookup_evalB2Gates_take (gs := C.gates) (vals := w0) (Nat.le_of_lt hk)
      (idx := C.gates[k].lhs) (by rw [padInput_length]; exact hlhs)
    have hr_eq := lookup_evalB2Gates_take (gs := C.gates) (vals := w0) (Nat.le_of_lt hk)
      (idx := C.gates[k].rhs) (by rw [padInput_length]; exact hrhs)
    rw [← hl_eq, ← hr_eq]
  have hwire_rail : ∀ (bound : Nat), bound ≤ C.gates.length →
      ∀ (w : Nat), w < C.varCount + bound → ∀ (neg : Bool),
        KC.evalGate (wireToDoubleRail hn w neg) x =
          xor (PNP.OracleCircuit.lookup vals w) neg := by
    intro bound
    induction bound with
    | zero =>
        intro _ w hw neg
        have hwn : w < C.varCount := by omega
        unfold wireToDoubleRail
        simp only [hwn, ↓reduceDIte]
        exact hin_rail ⟨w, hwn⟩ neg
    | succ b ih =>
        intro hb_le w hw neg
        by_cases hprev : w < C.varCount + b
        · exact ih (Nat.le_of_lt hb_le) w hprev neg
        · have hw_eq : w = C.varCount + b := by omega
          subst hw_eq
          have hb_lt : b < C.gates.length := hb_le
          unfold wireToDoubleRail
          have hnot_lt : ¬(C.varCount + b < C.varCount) := by omega
          have hsub_lt : (C.varCount + b) - C.varCount < C.gates.length := by omega
          simp only [hnot_lt, hsub_lt, ↓reduceDIte]
          have hfin_eq : (⟨(C.varCount + b) - C.varCount, hsub_lt⟩ : Fin C.gates.length) =
              ⟨b, hb_lt⟩ := Fin.ext (by dsimp; omega)
          rw [hfin_eq]
          rw [hspec_eval (Sum.inl (⟨b, hb_lt⟩, neg))]
          have ⟨hlhs, hrhs⟩ := hwf.2 ⟨b, hb_lt⟩
          have hgu2 : C.gates[b].op.isU2 = true := hu2 C.gates[b] (List.getElem_mem hb_lt)
          have hlP := ih (Nat.le_of_lt hb_le) C.gates[b].lhs hlhs false
          have hlN := ih (Nat.le_of_lt hb_le) C.gates[b].lhs hlhs true
          have hrP := ih (Nat.le_of_lt hb_le) C.gates[b].rhs hrhs false
          have hrN := ih (Nat.le_of_lt hb_le) C.gates[b].rhs hrhs true
          have hxP := hin_rail ⟨0, hn⟩ false
          have hxN := hin_rail ⟨0, hn⟩ true
          simp only [Bool.xor_false, Bool.xor_true] at hlP hlN hrP hrN hxP hxN
          cases neg
          · have hrec := u2OpRecipe_eval_eq hgu2 (fun v => KC.evalGate v x)
              (wireToDoubleRail hn C.gates[b].lhs false) (wireToDoubleRail hn C.gates[b].lhs true)
              (wireToDoubleRail hn C.gates[b].rhs false) (wireToDoubleRail hn C.gates[b].rhs true)
              (Sum.inl (⟨0, hn⟩, false)) (Sum.inl (⟨0, hn⟩, true))
              (PNP.OracleCircuit.lookup vals C.gates[b].lhs)
              (PNP.OracleCircuit.lookup vals C.gates[b].rhs)
              (PNP.OracleCircuit.lookup vals 0)
              hlP hlN hrP hrN hxP hxN
            rw [Bool.xor_false, hgate_step b hb_lt]
            exact hrec
          · have hrec := u2OpRecipe_eval_eq (B2Op.negOut_isU2 hgu2) (fun v => KC.evalGate v x)
              (wireToDoubleRail hn C.gates[b].lhs false) (wireToDoubleRail hn C.gates[b].lhs true)
              (wireToDoubleRail hn C.gates[b].rhs false) (wireToDoubleRail hn C.gates[b].rhs true)
              (Sum.inl (⟨0, hn⟩, false)) (Sum.inl (⟨0, hn⟩, true))
              (PNP.OracleCircuit.lookup vals C.gates[b].lhs)
              (PNP.OracleCircuit.lookup vals C.gates[b].rhs)
              (PNP.OracleCircuit.lookup vals 0)
              hlP hlN hrP hrN hxP hxN
            rw [Bool.xor_true, hgate_step b hb_lt, ← B2Op.eval_negOut]
            exact hrec
  change KC.evalGate (Sum.inr (Sum.inr ())) x = B2Out.eval vals C.out
  rw [hspec_eval (Sum.inr ())]
  have hout_valid := hwf.1
  rcases hco : C.out with b | ⟨idx, neg⟩
  · have hspec_eq : b2DoubleRailGateSpec C hn (Sum.inr ()) =
        (if b then (true, Sum.inl (⟨0, hn⟩, false), Sum.inl (⟨0, hn⟩, true))
         else (false, Sum.inl (⟨0, hn⟩, false), Sum.inl (⟨0, hn⟩, true))) := by
      cases b <;> simp [b2DoubleRailGateSpec, hco]
    rw [hspec_eq]
    have hxP := hin_rail ⟨0, hn⟩ false
    have hxN := hin_rail ⟨0, hn⟩ true
    simp only [Bool.xor_false, Bool.xor_true] at hxP hxN
    cases b <;> simp [B2Out.eval, hxP, hxN]
  · have hspec_eq : b2DoubleRailGateSpec C hn (Sum.inr ()) =
        (false, wireToDoubleRail hn idx neg, wireToDoubleRail hn idx neg) := by
      simp [b2DoubleRailGateSpec, hco]
    rw [hspec_eq]
    rw [hco] at hout_valid
    simp only [B2Out.valid, decide_eq_true_eq] at hout_valid
    have hw := hwire_rail C.gates.length (Nat.le_refl _) idx hout_valid neg
    simp [B2Out.eval, hw]

end PNP.KS25CircuitDagBridgeCore
