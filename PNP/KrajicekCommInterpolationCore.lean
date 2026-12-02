/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MonotoneKWAndRazborovBarrier

/-!
# Krajíček's Communication-Protocol Interpolation Framework

This module formalizes the communication-protocol framework of Jan Krajíček, *Interpolation
Theorems, Lower Bounds for Proof Systems, and Independence Results for Bounded Arithmetic*,
J. Symbolic Logic 62(2):457–486, 1997. The framework turns a refutation of a split CNF
`A(p, q) ∧ B(p, r)` into a communication protocol for a Karchmer–Wigderson style game and then
turns the protocol into a (monotone) Boolean circuit that interpolates `A` and `B`.

## Protocols

- A **local tree** (`LocalTree α β n`) is a small binary communication tree in which Alice (holding
  `a : α`) and Bob (holding `b : β`) alternately send single bits. Its leaves either output a
  coordinate `i : Fin n` (`ProtoLeaf.out`), give up with a constant (`ProtoLeaf.const`), or jump
  to another node of the surrounding protocol (`ProtoLeaf.goto`). A tree of depth `c` models one
  round of `c`-bit communication.
- A **DAG communication protocol** (`DAGCommInterpProto α β n`) is a list of local trees indexed
  by node numbers, where node `k` may only jump to nodes `j < k`, together with a root node.
- A **tree communication protocol** (`TreeCommInterpProto`) is a single local tree without jumps.

## Correctness via feasible rectangles

Following Krajíček, correctness is certified by assigning to every node `k` a *feasible
rectangle* `X k × Y k` of input pairs (`SolvesMonoKW`). The certificate is local: walking down a
local tree, an Alice bit refines only Alice's side, a Bob bit refines only Bob's side, and every
leaf must be justified (`LocalOK`):
- `out i` requires `pa a i = true` on Alice's side and `pb b i = false` on Bob's side (a correct
  answer of the monotone Karchmer–Wigderson game),
- `const true` requires Bob's side to be empty and `const false` requires Alice's side to be empty,
- `goto j` requires both sides to be included in the feasible rectangle of node `j < k`.

`exec_solves_monoKW` checks that a certified protocol really solves the game when executed.

## Circuit extraction (Krajíček's Theorem 3.1)

`DAGCommInterpProto.toMonotoneCircuit` replaces every Alice node by an `OR` gate, every Bob node
by an `AND` gate, every `out i` leaf by the input `p_i`, and every jump by the wire computed for
its target node. `dagCommProto_to_monotoneCircuit` proves that the resulting negation-free circuit
is well formed, has exactly `P.totalCost` gates (at most `P.size * 2 ^ c` when every local tree
has depth at most `c`), outputs `1` on Alice's projected inputs, and outputs `0` on Bob's.
For tree protocols `TreeCommInterpProto.toMonoFormula` produces a monotone *formula* whose
leaf count and depth are those of the protocol (`treeCommProto_to_monoFormula`).

The non-monotone game (find `i` with `u i ≠ v i`) reduces to the monotone game on the doubled
literal encoding `litEnc` (`litEnc u i = u i`, `litEnc u (n + i) = !u i`), and
`dagCommProto_to_interpCircuit` returns a general De Morgan `InterpCircuit` of the same size.

## Split CNFs

For a split CNF `S : SplitCNF nA nB nZ`, Alice holds `(x, z)` with `A(x, z)` and Bob holds
`(y, z')` with `B(y, z')`; `krajicek_monotone_interpolation` and `krajicek_general_interpolation`
convert protocols for this game into interpolating circuits of size `≤ P.totalCost`.
-/

set_option linter.unusedSectionVars false

namespace PNP.KrajicekCommInterpolationCore

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation
open PNP.MonotoneKWAndRazborovBarrier

/-! ## Section 1: Local Communication Trees -/

/-- Leaf of a local communication tree: output a coordinate, give up with a constant, or jump
to another protocol node. -/
inductive ProtoLeaf (n : Nat) where
  | out (i : Fin n)
  | const (b : Bool)
  | goto (k : Nat)
  deriving DecidableEq, Repr

/-- Local binary communication tree: Alice sends `bit a`, Bob sends `bit b`, and the leaves are
`ProtoLeaf`s. A tree of depth `c` represents one round of `c`-bit communication. -/
inductive LocalTree (α β : Type) (n : Nat) where
  | leaf (l : ProtoLeaf n)
  | alice (bit : α → Bool) (onFalse onTrue : LocalTree α β n)
  | bob (bit : β → Bool) (onFalse onTrue : LocalTree α β n)

variable {α β : Type} {n : Nat}

/-- Number of bits exchanged on the longest path of a local tree. -/
def LocalTree.depth : LocalTree α β n → Nat
  | .leaf _ => 0
  | .alice _ l r => max l.depth r.depth + 1
  | .bob _ l r => max l.depth r.depth + 1

/-- Number of communication nodes (Alice or Bob nodes) of a local tree; each becomes one gate. -/
def LocalTree.cost : LocalTree α β n → Nat
  | .leaf _ => 0
  | .alice _ l r => l.cost + r.cost + 1
  | .bob _ l r => l.cost + r.cost + 1

/-- Number of leaves of a local tree; for tree protocols this is the monotone formula size. -/
def LocalTree.leafCount : LocalTree α β n → Nat
  | .leaf _ => 1
  | .alice _ l r => l.leafCount + r.leafCount
  | .bob _ l r => l.leafCount + r.leafCount

/-- Execute a local tree on Alice's input `a` and Bob's input `b`, returning the leaf reached. -/
def LocalTree.run : LocalTree α β n → α → β → ProtoLeaf n
  | .leaf l, _, _ => l
  | .alice bit l r, a, b => if bit a then r.run a b else l.run a b
  | .bob bit l r, a, b => if bit b then r.run a b else l.run a b

/-- A local tree with `c` bits of communication has at most `2 ^ c - 1` communication nodes. -/
theorem LocalTree.cost_add_one_le (t : LocalTree α β n) : t.cost + 1 ≤ 2 ^ t.depth := by
  have key : ∀ (cl cr dl dr : Nat), cl + 1 ≤ 2 ^ dl → cr + 1 ≤ 2 ^ dr →
      cl + cr + 1 + 1 ≤ 2 ^ (max dl dr + 1) := by
    intro cl cr dl dr hl hr
    have h1 : 2 ^ dl ≤ 2 ^ max dl dr := Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
    have h2 : 2 ^ dr ≤ 2 ^ max dl dr := Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
    rw [Nat.pow_succ]
    omega
  induction t with
  | leaf _ => simp only [LocalTree.cost, LocalTree.depth, Nat.pow_zero, Nat.le_refl]
  | alice _ l r ihl ihr => exact key _ _ _ _ ihl ihr
  | bob _ l r ihl ihr => exact key _ _ _ _ ihl ihr

/-- A tree with `c` bits of communication has at most `2 ^ c` leaves. -/
theorem LocalTree.leafCount_le (t : LocalTree α β n) : t.leafCount ≤ 2 ^ t.depth := by
  have key : ∀ (cl cr dl dr : Nat), cl ≤ 2 ^ dl → cr ≤ 2 ^ dr →
      cl + cr ≤ 2 ^ (max dl dr + 1) := by
    intro cl cr dl dr hl hr
    have h1 : 2 ^ dl ≤ 2 ^ max dl dr := Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
    have h2 : 2 ^ dr ≤ 2 ^ max dl dr := Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
    rw [Nat.pow_succ]
    omega
  induction t with
  | leaf _ => simp only [LocalTree.leafCount, LocalTree.depth, Nat.pow_zero, Nat.le_refl]
  | alice _ l r ihl ihr => exact key _ _ _ _ ihl ihr
  | bob _ l r ihl ihr => exact key _ _ _ _ ihl ihr

/-- Every binary tree has exactly one more leaf than internal communication nodes. -/
theorem LocalTree.leafCount_eq_cost_add_one (t : LocalTree α β n) : t.leafCount = t.cost + 1 := by
  induction t with
  | leaf _ => rfl
  | alice _ l r ihl ihr => simp only [LocalTree.leafCount, LocalTree.cost, ihl, ihr]; omega
  | bob _ l r ihl ihr => simp only [LocalTree.leafCount, LocalTree.cost, ihl, ihr]; omega

/-! ## Section 2: Feasible-Rectangle Certificates -/

/-- Justification of a single leaf with respect to the current sub-rectangle `Xs × Ys` at
protocol node `k`, given the feasible rectangles `X j × Y j` of all nodes. -/
def LeafOK (pa : α → Assignment n) (pb : β → Assignment n)
    (X : Nat → α → Prop) (Y : Nat → β → Prop) (k : Nat)
    (Xs : α → Prop) (Ys : β → Prop) : ProtoLeaf n → Prop
  | .out i => (∀ a, Xs a → pa a i = true) ∧ (∀ b, Ys b → pb b i = false)
  | .const true => ∀ b, ¬ Ys b
  | .const false => ∀ a, ¬ Xs a
  | .goto j => j < k ∧ (∀ a, Xs a → X j a) ∧ (∀ b, Ys b → Y j b)

/-- Local correctness of a local tree on the sub-rectangle `Xs × Ys`: Alice's bits split only
Alice's side, Bob's bits split only Bob's side, and every leaf satisfies `LeafOK`. -/
def LocalOK (pa : α → Assignment n) (pb : β → Assignment n)
    (X : Nat → α → Prop) (Y : Nat → β → Prop) (k : Nat) :
    LocalTree α β n → (α → Prop) → (β → Prop) → Prop
  | .leaf l, Xs, Ys => LeafOK pa pb X Y k Xs Ys l
  | .alice bit l r, Xs, Ys =>
      LocalOK pa pb X Y k l (fun a => Xs a ∧ bit a = false) Ys ∧
      LocalOK pa pb X Y k r (fun a => Xs a ∧ bit a = true) Ys
  | .bob bit l r, Xs, Ys =>
      LocalOK pa pb X Y k l Xs (fun b => Ys b ∧ bit b = false) ∧
      LocalOK pa pb X Y k r Xs (fun b => Ys b ∧ bit b = true)

/-- Local correctness is antitone in the sub-rectangle: shrinking either side preserves it. -/
theorem LocalOK.mono {pa : α → Assignment n} {pb : β → Assignment n}
    {X : Nat → α → Prop} {Y : Nat → β → Prop} {k : Nat} (t : LocalTree α β n) :
    ∀ {Xs Xs' : α → Prop} {Ys Ys' : β → Prop}, (∀ a, Xs' a → Xs a) → (∀ b, Ys' b → Ys b) →
      LocalOK pa pb X Y k t Xs Ys → LocalOK pa pb X Y k t Xs' Ys' := by
  induction t with
  | leaf l =>
      intro Xs Xs' Ys Ys' hX hY h
      cases l with
      | out i => exact ⟨fun a ha => h.1 a (hX a ha), fun b hb => h.2 b (hY b hb)⟩
      | const c =>
          cases c with
          | true => exact fun b hb => h b (hY b hb)
          | false => exact fun a ha => h a (hX a ha)
      | goto j => exact ⟨h.1, fun a ha => h.2.1 a (hX a ha), fun b hb => h.2.2 b (hY b hb)⟩
  | alice bit l r ihl ihr =>
      intro Xs Xs' Ys Ys' hX hY h
      exact ⟨ihl (fun a ha => ⟨hX a ha.1, ha.2⟩) hY h.1, ihr (fun a ha => ⟨hX a ha.1, ha.2⟩) hY h.2⟩
  | bob bit l r ihl ihr =>
      intro Xs Xs' Ys Ys' hX hY h
      exact ⟨ihl hX (fun b hb => ⟨hY b hb.1, hb.2⟩) h.1, ihr hX (fun b hb => ⟨hY b hb.1, hb.2⟩) h.2⟩

/-- DAG-like communication protocol: node `k` is a local tree whose jumps target nodes `j < k`;
execution starts at `root`. -/
structure DAGCommInterpProto (α β : Type) (n : Nat) where
  nodes : List (LocalTree α β n)
  root : Nat

/-- Number of protocol nodes. -/
def DAGCommInterpProto.size (P : DAGCommInterpProto α β n) : Nat :=
  P.nodes.length

/-- Total number of communication nodes summed over all local trees (the extracted circuit size). -/
def DAGCommInterpProto.totalCost (P : DAGCommInterpProto α β n) : Nat :=
  (P.nodes.map LocalTree.cost).sum

/-- Every local tree of `P` uses at most `c` bits of communication. -/
def DAGCommInterpProto.MaxBits (P : DAGCommInterpProto α β n) (c : Nat) : Prop :=
  ∀ t ∈ P.nodes, t.depth ≤ c

/-- **Certified solution of the monotone Karchmer–Wigderson game.** There are feasible
rectangles `X k × Y k` such that every node is locally correct on its rectangle, the root is a
valid node, and the root rectangle contains every admissible input pair `U a`, `V b`. -/
def DAGCommInterpProto.SolvesMonoKW (P : DAGCommInterpProto α β n)
    (pa : α → Assignment n) (pb : β → Assignment n) (U : α → Prop) (V : β → Prop) : Prop :=
  ∃ (X : Nat → α → Prop) (Y : Nat → β → Prop),
    (∀ (k : Nat) (hk : k < P.nodes.length), LocalOK pa pb X Y k P.nodes[k] (X k) (Y k)) ∧
    P.root < P.nodes.length ∧ (∀ a, U a → X P.root a) ∧ (∀ b, V b → Y P.root b)

/-- Sum of local costs is bounded by the number of nodes times `2 ^ c` for `c`-bit protocols. -/
theorem DAGCommInterpProto.totalCost_le (P : DAGCommInterpProto α β n) {c : Nat}
    (hc : P.MaxBits c) : P.totalCost ≤ P.size * 2 ^ c := by
  unfold DAGCommInterpProto.totalCost DAGCommInterpProto.size
  unfold DAGCommInterpProto.MaxBits at hc
  revert hc
  generalize P.nodes = l
  intro hc
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, Nat.zero_le]
  | cons t ts ih =>
      have ht := t.cost_add_one_le
      have hd : 2 ^ t.depth ≤ 2 ^ c := Nat.pow_le_pow_right (by omega) (hc t List.mem_cons_self)
      have hrest := ih (fun s hs => hc s (List.mem_cons_of_mem _ hs))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      omega

/-! ## Section 3: Operational Semantics -/

/-- Leaf reached at protocol node `k` (a missing node behaves as `const false`). -/
def DAGCommInterpProto.step (P : DAGCommInterpProto α β n) (k : Nat) (a : α) (b : β) :
    ProtoLeaf n :=
  (P.nodes.getD k (.leaf (.const false))).run a b

/-- Execute the protocol from node `k` with `fuel` remaining node visits. -/
def DAGCommInterpProto.exec (P : DAGCommInterpProto α β n) (a : α) (b : β) :
    Nat → Nat → Option (Fin n)
  | 0, _ => none
  | fuel + 1, k =>
      match P.step k a b with
      | .out i => some i
      | .const _ => none
      | .goto j => DAGCommInterpProto.exec P a b fuel j

/-- On an input pair inside the current sub-rectangle, a locally correct tree reaches a leaf
that is either a correct answer or a jump into the feasible rectangle of an earlier node. -/
theorem LocalOK.run_spec {pa : α → Assignment n} {pb : β → Assignment n}
    {X : Nat → α → Prop} {Y : Nat → β → Prop} {k : Nat} (t : LocalTree α β n) :
    ∀ {Xs : α → Prop} {Ys : β → Prop}, LocalOK pa pb X Y k t Xs Ys →
      ∀ a b, Xs a → Ys b →
        (∃ i, t.run a b = .out i ∧ pa a i = true ∧ pb b i = false) ∨
        (∃ j, t.run a b = .goto j ∧ j < k ∧ X j a ∧ Y j b) := by
  induction t with
  | leaf l =>
      intro Xs Ys h a b ha hb
      cases l with
      | out i => exact Or.inl ⟨i, rfl, h.1 a ha, h.2 b hb⟩
      | const c =>
          cases c with
          | true => exact absurd hb (h b)
          | false => exact absurd ha (h a)
      | goto j => exact Or.inr ⟨j, rfl, h.1, h.2.1 a ha, h.2.2 b hb⟩
  | alice bit l r ihl ihr =>
      intro Xs Ys h a b ha hb
      cases hbit : bit a with
      | false =>
          have := ihl h.1 a b ⟨ha, hbit⟩ hb
          simpa only [LocalTree.run, hbit, Bool.false_eq_true, ↓reduceIte] using this
      | true =>
          have := ihr h.2 a b ⟨ha, hbit⟩ hb
          simpa only [LocalTree.run, hbit, ↓reduceIte] using this
  | bob bit l r ihl ihr =>
      intro Xs Ys h a b ha hb
      cases hbit : bit b with
      | false =>
          have := ihl h.1 a b ha ⟨hb, hbit⟩
          simpa only [LocalTree.run, hbit, Bool.false_eq_true, ↓reduceIte] using this
      | true =>
          have := ihr h.2 a b ha ⟨hb, hbit⟩
          simpa only [LocalTree.run, hbit, ↓reduceIte] using this

/-- **Operational correctness.** A certified protocol, executed from the root on any admissible
pair `(a, b)`, terminates within `root + 1` node visits with a coordinate `i` satisfying
`pa a i = true` and `pb b i = false`. -/
theorem exec_solves_monoKW {P : DAGCommInterpProto α β n}
    {pa : α → Assignment n} {pb : β → Assignment n} {U : α → Prop} {V : β → Prop}
    (h : P.SolvesMonoKW pa pb U V) (a : α) (b : β) (ha : U a) (hb : V b) :
    ∃ i, P.exec a b (P.root + 1) P.root = some i ∧ pa a i = true ∧ pb b i = false := by
  obtain ⟨X, Y, hloc, hroot, hU, hV⟩ := h
  have main : ∀ k, k < P.nodes.length → X k a → Y k b → ∀ fuel, k < fuel →
      ∃ i, P.exec a b fuel k = some i ∧ pa a i = true ∧ pb b i = false := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
        intro hk hXk hYk fuel hfuel
        obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
        have hstep : P.step k a b = P.nodes[k].run a b := by
          simp only [DAGCommInterpProto.step, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hk, Option.getD_some]
        rcases LocalOK.run_spec _ (hloc k hk) a b hXk hYk with ⟨i, hi, hia, hib⟩ |
            ⟨j, hj, hjk, hXj, hYj⟩
        · refine ⟨i, ?_, hia, hib⟩
          simp only [DAGCommInterpProto.exec, hstep, hi]
        · obtain ⟨i, hi, hia, hib⟩ := ih j hjk (by omega) hXj hYj f (by omega)
          refine ⟨i, ?_, hia, hib⟩
          simp only [DAGCommInterpProto.exec, hstep, hj, hi]
  exact main P.root hroot (hU a ha) (hV b hb) (P.root + 1) (Nat.lt_succ_self _)

/-! ## Section 4: Compiling Protocols into Monotone Circuits -/

/-- Well-formedness of a monotone gate list: gate `i` references only gates `< i`. -/
def GatesWF (gs : List (MonoGate n)) : Prop :=
  ∀ (i : Nat) (hi : i < gs.length), gs[i].valid i = true

/-- Value of wire `w` under input `z` after evaluating gate list `gs`. -/
def wireVal (z : Assignment n) (gs : List (MonoGate n)) (w : MonoWire n) : Bool :=
  w.eval z (evalMonoGates z gs [])

/-- Appending one gate whose inputs are valid keeps a gate list well formed. -/
theorem gatesWF_snoc {gs : List (MonoGate n)} {g : MonoGate n} (h : GatesWF gs)
    (hg : g.valid gs.length = true) : GatesWF (gs ++ [g]) := by
  intro i hi
  rw [List.length_append, List.length_singleton] at hi
  rcases Nat.lt_or_ge i gs.length with hlt | hge
  · rw [List.getElem_append_left hlt]; exact h i hlt
  · have heq : i = gs.length := by omega
    subst heq
    simpa only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem_cons_zero] using hg

/-- Wire values are stable under extension of the gate list when the wire is valid. -/
theorem wireVal_append (z : Assignment n) (gs e : List (MonoGate n)) {w : MonoWire n}
    (hw : w.valid gs.length = true) : wireVal z (gs ++ e) w = wireVal z gs w :=
  MonoWire.eval_append z gs e hw

/-- Compile a local tree into gates appended to `gs`, using `ws` as the wires of the
previously compiled protocol nodes. Alice nodes become `OR` gates and Bob nodes `AND` gates. -/
def compileLocal (ws : List (MonoWire n)) :
    LocalTree α β n → List (MonoGate n) → List (MonoGate n) × MonoWire n
  | .leaf (.out i), gs => (gs, .var i)
  | .leaf (.const b), gs => (gs, .const b)
  | .leaf (.goto j), gs => (gs, ws.getD j (.const false))
  | .alice _ l r, gs =>
      let p1 := compileLocal ws l gs
      let p2 := compileLocal ws r p1.1
      (p2.1 ++ [.or p1.2 p2.2], .gate p2.1.length)
  | .bob _ l r, gs =>
      let p1 := compileLocal ws l gs
      let p2 := compileLocal ws r p1.1
      (p2.1 ++ [.and p1.2 p2.2], .gate p2.1.length)

/-- All node wires `ws` are valid for gate-count bound `m`. -/
def WiresValid (ws : List (MonoWire n)) (m : Nat) : Prop :=
  ∀ j, (ws.getD j (.const false)).valid m = true

private theorem wiresValid_mono {ws : List (MonoWire n)} {m m' : Nat} (h : WiresValid ws m)
    (hle : m ≤ m') : WiresValid ws m' := fun j => MonoWire.valid_mono hle (h j)

/-- Structural specification of `compileLocal`: it appends exactly `t.cost` well-formed gates and
returns a valid output wire. -/
theorem compileLocal_struct (ws : List (MonoWire n)) (t : LocalTree α β n) :
    ∀ gs : List (MonoGate n), WiresValid ws gs.length → GatesWF gs →
      (∃ extra, (compileLocal ws t gs).1 = gs ++ extra) ∧
      (compileLocal ws t gs).1.length = gs.length + t.cost ∧
      GatesWF (compileLocal ws t gs).1 ∧
      (compileLocal ws t gs).2.valid (compileLocal ws t gs).1.length = true := by
  have bin : ∀ (gs g1 g2 : List (MonoGate n)) (wL wR : MonoWire n) (mk : MonoWire n →
      MonoWire n → MonoGate n) (cl cr : Nat),
      (∀ l r, (mk l r).valid g2.length = (l.valid g2.length && r.valid g2.length)) →
      (∃ e1, g1 = gs ++ e1) → g1.length = gs.length + cl → GatesWF g1 →
      wL.valid g1.length = true →
      (∃ e2, g2 = g1 ++ e2) → g2.length = g1.length + cr → GatesWF g2 →
      wR.valid g2.length = true →
      (∃ extra, g2 ++ [mk wL wR] = gs ++ extra) ∧
      (g2 ++ [mk wL wR]).length = gs.length + (cl + cr + 1) ∧
      GatesWF (g2 ++ [mk wL wR]) ∧
      (MonoWire.gate g2.length : MonoWire n).valid (g2 ++ [mk wL wR]).length = true := by
    intro gs g1 g2 wL wR mk cl cr hmk ⟨e1, he1⟩ hl1 hwf1 hvL ⟨e2, he2⟩ hl2 hwf2 hvR
    refine ⟨⟨e1 ++ e2 ++ [mk wL wR], by rw [he2, he1]; simp only [List.append_assoc]⟩, ?_, ?_, ?_⟩
    · rw [List.length_append, List.length_singleton]; omega
    · refine gatesWF_snoc hwf2 ?_
      rw [hmk, Bool.and_eq_true]
      exact ⟨MonoWire.valid_mono (by omega) hvL, hvR⟩
    · simp only [MonoWire.valid, List.length_append, List.length_singleton]
      exact decide_eq_true (Nat.lt_succ_self _)
  induction t with
  | leaf l =>
      intro gs hws hwf
      cases l with
      | out i => exact ⟨⟨[], (List.append_nil gs).symm⟩, rfl, hwf, rfl⟩
      | const b => exact ⟨⟨[], (List.append_nil gs).symm⟩, rfl, hwf, rfl⟩
      | goto j => exact ⟨⟨[], (List.append_nil gs).symm⟩, rfl, hwf, hws j⟩
  | alice bit l r ihl ihr =>
      intro gs hws hwf
      obtain ⟨hx1, hl1, hwf1, hv1⟩ := ihl gs hws hwf
      obtain ⟨hx2, hl2, hwf2, hv2⟩ := ihr (compileLocal ws l gs).1
        (wiresValid_mono hws (by omega)) hwf1
      exact bin gs _ _ _ _ MonoGate.or l.cost r.cost (fun _ _ => rfl) hx1 hl1 hwf1 hv1 hx2 hl2
        hwf2 hv2
  | bob bit l r ihl ihr =>
      intro gs hws hwf
      obtain ⟨hx1, hl1, hwf1, hv1⟩ := ihl gs hws hwf
      obtain ⟨hx2, hl2, hwf2, hv2⟩ := ihr (compileLocal ws l gs).1
        (wiresValid_mono hws (by omega)) hwf1
      exact bin gs _ _ _ _ MonoGate.and l.cost r.cost (fun _ _ => rfl) hx1 hl1 hwf1 hv1 hx2 hl2
        hwf2 hv2

/-- Semantic invariant of the already compiled nodes `j < k`: on the feasible rectangle of node
`j`, the wire of node `j` is `1` on Alice's projections and `0` on Bob's projections. -/
def NodesSound (pa : α → Assignment n) (pb : β → Assignment n)
    (X : Nat → α → Prop) (Y : Nat → β → Prop) (k : Nat)
    (gs : List (MonoGate n)) (ws : List (MonoWire n)) : Prop :=
  ∀ j, j < k →
    (∀ a, X j a → wireVal (pa a) gs (ws.getD j (.const false)) = true) ∧
    (∀ b, Y j b → wireVal (pb b) gs (ws.getD j (.const false)) = false)

private theorem nodesSound_append {pa : α → Assignment n} {pb : β → Assignment n}
    {X : Nat → α → Prop} {Y : Nat → β → Prop} {k : Nat}
    {gs : List (MonoGate n)} {ws : List (MonoWire n)} (hws : WiresValid ws gs.length)
    (h : NodesSound pa pb X Y k gs ws) (e : List (MonoGate n)) :
    NodesSound pa pb X Y k (gs ++ e) ws := by
  intro j hj
  have h1 := fun z => wireVal_append z gs e (hws j)
  simp only [h1]
  exact h j hj

/-- Semantic specification of `compileLocal`: on a locally correct tree, the output wire is `1`
on Alice's side of the sub-rectangle and `0` on Bob's side. -/
theorem compileLocal_sem (pa : α → Assignment n) (pb : β → Assignment n)
    (X : Nat → α → Prop) (Y : Nat → β → Prop) (k : Nat) (ws : List (MonoWire n))
    (t : LocalTree α β n) :
    ∀ (gs : List (MonoGate n)) (Xs : α → Prop) (Ys : β → Prop),
      WiresValid ws gs.length → GatesWF gs → NodesSound pa pb X Y k gs ws →
      LocalOK pa pb X Y k t Xs Ys →
      (∀ a, Xs a → wireVal (pa a) (compileLocal ws t gs).1 (compileLocal ws t gs).2 = true) ∧
      (∀ b, Ys b → wireVal (pb b) (compileLocal ws t gs).1 (compileLocal ws t gs).2 = false) := by
  induction t with
  | leaf l =>
      intro gs Xs Ys _ _ hsound hok
      cases l with
      | out i =>
          exact ⟨fun a ha => hok.1 a ha, fun b hb => hok.2 b hb⟩
      | const c =>
          cases c with
          | true => exact ⟨fun _ _ => rfl, fun b hb => absurd hb (hok b)⟩
          | false => exact ⟨fun a ha => absurd ha (hok a), fun _ _ => rfl⟩
      | goto j =>
          obtain ⟨hjk, hX, hY⟩ := hok
          exact ⟨fun a ha => (hsound j hjk).1 a (hX a ha),
            fun b hb => (hsound j hjk).2 b (hY b hb)⟩
  | alice bit l r ihl ihr =>
      intro gs Xs Ys hws hwf hsound hok
      obtain ⟨⟨e1, he1⟩, hl1, hwf1, hv1⟩ := compileLocal_struct ws l gs hws hwf
      have hws1 : WiresValid ws (compileLocal ws l gs).1.length := wiresValid_mono hws (by omega)
      obtain ⟨⟨e2, he2⟩, _, _, hv2⟩ := compileLocal_struct ws r _ hws1 hwf1
      have hsound1 : NodesSound pa pb X Y k (compileLocal ws l gs).1 ws := by
        rw [he1]; exact nodesSound_append hws hsound e1
      have hL := ihl gs _ Ys hws hwf hsound hok.1
      have hR := ihr _ _ Ys hws1 hwf1 hsound1 hok.2
      have hval : ∀ z, wireVal z (compileLocal ws (.alice bit l r) gs).1
          (compileLocal ws (.alice bit l r) gs).2 =
          (wireVal z (compileLocal ws l gs).1 (compileLocal ws l gs).2 ||
            wireVal z (compileLocal ws r (compileLocal ws l gs).1).1
              (compileLocal ws r (compileLocal ws l gs).1).2) := by
        intro z
        simp only [compileLocal, wireVal, MonoWire.eval]
        rw [evalMonoGates_snoc_getD]
        simp only [MonoGate.eval]
        congr 1
        rw [he2]; exact MonoWire.eval_append z _ e2 hv1
      refine ⟨fun a ha => ?_, fun b hb => ?_⟩
      · rw [hval]
        cases hbit : bit a with
        | false => rw [hL.1 a ⟨ha, hbit⟩, Bool.true_or]
        | true => rw [hR.1 a ⟨ha, hbit⟩, Bool.or_true]
      · rw [hval, hL.2 b hb, hR.2 b hb]; rfl
  | bob bit l r ihl ihr =>
      intro gs Xs Ys hws hwf hsound hok
      obtain ⟨⟨e1, he1⟩, hl1, hwf1, hv1⟩ := compileLocal_struct ws l gs hws hwf
      have hws1 : WiresValid ws (compileLocal ws l gs).1.length := wiresValid_mono hws (by omega)
      obtain ⟨⟨e2, he2⟩, _, _, hv2⟩ := compileLocal_struct ws r _ hws1 hwf1
      have hsound1 : NodesSound pa pb X Y k (compileLocal ws l gs).1 ws := by
        rw [he1]; exact nodesSound_append hws hsound e1
      have hL := ihl gs Xs _ hws hwf hsound hok.1
      have hR := ihr _ Xs _ hws1 hwf1 hsound1 hok.2
      have hval : ∀ z, wireVal z (compileLocal ws (.bob bit l r) gs).1
          (compileLocal ws (.bob bit l r) gs).2 =
          (wireVal z (compileLocal ws l gs).1 (compileLocal ws l gs).2 &&
            wireVal z (compileLocal ws r (compileLocal ws l gs).1).1
              (compileLocal ws r (compileLocal ws l gs).1).2) := by
        intro z
        simp only [compileLocal, wireVal, MonoWire.eval]
        rw [evalMonoGates_snoc_getD]
        simp only [MonoGate.eval]
        congr 1
        rw [he2]; exact MonoWire.eval_append z _ e2 hv1
      refine ⟨fun a ha => ?_, fun b hb => ?_⟩
      · rw [hval, hL.1 a ha, hR.1 a ha]; rfl
      · rw [hval]
        cases hbit : bit b with
        | false => rw [hL.2 b ⟨hb, hbit⟩, Bool.false_and]
        | true => rw [hR.2 b ⟨hb, hbit⟩, Bool.and_false]

/-- Compile one protocol node: append its gates and record its output wire. -/
def compileNode (st : List (MonoGate n) × List (MonoWire n)) (t : LocalTree α β n) :
    List (MonoGate n) × List (MonoWire n) :=
  ((compileLocal st.2 t st.1).1, st.2 ++ [(compileLocal st.2 t st.1).2])

/-- Compiled gate list and node wires of a DAG protocol. -/
def DAGCommInterpProto.compiled (P : DAGCommInterpProto α β n) :
    List (MonoGate n) × List (MonoWire n) :=
  P.nodes.foldl compileNode ([], [])

/-- **Krajíček's circuit extraction.** The negation-free circuit obtained from a DAG protocol. -/
def DAGCommInterpProto.toMonotoneCircuit (P : DAGCommInterpProto α β n) : MonotoneCircuit n :=
  { gates := P.compiled.1
    output := P.compiled.2.getD P.root (.const false) }

private theorem getD_append_lt {γ : Type} (l l' : List γ) (d : γ) {j : Nat} (hj : j < l.length) :
    (l ++ l').getD j d = l.getD j d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

private theorem getD_append_eq {γ : Type} (l : List γ) (x d : γ) :
    (l ++ [x]).getD l.length d = x := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

private theorem getD_append_eq_of_length {γ : Type} (l : List γ) (x d : γ) {j : Nat}
    (hj : l.length = j) : (l ++ [x]).getD j d = x := by
  subst hj; exact getD_append_eq l x d

private theorem getD_append_gt {γ : Type} (l : List γ) (x d : γ) {j : Nat}
    (hj : l.length < j) : (l ++ [x]).getD j d = d := by
  have hlen : (l ++ [x]).length ≤ j := by rw [List.length_append, List.length_singleton]; omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen, Option.getD_none]

/-- Fold invariant after compiling the first `m` nodes. -/
private def FoldInv (pa : α → Assignment n) (pb : β → Assignment n)
    (X : Nat → α → Prop) (Y : Nat → β → Prop) (nodes : List (LocalTree α β n)) (m : Nat)
    (st : List (MonoGate n) × List (MonoWire n)) : Prop :=
  st.2.length = m ∧ st.1.length = ((nodes.take m).map LocalTree.cost).sum ∧ GatesWF st.1 ∧
    WiresValid st.2 st.1.length ∧ NodesSound pa pb X Y m st.1 st.2

private theorem foldInv_step (pa : α → Assignment n) (pb : β → Assignment n)
    (X : Nat → α → Prop) (Y : Nat → β → Prop) (nodes : List (LocalTree α β n)) (m : Nat)
    (hm : m < nodes.length) (st : List (MonoGate n) × List (MonoWire n))
    (hinv : FoldInv pa pb X Y nodes m st)
    (hok : LocalOK pa pb X Y m nodes[m] (X m) (Y m)) :
    FoldInv pa pb X Y nodes (m + 1) (compileNode st nodes[m]) := by
  obtain ⟨hlen, hsz, hwf, hws, hsound⟩ := hinv
  obtain ⟨⟨e, he⟩, hl, hwf', hv⟩ := compileLocal_struct st.2 nodes[m] st.1 hws hwf
  have hsem := compileLocal_sem pa pb X Y m st.2 nodes[m] st.1 (X m) (Y m) hws hwf hsound hok
  refine ⟨?_, ?_, hwf', ?_, ?_⟩
  · simp only [compileNode, List.length_append, List.length_singleton, hlen]
  · simp only [compileNode]
    rw [hl, hsz, List.take_succ_eq_append_getElem hm, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  · intro j
    simp only [compileNode]
    rcases Nat.lt_trichotomy j st.2.length with hj | hj | hj
    · rw [getD_append_lt _ _ _ hj]
      exact MonoWire.valid_mono (by omega) (hws j)
    · subst hj; rw [getD_append_eq]; exact hv
    · rw [getD_append_gt _ _ _ hj]; rfl
  · intro j hj
    simp only [compileNode]
    rcases Nat.lt_or_ge j m with hjm | hjm
    · rw [getD_append_lt _ _ _ (by omega), he]
      have h1 := fun z => wireVal_append z st.1 e (hws j)
      simp only [h1]
      exact hsound j hjm
    · obtain rfl : j = m := by omega
      rw [getD_append_eq_of_length _ _ _ hlen]
      exact hsem

private theorem foldInv_take (pa : α → Assignment n) (pb : β → Assignment n)
    (X : Nat → α → Prop) (Y : Nat → β → Prop) (nodes : List (LocalTree α β n))
    (hloc : ∀ (k : Nat) (hk : k < nodes.length), LocalOK pa pb X Y k nodes[k] (X k) (Y k)) :
    ∀ m, m ≤ nodes.length →
      FoldInv pa pb X Y nodes m ((nodes.take m).foldl compileNode ([], [])) := by
  intro m
  induction m with
  | zero =>
      intro _
      refine ⟨rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero _), fun _ => rfl,
        fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ m ih =>
      intro hm
      have hm' : m < nodes.length := by omega
      rw [List.take_succ_eq_append_getElem hm', List.foldl_append, List.foldl_cons,
        List.foldl_nil]
      exact foldInv_step pa pb X Y nodes m hm' _ (ih (by omega)) (hloc m hm')

/-- **Krajíček (1997), Theorem 3.1 (monotone case).** A DAG protocol certified to solve the
monotone Karchmer–Wigderson game on `U × V` compiles into a well-formed negation-free circuit
with exactly `P.totalCost` gates (hence at most `P.size * 2 ^ c` gates for `c`-bit protocols)
that outputs `1` on `pa a` for every `U a` and `0` on `pb b` for every `V b`. -/
theorem dagCommProto_to_monotoneCircuit {P : DAGCommInterpProto α β n}
    {pa : α → Assignment n} {pb : β → Assignment n} {U : α → Prop} {V : β → Prop}
    (h : P.SolvesMonoKW pa pb U V) :
    P.toMonotoneCircuit.WellFormed ∧ P.toMonotoneCircuit.size = P.totalCost ∧
    (∀ a, U a → P.toMonotoneCircuit.eval (pa a) = true) ∧
    (∀ b, V b → P.toMonotoneCircuit.eval (pb b) = false) := by
  obtain ⟨X, Y, hloc, hroot, hU, hV⟩ := h
  have hinv := foldInv_take pa pb X Y P.nodes hloc P.nodes.length (Nat.le_refl _)
  obtain ⟨hlen, hsz, hwf, hws, hsound⟩ := hinv
  rw [List.take_of_length_le (Nat.le_refl _)] at hsz hlen hwf hws hsound
  refine ⟨⟨hws P.root, hwf⟩, hsz, fun a ha => ?_, fun b hb => ?_⟩
  · exact (hsound P.root (by rw [← hlen] at hroot; exact hlen ▸ hroot)).1 a (hU a ha)
  · exact (hsound P.root (by rw [← hlen] at hroot; exact hlen ▸ hroot)).2 b (hV b hb)

/-- Size form of Theorem 3.1: a certified `c`-bit protocol with `S` nodes yields a separating
monotone circuit with at most `S * 2 ^ c` gates. -/
theorem dagCommProto_monotoneCircuit_size_le {P : DAGCommInterpProto α β n}
    {pa : α → Assignment n} {pb : β → Assignment n} {U : α → Prop} {V : β → Prop}
    (h : P.SolvesMonoKW pa pb U V) {c : Nat} (hc : P.MaxBits c) :
    P.toMonotoneCircuit.size ≤ P.size * 2 ^ c := by
  rw [(dagCommProto_to_monotoneCircuit h).2.1]
  exact P.totalCost_le hc

/-! ## Section 5: Tree-Like Protocols and Monotone Formulas -/

/-- Tree-like communication protocol: a single local tree whose leaves never jump. -/
abbrev TreeCommInterpProto (α β : Type) (n : Nat) := LocalTree α β n

/-- Certified solution of the monotone Karchmer–Wigderson game by a tree protocol: local
correctness with no jump targets available (`k = 0`). -/
def TreeCommInterpProto.SolvesMonoKW (t : TreeCommInterpProto α β n)
    (pa : α → Assignment n) (pb : β → Assignment n) (U : α → Prop) (V : β → Prop) : Prop :=
  LocalOK pa pb (fun _ _ => False) (fun _ _ => False) 0 t U V

/-- Monotone formula read off a tree protocol: Alice nodes become `OR`, Bob nodes `AND`. -/
def LocalTree.toMonoFormula : LocalTree α β n → MonoFormula n
  | .leaf (.out i) => .var i
  | .leaf (.const b) => .const b
  | .leaf (.goto _) => .const false
  | .alice _ l r => .or l.toMonoFormula r.toMonoFormula
  | .bob _ l r => .and l.toMonoFormula r.toMonoFormula

/-- The formula of a tree protocol has the protocol's communication depth. -/
theorem LocalTree.toMonoFormula_depth (t : LocalTree α β n) :
    t.toMonoFormula.depth = t.depth := by
  induction t with
  | leaf l => cases l <;> rfl
  | alice _ l r ihl ihr =>
      simp only [LocalTree.toMonoFormula, MonoFormula.depth, LocalTree.depth, ihl, ihr]
  | bob _ l r ihl ihr =>
      simp only [LocalTree.toMonoFormula, MonoFormula.depth, LocalTree.depth, ihl, ihr]

/-- Semantic correctness of `toMonoFormula` on any sub-rectangle where the tree is locally
correct without jumps. -/
theorem LocalTree.toMonoFormula_sem {pa : α → Assignment n} {pb : β → Assignment n}
    {X : Nat → α → Prop} {Y : Nat → β → Prop} (t : LocalTree α β n) :
    ∀ {Xs : α → Prop} {Ys : β → Prop}, LocalOK pa pb X Y 0 t Xs Ys →
      (∀ a, Xs a → t.toMonoFormula.eval (pa a) = true) ∧
      (∀ b, Ys b → t.toMonoFormula.eval (pb b) = false) := by
  induction t with
  | leaf l =>
      intro Xs Ys h
      cases l with
      | out i => exact ⟨fun a ha => h.1 a ha, fun b hb => h.2 b hb⟩
      | const c =>
          cases c with
          | true => exact ⟨fun _ _ => rfl, fun b hb => absurd hb (h b)⟩
          | false => exact ⟨fun a ha => absurd ha (h a), fun _ _ => rfl⟩
      | goto j => exact absurd h.1 (Nat.not_lt_zero j)
  | alice bit l r ihl ihr =>
      intro Xs Ys h
      have hL := ihl h.1
      have hR := ihr h.2
      refine ⟨fun a ha => ?_, fun b hb => ?_⟩
      · simp only [LocalTree.toMonoFormula, MonoFormula.eval]
        cases hbit : bit a with
        | false => rw [hL.1 a ⟨ha, hbit⟩, Bool.true_or]
        | true => rw [hR.1 a ⟨ha, hbit⟩, Bool.or_true]
      · simp only [LocalTree.toMonoFormula, MonoFormula.eval, hL.2 b hb, hR.2 b hb]; rfl
  | bob bit l r ihl ihr =>
      intro Xs Ys h
      have hL := ihl h.1
      have hR := ihr h.2
      refine ⟨fun a ha => ?_, fun b hb => ?_⟩
      · simp only [LocalTree.toMonoFormula, MonoFormula.eval, hL.1 a ha, hR.1 a ha]; rfl
      · simp only [LocalTree.toMonoFormula, MonoFormula.eval]
        cases hbit : bit b with
        | false => rw [hL.2 b ⟨hb, hbit⟩, Bool.false_and]
        | true => rw [hR.2 b ⟨hb, hbit⟩, Bool.and_false]

/-- **Tree-like case of Theorem 3.1.** A certified tree protocol yields a monotone formula of
the same depth that is `1` on Alice's projected inputs and `0` on Bob's. Its number of leaves
is `t.leafCount ≤ 2 ^ t.depth`. -/
theorem treeCommProto_to_monoFormula {t : TreeCommInterpProto α β n}
    {pa : α → Assignment n} {pb : β → Assignment n} {U : α → Prop} {V : β → Prop}
    (h : t.SolvesMonoKW pa pb U V) :
    t.toMonoFormula.depth = t.depth ∧ t.leafCount ≤ 2 ^ t.depth ∧
    (∀ a, U a → t.toMonoFormula.eval (pa a) = true) ∧
    (∀ b, V b → t.toMonoFormula.eval (pb b) = false) :=
  ⟨t.toMonoFormula_depth, t.leafCount_le, (t.toMonoFormula_sem h).1, (t.toMonoFormula_sem h).2⟩

/-- Local correctness without jumps does not depend on the (unused) feasible rectangles. -/
theorem LocalOK.of_noJump {pa : α → Assignment n} {pb : β → Assignment n}
    {X X' : Nat → α → Prop} {Y Y' : Nat → β → Prop} (k : Nat) (t : LocalTree α β n) :
    ∀ {Xs : α → Prop} {Ys : β → Prop}, LocalOK pa pb X Y 0 t Xs Ys →
      LocalOK pa pb X' Y' k t Xs Ys := by
  induction t with
  | leaf l =>
      intro Xs Ys h
      cases l with
      | out i => exact h
      | const c => cases c <;> exact h
      | goto j => exact absurd h.1 (Nat.not_lt_zero j)
  | alice _ l r ihl ihr => intro Xs Ys h; exact ⟨ihl h.1, ihr h.2⟩
  | bob _ l r ihl ihr => intro Xs Ys h; exact ⟨ihl h.1, ihr h.2⟩

/-- A tree protocol is a one-node DAG protocol. -/
def TreeCommInterpProto.toDAG (t : TreeCommInterpProto α β n) : DAGCommInterpProto α β n :=
  { nodes := [t], root := 0 }

/-- Tree protocols embed into DAG protocols, preserving certification and cost. -/
theorem TreeCommInterpProto.toDAG_solves {t : TreeCommInterpProto α β n}
    {pa : α → Assignment n} {pb : β → Assignment n} {U : α → Prop} {V : β → Prop}
    (h : t.SolvesMonoKW pa pb U V) :
    t.toDAG.SolvesMonoKW pa pb U V ∧ t.toDAG.totalCost = t.cost ∧ t.toDAG.size = 1 := by
  refine ⟨⟨fun _ => U, fun _ => V, fun k hk => ?_, Nat.zero_lt_one, fun _ h => h, fun _ h => h⟩,
    by simp only [TreeCommInterpProto.toDAG, DAGCommInterpProto.totalCost, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero], rfl⟩
  have hk0 : k = 0 := by
    simp only [TreeCommInterpProto.toDAG, List.length_cons, List.length_nil] at hk; omega
  subst hk0
  exact LocalOK.of_noJump 0 t h

/-! ## Section 6: The Non-Monotone Game via Doubled Literals -/

/-- Doubled literal encoding: coordinate `i < n` reads `u i`, coordinate `n + i` reads `!u i`.
A coordinate `j` with `litEnc u j = true` and `litEnc v j = false` is exactly a coordinate where
`u` and `v` differ, together with the direction of the difference. -/
def litEnc (u : Assignment n) : Assignment (n + n) := fun j =>
  if h : j.val < n then u ⟨j.val, h⟩ else !u ⟨j.val - n, by omega⟩

/-- Underlying coordinate of a doubled literal index. -/
def litVar (j : Fin (n + n)) : Fin n :=
  if h : j.val < n then ⟨j.val, h⟩ else ⟨j.val - n, by omega⟩

/-- A correct answer of the monotone game on doubled literals is a coordinate where the two
underlying assignments differ: the non-monotone Karchmer–Wigderson answer. -/
theorem litEnc_answer_differs (u v : Assignment n) (j : Fin (n + n))
    (hu : litEnc u j = true) (hv : litEnc v j = false) : u (litVar j) ≠ v (litVar j) := by
  unfold litEnc at hu hv
  unfold litVar
  split <;> rename_i h <;> simp only [h, ↓reduceDIte] at hu hv
  · rw [hu, hv]; exact Bool.noConfusion
  · rw [Bool.not_eq_true'] at hu
    rw [Bool.not_eq_false'] at hv
    rw [hu, hv]; exact Bool.noConfusion

/-- Translate a monotone wire over doubled literals into a De Morgan wire over `n` inputs. -/
def monoWireToLit : MonoWire (n + n) → InterpWire n
  | .const b => .const b
  | .var j => if h : j.val < n then .lit ⟨j.val, h⟩ true else .lit ⟨j.val - n, by omega⟩ false
  | .gate i => .gate i

/-- Translate a monotone gate over doubled literals into a De Morgan gate over `n` inputs. -/
def monoGateToLit : MonoGate (n + n) → InterpGate n
  | .and l r => .and (monoWireToLit l) (monoWireToLit r)
  | .or l r => .or (monoWireToLit l) (monoWireToLit r)

/-- De Morgan circuit (negations only at inputs) obtained by reading doubled literals. -/
def toLitCircuit (C : MonotoneCircuit (n + n)) : InterpCircuit n :=
  { gates := C.gates.map monoGateToLit, output := monoWireToLit C.output }

/-- Wire translation commutes with evaluation on the doubled encoding. -/
theorem monoWireToLit_eval (u : Assignment n) (vals : List Bool) (w : MonoWire (n + n)) :
    (monoWireToLit w).eval u vals = w.eval (litEnc u) vals := by
  cases w with
  | const b => rfl
  | gate i => rfl
  | var j =>
      simp only [monoWireToLit, MonoWire.eval, litEnc]
      split
      · simp only [InterpWire.eval, beq_true]
      · simp only [InterpWire.eval, beq_false]

/-- Gate-list translation commutes with sequential evaluation. -/
theorem evalInterpGates_toLit (u : Assignment n) (gs : List (MonoGate (n + n))) :
    ∀ acc : List Bool,
      evalInterpGates u (gs.map monoGateToLit) acc = evalMonoGates (litEnc u) gs acc := by
  induction gs with
  | nil => intro acc; rfl
  | cons g gs ih =>
      intro acc
      simp only [List.map_cons, evalInterpGates, evalMonoGates, List.foldl_cons] at ih ⊢
      have hg : (monoGateToLit g).eval u acc = g.eval (litEnc u) acc := by
        cases g <;> simp only [monoGateToLit, InterpGate.eval, MonoGate.eval,
          monoWireToLit_eval]
      rw [hg]
      exact ih _

/-- The De Morgan circuit computes the monotone circuit composed with `litEnc`. -/
theorem toLitCircuit_eval (C : MonotoneCircuit (n + n)) (u : Assignment n) :
    (toLitCircuit C).eval u = C.eval (litEnc u) := by
  simp only [toLitCircuit, InterpCircuit.eval, MonotoneCircuit.eval,
    evalInterpGates_toLit, monoWireToLit_eval]

private theorem monoWireToLit_valid (m : Nat) (w : MonoWire (n + n)) :
    (monoWireToLit w).valid m = w.valid m := by
  cases w with
  | const b => rfl
  | gate i => rfl
  | var j => simp only [monoWireToLit]; split <;> rfl

/-- The doubled-literal translation preserves size and well-formedness. -/
theorem toLitCircuit_wf (C : MonotoneCircuit (n + n)) (h : C.WellFormed) :
    (toLitCircuit C).WellFormed ∧ (toLitCircuit C).size = C.size := by
  refine ⟨⟨?_, fun i hi => ?_⟩, by simp only [toLitCircuit, InterpCircuit.size,
    MonotoneCircuit.size, List.length_map]⟩
  · simp only [toLitCircuit, List.length_map, monoWireToLit_valid]
    exact h.1
  · simp only [toLitCircuit, List.getElem_map]
    have hi' : i < C.gates.length := by simpa [toLitCircuit] using hi
    have hv := h.2 i hi'
    revert hv
    cases C.gates[i] <;> simp only [monoGateToLit, InterpGate.valid, MonoGate.valid,
      monoWireToLit_valid, imp_self]

/-- **Krajíček (1997), Theorem 3.1 (general case).** A DAG protocol certified for the monotone
game on doubled literals, i.e. for the game "find `i` with `pa a i ≠ pb b i`", compiles into a
well-formed De Morgan circuit with `P.totalCost` gates that is `1` on Alice's projections and
`0` on Bob's. -/
theorem dagCommProto_to_interpCircuit {P : DAGCommInterpProto α β (n + n)}
    {pa : α → Assignment n} {pb : β → Assignment n} {U : α → Prop} {V : β → Prop}
    (h : P.SolvesMonoKW (fun a => litEnc (pa a)) (fun b => litEnc (pb b)) U V) :
    (toLitCircuit P.toMonotoneCircuit).WellFormed ∧
    (toLitCircuit P.toMonotoneCircuit).size = P.totalCost ∧
    (∀ a, U a → (toLitCircuit P.toMonotoneCircuit).eval (pa a) = true) ∧
    (∀ b, V b → (toLitCircuit P.toMonotoneCircuit).eval (pb b) = false) := by
  obtain ⟨hwf, hsz, hU, hV⟩ := dagCommProto_to_monotoneCircuit h
  obtain ⟨hwf', hsz'⟩ := toLitCircuit_wf P.toMonotoneCircuit hwf
  refine ⟨hwf', hsz'.trans hsz, fun a ha => ?_, fun b hb => ?_⟩
  · rw [toLitCircuit_eval]; exact hU a ha
  · rw [toLitCircuit_eval]; exact hV b hb

/-! ## Section 7: The Interpolation Game of a Split CNF -/

/-- Alice's input in the interpolation game: a private assignment `x` and a shared `z`. -/
abbrev AliceInput (nA nZ : Nat) := Assignment nA × Assignment nZ

/-- Bob's input in the interpolation game: a private assignment `y` and a shared `z`. -/
abbrev BobInput (nB nZ : Nat) := Assignment nB × Assignment nZ

/-- Alice's admissible inputs: `(x, z)` satisfies the `A`-part. -/
def InterpGameU {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) (a : AliceInput nA nZ) : Prop :=
  S.evalA a.1 a.2 = true

/-- Bob's admissible inputs: `(y, z)` satisfies the `B`-part. -/
def InterpGameV {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) (b : BobInput nB nZ) : Prop :=
  S.evalB b.1 b.2 = true

/-- Monotone interpolation game `InterpGame A B`: a DAG protocol solving it outputs `i` with
`z_A i = true` and `z_B i = false`. -/
def SolvesMonoInterpGame {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (P : DAGCommInterpProto (AliceInput nA nZ) (BobInput nB nZ) nZ) : Prop :=
  P.SolvesMonoKW Prod.snd Prod.snd (InterpGameU S) (InterpGameV S)

/-- General interpolation game on doubled literals: the answer is a coordinate where Alice's and
Bob's shared assignments differ. -/
def SolvesInterpGame {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (P : DAGCommInterpProto (AliceInput nA nZ) (BobInput nB nZ) (nZ + nZ)) : Prop :=
  P.SolvesMonoKW (fun a => litEnc a.2) (fun b => litEnc b.2) (InterpGameU S) (InterpGameV S)

/-- **Monotone communication interpolation.** A protocol for the monotone game of `S` yields a
negation-free interpolant with `P.totalCost` gates. -/
theorem krajicek_monotone_interpolation {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (P : DAGCommInterpProto (AliceInput nA nZ) (BobInput nB nZ) nZ)
    (h : SolvesMonoInterpGame S P) :
    P.toMonotoneCircuit.WellFormed ∧ P.toMonotoneCircuit.size = P.totalCost ∧
    (∀ z, (∃ x, S.evalA x z = true) → P.toMonotoneCircuit.eval z = true) ∧
    (∀ z, (∃ y, S.evalB y z = true) → P.toMonotoneCircuit.eval z = false) := by
  obtain ⟨hwf, hsz, hU, hV⟩ := dagCommProto_to_monotoneCircuit h
  exact ⟨hwf, hsz, fun z ⟨x, hx⟩ => hU (x, z) hx, fun z ⟨y, hy⟩ => hV (y, z) hy⟩

/-- **General communication interpolation.** A protocol for the general game of `S` yields a
De Morgan interpolant with `P.totalCost` gates. -/
theorem krajicek_general_interpolation {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (P : DAGCommInterpProto (AliceInput nA nZ) (BobInput nB nZ) (nZ + nZ))
    (h : SolvesInterpGame S P) :
    (toLitCircuit P.toMonotoneCircuit).WellFormed ∧
    (toLitCircuit P.toMonotoneCircuit).size = P.totalCost ∧
    (∀ z, (∃ x, S.evalA x z = true) → (toLitCircuit P.toMonotoneCircuit).eval z = true) ∧
    (∀ z, (∃ y, S.evalB y z = true) → (toLitCircuit P.toMonotoneCircuit).eval z = false) := by
  obtain ⟨hwf, hsz, hU, hV⟩ := dagCommProto_to_interpCircuit (pa := Prod.snd) (pb := Prod.snd) h
  exact ⟨hwf, hsz, fun z ⟨x, hx⟩ => hU (x, z) hx, fun z ⟨y, hy⟩ => hV (y, z) hy⟩

/-- **Monotone formula interpolation from tree protocols.** -/
theorem krajicek_tree_monotone_interpolation {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (t : TreeCommInterpProto (AliceInput nA nZ) (BobInput nB nZ) nZ)
    (h : t.SolvesMonoKW Prod.snd Prod.snd (InterpGameU S) (InterpGameV S)) :
    t.toMonoFormula.depth = t.depth ∧
    (∀ z, (∃ x, S.evalA x z = true) → t.toMonoFormula.eval z = true) ∧
    (∀ z, (∃ y, S.evalB y z = true) → t.toMonoFormula.eval z = false) := by
  obtain ⟨hd, _, hU, hV⟩ := treeCommProto_to_monoFormula h
  exact ⟨hd, fun z ⟨x, hx⟩ => hU (x, z) hx, fun z ⟨y, hy⟩ => hV (y, z) hy⟩

end PNP.KrajicekCommInterpolationCore
