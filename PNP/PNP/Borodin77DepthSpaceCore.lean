/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-!
# Borodin (1977) Depth-to-Space Core: Circuits, Space Machines, and DFS Simulation

Formalizes the foundational models and Theorem 1 of Allan Borodin, *On Relating Time and Space to
Size and Depth*, *SIAM Journal on Computing* 6(4):733–744, 1977 (`doi:10.1137/0206054`):

1. **Fan-In-2 Boolean DAG Circuits (`BorGate`, `BorCircuit`):**
   - Straight-line De Morgan circuits (`const`, `var`, `not`, `and`, `or`) over `n` Boolean inputs
     with topological well-formedness (`BorCircuit.WellFormed`), exact wire evaluation
     (`BorCircuit.evalWire`, `BorCircuit.eval`), positive syntactic size (`BorCircuit.size`), and
     syntactic wire depth (`BorCircuit.depthWire`, `BorCircuit.depth`).
   - Incremental circuit builder (`BorBuilder`) with prefix-preservation lemmas (`IsPrefix`) used
     for modular circuit construction.

2. **Space-Bounded Deterministic and Nondeterministic Configuration Machines (`SpaceMachine`,
   `NSpaceMachine`):**
   - Finite configuration-graph models over `n` Boolean inputs where every transition inspects at
     most one input coordinate (`DetTransition`, `InputGuard`), bounded by `numConfigs ≤ 2 ^ space`.
   - Canonical embedding `SpaceMachine.toNSpaceMachine` proving `DSPACE(S) ⊆ NSPACE(S)`.

3. **Borodin's Theorem 1 (`DEPTH(D) ⊆ DSPACE(O(D))`):**
   - Explicit deterministic depth-first recursive stack evaluator (`DFSFrame`, `DFSMode`,
     `DFSState`, `dfsStep`) using `2` bits per stack frame (`4` frame tags) and `3` control modes.
   - Proves exact soundness (`dfsStep_eval_wire`, `evalCircuitStack_sound`), the strict stack-depth
     invariant (`stack.length ≤ C.depth`, i.e. at most `2 * C.depth` stack bits throughout the
     entire run), and injective state encoding into `Fin (2 ^ (2 * C.depth + 3))`.
   - Packages the evaluator as a concrete `SpaceMachine n` (`dfsSpaceMachine`) with
     `space = 2 * C.depth + 3` (`borodin77_depth_subseteq_dspace`), plus explicit worktape
     accounting `2 * C.depth + Nat.clog 2 (C.size + 1) + 3` for DAG-address scratch.
-/

namespace PNP.Borodin77DepthSpaceCore

/-! ## Section 1: Fan-In-2 Boolean DAG Circuits -/

/-- A single gate in a fan-in-2 De Morgan Boolean DAG circuit over `n` input variables. -/
inductive BorGate (n : Nat) : Type where
  | const (b : Bool)
  | var (i : Fin n)
  | not (u : Nat)
  | and (u v : Nat)
  | or (u v : Nat)
  deriving DecidableEq, Repr

/-- Topological well-formedness of a gate at wire index `idx`: every fan-in wire is `< idx`. -/
def BorGate.WellFormed {n : Nat} (idx : Nat) : BorGate n → Prop
  | .const _ => True
  | .var _ => True
  | .not u => u < idx
  | .and u v => u < idx ∧ v < idx
  | .or u v => u < idx ∧ v < idx

/-- Evaluate one `BorGate` given input `x` and previously computed wire values `vals`. -/
def evalBorGate {n : Nat} (x : Fin n → Bool) (vals : List Bool) : BorGate n → Bool
  | .const b => b
  | .var i => x i
  | .not u => !(vals.getD u false)
  | .and u v => vals.getD u false && vals.getD v false
  | .or u v => vals.getD u false || vals.getD v false

/-- Accumulate wire values across a list of `BorGate`s. -/
def evalBorGates {n : Nat} (x : Fin n → Bool) (vals : List Bool) :
    List (BorGate n) → List Bool
  | [] => vals
  | g :: gs => evalBorGates x (vals ++ [evalBorGate x vals g]) gs

/-- Syntactic depth of one `BorGate` (`const` and `var` have depth `0`). -/
def evalBorGateDepth {n : Nat} (ds : List Nat) : BorGate n → Nat
  | .const _ => 0
  | .var _ => 0
  | .not u => ds.getD u 0 + 1
  | .and u v => max (ds.getD u 0) (ds.getD v 0) + 1
  | .or u v => max (ds.getD u 0) (ds.getD v 0) + 1

/-- Accumulate syntactic wire depths across a list of `BorGate`s. -/
def evalBorGateDepths {n : Nat} (ds : List Nat) : List (BorGate n) → List Nat
  | [] => ds
  | g :: gs => evalBorGateDepths (ds ++ [evalBorGateDepth ds g]) gs

/-- Fan-in-2 De Morgan Boolean DAG circuit over `n` Boolean inputs. -/
structure BorCircuit (n : Nat) : Type where
  gates : List (BorGate n)
  out : Nat

/-- Topological well-formedness of a gate list: every gate `i` references wires `< i`. -/
def GatesWellFormed {n : Nat} (gs : List (BorGate n)) : Prop :=
  ∀ (i : Nat) (hi : i < gs.length), (gs[i]'hi).WellFormed i

/-- Topological well-formedness of a `BorCircuit`: the output wire is in bounds and all gates are
acyclic in topological order. -/
def BorCircuit.WellFormed {n : Nat} (C : BorCircuit n) : Prop :=
  C.out < C.gates.length ∧ GatesWellFormed C.gates

/-- Positive syntactic size `gates.length + 1` of a `BorCircuit`. -/
def BorCircuit.size {n : Nat} (C : BorCircuit n) : Nat :=
  C.gates.length + 1

/-- Boolean value of wire `w` in a gate list `gs` on input `x`. -/
def evalWire {n : Nat} (gs : List (BorGate n)) (x : Fin n → Bool) (w : Nat) : Bool :=
  (evalBorGates x [] gs).getD w false

/-- Syntactic depth of wire `w` in a gate list `gs`. -/
def depthWire {n : Nat} (gs : List (BorGate n)) (w : Nat) : Nat :=
  (evalBorGateDepths [] gs).getD w 0

/-- Boolean value of wire `w` in circuit `C` on input `x`. -/
def BorCircuit.evalWire {n : Nat} (C : BorCircuit n) (x : Fin n → Bool) (w : Nat) : Bool :=
  PNP.Borodin77DepthSpaceCore.evalWire C.gates x w

/-- Syntactic depth of wire `w` in circuit `C`. -/
def BorCircuit.depthWire {n : Nat} (C : BorCircuit n) (w : Nat) : Nat :=
  PNP.Borodin77DepthSpaceCore.depthWire C.gates w

/-- Boolean output of circuit `C` on input `x`. -/
def BorCircuit.eval {n : Nat} (C : BorCircuit n) (x : Fin n → Bool) : Bool :=
  C.evalWire x C.out

/-- Syntactic depth of the output wire of circuit `C`. -/
def BorCircuit.depth {n : Nat} (C : BorCircuit n) : Nat :=
  C.depthWire C.out

/-- Append homomorphism for `evalBorGates`. -/
theorem evalBorGates_append {n : Nat} (x : Fin n → Bool) (vals : List Bool)
    (gs₁ gs₂ : List (BorGate n)) :
    evalBorGates x vals (gs₁ ++ gs₂) = evalBorGates x (evalBorGates x vals gs₁) gs₂ := by
  induction gs₁ generalizing vals with
  | nil => rfl
  | cons g gs₁ ih => exact ih (vals ++ [evalBorGate x vals g])

/-- Length invariant for `evalBorGates`. -/
theorem evalBorGates_length {n : Nat} (x : Fin n → Bool) (vals : List Bool)
    (gs : List (BorGate n)) :
    (evalBorGates x vals gs).length = vals.length + gs.length := by
  induction gs generalizing vals with
  | nil => exact (Nat.add_zero _).symm
  | cons g gs ih =>
      rw [evalBorGates, ih, List.length_append, List.length_singleton, List.length_cons]
      omega

/-- Appending additional gates does not alter previously computed wire values. -/
theorem evalBorGates_prefix_getD {n : Nat} (x : Fin n → Bool) (vals : List Bool)
    (gs : List (BorGate n)) (i : Nat) (hi : i < vals.length) :
    (evalBorGates x vals gs).getD i false = vals.getD i false := by
  induction gs generalizing vals with
  | nil => rfl
  | cons g gs ih =>
      have hi' : i < (vals ++ [evalBorGate x vals g]).length := by
        rw [List.length_append, List.length_singleton]
        omega
      rw [evalBorGates, ih _ hi']
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- Append homomorphism for `evalBorGateDepths`. -/
theorem evalBorGateDepths_append {n : Nat} (ds : List Nat) (gs₁ gs₂ : List (BorGate n)) :
    evalBorGateDepths ds (gs₁ ++ gs₂) = evalBorGateDepths (evalBorGateDepths ds gs₁) gs₂ := by
  induction gs₁ generalizing ds with
  | nil => rfl
  | cons g gs₁ ih => exact ih (ds ++ [evalBorGateDepth ds g])

/-- Length invariant for `evalBorGateDepths`. -/
theorem evalBorGateDepths_length {n : Nat} (ds : List Nat) (gs : List (BorGate n)) :
    (evalBorGateDepths ds gs).length = ds.length + gs.length := by
  induction gs generalizing ds with
  | nil => exact (Nat.add_zero _).symm
  | cons g gs ih =>
      rw [evalBorGateDepths, ih, List.length_append, List.length_singleton, List.length_cons]
      omega

/-- Appending additional gates does not alter previously computed wire depths. -/
theorem evalBorGateDepths_prefix_getD {n : Nat} (ds : List Nat) (gs : List (BorGate n))
    (i : Nat) (hi : i < ds.length) :
    (evalBorGateDepths ds gs).getD i 0 = ds.getD i 0 := by
  induction gs generalizing ds with
  | nil => rfl
  | cons g gs ih =>
      have hi' : i < (ds ++ [evalBorGateDepth ds g]).length := by
        rw [List.length_append, List.length_singleton]
        omega
      rw [evalBorGateDepths, ih _ hi']
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- Prefix preservation of `evalWire` when extending a gate list. -/
theorem evalWire_append_left {n : Nat} (gs₁ gs₂ : List (BorGate n)) (x : Fin n → Bool)
    (w : Nat) (hw : w < gs₁.length) :
    evalWire (gs₁ ++ gs₂) x w = evalWire gs₁ x w := by
  unfold evalWire
  rw [evalBorGates_append]
  have hlen : w < (evalBorGates x [] gs₁).length := by
    rw [evalBorGates_length, List.length_nil, Nat.zero_add]
    exact hw
  exact evalBorGates_prefix_getD x (evalBorGates x [] gs₁) gs₂ w hlen

/-- Prefix preservation of `depthWire` when extending a gate list. -/
theorem depthWire_append_left {n : Nat} (gs₁ gs₂ : List (BorGate n))
    (w : Nat) (hw : w < gs₁.length) :
    depthWire (gs₁ ++ gs₂) w = depthWire gs₁ w := by
  unfold depthWire
  rw [evalBorGateDepths_append]
  have hlen : w < (evalBorGateDepths [] gs₁).length := by
    rw [evalBorGateDepths_length, List.length_nil, Nat.zero_add]
    exact hw
  exact evalBorGateDepths_prefix_getD (evalBorGateDepths [] gs₁) gs₂ w hlen

/-- Value of a newly appended gate at index `gs.length`. -/
theorem evalWire_append_singleton {n : Nat} (gs : List (BorGate n)) (g : BorGate n)
    (x : Fin n → Bool) :
    evalWire (gs ++ [g]) x gs.length = evalBorGate x (evalBorGates x [] gs) g := by
  unfold evalWire
  rw [evalBorGates_append, evalBorGates, evalBorGates]
  have hlen : (evalBorGates x [] gs).length = gs.length := by
    rw [evalBorGates_length, List.length_nil, Nat.zero_add]
  simp only [List.getD_eq_getElem?_getD]
  rw [← hlen, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

/-- Depth of a newly appended gate at index `gs.length`. -/
theorem depthWire_append_singleton {n : Nat} (gs : List (BorGate n)) (g : BorGate n) :
    depthWire (gs ++ [g]) gs.length = evalBorGateDepth (evalBorGateDepths [] gs) g := by
  unfold depthWire
  rw [evalBorGateDepths_append, evalBorGateDepths, evalBorGateDepths]
  have hlen : (evalBorGateDepths [] gs).length = gs.length := by
    rw [evalBorGateDepths_length, List.length_nil, Nat.zero_add]
  simp only [List.getD_eq_getElem?_getD]
  rw [← hlen, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

private theorem list_split_at {α : Type} (xs : List α) (w : Nat) (hw : w < xs.length) :
    xs = xs.take w ++ [xs[w]'hw] ++ xs.drop (w + 1) := by
  have h1 : xs.take (w + 1) = xs.take w ++ [xs[w]'hw] := List.take_succ_eq_append_getElem hw
  have h2 : xs = xs.take (w + 1) ++ xs.drop (w + 1) := (List.take_append_drop (w + 1) xs).symm
  exact h2.trans (by rw [h1])

/-- Recursive unwinding equation for `evalWire` on any well-formed gate list. -/
theorem evalWire_unfold {n : Nat} {gs : List (BorGate n)} (hwf : GatesWellFormed gs)
    (x : Fin n → Bool) (w : Nat) (hw : w < gs.length) :
    evalWire gs x w =
      match gs[w]'hw with
      | .const b => b
      | .var i => x i
      | .not u => !(evalWire gs x u)
      | .and u v => evalWire gs x u && evalWire gs x v
      | .or u v => evalWire gs x u || evalWire gs x v := by
  have hsplit := list_split_at gs w hw
  have htake_len : (gs.take w).length = w := List.length_take_of_le (Nat.le_of_lt hw)
  have hlt1 : w < (gs.take w ++ [gs[w]'hw]).length := by
    rw [List.length_append, List.length_singleton, htake_len]
    omega
  have hmain : evalWire gs x w = evalBorGate x (evalBorGates x [] (gs.take w)) (gs[w]'hw) := by
    conv_lhs => rw [hsplit]
    rw [evalWire_append_left _ _ x w hlt1]
    have := evalWire_append_singleton (gs.take w) (gs[w]'hw) x
    rwa [htake_len] at this
  have hpre : ∀ u < w, (evalBorGates x [] (gs.take w)).getD u false = evalWire gs x u := by
    intro u hu
    have hu' : u < (gs.take w).length := by rw [htake_len]; exact hu
    have hpref : evalWire gs x u = evalWire (gs.take w) x u := by
      conv_lhs => rw [hsplit, List.append_assoc]
      exact evalWire_append_left (gs.take w) _ x u hu'
    rw [hpref]
    rfl
  have hgwf := hwf w hw
  rw [hmain]
  cases hg : gs[w]'hw with
  | const b => rfl
  | var i => rfl
  | not u =>
      rw [hg] at hgwf
      dsimp only [evalBorGate]
      rw [hpre u hgwf]
  | and u v =>
      rw [hg] at hgwf
      dsimp only [evalBorGate]
      rw [hpre u hgwf.1, hpre v hgwf.2]
  | or u v =>
      rw [hg] at hgwf
      dsimp only [evalBorGate]
      rw [hpre u hgwf.1, hpre v hgwf.2]

/-- Recursive unwinding equation for `depthWire` on any well-formed gate list. -/
theorem depthWire_unfold {n : Nat} {gs : List (BorGate n)} (hwf : GatesWellFormed gs)
    (w : Nat) (hw : w < gs.length) :
    depthWire gs w =
      match gs[w]'hw with
      | .const _ => 0
      | .var _ => 0
      | .not u => depthWire gs u + 1
      | .and u v => max (depthWire gs u) (depthWire gs v) + 1
      | .or u v => max (depthWire gs u) (depthWire gs v) + 1 := by
  have hsplit := list_split_at gs w hw
  have htake_len : (gs.take w).length = w := List.length_take_of_le (Nat.le_of_lt hw)
  have hlt1 : w < (gs.take w ++ [gs[w]'hw]).length := by
    rw [List.length_append, List.length_singleton, htake_len]
    omega
  have hmain : depthWire gs w = evalBorGateDepth (evalBorGateDepths [] (gs.take w)) (gs[w]'hw) := by
    conv_lhs => rw [hsplit]
    rw [depthWire_append_left _ _ w hlt1]
    have := depthWire_append_singleton (gs.take w) (gs[w]'hw)
    rwa [htake_len] at this
  have hpre : ∀ u < w, (evalBorGateDepths [] (gs.take w)).getD u 0 = depthWire gs u := by
    intro u hu
    have hu' : u < (gs.take w).length := by rw [htake_len]; exact hu
    have hpref : depthWire gs u = depthWire (gs.take w) u := by
      conv_lhs => rw [hsplit, List.append_assoc]
      exact depthWire_append_left (gs.take w) _ u hu'
    rw [hpref]
    rfl
  have hgwf := hwf w hw
  rw [hmain]
  cases hg : gs[w]'hw with
  | const _ => rfl
  | var _ => rfl
  | not u =>
      rw [hg] at hgwf
      dsimp only [evalBorGateDepth]
      rw [hpre u hgwf]
  | and u v =>
      rw [hg] at hgwf
      dsimp only [evalBorGateDepth]
      rw [hpre u hgwf.1, hpre v hgwf.2]
  | or u v =>
      rw [hg] at hgwf
      dsimp only [evalBorGateDepth]
      rw [hpre u hgwf.1, hpre v hgwf.2]

/-! ## Section 2: Incremental Circuit Builder (`BorBuilder`) -/

/-- Incremental straight-line builder for `BorCircuit n`. -/
structure BorBuilder (n : Nat) : Type where
  gates : List (BorGate n)

/-- Empty `BorBuilder` with zero gates. -/
def BorBuilder.empty (n : Nat) : BorBuilder n := ⟨[]⟩

/-- Number of gates emitted so far (equals the index of the next wire to emit). -/
def BorBuilder.size {n : Nat} (b : BorBuilder n) : Nat := b.gates.length

/-- Topological well-formedness of a `BorBuilder`. -/
def BorBuilder.WellFormed {n : Nat} (b : BorBuilder n) : Prop :=
  GatesWellFormed b.gates

/-- Prefix relation between two builders: `b₂` extends `b₁` only by appending new gates. -/
def BorBuilder.IsPrefix {n : Nat} (b₁ b₂ : BorBuilder n) : Prop :=
  ∃ extra : List (BorGate n), b₂.gates = b₁.gates ++ extra

/-- Append one gate to a builder, returning the updated builder and new wire index. -/
def BorBuilder.emit {n : Nat} (b : BorBuilder n) (g : BorGate n) : BorBuilder n × Nat :=
  (⟨b.gates ++ [g]⟩, b.gates.length)

/-- Package a builder and designated output wire into a `BorCircuit`. -/
def BorBuilder.toCircuit {n : Nat} (b : BorBuilder n) (out : Nat) : BorCircuit n :=
  ⟨b.gates, out⟩

/-- `BorBuilder.empty` is well-formed. -/
theorem BorBuilder.empty_wellFormed (n : Nat) : (BorBuilder.empty n).WellFormed := by
  intro i hi
  simp [BorBuilder.empty] at hi

/-- Reflexivity of `BorBuilder.IsPrefix`. -/
theorem BorBuilder.IsPrefix.refl {n : Nat} (b : BorBuilder n) : b.IsPrefix b :=
  ⟨[], (List.append_nil _).symm⟩

/-- Transitivity of `BorBuilder.IsPrefix`. -/
theorem BorBuilder.IsPrefix.trans {n : Nat} {b₁ b₂ b₃ : BorBuilder n}
    (h₁₂ : b₁.IsPrefix b₂) (h₂₃ : b₂.IsPrefix b₃) : b₁.IsPrefix b₃ := by
  rcases h₁₂ with ⟨e₁, he₁⟩
  rcases h₂₃ with ⟨e₂, he₂⟩
  exact ⟨e₁ ++ e₂, by rw [he₂, he₁, List.append_assoc]⟩

/-- Monotonicity of gate count under `IsPrefix`. -/
theorem BorBuilder.IsPrefix.size_le {n : Nat} {b₁ b₂ : BorBuilder n} (h : b₁.IsPrefix b₂) :
    b₁.size ≤ b₂.size := by
  rcases h with ⟨e, he⟩
  dsimp only [BorBuilder.size]
  rw [he, List.length_append]
  omega

/-- Preservation of wire evaluation under `IsPrefix`. -/
theorem BorBuilder.IsPrefix.evalWire_eq {n : Nat} {b₁ b₂ : BorBuilder n} (h : b₁.IsPrefix b₂)
    (x : Fin n → Bool) (w : Nat) (hw : w < b₁.size) :
    evalWire b₂.gates x w = evalWire b₁.gates x w := by
  rcases h with ⟨e, he⟩
  rw [he]
  exact evalWire_append_left b₁.gates e x w hw

/-- Preservation of wire depth under `IsPrefix`. -/
theorem BorBuilder.IsPrefix.depthWire_eq {n : Nat} {b₁ b₂ : BorBuilder n} (h : b₁.IsPrefix b₂)
    (w : Nat) (hw : w < b₁.size) :
    depthWire b₂.gates w = depthWire b₁.gates w := by
  rcases h with ⟨e, he⟩
  rw [he]
  exact depthWire_append_left b₁.gates e w hw

/-- `emit` extends the builder by a single gate. -/
theorem BorBuilder.emit_isPrefix {n : Nat} (b : BorBuilder n) (g : BorGate n) :
    b.IsPrefix (b.emit g).1 :=
  ⟨[g], rfl⟩

/-- `emit` increases builder size by exactly `1`. -/
theorem BorBuilder.emit_size {n : Nat} (b : BorBuilder n) (g : BorGate n) :
    (b.emit g).1.size = b.size + 1 := by
  dsimp only [BorBuilder.emit, BorBuilder.size]
  rw [List.length_append, List.length_singleton]

/-- `emit` preserves well-formedness when the emitted gate references only existing wires. -/
theorem BorBuilder.emit_wellFormed {n : Nat} {b : BorBuilder n} (hb : b.WellFormed)
    {g : BorGate n} (hg : g.WellFormed b.size) : (b.emit g).1.WellFormed := by
  intro i hi
  dsimp only [BorBuilder.emit] at hi ⊢
  rw [List.length_append, List.length_singleton] at hi
  by_cases hilt : i < b.gates.length
  · rw [List.getElem_append_left hilt]
    exact hb i hilt
  · have hieq : i = b.gates.length := by omega
    subst hieq
    rw [List.getElem_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    exact hg

/-- Evaluation of the wire returned by `emit` on a well-formed builder. -/
theorem BorBuilder.emit_evalWire {n : Nat} (b : BorBuilder n) (g : BorGate n)
    (x : Fin n → Bool) :
    evalWire (b.emit g).1.gates x (b.emit g).2 = evalBorGate x (evalBorGates x [] b.gates) g :=
  evalWire_append_singleton b.gates g x

/-- Depth of the wire returned by `emit`. -/
theorem BorBuilder.emit_depthWire {n : Nat} (b : BorBuilder n) (g : BorGate n) :
    depthWire (b.emit g).1.gates (b.emit g).2 = evalBorGateDepth (evalBorGateDepths [] b.gates) g :=
  depthWire_append_singleton b.gates g

/-- Wire value specification for a `BorBuilder` gate emitted as `.const`. -/
theorem BorBuilder.emit_const_spec {n : Nat} (b : BorBuilder n) (c : Bool) (x : Fin n → Bool) :
    evalWire (b.emit (.const c)).1.gates x (b.emit (.const c)).2 = c ∧
    depthWire (b.emit (.const c)).1.gates (b.emit (.const c)).2 = 0 :=
  ⟨by rw [b.emit_evalWire]; rfl, by rw [b.emit_depthWire]; rfl⟩

/-- Wire value specification for a `BorBuilder` gate emitted as `.var`. -/
theorem BorBuilder.emit_var_spec {n : Nat} (b : BorBuilder n) (i : Fin n) (x : Fin n → Bool) :
    evalWire (b.emit (.var i)).1.gates x (b.emit (.var i)).2 = x i ∧
    depthWire (b.emit (.var i)).1.gates (b.emit (.var i)).2 = 0 :=
  ⟨by rw [b.emit_evalWire]; rfl, by rw [b.emit_depthWire]; rfl⟩

/-- Wire value specification for a `BorBuilder` gate emitted as `.not`. -/
theorem BorBuilder.emit_not_spec {n : Nat} (b : BorBuilder n) (u : Nat) (x : Fin n → Bool) :
    evalWire (b.emit (.not u)).1.gates x (b.emit (.not u)).2 = !(evalWire b.gates x u) ∧
    depthWire (b.emit (.not u)).1.gates (b.emit (.not u)).2 = depthWire b.gates u + 1 :=
  ⟨by rw [b.emit_evalWire]; rfl, by rw [b.emit_depthWire]; rfl⟩

/-- Wire value specification for a `BorBuilder` gate emitted as `.and`. -/
theorem BorBuilder.emit_and_spec {n : Nat} (b : BorBuilder n) (u v : Nat) (x : Fin n → Bool) :
    evalWire (b.emit (.and u v)).1.gates x (b.emit (.and u v)).2 =
      (evalWire b.gates x u && evalWire b.gates x v) ∧
    depthWire (b.emit (.and u v)).1.gates (b.emit (.and u v)).2 =
      max (depthWire b.gates u) (depthWire b.gates v) + 1 :=
  ⟨by rw [b.emit_evalWire]; rfl, by rw [b.emit_depthWire]; rfl⟩

/-- Wire value specification for a `BorBuilder` gate emitted as `.or`. -/
theorem BorBuilder.emit_or_spec {n : Nat} (b : BorBuilder n) (u v : Nat) (x : Fin n → Bool) :
    evalWire (b.emit (.or u v)).1.gates x (b.emit (.or u v)).2 =
      (evalWire b.gates x u || evalWire b.gates x v) ∧
    depthWire (b.emit (.or u v)).1.gates (b.emit (.or u v)).2 =
      max (depthWire b.gates u) (depthWire b.gates v) + 1 :=
  ⟨by rw [b.emit_evalWire]; rfl, by rw [b.emit_depthWire]; rfl⟩

/-! ## Section 3: Deterministic and Nondeterministic Space-Bounded Machines -/

/-- Input-bit guard on a single transition edge of a space-bounded machine: each step inspects at
most one read-only input coordinate `x i`. -/
inductive InputGuard (n : Nat) : Type where
  | never
  | always
  | varTrue (i : Fin n)
  | varFalse (i : Fin n)
  deriving DecidableEq, Repr

/-- Evaluate an `InputGuard` on input `x : Fin n → Bool`. -/
def InputGuard.eval {n : Nat} (x : Fin n → Bool) : InputGuard n → Bool
  | .never => false
  | .always => true
  | .varTrue i => x i
  | .varFalse i => !(x i)

/-- Deterministic one-step transition rule from a configuration, reading at most one input bit. -/
inductive DetTransition (n M : Nat) : Type where
  | unconditional (next : Fin M)
  | branch (i : Fin n) (ifFalse ifTrue : Fin M)
  deriving DecidableEq, Repr

/-- Execute a `DetTransition` on input `x : Fin n → Bool`. -/
def DetTransition.step {n M : Nat} (x : Fin n → Bool) : DetTransition n M → Fin M
  | .unconditional next => next
  | .branch i ifFalse ifTrue => if x i then ifTrue else ifFalse

/-- Deterministic space-bounded configuration-graph machine over `n` Boolean inputs with
`numConfigs ≤ 2 ^ space` configurations. -/
structure SpaceMachine (n : Nat) : Type where
  numConfigs : Nat
  space : Nat
  configs_le : numConfigs ≤ 2 ^ space
  start : Fin numConfigs
  accept : Fin numConfigs
  trans : Fin numConfigs → DetTransition n numConfigs

/-- Single deterministic step of `M : SpaceMachine n` on input `x`. -/
def SpaceMachine.step {n : Nat} (M : SpaceMachine n) (x : Fin n → Bool)
    (u : Fin M.numConfigs) : Fin M.numConfigs :=
  (M.trans u).step x

/-- State reached by `M` after `t` steps from configuration `u` on input `x`. -/
def SpaceMachine.runFrom {n : Nat} (M : SpaceMachine n) (x : Fin n → Bool)
    (u : Fin M.numConfigs) : Nat → Fin M.numConfigs
  | 0 => u
  | t + 1 => M.runFrom x (M.step x u) t

/-- State reached by `M` after `t` steps from `M.start` on input `x`. -/
def SpaceMachine.run {n : Nat} (M : SpaceMachine n) (x : Fin n → Bool) (t : Nat) :
    Fin M.numConfigs :=
  M.runFrom x M.start t

/-- Acceptance predicate of a deterministic `SpaceMachine`: `M.accept` is reached in finitely many
steps from `M.start`. -/
def SpaceMachine.accepts {n : Nat} (M : SpaceMachine n) (x : Fin n → Bool) : Prop :=
  ∃ t : Nat, M.run x t = M.accept

/-- Additivity of `SpaceMachine.runFrom` over step counts. -/
theorem SpaceMachine.runFrom_add {n : Nat} (M : SpaceMachine n) (x : Fin n → Bool)
    (u : Fin M.numConfigs) (t₁ t₂ : Nat) :
    M.runFrom x u (t₁ + t₂) = M.runFrom x (M.runFrom x u t₁) t₂ := by
  induction t₁ generalizing u with
  | zero => simp [SpaceMachine.runFrom]
  | succ t₁ ih =>
      rw [Nat.succ_add, SpaceMachine.runFrom, SpaceMachine.runFrom]
      exact ih (M.step x u)

/-- Nondeterministic space-bounded configuration-graph machine over `n` Boolean inputs with
`numConfigs ≤ 2 ^ space` configurations and single-bit guarded transitions. -/
structure NSpaceMachine (n : Nat) : Type where
  numConfigs : Nat
  space : Nat
  configs_le : numConfigs ≤ 2 ^ space
  start : Fin numConfigs
  accept : Fin numConfigs
  guard : Fin numConfigs → Fin numConfigs → InputGuard n

/-- Adjacency predicate of `M : NSpaceMachine n` on input `x`. -/
def NSpaceMachine.edge {n : Nat} (M : NSpaceMachine n) (x : Fin n → Bool)
    (u v : Fin M.numConfigs) : Bool :=
  (M.guard u v).eval x

/-- Directed reachability in a Boolean adjacency relation `E` on `Fin N` in at most `k` steps. -/
inductive WalkLe {N : Nat} (E : Fin N → Fin N → Bool) : Nat → Fin N → Fin N → Prop where
  | refl (k : Nat) (u : Fin N) : WalkLe E k u u
  | step {k : Nat} {u w v : Fin N} (h : E u w = true) (hw : WalkLe E k w v) :
      WalkLe E (k + 1) u v

/-- Directed reachability in a Boolean adjacency relation `E` on `Fin N`. -/
def Reachable {N : Nat} (E : Fin N → Fin N → Bool) (u v : Fin N) : Prop :=
  ∃ k : Nat, WalkLe E k u v

/-- Acceptance predicate of a nondeterministic `NSpaceMachine`: `M.accept` is reachable from
`M.start` in the input-induced configuration graph. -/
def NSpaceMachine.accepts {n : Nat} (M : NSpaceMachine n) (x : Fin n → Bool) : Prop :=
  Reachable (M.edge x) M.start M.accept

/-- Canonical conversion of a deterministic `DetTransition` into a nondeterministic `InputGuard`
targeting `v`. -/
def DetTransition.toGuard {n M : Nat} (tr : DetTransition n M) (v : Fin M) : InputGuard n :=
  match tr with
  | .unconditional next => if next = v then .always else .never
  | .branch i ifFalse ifTrue =>
      if ifFalse = v then
        if ifTrue = v then .always else .varFalse i
      else
        if ifTrue = v then .varTrue i else .never

/-- Exact agreement between `DetTransition.step` and `DetTransition.toGuard`. -/
theorem DetTransition.toGuard_eval_iff {n M : Nat} (tr : DetTransition n M)
    (x : Fin n → Bool) (v : Fin M) :
    (tr.toGuard v).eval x = true ↔ tr.step x = v := by
  cases tr with
  | unconditional next =>
      dsimp only [DetTransition.toGuard, DetTransition.step]
      by_cases h : next = v <;> simp [h, InputGuard.eval]
  | branch i ifFalse ifTrue =>
      dsimp only [DetTransition.toGuard, DetTransition.step]
      cases hx : x i <;>
        by_cases h0 : ifFalse = v <;>
        by_cases h1 : ifTrue = v <;>
        simp [h0, h1, hx, InputGuard.eval]

/-- Canonical embedding of any deterministic `SpaceMachine` into an `NSpaceMachine` with identical
configuration count and space bound. -/
def SpaceMachine.toNSpaceMachine {n : Nat} (M : SpaceMachine n) : NSpaceMachine n where
  numConfigs := M.numConfigs
  space := M.space
  configs_le := M.configs_le
  start := M.start
  accept := M.accept
  guard u v := (M.trans u).toGuard v

/-- Exact acceptance preservation under `SpaceMachine.toNSpaceMachine` (`DSPACE(S) ⊆ NSPACE(S)`). -/
theorem SpaceMachine.toNSpaceMachine_accepts_iff {n : Nat} (M : SpaceMachine n)
    (x : Fin n → Bool) :
    M.toNSpaceMachine.accepts x ↔ M.accepts x := by
  constructor
  · rintro ⟨k, hk⟩
    have hrun : ∀ {k : Nat} {u v : Fin M.numConfigs},
        WalkLe (M.toNSpaceMachine.edge x) k u v → ∃ t, M.runFrom x u t = v := by
      intro k u v hw
      induction hw with
      | refl _ u => exact ⟨0, rfl⟩
      | step h _ ih =>
          have hstep : M.step x _ = _ := (DetTransition.toGuard_eval_iff _ x _).mp h
          rcases ih with ⟨t, ht⟩
          exact ⟨t + 1, by rw [SpaceMachine.runFrom, hstep, ht]⟩
    exact hrun hk
  · rintro ⟨t, ht⟩
    have hwalk : ∀ (u : Fin M.numConfigs) (t : Nat),
        WalkLe (M.toNSpaceMachine.edge x) t u (M.runFrom x u t) := by
      intro u t
      induction t generalizing u with
      | zero => exact WalkLe.refl 0 u
      | succ t ih =>
          have hedge : M.toNSpaceMachine.edge x u (M.step x u) = true :=
            (DetTransition.toGuard_eval_iff (M.trans u) x (M.step x u)).mpr rfl
          exact WalkLe.step hedge (ih (M.step x u))
    refine ⟨t, ?_⟩
    dsimp only [SpaceMachine.toNSpaceMachine]
    rw [← ht]
    exact hwalk M.start t

/-! ## Section 4: Borodin's Theorem 1 — `2`-Bit-Per-Level DFS Stack Evaluator -/

/-- A single stack frame in Borodin's depth-first circuit evaluator: `4` possible values, occupying
exactly `2` bits per recursion level. -/
inductive DFSFrame : Type where
  | negChild
  | leftChild
  | rightChild (leftVal : Bool)
  deriving DecidableEq, Repr

/-- Control mode of Borodin's depth-first circuit evaluator (`3` possible values). -/
inductive DFSMode : Type where
  | descend
  | ascend (val : Bool)
  deriving DecidableEq, Repr

/-- Full state of the depth-first circuit evaluator: control mode plus stack of `2`-bit frames. -/
structure DFSState : Type where
  mode : DFSMode
  stack : List DFSFrame
  deriving DecidableEq, Repr

/-- Follow one stack frame downward from gate wire `w` to its active child wire. -/
def stepDown {n : Nat} (C : BorCircuit n) (w : Nat) (f : DFSFrame) : Nat :=
  match C.gates.getD w (.const false), f with
  | .not u, .negChild => u
  | .and u _, .leftChild => u
  | .and _ v, .rightChild _ => v
  | .or u _, .leftChild => u
  | .or _ v, .rightChild _ => v
  | _, _ => w

/-- Follow a root-to-node list of stack frames downward from wire `root`. -/
def resolvePath {n : Nat} (C : BorCircuit n) (root : Nat) : List DFSFrame → Nat
  | [] => root
  | f :: fs => resolvePath C (stepDown C root f) fs

/-- Recompute the active gate wire from `C.out` using only the stack's child-branch flags. -/
def resolveWire {n : Nat} (C : BorCircuit n) (stk : List DFSFrame) : Nat :=
  resolvePath C C.out stk.reverse

private theorem resolvePath_append {n : Nat} (C : BorCircuit n) (root : Nat)
    (ps qs : List DFSFrame) :
    resolvePath C root (ps ++ qs) = resolvePath C (resolvePath C root ps) qs := by
  induction ps generalizing root with
  | nil => rfl
  | cons p ps ih => exact ih (stepDown C root p)

/-- Pushing one frame `f` onto the stack advances `resolveWire` by one `stepDown` hop. -/
theorem resolveWire_cons {n : Nat} (C : BorCircuit n) (f : DFSFrame) (stk : List DFSFrame) :
    resolveWire C (f :: stk) = stepDown C (resolveWire C stk) f := by
  unfold resolveWire
  rw [List.reverse_cons, resolvePath_append]
  rfl

/-- Deterministic single-step transition of Borodin's DFS stack machine, reading at most one input
variable when descending into a `.var i` gate. -/
def dfsStep {n : Nat} (C : BorCircuit n) (x : Fin n → Bool) (s : DFSState) : DFSState :=
  match s.mode with
  | .descend =>
      match C.gates.getD (resolveWire C s.stack) (.const false) with
      | .const b => ⟨.ascend b, s.stack⟩
      | .var i => ⟨.ascend (x i), s.stack⟩
      | .not _ => ⟨.descend, .negChild :: s.stack⟩
      | .and _ _ => ⟨.descend, .leftChild :: s.stack⟩
      | .or _ _ => ⟨.descend, .leftChild :: s.stack⟩
  | .ascend v =>
      match s.stack with
      | [] => ⟨.ascend v, []⟩
      | .negChild :: rest => ⟨.ascend (!v), rest⟩
      | .leftChild :: rest => ⟨.descend, .rightChild v :: rest⟩
      | .rightChild lv :: rest =>
          match C.gates.getD (resolveWire C rest) (.const false) with
          | .and _ _ => ⟨.ascend (lv && v), rest⟩
          | .or _ _ => ⟨.ascend (lv || v), rest⟩
          | _ => ⟨.ascend v, rest⟩

/-- Iterate `dfsStep` for `t` steps from state `s`. -/
def dfsRun {n : Nat} (C : BorCircuit n) (x : Fin n → Bool) (s : DFSState) : Nat → DFSState
  | 0 => s
  | t + 1 => dfsRun C x (dfsStep C x s) t

/-- One step of `dfsRun` equals `dfsStep`. -/
theorem dfsRun_one {n : Nat} (C : BorCircuit n) (x : Fin n → Bool) (s : DFSState) :
    dfsRun C x s 1 = dfsStep C x s := rfl

/-- Additivity of `dfsRun` over step counts. -/
theorem dfsRun_add {n : Nat} (C : BorCircuit n) (x : Fin n → Bool) (s : DFSState) (t₁ t₂ : Nat) :
    dfsRun C x s (t₁ + t₂) = dfsRun C x (dfsRun C x s t₁) t₂ := by
  induction t₁ generalizing s with
  | zero => simp [dfsRun]
  | succ t₁ ih =>
      rw [Nat.succ_add, dfsRun, dfsRun]
      exact ih (dfsStep C x s)

/-- Once the DFS evaluator reaches a halting state `(ascend v, [])`, it remains fixed forever. -/
theorem dfsRun_halt_fixed {n : Nat} (C : BorCircuit n) (x : Fin n → Bool) (v : Bool) (t : Nat) :
    dfsRun C x ⟨.ascend v, []⟩ t = ⟨.ascend v, []⟩ := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih

private theorem getD_eq_getElem_of_lt {α : Type} (xs : List α) (w : Nat) (hw : w < xs.length)
    (d : α) : xs.getD w d = xs[w]'hw := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hw, Option.getD_some]

/-- **Core DFS Evaluation & Stack-Space Invariant (`dfsStep_eval_wire`):**
Starting from `(descend, stk)` with `resolveWire C stk = w`, the deterministic DFS stack machine
reaches `(ascend (C.evalWire x w), stk)` in some finite `t ≥ 1` steps, keeping the stack height
strictly above `stk.length` at every intermediate step `0 < k < t` and bounded above by
`stk.length + C.depthWire w` throughout the entire execution. -/
theorem dfsStep_eval_wire {n : Nat} {C : BorCircuit n} (hwf : C.WellFormed) (x : Fin n → Bool) :
    ∀ (w : Nat), w < C.gates.length → ∀ (stk : List DFSFrame),
      resolveWire C stk = w →
      ∃ t : Nat, 1 ≤ t ∧
        dfsRun C x ⟨.descend, stk⟩ t = ⟨.ascend (C.evalWire x w), stk⟩ ∧
        (∀ k ≤ t, (dfsRun C x ⟨.descend, stk⟩ k).stack.length ≤ stk.length + C.depthWire w) ∧
        (∀ k, 0 < k → k < t → stk.length < (dfsRun C x ⟨.descend, stk⟩ k).stack.length) := by
  intro w
  induction w using Nat.strong_induction_on with
  | h w ih =>
      intro hw stk hres
      have hgwf := hwf.2 w hw
      have hget : C.gates.getD w (.const false) = C.gates[w]'hw :=
        getD_eq_getElem_of_lt C.gates w hw (.const false)
      have hev := evalWire_unfold hwf.2 x w hw
      have hdp := depthWire_unfold hwf.2 w hw
      cases hg : C.gates[w]'hw with
      | const b =>
          rw [hg] at hev
          dsimp only at hev
          refine ⟨1, Nat.le_refl 1, ?_, ?_, ?_⟩
          · rw [dfsRun_one]
            simp only [dfsStep, hres, hget, hg, BorCircuit.evalWire, hev]
          · intro k hk
            have hcases : k = 0 ∨ k = 1 := by omega
            rcases hcases with rfl | rfl
            · simp [dfsRun]
            · rw [dfsRun_one]
              simp only [dfsStep, hres, hget, hg]
              exact Nat.le_add_right _ _
          · intro k hk0 hk1; omega
      | var i =>
          rw [hg] at hev
          dsimp only at hev
          refine ⟨1, Nat.le_refl 1, ?_, ?_, ?_⟩
          · rw [dfsRun_one]
            simp only [dfsStep, hres, hget, hg, BorCircuit.evalWire, hev]
          · intro k hk
            have hcases : k = 0 ∨ k = 1 := by omega
            rcases hcases with rfl | rfl
            · simp [dfsRun]
            · rw [dfsRun_one]
              simp only [dfsStep, hres, hget, hg]
              exact Nat.le_add_right _ _
          · intro k hk0 hk1; omega
      | not u =>
          rw [hg] at hgwf hev hdp
          dsimp only at hgwf hev hdp
          have hu_lt : u < C.gates.length := Nat.lt_trans hgwf hw
          have hstep0 : dfsStep C x ⟨.descend, stk⟩ = ⟨.descend, .negChild :: stk⟩ := by
            simp only [dfsStep, hres, hget, hg]
          have hres_u : resolveWire C (.negChild :: stk) = u := by
            rw [resolveWire_cons, hres]
            simp only [stepDown, hget, hg]
          obtain ⟨t₁, ht₁_pos, ht₁_end, ht₁_max, ht₁_strict⟩ :=
            ih u hgwf hu_lt (.negChild :: stk) hres_u
          have h1 : dfsRun C x ⟨.descend, stk⟩ 1 = ⟨.descend, .negChild :: stk⟩ := by
            rw [dfsRun_one, hstep0]
          refine ⟨1 + t₁ + 1, by omega, ?_, ?_, ?_⟩
          · rw [dfsRun_add, dfsRun_add, h1, ht₁_end, dfsRun_one]
            simp only [dfsStep, BorCircuit.evalWire, hev]
          · intro k hk
            by_cases hk0 : k = 0
            · subst hk0; simp [dfsRun]
            · by_cases hkmid : k ≤ 1 + t₁
              · have hksub : k = 1 + (k - 1) := by omega
                rw [hksub, dfsRun_add, h1]
                have hle := ht₁_max (k - 1) (by omega)
                refine Nat.le_trans hle ?_
                simp only [List.length_cons, BorCircuit.depthWire]
                rw [hdp, Nat.add_assoc, Nat.add_comm 1]
              · have hkeq : k = 1 + t₁ + 1 := by omega
                subst hkeq
                rw [dfsRun_add, dfsRun_add, h1, ht₁_end, dfsRun_one]
                simp only [dfsStep]
                exact Nat.le_add_right _ _
          · intro k hk0 hklt
            have hksub : k = 1 + (k - 1) := by omega
            rw [hksub, dfsRun_add, h1]
            by_cases hkm0 : k - 1 = 0
            · rw [hkm0]; simp [dfsRun]
            · by_cases hkmt : k - 1 < t₁
              · have hst := ht₁_strict (k - 1) (by omega) hkmt
                simp only [List.length_cons] at hst
                omega
              · have hkeq : k - 1 = t₁ := by omega
                rw [hkeq, ht₁_end]
                simp
      | and u v =>
          rw [hg] at hgwf hev hdp
          dsimp only at hgwf hev hdp
          have hu_lt : u < C.gates.length := Nat.lt_trans hgwf.1 hw
          have hv_lt : v < C.gates.length := Nat.lt_trans hgwf.2 hw
          have hstep0 : dfsStep C x ⟨.descend, stk⟩ = ⟨.descend, .leftChild :: stk⟩ := by
            simp only [dfsStep, hres, hget, hg]
          have hres_u : resolveWire C (.leftChild :: stk) = u := by
            rw [resolveWire_cons, hres]
            simp only [stepDown, hget, hg]
          obtain ⟨t₁, ht₁_pos, ht₁_end, ht₁_max, ht₁_strict⟩ :=
            ih u hgwf.1 hu_lt (.leftChild :: stk) hres_u
          let lv := C.evalWire x u
          have hstep_mid :
              dfsStep C x ⟨.ascend lv, .leftChild :: stk⟩ = ⟨.descend, .rightChild lv :: stk⟩ := rfl
          have hres_v : resolveWire C (.rightChild lv :: stk) = v := by
            rw [resolveWire_cons, hres]
            simp only [stepDown, hget, hg]
          obtain ⟨t₂, ht₂_pos, ht₂_end, ht₂_max, ht₂_strict⟩ :=
            ih v hgwf.2 hv_lt (.rightChild lv :: stk) hres_v
          have h1 : dfsRun C x ⟨.descend, stk⟩ 1 = ⟨.descend, .leftChild :: stk⟩ := by
            rw [dfsRun_one, hstep0]
          have hmid_run :
              dfsRun C x ⟨.descend, stk⟩ (1 + t₁ + 1) = ⟨.descend, .rightChild lv :: stk⟩ := by
            rw [dfsRun_add, dfsRun_add, h1, ht₁_end, dfsRun_one]
            exact hstep_mid
          refine ⟨1 + t₁ + 1 + t₂ + 1, by omega, ?_, ?_, ?_⟩
          · rw [dfsRun_add, dfsRun_add, hmid_run, ht₂_end, dfsRun_one]
            simp only [dfsStep, hres, hget, hg, BorCircuit.evalWire, hev, lv]
          · intro k hk
            by_cases hk0 : k = 0
            · subst hk0; simp [dfsRun]
            · by_cases hk1 : k ≤ 1 + t₁
              · have hksub : k = 1 + (k - 1) := by omega
                rw [hksub, dfsRun_add, h1]
                have hle := ht₁_max (k - 1) (by omega)
                refine Nat.le_trans hle ?_
                simp only [List.length_cons, BorCircuit.depthWire]
                rw [hdp, Nat.add_assoc, Nat.add_comm 1]
                exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.le_max_left _ _) 1) _
              · by_cases hk2 : k ≤ 1 + t₁ + 1 + t₂
                · have hksub : k = (1 + t₁ + 1) + (k - (1 + t₁ + 1)) := by omega
                  rw [hksub, dfsRun_add, hmid_run]
                  have hle := ht₂_max (k - (1 + t₁ + 1)) (by omega)
                  refine Nat.le_trans hle ?_
                  simp only [List.length_cons, BorCircuit.depthWire]
                  rw [hdp, Nat.add_assoc, Nat.add_comm 1]
                  exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.le_max_right _ _) 1) _
                · have hkeq : k = 1 + t₁ + 1 + t₂ + 1 := by omega
                  subst hkeq
                  rw [dfsRun_add, dfsRun_add, hmid_run, ht₂_end, dfsRun_one]
                  simp only [dfsStep, hres, hget, hg]
                  exact Nat.le_add_right _ _
          · intro k hk0 hklt
            by_cases hk1 : k ≤ 1 + t₁
            · have hksub : k = 1 + (k - 1) := by omega
              rw [hksub, dfsRun_add, h1]
              by_cases hkm0 : k - 1 = 0
              · rw [hkm0]; simp [dfsRun]
              · by_cases hkmt : k - 1 < t₁
                · have hst := ht₁_strict (k - 1) (by omega) hkmt
                  simp only [List.length_cons] at hst
                  omega
                · have hkeq : k - 1 = t₁ := by omega
                  rw [hkeq, ht₁_end]
                  simp
            · have hksub : k = (1 + t₁ + 1) + (k - (1 + t₁ + 1)) := by omega
              rw [hksub, dfsRun_add, hmid_run]
              by_cases hkm0 : k - (1 + t₁ + 1) = 0
              · rw [hkm0]; simp [dfsRun]
              · by_cases hkmt : k - (1 + t₁ + 1) < t₂
                · have hst := ht₂_strict (k - (1 + t₁ + 1)) (by omega) hkmt
                  simp only [List.length_cons] at hst
                  omega
                · have hkeq : k - (1 + t₁ + 1) = t₂ := by omega
                  rw [hkeq, ht₂_end]
                  simp
      | or u v =>
          rw [hg] at hgwf hev hdp
          dsimp only at hgwf hev hdp
          have hu_lt : u < C.gates.length := Nat.lt_trans hgwf.1 hw
          have hv_lt : v < C.gates.length := Nat.lt_trans hgwf.2 hw
          have hstep0 : dfsStep C x ⟨.descend, stk⟩ = ⟨.descend, .leftChild :: stk⟩ := by
            simp only [dfsStep, hres, hget, hg]
          have hres_u : resolveWire C (.leftChild :: stk) = u := by
            rw [resolveWire_cons, hres]
            simp only [stepDown, hget, hg]
          obtain ⟨t₁, ht₁_pos, ht₁_end, ht₁_max, ht₁_strict⟩ :=
            ih u hgwf.1 hu_lt (.leftChild :: stk) hres_u
          let lv := C.evalWire x u
          have hstep_mid :
              dfsStep C x ⟨.ascend lv, .leftChild :: stk⟩ = ⟨.descend, .rightChild lv :: stk⟩ := rfl
          have hres_v : resolveWire C (.rightChild lv :: stk) = v := by
            rw [resolveWire_cons, hres]
            simp only [stepDown, hget, hg]
          obtain ⟨t₂, ht₂_pos, ht₂_end, ht₂_max, ht₂_strict⟩ :=
            ih v hgwf.2 hv_lt (.rightChild lv :: stk) hres_v
          have h1 : dfsRun C x ⟨.descend, stk⟩ 1 = ⟨.descend, .leftChild :: stk⟩ := by
            rw [dfsRun_one, hstep0]
          have hmid_run :
              dfsRun C x ⟨.descend, stk⟩ (1 + t₁ + 1) = ⟨.descend, .rightChild lv :: stk⟩ := by
            rw [dfsRun_add, dfsRun_add, h1, ht₁_end, dfsRun_one]
            exact hstep_mid
          refine ⟨1 + t₁ + 1 + t₂ + 1, by omega, ?_, ?_, ?_⟩
          · rw [dfsRun_add, dfsRun_add, hmid_run, ht₂_end, dfsRun_one]
            simp only [dfsStep, hres, hget, hg, BorCircuit.evalWire, hev, lv]
          · intro k hk
            by_cases hk0 : k = 0
            · subst hk0; simp [dfsRun]
            · by_cases hk1 : k ≤ 1 + t₁
              · have hksub : k = 1 + (k - 1) := by omega
                rw [hksub, dfsRun_add, h1]
                have hle := ht₁_max (k - 1) (by omega)
                refine Nat.le_trans hle ?_
                simp only [List.length_cons, BorCircuit.depthWire]
                rw [hdp, Nat.add_assoc, Nat.add_comm 1]
                exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.le_max_left _ _) 1) _
              · by_cases hk2 : k ≤ 1 + t₁ + 1 + t₂
                · have hksub : k = (1 + t₁ + 1) + (k - (1 + t₁ + 1)) := by omega
                  rw [hksub, dfsRun_add, hmid_run]
                  have hle := ht₂_max (k - (1 + t₁ + 1)) (by omega)
                  refine Nat.le_trans hle ?_
                  simp only [List.length_cons, BorCircuit.depthWire]
                  rw [hdp, Nat.add_assoc, Nat.add_comm 1]
                  exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.le_max_right _ _) 1) _
                · have hkeq : k = 1 + t₁ + 1 + t₂ + 1 := by omega
                  subst hkeq
                  rw [dfsRun_add, dfsRun_add, hmid_run, ht₂_end, dfsRun_one]
                  simp only [dfsStep, hres, hget, hg]
                  exact Nat.le_add_right _ _
          · intro k hk0 hklt
            by_cases hk1 : k ≤ 1 + t₁
            · have hksub : k = 1 + (k - 1) := by omega
              rw [hksub, dfsRun_add, h1]
              by_cases hkm0 : k - 1 = 0
              · rw [hkm0]; simp [dfsRun]
              · by_cases hkmt : k - 1 < t₁
                · have hst := ht₁_strict (k - 1) (by omega) hkmt
                  simp only [List.length_cons] at hst
                  omega
                · have hkeq : k - 1 = t₁ := by omega
                  rw [hkeq, ht₁_end]
                  simp
            · have hksub : k = (1 + t₁ + 1) + (k - (1 + t₁ + 1)) := by omega
              rw [hksub, dfsRun_add, hmid_run]
              by_cases hkm0 : k - (1 + t₁ + 1) = 0
              · rw [hkm0]; simp [dfsRun]
              · by_cases hkmt : k - (1 + t₁ + 1) < t₂
                · have hst := ht₂_strict (k - (1 + t₁ + 1)) (by omega) hkmt
                  simp only [List.length_cons] at hst
                  omega
                · have hkeq : k - (1 + t₁ + 1) = t₂ := by omega
                  rw [hkeq, ht₂_end]
                  simp

/-- **Stack-Evaluator Soundness and `≤ C.depth` Frame Invariant (`evalStack_sound_and_maxSpace`):**
For any well-formed circuit `C` and input `x`, Borodin's DFS stack evaluator halts at
`(ascend (C.eval x), [])`, never visits `(ascend _, [])` prematurely, and maintains
`stack.length ≤ C.depth` (at most `2 * C.depth` stack bits) at every step `k : Nat`. -/
theorem evalStack_sound_and_maxSpace {n : Nat} {C : BorCircuit n} (hwf : C.WellFormed)
    (x : Fin n → Bool) :
    (∃ t : Nat, dfsRun C x ⟨.descend, []⟩ t = ⟨.ascend (C.eval x), []⟩) ∧
    (∀ k : Nat, (dfsRun C x ⟨.descend, []⟩ k).stack.length ≤ C.depth) ∧
    ((∃ k : Nat, dfsRun C x ⟨.descend, []⟩ k = ⟨.ascend true, []⟩) ↔ C.eval x = true) := by
  obtain ⟨t, ht_pos, ht_end, ht_max, ht_strict⟩ :=
    dfsStep_eval_wire hwf x C.out hwf.1 [] rfl
  have hmax_all : ∀ k : Nat, (dfsRun C x ⟨.descend, []⟩ k).stack.length ≤ C.depth := by
    intro k
    by_cases hk : k ≤ t
    · simpa [BorCircuit.depth] using ht_max k hk
    · have hsub : k = t + (k - t) := by omega
      rw [hsub, dfsRun_add, ht_end, dfsRun_halt_fixed]
      simp
  refine ⟨⟨t, ht_end⟩, hmax_all, ?_⟩
  constructor
  · rintro ⟨k, hk⟩
    by_cases hkl : k < t
    · by_cases hk0 : k = 0
      · subst hk0; simp [dfsRun] at hk
      · have hpos := ht_strict k (by omega) hkl
        rw [hk] at hpos
        simp at hpos
    · have hsub : k = t + (k - t) := by omega
      rw [hsub, dfsRun_add, ht_end, dfsRun_halt_fixed] at hk
      injection hk with hmode _
      injection hmode
  · intro hev
    dsimp only [BorCircuit.eval] at hev
    exact ⟨t, by rw [ht_end, hev]⟩

/-! ## Section 5: Bijective `2 * D + 3`-Bit Encoding & Compilation to `SpaceMachine` -/

/-- `2`-bit code (`0..3`) for a single `DFSFrame`. -/
def frameCode : DFSFrame → Nat
  | .negChild => 0
  | .leftChild => 1
  | .rightChild false => 2
  | .rightChild true => 3

/-- Decode a `2`-bit code (`0..3`) back to a `DFSFrame`. -/
def codeToFrame : Nat → DFSFrame
  | 0 => .negChild
  | 1 => .leftChild
  | 2 => .rightChild false
  | _ => .rightChild true

/-- Round-trip inversion `codeToFrame (frameCode f) = f`. -/
theorem codeToFrame_frameCode (f : DFSFrame) : codeToFrame (frameCode f) = f := by
  cases f with
  | negChild => rfl
  | leftChild => rfl
  | rightChild b => cases b <;> rfl

/-- `frameCode f < 4` for every `DFSFrame`. -/
theorem frameCode_lt_four (f : DFSFrame) : frameCode f < 4 := by
  cases f with
  | negChild => decide
  | leftChild => decide
  | rightChild b => cases b <;> decide

/-- `2`-bit code (`0..2`) for a `DFSMode`. -/
def modeCode : DFSMode → Nat
  | .descend => 0
  | .ascend false => 1
  | .ascend true => 2

/-- Decode a `DFSMode` code (`0..2`), returning `none` on `3`. -/
def codeToMode : Nat → Option DFSMode
  | 0 => some .descend
  | 1 => some (.ascend false)
  | 2 => some (.ascend true)
  | _ => none

/-- Round-trip inversion `codeToMode (modeCode m) = some m`. -/
theorem codeToMode_modeCode (m : DFSMode) : codeToMode (modeCode m) = some m := by
  cases m with
  | descend => rfl
  | ascend b => cases b <;> rfl

/-- `modeCode m < 4` for every `DFSMode`. -/
theorem modeCode_lt_four (m : DFSMode) : modeCode m < 4 := by
  cases m with
  | descend => decide
  | ascend b => cases b <;> decide

/-- Sentinel-prefixed base-`4` encoding of a `DFSFrame` stack (`1` for `[]`, `4 * enc fs + code f`
for `f :: fs`). Uses strictly `≤ 2 * stk.length + 1` bits. -/
def encodeStack : List DFSFrame → Nat
  | [] => 1
  | f :: fs => 4 * encodeStack fs + frameCode f

/-- Decode a sentinel-prefixed base-`4` stack code with fuel `fuel`. -/
def decodeStackAux : Nat → Nat → Option (List DFSFrame)
  | _, 0 => none
  | _, 1 => some []
  | 0, _ => none
  | fuel + 1, k =>
      if k < 4 then none
      else
        match decodeStackAux fuel (k / 4) with
        | some fs => some (codeToFrame (k % 4) :: fs)
        | none => none

/-- `encodeStack stk ≥ 1` for every stack. -/
theorem encodeStack_pos (stk : List DFSFrame) : 1 ≤ encodeStack stk := by
  induction stk with
  | nil => decide
  | cons f fs ih =>
      dsimp only [encodeStack]
      omega

/-- Tight upper bound `encodeStack stk < 2 ^ (2 * stk.length + 1)`. -/
theorem encodeStack_lt (stk : List DFSFrame) : encodeStack stk < 2 ^ (2 * stk.length + 1) := by
  induction stk with
  | nil => decide
  | cons f fs ih =>
      have hf := frameCode_lt_four f
      have hpow : 2 ^ (2 * (f :: fs).length + 1) = 4 * 2 ^ (2 * fs.length + 1) := by
        simp only [List.length_cons]
        have hexp : 2 * (fs.length + 1) + 1 = (2 * fs.length + 1) + 2 := by ring
        rw [hexp, Nat.pow_add]
        ring
      rw [hpow]
      dsimp only [encodeStack]
      omega

/-- Exact round-trip decoding of `encodeStack` with fuel `≥ stk.length`. -/
theorem decodeStackAux_encodeStack (stk : List DFSFrame) (fuel : Nat) (hfuel : stk.length ≤ fuel) :
    decodeStackAux fuel (encodeStack stk) = some stk := by
  induction stk generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons f fs ih =>
      cases fuel with
      | zero => simp at hfuel
      | succ fuel =>
          have hpos := encodeStack_pos fs
          have hf := frameCode_lt_four f
          have hge4 : 4 ≤ encodeStack (f :: fs) := by
            dsimp only [encodeStack]; omega
          have hne0 : encodeStack (f :: fs) ≠ 0 := by omega
          have hne1 : encodeStack (f :: fs) ≠ 1 := by omega
          have hdiv : encodeStack (f :: fs) / 4 = encodeStack fs := by
            dsimp only [encodeStack]; omega
          have hmod : encodeStack (f :: fs) % 4 = frameCode f := by
            dsimp only [encodeStack]; omega
          have hstep :
              decodeStackAux (fuel + 1) (encodeStack (f :: fs)) =
                match decodeStackAux fuel (encodeStack (f :: fs) / 4) with
                | some rs => some (codeToFrame (encodeStack (f :: fs) % 4) :: rs)
                | none => none := by
            cases hk : encodeStack (f :: fs) with
            | zero => exact absurd hk hne0
            | succ k' =>
                cases k' with
                | zero => exact absurd hk hne1
                | succ k'' =>
                    have hne1' : ¬ (k'' + 1 + 1 = 1) := by omega
                    have hnotlt : ¬ (k'' + 2 < 4) := by omega
                    simp [decodeStackAux, hnotlt]
          rw [hstep, hdiv, hmod, ih fuel (by simp at hfuel; omega), codeToFrame_frameCode]

/-- Encode a `DFSState` into a natural number `< 2 ^ (2 * D + 3)` whenever `s.stack.length ≤ D`. -/
def encodeDFSState (s : DFSState) : Nat :=
  4 * encodeStack s.stack + modeCode s.mode

/-- Decode a `DFSState` from a natural number with stack-depth bound `D`. -/
def decodeDFSState (D : Nat) (k : Nat) : Option DFSState :=
  match codeToMode (k % 4), decodeStackAux D (k / 4) with
  | some m, some stk => some ⟨m, stk⟩
  | _, _ => none

/-- Tight bit-width bound: `encodeDFSState s < 2 ^ (2 * D + 3)` whenever `s.stack.length ≤ D`. -/
theorem encodeDFSState_lt (D : Nat) (s : DFSState) (hlen : s.stack.length ≤ D) :
    encodeDFSState s < 2 ^ (2 * D + 3) := by
  have hstk := encodeStack_lt s.stack
  have hmono : 2 ^ (2 * s.stack.length + 1) ≤ 2 ^ (2 * D + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hpow : 2 ^ (2 * D + 3) = 4 * 2 ^ (2 * D + 1) := by
    have hexp : 2 * D + 3 = (2 * D + 1) + 2 := by ring
    rw [hexp, Nat.pow_add]
    ring
  have hm := modeCode_lt_four s.mode
  dsimp only [encodeDFSState]
  omega

/-- Exact round-trip decoding of `encodeDFSState` for all stacks of length `≤ D`. -/
theorem decodeDFSState_encodeDFSState (D : Nat) (s : DFSState) (hlen : s.stack.length ≤ D) :
    decodeDFSState D (encodeDFSState s) = some s := by
  have hm := modeCode_lt_four s.mode
  have hdiv : encodeDFSState s / 4 = encodeStack s.stack := by
    dsimp only [encodeDFSState]; omega
  have hmod : encodeDFSState s % 4 = modeCode s.mode := by
    dsimp only [encodeDFSState]; omega
  unfold decodeDFSState
  rw [hdiv, hmod, codeToMode_modeCode, decodeStackAux_encodeStack s.stack D hlen]

/-- Clamp a `DFSState` into `Fin (2 ^ (2 * D + 3))`, falling back to `fallback` if out of range. -/
def encodeDFSStateFin (D : Nat) (s : DFSState) (fallback : Fin (2 ^ (2 * D + 3))) :
    Fin (2 ^ (2 * D + 3)) :=
  if h : encodeDFSState s < 2 ^ (2 * D + 3) then ⟨encodeDFSState s, h⟩ else fallback

/-- Deterministic `DetTransition` corresponding to `dfsStep C` on state index `u`. -/
def dfsDetTransition {n : Nat} (C : BorCircuit n) (u : Fin (2 ^ (2 * C.depth + 3))) :
    DetTransition n (2 ^ (2 * C.depth + 3)) :=
  match decodeDFSState C.depth u.val with
  | none => .unconditional u
  | some s =>
      match s.mode with
      | .descend =>
          match C.gates.getD (resolveWire C s.stack) (.const false) with
          | .const b => .unconditional (encodeDFSStateFin C.depth ⟨.ascend b, s.stack⟩ u)
          | .var i =>
              .branch i
                (encodeDFSStateFin C.depth ⟨.ascend false, s.stack⟩ u)
                (encodeDFSStateFin C.depth ⟨.ascend true, s.stack⟩ u)
          | .not _ => .unconditional (encodeDFSStateFin C.depth ⟨.descend, .negChild :: s.stack⟩ u)
          | .and _ _ => .unconditional (encodeDFSStateFin C.depth ⟨.descend, .leftChild :: s.stack⟩ u)
          | .or _ _ => .unconditional (encodeDFSStateFin C.depth ⟨.descend, .leftChild :: s.stack⟩ u)
      | .ascend v =>
          match s.stack with
          | [] => .unconditional (encodeDFSStateFin C.depth ⟨.ascend v, []⟩ u)
          | .negChild :: rest => .unconditional (encodeDFSStateFin C.depth ⟨.ascend (!v), rest⟩ u)
          | .leftChild :: rest =>
              .unconditional (encodeDFSStateFin C.depth ⟨.descend, .rightChild v :: rest⟩ u)
          | .rightChild lv :: rest =>
              match C.gates.getD (resolveWire C rest) (.const false) with
              | .and _ _ =>
                  .unconditional (encodeDFSStateFin C.depth ⟨.ascend (lv && v), rest⟩ u)
              | .or _ _ =>
                  .unconditional (encodeDFSStateFin C.depth ⟨.ascend (lv || v), rest⟩ u)
              | _ =>
                  .unconditional (encodeDFSStateFin C.depth ⟨.ascend v, rest⟩ u)

/-- **Borodin's DFS Space Machine (`dfsSpaceMachine`):**
Compiles any fan-in-2 Boolean circuit `C : BorCircuit n` into a deterministic `SpaceMachine n`
with `space = 2 * C.depth + 3` bits (`numConfigs = 2 ^ (2 * C.depth + 3)`). -/
def dfsSpaceMachine {n : Nat} (C : BorCircuit n) : SpaceMachine n where
  numConfigs := 2 ^ (2 * C.depth + 3)
  space := 2 * C.depth + 3
  configs_le := Nat.le_refl _
  start := ⟨encodeDFSState ⟨.descend, []⟩, encodeDFSState_lt C.depth ⟨.descend, []⟩ (Nat.zero_le _)⟩
  accept :=
    ⟨encodeDFSState ⟨.ascend true, []⟩, encodeDFSState_lt C.depth ⟨.ascend true, []⟩ (Nat.zero_le _)⟩
  trans := dfsDetTransition C

private theorem dfsSpaceMachine_step_eq {n : Nat} (C : BorCircuit n) (x : Fin n → Bool)
    (s : DFSState) (hs : s.stack.length ≤ C.depth)
    (hnext : (dfsStep C x s).stack.length ≤ C.depth) :
    (dfsSpaceMachine C).step x ⟨encodeDFSState s, encodeDFSState_lt C.depth s hs⟩ =
      ⟨encodeDFSState (dfsStep C x s), encodeDFSState_lt C.depth (dfsStep C x s) hnext⟩ := by
  apply Fin.ext
  dsimp only [SpaceMachine.step, dfsSpaceMachine, dfsDetTransition]
  rw [decodeDFSState_encodeDFSState C.depth s hs]
  have hfin : ∀ s' (h' : s'.stack.length ≤ C.depth) (fb : Fin (2 ^ (2 * C.depth + 3))),
      (encodeDFSStateFin C.depth s' fb).val = encodeDFSState s' := by
    intro s' h' fb
    unfold encodeDFSStateFin
    split
    · rfl
    · rename_i hneg; exact absurd (encodeDFSState_lt C.depth s' h') hneg
  rcases s with ⟨m, stk⟩
  cases m with
  | descend =>
      dsimp only [dfsStep] at hnext ⊢
      cases hg : C.gates.getD (resolveWire C stk) (.const false) with
      | const b =>
          simp only [hg, DetTransition.step] at hnext ⊢
          exact hfin _ hnext _
      | var i =>
          simp only [hg, DetTransition.step] at hnext ⊢
          cases hx : x i
          · simp only [Bool.false_eq_true, ↓reduceIte] at hnext ⊢
            exact hfin _ hnext _
          · simp only [↓reduceIte] at hnext ⊢
            exact hfin _ hnext _
      | not u =>
          simp only [hg, DetTransition.step] at hnext ⊢
          exact hfin _ hnext _
      | and u v =>
          simp only [hg, DetTransition.step] at hnext ⊢
          exact hfin _ hnext _
      | or u v =>
          simp only [hg, DetTransition.step] at hnext ⊢
          exact hfin _ hnext _
  | ascend v =>
      dsimp only [dfsStep] at hnext ⊢
      cases stk with
      | nil =>
          dsimp only [DetTransition.step]
          exact hfin _ hnext _
      | cons f rest =>
          cases f with
          | negChild =>
              dsimp only [DetTransition.step]
              exact hfin _ hnext _
          | leftChild =>
              dsimp only [DetTransition.step]
              exact hfin _ hnext _
          | rightChild lv =>
              dsimp only at hnext ⊢
              cases hg : C.gates.getD (resolveWire C rest) (.const false) with
              | const _ => simp only [hg, DetTransition.step] at hnext ⊢; exact hfin _ hnext _
              | var _ => simp only [hg, DetTransition.step] at hnext ⊢; exact hfin _ hnext _
              | not _ => simp only [hg, DetTransition.step] at hnext ⊢; exact hfin _ hnext _
              | and _ _ => simp only [hg, DetTransition.step] at hnext ⊢; exact hfin _ hnext _
              | or _ _ => simp only [hg, DetTransition.step] at hnext ⊢; exact hfin _ hnext _

/-- Exact lockstep simulation between `dfsSpaceMachine C` and `dfsRun C`. -/
theorem dfsSpaceMachine_run_eq {n : Nat} {C : BorCircuit n} (hwf : C.WellFormed)
    (x : Fin n → Bool) (k : Nat) :
    (dfsSpaceMachine C).run x k =
      ⟨encodeDFSState (dfsRun C x ⟨.descend, []⟩ k),
        encodeDFSState_lt C.depth _ ((evalStack_sound_and_maxSpace hwf x).2.1 k)⟩ := by
  have hinv := (evalStack_sound_and_maxSpace hwf x).2.1
  have hgen : ∀ (k : Nat) (s : DFSState) (hbound : ∀ j ≤ k, (dfsRun C x s j).stack.length ≤ C.depth),
      (dfsSpaceMachine C).runFrom x ⟨encodeDFSState s, encodeDFSState_lt C.depth s (hbound 0 (Nat.zero_le _))⟩ k =
        ⟨encodeDFSState (dfsRun C x s k), encodeDFSState_lt C.depth (dfsRun C x s k) (hbound k (Nat.le_refl _))⟩ := by
    intro k
    induction k with
    | zero => intro s _; rfl
    | succ k ih =>
        intro s hbound
        dsimp only [SpaceMachine.runFrom, dfsRun]
        have hstep := dfsSpaceMachine_step_eq C x s (hbound 0 (Nat.zero_le _)) (hbound 1 (by omega))
        rw [hstep]
        exact ih (dfsStep C x s) (fun j hj => hbound (j + 1) (by omega))
  exact hgen k ⟨.descend, []⟩ (fun j _ => hinv j)

/-- **Borodin's Theorem 1 (`borodin77_depth_subseteq_dspace`):**
Every well-formed fan-in-2 Boolean circuit `C : BorCircuit n` of depth `D` is simulated exactly by
the deterministic `SpaceMachine` `dfsSpaceMachine C` using strictly `2 * D + 3` bits of space
(`2 * D` stack bits + `3` mode/sentinel bits). -/
theorem borodin77_depth_subseteq_dspace {n : Nat} {C : BorCircuit n} (hwf : C.WellFormed) :
    (dfsSpaceMachine C).space = 2 * C.depth + 3 ∧
    ∀ x : Fin n → Bool, (dfsSpaceMachine C).accepts x ↔ C.eval x = true := by
  refine ⟨rfl, fun x => ?_⟩
  have hsound := (evalStack_sound_and_maxSpace hwf x).2.2
  rw [← hsound]
  constructor
  · rintro ⟨k, hk⟩
    rw [dfsSpaceMachine_run_eq hwf x k] at hk
    have hval : encodeDFSState (dfsRun C x ⟨.descend, []⟩ k) = encodeDFSState ⟨.ascend true, []⟩ :=
      congrArg Fin.val hk
    have hdec := congrArg (decodeDFSState C.depth) hval
    rw [decodeDFSState_encodeDFSState C.depth _ ((evalStack_sound_and_maxSpace hwf x).2.1 k),
      decodeDFSState_encodeDFSState C.depth _ (Nat.zero_le _)] at hdec
    injection hdec with hs
    exact ⟨k, hs⟩
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [dfsSpaceMachine_run_eq hwf x k]
    apply Fin.ext
    dsimp only [dfsSpaceMachine]
    rw [hk]

/-- Total worktape bit budget when `resolveWire` is additionally executed with an explicit
`⌈log₂(C.size + 1)⌉`-bit wire-index register on a uniform circuit description. -/
def explicitDagWorktapeBits {n : Nat} (C : BorCircuit n) : Nat :=
  2 * C.depth + Nat.clog 2 (C.size + 1) + 3

/-- For polynomial-size `O(log n)`-depth circuits (`NC¹`), the explicit-register worktape budget
`2 * C.depth + ⌈log₂(C.size + 1)⌉ + 3` is `O(log n)` (`U-NC¹ ⊆ L`). -/
theorem explicitDagWorktapeBits_nc1_log {n cs ks cd : Nat} (C : BorCircuit n)
    (hsize : C.size ≤ cs * (n + 2) ^ ks)
    (hdepth : C.depth ≤ cd * (Nat.log2 (n + 2) + 1)) :
    explicitDagWorktapeBits C ≤
      (2 * cd + ks + Nat.clog 2 (cs + 2) + 4) * (Nat.log2 (n + 2) + 1) := by
  unfold explicitDagWorktapeBits
  have hlog_ge : 1 ≤ Nat.log2 (n + 2) + 1 := by omega
  have hpow_n : n + 2 ≤ 2 ^ (Nat.log2 (n + 2) + 1) := by
    have hlt := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (n + 2)
    rw [← Nat.log2_eq_log_two] at hlt
    omega
  have hpow_nk : (n + 2) ^ ks ≤ 2 ^ (ks * (Nat.log2 (n + 2) + 1)) := by
    calc (n + 2) ^ ks ≤ (2 ^ (Nat.log2 (n + 2) + 1)) ^ ks := Nat.pow_le_pow_left hpow_n ks
      _ = 2 ^ ((Nat.log2 (n + 2) + 1) * ks) := (Nat.pow_mul 2 _ _).symm
      _ = 2 ^ (ks * (Nat.log2 (n + 2) + 1)) := by rw [Nat.mul_comm]
  have hpow_cs : cs + 2 ≤ 2 ^ Nat.clog 2 (cs + 2) := Nat.le_pow_clog (by omega) (cs + 2)
  have hsz1 : C.size + 1 ≤ (cs + 2) * (n + 2) ^ ks := by
    have h1 : 1 ≤ (n + 2) ^ ks := Nat.pow_pos (by omega)
    calc C.size + 1 ≤ cs * (n + 2) ^ ks + 1 := by omega
      _ ≤ cs * (n + 2) ^ ks + 2 * (n + 2) ^ ks := by omega
      _ = (cs + 2) * (n + 2) ^ ks := by ring
  have hsz_pow : C.size + 1 ≤ 2 ^ (Nat.clog 2 (cs + 2) + ks * (Nat.log2 (n + 2) + 1)) := by
    calc C.size + 1 ≤ (cs + 2) * (n + 2) ^ ks := hsz1
      _ ≤ 2 ^ Nat.clog 2 (cs + 2) * 2 ^ (ks * (Nat.log2 (n + 2) + 1)) :=
          Nat.mul_le_mul hpow_cs hpow_nk
      _ = 2 ^ (Nat.clog 2 (cs + 2) + ks * (Nat.log2 (n + 2) + 1)) := (Nat.pow_add 2 _ _).symm
  have hclog : Nat.clog 2 (C.size + 1) ≤ Nat.clog 2 (cs + 2) + ks * (Nat.log2 (n + 2) + 1) :=
    Nat.clog_le_of_le_pow hsz_pow
  have hclog_cs : Nat.clog 2 (cs + 2) ≤ Nat.clog 2 (cs + 2) * (Nat.log2 (n + 2) + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have h3 : 3 ≤ 4 * (Nat.log2 (n + 2) + 1) := by omega
  have hlin :
      (2 * cd + ks + Nat.clog 2 (cs + 2) + 4) * (Nat.log2 (n + 2) + 1) =
        2 * (cd * (Nat.log2 (n + 2) + 1)) + ks * (Nat.log2 (n + 2) + 1) +
        Nat.clog 2 (cs + 2) * (Nat.log2 (n + 2) + 1) + 4 * (Nat.log2 (n + 2) + 1) := by ring
  omega

end PNP.Borodin77DepthSpaceCore
