/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Krajicek97CommInterpCore

/-!
# Krajíček (1997) Communication `DAG`-Protocols & Monotone Circuit Feasible Interpolation

This module formalizes Theorems 5.2 and 6.1 of Jan Krajíček, *Interpolation Theorems, Lower Bounds
for Proof Systems, and Independence Results for Bounded Arithmetic*, *The Journal of Symbolic Logic*
62(2):457–486, 1997 (`doi:10.2307/2275541`), together with the tree-like formula trade-off:

1. **Krajíček's `S`-Size, `c`-Bit Communication `DAG`-Protocol (`Section 1`):**
   - `CommDAGLeaf n` and `CommDAGProtocol α β n`: topologically ordered DAGs of `DetCommProto`
     local communication trees of depth `≤ c`, certified by feasible rectangles (`LocalRectOK`,
     `SolvesDisjointMono`) and verified operationally (`CommDAGProtocol.exec_solves`).

2. **Theorem B Core: `CommDAGProtocol` → `MonotoneCircuit` of Size `≤ S · 2 ^ c` (`Section 2`):**
   - `CommDAGProtocol.toMonotoneCircuit` compiles every Alice node to `MonoGate.or` and every Bob
     node to `MonoGate.and`, proving `commDAGProtocol_to_monotoneCircuit`: well-formedness, exact
     gate count `C.size = P.totalGates ≤ P.size * 2 ^ c`, and separation of `(U, V)`.

3. **Theorem A: DAG Semantic Proofs → `CommDAGProtocol` & Monotone Circuits (`Section 3`):**
   - **Single-state `c`-bit monotone-step semantic proofs (`krajicek_step_comm_semantic_to_commDAG`,
     `krajicek_step_comm_semantic_to_monotoneCircuit`):** exact `S`-node, `c`-bit protocol and
     `≤ S * 2 ^ c` monotone Boolean circuit.
   - **Resolution (`krajicek_dagRes_to_commDAG`, `krajicek_dagRes_monotone_circuit`):** `2`-bit
     `S`-node protocol yielding a monotone circuit of size `≤ 2 * S`.
   - **General arbitrary `c`-bit line-communication DAG semantic proofs
     (`krajicek_general_dag_semantic_to_commDAG`, `krajicek_general_dag_semantic_to_monotoneCircuit`):**
     any size-`S` DAG semantic proof with `HasCommCost L c` on every line and `c_ax`-bit monotone
     KW leaf resolvers on `axA` leaves compiles into a `CommDAGProtocol` of size `S * 2 ^ c + 1`
     and a monotone Boolean circuit of size `≤ S * 2 ^ (c + max (2 * c) c_ax) + 2 ^ c`.

4. **Theorem B2: Krajíček's `CP*` Monotone Boolean Circuit Interpolation (`Section 4`):**
   - Self-contained constructive Batcher bitonic merge (`monoBitonicMerge`, exact 0–1 sorting
     proof `monoBitonicMerge_eval_sorted`) over `MonotoneCircuit` wires (`r * 2 ^ r` gates).
   - `krajicek_cpStar_monotone_circuit`: compiles any weight-`W` Cutting Planes refutation (`CP*`,
     `CPStarBound π W`) of a monotone `SplitCNF` (`S.zPosOnlyInA`) into a well-formed Boolean
     `MonotoneCircuit nZ` of near-linear size `≤ π.size * (2 * (r + 1) * 2 ^ r + nZ)` where
     `r = Nat.clog 2 (3 * (W * nA) + 1)` (i.e. `O(S * ((W * nA + 1) * log (W * nA + 2) + nZ))`,
     without needing Pudlák's monotone real circuits).

5. **Theorem C: Tree-Like vs. DAG Trade-Off (`Section 5`):**
   - `detCommProtoToMonoFormula` and `krajicek_tree_semantic_monotone_formula`: every size-`S`
     tree-like semantic proof with `c`-bit lines and `c_ax`-bit `axA` resolvers compiles into a
     separating `MonoFormula n` of depth `≤ 4 * c * (Nat.log 2 S + 1) + c_ax` and leaf count
     `≤ 2 ^ (4 * c + c_ax) * S ^ (4 * c)`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.Krajicek97MonotoneFeasInterpCore

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.MonotoneKWAndRazborovBarrier
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons intSum_append intSum_congr
  intSum_add intSum_const)
open PNP.Krajicek97CommInterpCore

/-! ## Section 1: Krajíček's `S`-Size, `c`-Bit Communication `DAG`-Protocol (`CommDAGProtocol`) -/

/-- Leaf action of a local tree inside a `CommDAGProtocol`. -/
inductive CommDAGLeaf (n : Nat) where
  -- Output a separating coordinate `i : Fin n`.
  | out (i : Fin n)
  -- Terminate with constant `b` (valid when one side of the rectangle is empty).
  | const (b : Bool)
  -- Jump to an earlier DAG node `j < k`.
  | goto (j : Nat)
  deriving DecidableEq, Repr

/-- **Krajíček's Communication `DAG`-Protocol (`CommDAGProtocol α β n`):**
A topologically ordered list of `S` local communication trees (`nodes[k]` may only jump to `j < k`)
with designated root node `root < nodes.length`. -/
structure CommDAGProtocol (α β : Type) (n : Nat) where
  -- Local communication trees indexed `0, …, S - 1`.
  nodes : List (DetCommProto α β (CommDAGLeaf n))
  -- Starting node index.
  root : Nat
  -- Root lies in bounds.
  root_lt : root < nodes.length

/-- Number of DAG nodes `S` in a `CommDAGProtocol`. -/
def CommDAGProtocol.size {α β : Type} {n : Nat} (P : CommDAGProtocol α β n) : Nat :=
  P.nodes.length

/-- Every local tree in `P` communicates at most `c` bits. -/
def CommDAGProtocol.MaxBits {α β : Type} {n : Nat} (P : CommDAGProtocol α β n) (c : Nat) : Prop :=
  ∀ t ∈ P.nodes, t.depth ≤ c

/-- Total number of internal communication nodes across all local trees in `P`. -/
def CommDAGProtocol.totalGates {α β : Type} {n : Nat} (P : CommDAGProtocol α β n) : Nat :=
  P.nodes.foldl (fun acc t => acc + t.cost) 0

private theorem foldl_cost_shift {α β : Type} {n : Nat}
    (ts : List (DetCommProto α β (CommDAGLeaf n))) (acc : Nat) :
    ts.foldl (fun a t => a + t.cost) acc = acc + ts.foldl (fun a t => a + t.cost) 0 := by
  induction ts generalizing acc with
  | nil => simp
  | cons t ts ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (acc + t.cost), ih t.cost, Nat.add_assoc]

/-- **Size-vs.-Bits Bound:** an `S`-node `CommDAGProtocol` with `≤ c` bits per node has at most
`S * 2 ^ c` total gates (`totalGates + size ≤ size * 2 ^ c`). -/
theorem CommDAGProtocol.totalGates_le_size_mul_two_pow {α β : Type} {n : Nat}
    (P : CommDAGProtocol α β n) (c : Nat) (hbits : P.MaxBits c) :
    P.totalGates ≤ P.size * 2 ^ c := by
  suffices ∀ ts : List (DetCommProto α β (CommDAGLeaf n)),
      (∀ t ∈ ts, t.depth ≤ c) → ts.foldl (fun a t => a + t.cost) 0 ≤ ts.length * 2 ^ c from
    this P.nodes hbits
  intro ts hts
  induction ts with
  | nil => simp
  | cons t ts ih =>
      rw [List.foldl_cons, Nat.zero_add, foldl_cost_shift, List.length_cons, Nat.succ_mul]
      have ht := t.cost_add_one_le
      have hpow : 2 ^ t.depth ≤ 2 ^ c :=
        Nat.pow_le_pow_right (by decide) (hts t List.mem_cons_self)
      have hrest := ih (fun t' ht' => hts t' (List.mem_cons_of_mem _ ht'))
      omega

/-- Local feasible-rectangle soundness for one local tree at DAG node `k` solving the monotone
Karchmer–Wigderson game `(pa, pb)`. -/
def LocalRectOK {α β : Type} {n : Nat}
    (pa : α → Assignment n) (pb : β → Assignment n)
    (X : Nat → α → Prop) (Y : Nat → β → Prop) (k : Nat) :
    DetCommProto α β (CommDAGLeaf n) → (α → Prop) → (β → Prop) → Prop
  | .out (.out i), A, B =>
      (∀ a, A a → pa a i = true) ∧ (∀ b, B b → pb b i = false)
  | .out (.const true), _, B => ∀ b, ¬ B b
  | .out (.const false), A, _ => ∀ a, ¬ A a
  | .out (.goto j), A, B =>
      j < k ∧ (∀ a, A a → X j a) ∧ (∀ b, B b → Y j b)
  | .alice bit l r, A, B =>
      LocalRectOK pa pb X Y k l (fun a => A a ∧ bit a = false) B ∧
      LocalRectOK pa pb X Y k r (fun a => A a ∧ bit a = true) B
  | .bob bit l r, A, B =>
      LocalRectOK pa pb X Y k l A (fun b => B b ∧ bit b = false) ∧
      LocalRectOK pa pb X Y k r A (fun b => B b ∧ bit b = true)

/-- Feasible-rectangle certification that `P` solves the monotone disjoint-pair game `(U, V)`
under projections `pa, pb`. -/
def CommDAGProtocol.SolvesDisjointMono {α β : Type} {n : Nat} (P : CommDAGProtocol α β n)
    (pa : α → Assignment n) (pb : β → Assignment n) (U : α → Prop) (V : β → Prop) : Prop :=
  ∃ (X : Nat → α → Prop) (Y : Nat → β → Prop),
    (∀ a, U a → X P.root a) ∧
    (∀ b, V b → Y P.root b) ∧
    ∀ (k : Nat) (hk : k < P.nodes.length),
      LocalRectOK pa pb X Y k (P.nodes[k]'hk) (X k) (Y k)

/-- Operational execution of a `CommDAGProtocol` starting at node `k` with step budget `fuel`. -/
def CommDAGProtocol.exec {α β : Type} {n : Nat} (P : CommDAGProtocol α β n) (a : α) (b : β) :
    Nat → Nat → Option (Fin n)
  | 0, _ => none
  | fuel + 1, k =>
      match P.nodes[k]? with
      | none => none
      | some t =>
          match t.run a b with
          | .out i => some i
          | .const _ => none
          | .goto j => P.exec a b fuel j

private theorem localRectOK_run {α β : Type} {n : Nat}
    {pa : α → Assignment n} {pb : β → Assignment n}
    {X : Nat → α → Prop} {Y : Nat → β → Prop} {k : Nat} :
    ∀ {t : DetCommProto α β (CommDAGLeaf n)} {A : α → Prop} {B : β → Prop},
      LocalRectOK pa pb X Y k t A B →
      ∀ {a : α} {b : β}, A a → B b →
        match t.run a b with
        | .out i => pa a i = true ∧ pb b i = false
        | .const _ => False
        | .goto j => j < k ∧ X j a ∧ Y j b
  | .out (.out i), _, _, h, _, _, ha, hb => ⟨h.1 _ ha, h.2 _ hb⟩
  | .out (.const true), _, _, h, _, _, _, hb => h _ hb
  | .out (.const false), _, _, h, _, _, ha, _ => h _ ha
  | .out (.goto j), _, _, h, _, _, ha, hb => ⟨h.1, h.2.1 _ ha, h.2.2 _ hb⟩
  | .alice bit l r, _, _, ⟨hl, hr⟩, a, b, ha, hb => by
      dsimp only [DetCommProto.run]
      cases hbit : bit a with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact localRectOK_run hl ⟨ha, hbit⟩ hb
      | true =>
          simp only [↓reduceIte]
          exact localRectOK_run hr ⟨ha, hbit⟩ hb
  | .bob bit l r, _, _, ⟨hl, hr⟩, a, b, ha, hb => by
      dsimp only [DetCommProto.run]
      cases hbit : bit b with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact localRectOK_run hl ha ⟨hb, hbit⟩
      | true =>
          simp only [↓reduceIte]
          exact localRectOK_run hr ha ⟨hb, hbit⟩

/-- **Operational Soundness of `CommDAGProtocol`:** every rectangle-certified `CommDAGProtocol`
terminates within `P.root + 1` DAG transitions on every `(a, b) ∈ U × V` and outputs a monotone
witness coordinate `i` with `pa a i = true ∧ pb b i = false`. -/
theorem CommDAGProtocol.exec_solves {α β : Type} {n : Nat} {P : CommDAGProtocol α β n}
    {pa : α → Assignment n} {pb : β → Assignment n} {U : α → Prop} {V : β → Prop}
    (hsol : P.SolvesDisjointMono pa pb U V) {a : α} {b : β} (ha : U a) (hb : V b) :
    ∃ i : Fin n, P.exec a b (P.root + 1) P.root = some i ∧ pa a i = true ∧ pb b i = false := by
  obtain ⟨X, Y, hU, hV, hnodes⟩ := hsol
  suffices ∀ (fuel k : Nat), k < fuel → k < P.nodes.length → X k a → Y k b →
      ∃ i : Fin n, P.exec a b fuel k = some i ∧ pa a i = true ∧ pb b i = false from
    this (P.root + 1) P.root (Nat.lt_succ_self _) P.root_lt (hU a ha) (hV b hb)
  intro fuel
  induction fuel with
  | zero => intro k hk; omega
  | succ fuel ih =>
      intro k hkf hklen hXk hYk
      dsimp only [CommDAGProtocol.exec]
      rw [List.getElem?_eq_getElem hklen]
      have hrun := localRectOK_run (hnodes k hklen) hXk hYk
      cases hres : (P.nodes[k]'hklen).run a b with
      | out i =>
          simp only [hres] at hrun ⊢
          exact ⟨i, rfl, hrun.1, hrun.2⟩
      | const _ =>
          rw [hres] at hrun
          exact False.elim hrun
      | goto j =>
          simp only [hres] at hrun ⊢
          exact ih j (by omega) (Nat.lt_trans hrun.1 hklen) hrun.2.1 hrun.2.2

/-! ## Section 2: Theorem B Core — `CommDAGProtocol` → `MonotoneCircuit` (`≤ S · 2 ^ c`) -/

/-- Compile one local communication tree into monotone gates (`OR` for Alice, `AND` for Bob),
referencing previously compiled DAG node wires in `wires`. -/
def compileLocalMono {α β : Type} {n : Nat} (wires : List (MonoWire n))
    (gates : List (MonoGate n)) : DetCommProto α β (CommDAGLeaf n) → List (MonoGate n) × MonoWire n
  | .out (.out i) => (gates, .var i)
  | .out (.const b) => (gates, .const b)
  | .out (.goto j) => (gates, wires.getD j (.const false))
  | .alice _ l r =>
      let (g1, w1) := compileLocalMono wires gates l
      let (g2, w2) := compileLocalMono wires g1 r
      (g2 ++ [.or w1 w2], .gate g2.length)
  | .bob _ l r =>
      let (g1, w1) := compileLocalMono wires gates l
      let (g2, w2) := compileLocalMono wires g1 r
      (g2 ++ [.and w1 w2], .gate g2.length)

private theorem compileLocalMono_prefix {α β : Type} {n : Nat} (wires : List (MonoWire n)) :
    ∀ (t : DetCommProto α β (CommDAGLeaf n)) (gates : List (MonoGate n)),
      ∃ extra : List (MonoGate n),
        (compileLocalMono wires gates t).1 = gates ++ extra ∧ extra.length = t.cost
  | .out (.out _), gates => ⟨[], (List.append_nil _).symm, rfl⟩
  | .out (.const _), gates => ⟨[], (List.append_nil _).symm, rfl⟩
  | .out (.goto _), gates => ⟨[], (List.append_nil _).symm, rfl⟩
  | .alice _ l r, gates => by
      dsimp only [compileLocalMono, DetCommProto.cost]
      obtain ⟨e1, h1, hlen1⟩ := compileLocalMono_prefix wires l gates
      obtain ⟨e2, h2, hlen2⟩ := compileLocalMono_prefix wires r (compileLocalMono wires gates l).1
      refine ⟨e1 ++ e2 ++ [.or (compileLocalMono wires gates l).2
          (compileLocalMono wires (compileLocalMono wires gates l).1 r).2], ?_, ?_⟩
      · rw [h2, h1]; simp [List.append_assoc]
      · simp [hlen1, hlen2]; omega
  | .bob _ l r, gates => by
      dsimp only [compileLocalMono, DetCommProto.cost]
      obtain ⟨e1, h1, hlen1⟩ := compileLocalMono_prefix wires l gates
      obtain ⟨e2, h2, hlen2⟩ := compileLocalMono_prefix wires r (compileLocalMono wires gates l).1
      refine ⟨e1 ++ e2 ++ [.and (compileLocalMono wires gates l).2
          (compileLocalMono wires (compileLocalMono wires gates l).1 r).2], ?_, ?_⟩
      · rw [h2, h1]; simp [List.append_assoc]
      · simp [hlen1, hlen2]; omega

private theorem append1_monoGates_valid {n : Nat} {gs : List (MonoGate n)} {g : MonoGate n}
    (hgs : ∀ (i : Nat) (hi : i < gs.length), gs[i].valid i = true)
    (hg : g.valid gs.length = true) :
    ∀ (i : Nat) (hi : i < (gs ++ [g]).length),
      (GetElem.getElem (gs ++ [g]) i hi).valid i = true := by
  intro i hi
  by_cases hlt : i < gs.length
  · rw [List.getElem_append_left hlt]; exact hgs i hlt
  · have heq : i = gs.length := by rw [List.length_append, List.length_singleton] at hi; omega
    subst heq
    rw [List.getElem_append_right (Nat.le_refl _)]
    simpa using hg

private theorem compileLocalMono_wf {α β : Type} {n : Nat} (wires : List (MonoWire n)) :
    ∀ (t : DetCommProto α β (CommDAGLeaf n)) (gates : List (MonoGate n)),
      (∀ w ∈ wires, w.valid gates.length = true) →
      (∀ (i : Nat) (hi : i < gates.length), gates[i].valid i = true) →
      let res := compileLocalMono wires gates t
      res.2.valid res.1.length = true ∧
      (∀ (i : Nat) (hi : i < res.1.length), res.1[i].valid i = true)
  | .out (.out _), gates, _, hG => ⟨rfl, hG⟩
  | .out (.const _), gates, _, hG => ⟨rfl, hG⟩
  | .out (.goto j), gates, hW, hG => by
      dsimp only [compileLocalMono]
      by_cases hj : j < wires.length
      · have hmem : wires.getD j (.const false) ∈ wires := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
          exact List.getElem_mem hj
        exact ⟨hW _ hmem, hG⟩
      · have hnone : wires[j]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hj)
        rw [List.getD_eq_getElem?_getD, hnone, Option.getD_none]
        exact ⟨rfl, hG⟩
  | .alice _ l r, gates, hW, hG => by
      dsimp only [compileLocalMono]
      obtain ⟨e1, h1, _⟩ := compileLocalMono_prefix wires l gates
      obtain ⟨hw1, hG1⟩ := compileLocalMono_wf wires l gates hW hG
      have hlen1 : gates.length ≤ (compileLocalMono wires gates l).1.length := by
        rw [h1, List.length_append]; omega
      have hW1 : ∀ w ∈ wires, w.valid (compileLocalMono wires gates l).1.length = true :=
        fun w hw => MonoWire.valid_mono hlen1 (hW w hw)
      obtain ⟨e2, h2, _⟩ := compileLocalMono_prefix wires r (compileLocalMono wires gates l).1
      obtain ⟨hw2, hG2⟩ := compileLocalMono_wf wires r (compileLocalMono wires gates l).1 hW1 hG1
      have hlen2 : (compileLocalMono wires gates l).1.length ≤
          (compileLocalMono wires (compileLocalMono wires gates l).1 r).1.length := by
        rw [h2, List.length_append]; omega
      have hw1' : (compileLocalMono wires gates l).2.valid
          (compileLocalMono wires (compileLocalMono wires gates l).1 r).1.length = true :=
        MonoWire.valid_mono hlen2 hw1
      refine ⟨by simp [MonoWire.valid], append1_monoGates_valid hG2 ?_⟩
      simp only [MonoGate.valid, hw1', hw2, Bool.and_self]
  | .bob _ l r, gates, hW, hG => by
      dsimp only [compileLocalMono]
      obtain ⟨e1, h1, _⟩ := compileLocalMono_prefix wires l gates
      obtain ⟨hw1, hG1⟩ := compileLocalMono_wf wires l gates hW hG
      have hlen1 : gates.length ≤ (compileLocalMono wires gates l).1.length := by
        rw [h1, List.length_append]; omega
      have hW1 : ∀ w ∈ wires, w.valid (compileLocalMono wires gates l).1.length = true :=
        fun w hw => MonoWire.valid_mono hlen1 (hW w hw)
      obtain ⟨e2, h2, _⟩ := compileLocalMono_prefix wires r (compileLocalMono wires gates l).1
      obtain ⟨hw2, hG2⟩ := compileLocalMono_wf wires r (compileLocalMono wires gates l).1 hW1 hG1
      have hlen2 : (compileLocalMono wires gates l).1.length ≤
          (compileLocalMono wires (compileLocalMono wires gates l).1 r).1.length := by
        rw [h2, List.length_append]; omega
      have hw1' : (compileLocalMono wires gates l).2.valid
          (compileLocalMono wires (compileLocalMono wires gates l).1 r).1.length = true :=
        MonoWire.valid_mono hlen2 hw1
      refine ⟨by simp [MonoWire.valid], append1_monoGates_valid hG2 ?_⟩
      simp only [MonoGate.valid, hw1', hw2, Bool.and_self]

private theorem compileLocalMono_eval {α β : Type} {n : Nat}
    {pa : α → Assignment n} {pb : β → Assignment n}
    {X : Nat → α → Prop} {Y : Nat → β → Prop} {k : Nat}
    (wires : List (MonoWire n)) (hlenW : wires.length = k) :
    ∀ (t : DetCommProto α β (CommDAGLeaf n)) (gates : List (MonoGate n))
      (A : α → Prop) (B : β → Prop),
      (∀ w ∈ wires, w.valid gates.length = true) →
      (∀ (i : Nat) (hi : i < gates.length), gates[i].valid i = true) →
      (∀ j, j < k →
        (∀ a, X j a → (wires.getD j (.const false)).eval (pa a) (evalMonoGates (pa a) gates []) =
          true) ∧
        (∀ b, Y j b → (wires.getD j (.const false)).eval (pb b) (evalMonoGates (pb b) gates []) =
          false)) →
      LocalRectOK pa pb X Y k t A B →
      let res := compileLocalMono wires gates t
      (∀ a, A a → res.2.eval (pa a) (evalMonoGates (pa a) res.1 []) = true) ∧
      (∀ b, B b → res.2.eval (pb b) (evalMonoGates (pb b) res.1 []) = false) := by
  intro t
  induction t with
  | out lf =>
      intro gates A B _ _ hinv hok
      cases lf with
      | out i => exact ⟨fun a ha => hok.1 a ha, fun b hb => hok.2 b hb⟩
      | const b =>
          cases b with
          | true => exact ⟨fun _ _ => rfl, fun b hb => False.elim (hok b hb)⟩
          | false => exact ⟨fun a ha => False.elim (hok a ha), fun _ _ => rfl⟩
      | goto j =>
          exact ⟨fun a ha => (hinv j hok.1).1 a (hok.2.1 a ha),
            fun b hb => (hinv j hok.1).2 b (hok.2.2 b hb)⟩
  | alice bit l r ihl ihr =>
      intro gates A B hW hG hinv ⟨hokL, hokR⟩
      dsimp only [compileLocalMono]
      obtain ⟨e1, h1, _⟩ := compileLocalMono_prefix wires l gates
      obtain ⟨hw1, hG1⟩ := compileLocalMono_wf wires l gates hW hG
      have hlen1 : gates.length ≤ (compileLocalMono wires gates l).1.length := by
        rw [h1, List.length_append]; omega
      have hW1 : ∀ w ∈ wires, w.valid (compileLocalMono wires gates l).1.length = true :=
        fun w hw => MonoWire.valid_mono hlen1 (hW w hw)
      have hinv1 : ∀ j, j < k →
          (∀ a, X j a → (wires.getD j (.const false)).eval (pa a)
            (evalMonoGates (pa a) (compileLocalMono wires gates l).1 []) = true) ∧
          (∀ b, Y j b → (wires.getD j (.const false)).eval (pb b)
            (evalMonoGates (pb b) (compileLocalMono wires gates l).1 []) = false) := fun j hj => by
        have hj' : j < wires.length := hlenW ▸ hj
        have hmem : wires.getD j (.const false) ∈ wires := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
          exact List.getElem_mem hj'
        have hwj := hW _ hmem
        rw [h1]
        exact ⟨fun a ha => by rw [MonoWire.eval_append _ _ _ hwj]; exact (hinv j hj).1 a ha,
          fun b hb => by rw [MonoWire.eval_append _ _ _ hwj]; exact (hinv j hj).2 b hb⟩
      have hevL := ihl gates (fun a => A a ∧ bit a = false) B hW hG hinv hokL
      have hevR := ihr (compileLocalMono wires gates l).1 (fun a => A a ∧ bit a = true) B hW1 hG1 hinv1 hokR
      obtain ⟨e2, h2, _⟩ := compileLocalMono_prefix wires r (compileLocalMono wires gates l).1
      let g1 := (compileLocalMono wires gates l).1
      let w1 := (compileLocalMono wires gates l).2
      let g2 := (compileLocalMono wires g1 r).1
      let w2 := (compileLocalMono wires g1 r).2
      have hgate : ∀ z, (MonoWire.gate g2.length).eval z (evalMonoGates z (g2 ++ [.or w1 w2]) []) =
          (w1.eval z (evalMonoGates z g1 []) || w2.eval z (evalMonoGates z g2 [])) := fun z => by
        change (evalMonoGates z (g2 ++ [.or w1 w2]) []).getD g2.length false = _
        rw [evalMonoGates_snoc_getD]; dsimp only [MonoGate.eval]
        have hw1_g2 : w1.eval z (evalMonoGates z g2 []) = w1.eval z (evalMonoGates z g1 []) := by
          dsimp only [g2]; rw [h2]; exact MonoWire.eval_append z g1 e2 hw1
        rw [hw1_g2]
      refine ⟨fun a ha => ?_, fun b hb => by rw [hgate (pb b), hevL.2 b hb, hevR.2 b hb]; rfl⟩
      rw [hgate (pa a)]
      cases hbit : bit a with
      | false => rw [hevL.1 a ⟨ha, hbit⟩, Bool.true_or]
      | true => rw [hevR.1 a ⟨ha, hbit⟩, Bool.or_true]
  | bob bit l r ihl ihr =>
      intro gates A B hW hG hinv ⟨hokL, hokR⟩
      dsimp only [compileLocalMono]
      obtain ⟨e1, h1, _⟩ := compileLocalMono_prefix wires l gates
      obtain ⟨hw1, hG1⟩ := compileLocalMono_wf wires l gates hW hG
      have hlen1 : gates.length ≤ (compileLocalMono wires gates l).1.length := by
        rw [h1, List.length_append]; omega
      have hW1 : ∀ w ∈ wires, w.valid (compileLocalMono wires gates l).1.length = true :=
        fun w hw => MonoWire.valid_mono hlen1 (hW w hw)
      have hinv1 : ∀ j, j < k →
          (∀ a, X j a → (wires.getD j (.const false)).eval (pa a)
            (evalMonoGates (pa a) (compileLocalMono wires gates l).1 []) = true) ∧
          (∀ b, Y j b → (wires.getD j (.const false)).eval (pb b)
            (evalMonoGates (pb b) (compileLocalMono wires gates l).1 []) = false) := fun j hj => by
        have hj' : j < wires.length := hlenW ▸ hj
        have hmem : wires.getD j (.const false) ∈ wires := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
          exact List.getElem_mem hj'
        have hwj := hW _ hmem
        rw [h1]
        exact ⟨fun a ha => by rw [MonoWire.eval_append _ _ _ hwj]; exact (hinv j hj).1 a ha,
          fun b hb => by rw [MonoWire.eval_append _ _ _ hwj]; exact (hinv j hj).2 b hb⟩
      have hevL := ihl gates A (fun b => B b ∧ bit b = false) hW hG hinv hokL
      have hevR := ihr (compileLocalMono wires gates l).1 A (fun b => B b ∧ bit b = true) hW1 hG1 hinv1 hokR
      obtain ⟨e2, h2, _⟩ := compileLocalMono_prefix wires r (compileLocalMono wires gates l).1
      let g1 := (compileLocalMono wires gates l).1
      let w1 := (compileLocalMono wires gates l).2
      let g2 := (compileLocalMono wires g1 r).1
      let w2 := (compileLocalMono wires g1 r).2
      have hgate : ∀ z, (MonoWire.gate g2.length).eval z (evalMonoGates z (g2 ++ [.and w1 w2]) []) =
          (w1.eval z (evalMonoGates z g1 []) && w2.eval z (evalMonoGates z g2 [])) := fun z => by
        change (evalMonoGates z (g2 ++ [.and w1 w2]) []).getD g2.length false = _
        rw [evalMonoGates_snoc_getD]; dsimp only [MonoGate.eval]
        have hw1_g2 : w1.eval z (evalMonoGates z g2 []) = w1.eval z (evalMonoGates z g1 []) := by
          dsimp only [g2]; rw [h2]; exact MonoWire.eval_append z g1 e2 hw1
        rw [hw1_g2]
      refine ⟨fun a ha => by rw [hgate (pa a), hevL.1 a ha, hevR.1 a ha]; rfl, fun b hb => ?_⟩
      rw [hgate (pb b)]
      cases hbit : bit b with
      | false => rw [hevL.2 b ⟨hb, hbit⟩, Bool.false_and]
      | true => rw [hevR.2 b ⟨hb, hbit⟩, Bool.and_false]

/-- Bottom-up compiler turning a `CommDAGProtocol` into a negation-free `MonotoneCircuit n`. -/
def CommDAGProtocol.toMonotoneCircuit {α β : Type} {n : Nat} (P : CommDAGProtocol α β n) :
    MonotoneCircuit n :=
  let st := P.nodes.foldl
    (fun (acc : List (MonoGate n) × List (MonoWire n)) t =>
      let (gs', w) := compileLocalMono acc.2 acc.1 t
      (gs', acc.2 ++ [w]))
    ([], [])
  { gates := st.1, output := st.2.getD P.root (.const false) }

private theorem compileDAG_inv {α β : Type} {n : Nat}
    {pa : α → Assignment n} {pb : β → Assignment n}
    {X : Nat → α → Prop} {Y : Nat → β → Prop} :
    ∀ (ts : List (DetCommProto α β (CommDAGLeaf n)))
      (gs : List (MonoGate n)) (ws : List (MonoWire n)),
      (∀ w ∈ ws, w.valid gs.length = true) →
      (∀ (i : Nat) (hi : i < gs.length), gs[i].valid i = true) →
      (∀ j, j < ws.length →
        (∀ a, X j a → (ws.getD j (.const false)).eval (pa a) (evalMonoGates (pa a) gs []) =
          true) ∧
        (∀ b, Y j b → (ws.getD j (.const false)).eval (pb b) (evalMonoGates (pb b) gs []) =
          false)) →
      (∀ (m : Nat) (hm : m < ts.length),
        LocalRectOK pa pb X Y (ws.length + m) (ts[m]'hm) (X (ws.length + m)) (Y (ws.length + m))) →
      let st := ts.foldl
        (fun (acc : List (MonoGate n) × List (MonoWire n)) t =>
          let (gs', w) := compileLocalMono acc.2 acc.1 t
          (gs', acc.2 ++ [w]))
        (gs, ws)
      st.1.length = gs.length + ts.foldl (fun a t => a + t.cost) 0 ∧
      st.2.length = ws.length + ts.length ∧
      (∀ w ∈ st.2, w.valid st.1.length = true) ∧
      (∀ (i : Nat) (hi : i < st.1.length), st.1[i].valid i = true) ∧
      (∀ j, j < ws.length + ts.length →
        (∀ a, X j a → (st.2.getD j (.const false)).eval (pa a) (evalMonoGates (pa a) st.1 []) =
          true) ∧
        (∀ b, Y j b → (st.2.getD j (.const false)).eval (pb b) (evalMonoGates (pb b) st.1 []) =
          false)) := by
  intro ts
  induction ts with
  | nil =>
      intro gs ws hW hG hinv _
      exact ⟨by simp, by simp, hW, hG, fun j hj => hinv j (by simpa using hj)⟩
  | cons t ts ih =>
      intro gs ws hW hG hinv hok
      simp only [List.foldl_cons]
      obtain ⟨e, he, hlen_e⟩ := compileLocalMono_prefix ws t gs
      obtain ⟨hw_t, hG_t⟩ := compileLocalMono_wf ws t gs hW hG
      have hok0 : LocalRectOK pa pb X Y ws.length t (X ws.length) (Y ws.length) := by
        simpa using hok 0 (Nat.zero_lt_succ _)
      have hev_t := compileLocalMono_eval ws rfl t gs (X ws.length) (Y ws.length) hW hG hinv hok0
      let gs1 := (compileLocalMono ws gs t).1
      let w1 := (compileLocalMono ws gs t).2
      have hlen_gs1 : gs1.length = gs.length + t.cost := by
        dsimp only [gs1]; rw [he, List.length_append, hlen_e]
      have hW1 : ∀ w ∈ ws ++ [w1], w.valid gs1.length = true := by
        intro w hw
        rcases List.mem_append.mp hw with h | h
        · exact MonoWire.valid_mono (by omega) (hW w h)
        · obtain rfl := List.mem_singleton.mp h; exact hw_t
      have hinv1 : ∀ j, j < (ws ++ [w1]).length →
          (∀ a, X j a → ((ws ++ [w1]).getD j (.const false)).eval (pa a)
            (evalMonoGates (pa a) gs1 []) = true) ∧
          (∀ b, Y j b → ((ws ++ [w1]).getD j (.const false)).eval (pb b)
            (evalMonoGates (pb b) gs1 []) = false) := by
        intro j hj
        by_cases hlt : j < ws.length
        · have hget : (ws ++ [w1]).getD j (.const false) = ws.getD j (.const false) := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
          have hmem : ws.getD j (.const false) ∈ ws := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
            exact List.getElem_mem hlt
          have hwj := hW _ hmem
          rw [hget]
          dsimp only [gs1]; rw [he]
          exact ⟨fun a ha => by rw [MonoWire.eval_append _ _ _ hwj]; exact (hinv j hlt).1 a ha,
            fun b hb => by rw [MonoWire.eval_append _ _ _ hwj]; exact (hinv j hlt).2 b hb⟩
        · have heq : j = ws.length := by rw [List.length_append, List.length_singleton] at hj; omega
          subst heq
          have hget : (ws ++ [w1]).getD ws.length (.const false) = w1 := by
            simp [List.getD_eq_getElem?_getD]
          rw [hget]
          exact hev_t
      have hok_rest : ∀ (m : Nat) (hm : m < ts.length),
          LocalRectOK pa pb X Y ((ws ++ [w1]).length + m) (ts[m]'hm)
            (X ((ws ++ [w1]).length + m)) (Y ((ws ++ [w1]).length + m)) := by
        intro m hm
        have hidx : (ws ++ [w1]).length + m = ws.length + (m + 1) := by simp; omega
        rw [hidx]
        exact hok (m + 1) (Nat.succ_lt_succ hm)
      obtain ⟨hL1, hL2, hWFw, hWFg, hI⟩ := ih gs1 (ws ++ [w1]) hW1 hG_t hinv1 hok_rest
      refine ⟨?_, ?_, hWFw, hWFg, ?_⟩
      · dsimp only [gs1, w1] at hL1 hlen_gs1
        rw [hL1, hlen_gs1, Nat.zero_add, foldl_cost_shift ts t.cost]; omega
      · rw [hL2, List.length_append, List.length_singleton, List.length_cons]; omega
      · intro j hj
        apply hI j
        simp only [List.length_append, List.length_singleton, List.length_cons] at hj ⊢
        omega

/-- **Krajíček (1997) Theorem 5.2 / 6.1 (`commDAGProtocol_to_monotoneCircuit`):**
Every rectangle-certified `S`-node, `c`-bit `CommDAGProtocol` solving the monotone disjoint-pair
game `(U, V)` compiles into a well-formed negation-free `MonotoneCircuit n` of size
`C.size = P.totalGates ≤ S * 2 ^ c` outputting `true` on `U` and `false` on `V`. -/
theorem commDAGProtocol_to_monotoneCircuit {α β : Type} {n : Nat}
    {P : CommDAGProtocol α β n} {pa : α → Assignment n} {pb : β → Assignment n}
    {U : α → Prop} {V : β → Prop}
    (hsol : P.SolvesDisjointMono pa pb U V) :
    let C := P.toMonotoneCircuit
    C.WellFormed ∧
    C.size = P.totalGates ∧
    (∀ c, P.MaxBits c → C.size ≤ P.size * 2 ^ c) ∧
    (∀ a, U a → C.eval (pa a) = true) ∧
    (∀ b, V b → C.eval (pb b) = false) := by
  obtain ⟨X, Y, hU, hV, hnodes⟩ := hsol
  have hinv := compileDAG_inv (pa := pa) (pb := pb) (X := X) (Y := Y)
    P.nodes [] [] (fun _ h => by cases h) (fun _ hi => False.elim (Nat.not_lt_zero _ hi))
    (fun _ hj => False.elim (Nat.not_lt_zero _ hj)) (by simpa using hnodes)
  obtain ⟨hL1, hL2, hWFw, hWFg, hI⟩ := hinv
  have hroot_lt : P.root < (P.nodes.foldl
      (fun (acc : List (MonoGate n) × List (MonoWire n)) t =>
        let (gs', w) := compileLocalMono acc.2 acc.1 t
        (gs', acc.2 ++ [w])) ([], [])).2.length := by
    rw [hL2, List.length_nil, Nat.zero_add]; exact P.root_lt
  have hmem_out : (P.nodes.foldl
      (fun (acc : List (MonoGate n) × List (MonoWire n)) t =>
        let (gs', w) := compileLocalMono acc.2 acc.1 t
        (gs', acc.2 ++ [w])) ([], [])).2.getD P.root (.const false) ∈
      (P.nodes.foldl
        (fun (acc : List (MonoGate n) × List (MonoWire n)) t =>
          let (gs', w) := compileLocalMono acc.2 acc.1 t
          (gs', acc.2 ++ [w])) ([], [])).2 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hroot_lt, Option.getD_some]
    exact List.getElem_mem hroot_lt
  have hsz : P.toMonotoneCircuit.size = P.totalGates := by
    dsimp only [CommDAGProtocol.toMonotoneCircuit, MonotoneCircuit.size, CommDAGProtocol.totalGates]
    rw [hL1, List.length_nil, Nat.zero_add]
  refine ⟨⟨hWFw _ hmem_out, hWFg⟩, hsz,
    fun c hc => hsz ▸ P.totalGates_le_size_mul_two_pow c hc,
    fun a ha => (hI P.root (by simpa using P.root_lt)).1 a (hU a ha),
    fun b hb => (hI P.root (by simpa using P.root_lt)).2 b (hV b hb)⟩

/-! ## Section 3: Theorem A — DAG Semantic Proofs → `CommDAGProtocol` & Monotone Circuits -/

/-- A `c`-bit monotone-step communication certificate attached to a `SemanticProof P`:
each proof line `k` carries a feasible rectangle `X k × Y k` and a `c`-bit local protocol
transitioning to predecessors `j < k` (or terminating with a witness coordinate `i`). -/
structure HasStepCommCost {n : Nat} {α β : Type} {P : SplitPred n α β}
    (π : SemanticProof P) (c : Nat) where
  -- Local `c`-bit transition protocols, one per proof line.
  localTrees : List (DetCommProto (Assignment n × α) (Assignment n × β) (CommDAGLeaf n))
  -- Exact node-count match with `π.size`.
  len_eq : localTrees.length = π.size
  -- Every local tree uses at most `c` bits.
  max_bits : ∀ t ∈ localTrees, t.depth ≤ c
  -- Feasible rectangle on Alice's side for each line.
  X : Nat → (Assignment n × α) → Prop
  -- Feasible rectangle on Bob's side for each line.
  Y : Nat → (Assignment n × β) → Prop
  -- Sink line covers all `A`-satisfiable inputs.
  root_X : ∀ a, P.A a.1 a.2 = true → X (π.size - 1) a
  -- Sink line covers all `B`-satisfiable inputs.
  root_Y : ∀ b, P.B b.1 b.2 = true → Y (π.size - 1) b
  -- Local rectangle soundness at every line `k < π.size`.
  ok : ∀ (k : Nat) (hk : k < localTrees.length),
    LocalRectOK Prod.fst Prod.fst X Y k (localTrees[k]'hk) (X k) (Y k)

/-- **Theorem A1 (Single-State `c`-Bit Semantic Proof → `S`-Node, `c`-Bit `CommDAGProtocol`):**
Compiles any size-`S` semantic proof equipped with `HasStepCommCost π c` into an `S`-node, `c`-bit
`CommDAGProtocol` solving the monotone disjoint-pair game `(U_A, V_B)`. -/
def stepCommSemanticToDAG {n : Nat} {α β : Type} {P : SplitPred n α β}
    {π : SemanticProof P} {c : Nat} (H : HasStepCommCost π c) :
    CommDAGProtocol (Assignment n × α) (Assignment n × β) n where
  nodes := H.localTrees
  root := π.size - 1
  root_lt := by rw [H.len_eq]; exact Nat.sub_lt π.nonempty Nat.one_pos

/-- Correctness, size, and `≤ S * 2 ^ c` monotone circuit extraction for `HasStepCommCost`. -/
theorem krajicek_step_comm_semantic_to_monotoneCircuit {n : Nat} {α β : Type} {P : SplitPred n α β}
    {π : SemanticProof P} {c : Nat} (H : HasStepCommCost π c) :
    let G := stepCommSemanticToDAG H
    G.size = π.size ∧ G.MaxBits c ∧
    G.SolvesDisjointMono Prod.fst Prod.fst (fun a => P.A a.1 a.2 = true)
      (fun b => P.B b.1 b.2 = true) ∧
    ∃ I : MonotoneCircuit n, I.WellFormed ∧ I.size ≤ π.size * 2 ^ c ∧
      (∀ p, P.U p → I.eval p = true) ∧ (∀ p, P.V p → I.eval p = false) := by
  have hsol : (stepCommSemanticToDAG H).SolvesDisjointMono Prod.fst Prod.fst
      (fun a => P.A a.1 a.2 = true) (fun b => P.B b.1 b.2 = true) :=
    ⟨H.X, H.Y, H.root_X, H.root_Y, H.ok⟩
  obtain ⟨hwf, _, hsz_le, hU, hV⟩ := commDAGProtocol_to_monotoneCircuit hsol
  refine ⟨H.len_eq, H.max_bits, hsol, (stepCommSemanticToDAG H).toMonotoneCircuit, hwf,
    by simpa [stepCommSemanticToDAG, CommDAGProtocol.size, H.len_eq] using hsz_le c H.max_bits,
    fun p ⟨q, hq⟩ => hU (p, q) hq, fun p ⟨r, hr⟩ => hV (p, r) hr⟩

/-! ### Instantiation 1: General DAG Resolution (`c = 2`, `≤ 2 * S` Monotone Circuit) -/

/-- Alice's monotone clause-falsification invariant: every `x`-literal and every positive `z`-literal
of `c` is false under `(x, z_A)`. -/
def resAliceFalse {nA nB nZ : Nat} (c : Clause (nA + nB + nZ))
    (a : Assignment nZ × Assignment nA) : Prop :=
  ∀ l ∈ c, (isVarX nA nB nZ l.var = true ∨ (isVarZ nA nB nZ l.var = true ∧ l.sign = true)) →
    l.eval (splitAssign a.2 (fun _ => false) a.1) = false

/-- Bob's clause-falsification invariant: every `y`-literal and every `z`-literal of `c` is false
under `(y, z_B)`. -/
def resBobFalse {nA nB nZ : Nat} (c : Clause (nA + nB + nZ))
    (b : Assignment nZ × Assignment nB) : Prop :=
  ∀ l ∈ c, (isVarY nA nB nZ l.var = true ∨ isVarZ nA nB nZ l.var = true) →
    l.eval (splitAssign (fun _ => false) b.2 b.1) = false

/-- Local `≤ 2`-bit transition gadget for one `DAGResStep` in the monotone Karchmer–Wigderson game. -/
def dagResLocalTree {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) :
    DAGResStep (nA + nB + nZ) →
      DetCommProto (Assignment nZ × Assignment nA) (Assignment nZ × Assignment nB) (CommDAGLeaf nZ)
  | .axiomClause c =>
      if decide (c ∈ S.clausesA) then .out (.const false) else .out (.const true)
  | .weaken idx _ => .out (.goto idx)
  | .resolve v iL iR _ =>
      if hA : v.val < nA then
        .alice (fun a => a.2 ⟨v.val, hA⟩) (.out (.goto iL)) (.out (.goto iR))
      else if hB : v.val < nA + nB then
        .bob (fun b => b.2 ⟨v.val - nA, by omega⟩) (.out (.goto iL)) (.out (.goto iR))
      else
        let pz : Fin nZ := ⟨v.val - (nA + nB), by omega⟩
        .bob (fun b => b.1 pz)
          (.alice (fun a => a.1 pz) (.out (.goto iL)) (.out (.out pz)))
          (.out (.goto iR))

/-- Every `dagResLocalTree` has depth `≤ 2` and cost `≤ 2`. -/
theorem dagResLocalTree_bounds {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (s : DAGResStep (nA + nB + nZ)) :
    (dagResLocalTree S s).depth ≤ 2 ∧ (dagResLocalTree S s).cost ≤ 2 := by
  cases s with
  | axiomClause c => dsimp only [dagResLocalTree]; split_ifs <;> exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | weaken _ _ => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | resolve v _ _ _ =>
      dsimp only [dagResLocalTree]
      split_ifs <;> simp [DetCommProto.depth, DetCommProto.cost]

private theorem dagStepsValid_step_at_m2 {n : Nat} {cnf : CNF n} :
    ∀ (steps : List (DAGResStep n)) (prev : List (Clause n)),
      dagStepsValid cnf prev steps = true →
      ∀ (k : Nat) (hk : k < steps.length),
        (steps[k]'hk).isValid cnf (prev ++ (steps.take k).map DAGResStep.clause) = true
  | [], _, _, k, hk => absurd hk (Nat.not_lt_zero _)
  | s :: ss, prev, hv, 0, _ => by
      simp only [dagStepsValid, Bool.and_eq_true] at hv; simpa using hv.1
  | s :: ss, prev, hv, k + 1, hk => by
      simp only [dagStepsValid, Bool.and_eq_true] at hv
      have ih := dagStepsValid_step_at_m2 ss (prev ++ [s.clause]) hv.2 k (Nat.lt_of_succ_lt_succ hk)
      simpa [List.take_succ_cons, List.map_cons, List.append_assoc] using ih

/-- **Krajíček (1997) Resolution Communication `DAG`-Protocol (`krajicek_dagRes_to_commDAG`):**
Every `DAGResProof` of size `S` for a monotone split CNF (`S.zPosOnlyInA`) yields an `S`-node,
`2`-bit `CommDAGProtocol` with total gate count `≤ 2 * S`, and hence a well-formed
`MonotoneCircuit nZ` of size `≤ 2 * S` separating `U_A` from `V_B`. -/
theorem krajicek_dagRes_to_commDAG {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (hpos : S.zPosOnlyInA) (π : DAGResProof S.toCNF) :
    ∃ G : CommDAGProtocol (Assignment nZ × Assignment nA) (Assignment nZ × Assignment nB) nZ,
      G.size = π.size ∧ G.MaxBits 2 ∧ G.totalGates ≤ 2 * π.size ∧
      G.SolvesDisjointMono Prod.fst Prod.fst
        (fun a => (splitCNFToPred S).A a.1 a.2 = true)
        (fun b => (splitCNFToPred S).B b.1 b.2 = true) ∧
      ∃ I : MonotoneCircuit nZ, I.WellFormed ∧ I.size ≤ 2 * π.size ∧
        (∀ p, (splitCNFToPred S).U p → I.eval p = true) ∧
        (∀ p, (splitCNFToPred S).V p → I.eval p = false) := by
  let G : CommDAGProtocol (Assignment nZ × Assignment nA) (Assignment nZ × Assignment nB) nZ :=
    { nodes := π.steps.map (dagResLocalTree S)
      root := π.steps.length - 1
      root_lt := by
        rw [List.length_map]
        exact Nat.sub_lt (List.length_pos_of_ne_nil π.nonempty) Nat.one_pos }
  have hbits : G.MaxBits 2 := by
    intro t ht
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp ht
    exact (dagResLocalTree_bounds S s).1
  have hgates : G.totalGates ≤ 2 * π.size := by
    dsimp only [G, CommDAGProtocol.totalGates, DAGResProof.size]
    suffices ∀ ss : List (DAGResStep (nA + nB + nZ)),
        (ss.map (dagResLocalTree S)).foldl (fun a t => a + t.cost) 0 ≤ 2 * ss.length from
      this π.steps
    intro ss
    induction ss with
    | nil => simp
    | cons s ss ih =>
        rw [List.map_cons, List.foldl_cons, Nat.zero_add, foldl_cost_shift, List.length_cons]
        have hc := (dagResLocalTree_bounds S s).2
        omega
  let X : Nat → Assignment nZ × Assignment nA → Prop := fun k a =>
    S.evalA a.2 a.1 = true ∧
    (∀ (hk : k < π.steps.length), resAliceFalse (π.steps[k]'hk).clause a)
  let Y : Nat → Assignment nZ × Assignment nB → Prop := fun k b =>
    S.evalB b.2 b.1 = true ∧
    (∀ (hk : k < π.steps.length), resBobFalse (π.steps[k]'hk).clause b)
  have hsol : G.SolvesDisjointMono Prod.fst Prod.fst
      (fun a => (splitCNFToPred S).A a.1 a.2 = true)
      (fun b => (splitCNFToPred S).B b.1 b.2 = true) := by
    refine ⟨X, Y, ?_, ?_, ?_⟩
    · intro a hA
      refine ⟨hA, fun hk => ?_⟩
      have hlast : (π.steps[π.steps.length - 1]'hk).clause = [] := by
        rw [← List.getLast_eq_getElem π.nonempty]; exact π.last_nil
      rw [hlast]; intro _ hl; cases hl
    · intro b hB
      refine ⟨hB, fun hk => ?_⟩
      have hlast : (π.steps[π.steps.length - 1]'hk).clause = [] := by
        rw [← List.getLast_eq_getElem π.nonempty]; exact π.last_nil
      rw [hlast]; intro _ hl; cases hl
    · intro k hk
      have hk' : k < π.steps.length := by simpa [G] using hk
      have hstep := dagStepsValid_step_at_m2 π.steps [] π.valid k hk'
      simp only [List.nil_append] at hstep
      simp only [G, List.getElem_map]
      cases hs : π.steps[k]'hk' with
      | axiomClause c =>
          rw [hs] at hstep
          have hc : c ∈ S.toCNF := of_decide_eq_true hstep
          dsimp only [dagResLocalTree]
          by_cases hcA : c ∈ S.clausesA
          · simp only [decide_eq_true hcA, ↓reduceIte, LocalRectOK]
            intro a ⟨hA, hAF⟩
            have hAF' : resAliceFalse c a := by
              have h1 := hAF hk'; rw [hs] at h1; exact h1
            have hcT : c.eval (splitAssign a.2 (fun _ => false) a.1) = true :=
              (CNF.eval_eq_true_iff S.clausesA _).mp hA c hcA
            obtain ⟨l, hl, hlev⟩ := (Clause.eval_eq_true_iff c _).mp hcT
            have hny : isVarY nA nB nZ l.var = false := by
              have := List.all_eq_true.mp (S.onlyXZ c hcA) l hl
              simpa using this
            have hrel : isVarX nA nB nZ l.var = true ∨
                (isVarZ nA nB nZ l.var = true ∧ l.sign = true) := by
              by_cases hx : isVarX nA nB nZ l.var = true
              · exact Or.inl hx
              · right
                have hz : isVarZ nA nB nZ l.var = true := by
                  dsimp only [isVarX, isVarY, isVarZ] at hx hny ⊢
                  have hna : ¬(l.var.val < nA) := fun h => hx (decide_eq_true h)
                  have hnb : ¬(l.var.val < nA + nB) := by
                    intro hlt
                    have h1 : decide (nA ≤ l.var.val) = true := decide_eq_true (by omega)
                    have h2 : decide (l.var.val < nA + nB) = true := decide_eq_true hlt
                    rw [h1, h2] at hny; cases hny
                  exact decide_eq_true (by omega)
                exact ⟨hz, hpos c hcA l hl hz⟩
            rw [hAF' l hl hrel] at hlev; cases hlev
          · have hcB : c ∈ S.clausesB := (List.mem_append.mp hc).resolve_left hcA
            simp only [decide_eq_false hcA, Bool.false_eq_true, ↓reduceIte, LocalRectOK]
            intro b ⟨hB, hBF⟩
            have hBF' : resBobFalse c b := by
              have h1 := hBF hk'; rw [hs] at h1; exact h1
            have hcT : c.eval (splitAssign (fun _ => false) b.2 b.1) = true :=
              (CNF.eval_eq_true_iff S.clausesB _).mp hB c hcB
            obtain ⟨l, hl, hlev⟩ := (Clause.eval_eq_true_iff c _).mp hcT
            have hnx : isVarX nA nB nZ l.var = false := by
              have := List.all_eq_true.mp (S.onlyYZ c hcB) l hl
              simpa using this
            have hrel : isVarY nA nB nZ l.var = true ∨ isVarZ nA nB nZ l.var = true := by
              dsimp only [isVarX, isVarY, isVarZ] at hnx ⊢
              have hna : nA ≤ l.var.val := by
                have := of_decide_eq_false hnx; omega
              by_cases hnb : l.var.val < nA + nB
              · exact Or.inl (by simp [hna, hnb])
              · exact Or.inr (decide_eq_true (by omega))
            rw [hBF' l hl hrel] at hlev; cases hlev
      | weaken idx c =>
          rw [hs] at hstep
          dsimp only [DAGResStep.isValid] at hstep
          generalize hprev_eq : List.map DAGResStep.clause (π.steps.take k) = prev at hstep
          rcases hget : prev[idx]? with _ | c₀
          · rw [hget] at hstep; cases hstep
          · rw [hget] at hstep
            have hidx_lt : idx < prev.length := (List.getElem?_eq_some_iff.mp hget).1
            have hidx_k : idx < k := by
              rw [← hprev_eq, List.length_map, List.length_take] at hidx_lt; omega
            have hc₀_eq : (π.steps[idx]'(Nat.lt_trans hidx_k hk')).clause = c₀ := by
              have h1 := (List.getElem?_eq_some_iff.mp hget).2
              simpa [← hprev_eq, List.getElem_map, List.getElem_take] using h1
            have hsub : ∀ lt ∈ c₀, lt ∈ c := fun lt hlt =>
              of_decide_eq_true (List.all_eq_true.mp hstep lt hlt)
            refine ⟨hidx_k, fun a ⟨hA, hAF⟩ => ⟨hA, fun hi => ?_⟩,
              fun b ⟨hB, hBF⟩ => ⟨hB, fun hi => ?_⟩⟩
            · have hAF' : resAliceFalse c a := by have h1 := hAF hk'; rw [hs] at h1; exact h1
              rw [hc₀_eq]; intro l hl hrel; exact hAF' l (hsub l hl) hrel
            · have hBF' : resBobFalse c b := by have h1 := hBF hk'; rw [hs] at h1; exact h1
              rw [hc₀_eq]; intro l hl hrel; exact hBF' l (hsub l hl) hrel
      | resolve v iL iR c =>
          rw [hs] at hstep
          dsimp only [DAGResStep.isValid] at hstep
          generalize hprev_eq : List.map DAGResStep.clause (π.steps.take k) = prev at hstep
          rcases hL : prev[iL]? with _ | cL
          · rw [hL] at hstep; cases hstep
          · rcases hR : prev[iR]? with _ | cR
            · rw [hL, hR] at hstep; cases hstep
            · rw [hL, hR] at hstep
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
                at hstep
              have hiL_lt : iL < k := by
                have h := (List.getElem?_eq_some_iff.mp hL).1
                rw [← hprev_eq, List.length_map, List.length_take] at h; omega
              have hiR_lt : iR < k := by
                have h := (List.getElem?_eq_some_iff.mp hR).1
                rw [← hprev_eq, List.length_map, List.length_take] at h; omega
              have hcL_eq : (π.steps[iL]'(Nat.lt_trans hiL_lt hk')).clause = cL := by
                have h1 := (List.getElem?_eq_some_iff.mp hL).2
                simpa [← hprev_eq, List.getElem_map, List.getElem_take] using h1
              have hcR_eq : (π.steps[iR]'(Nat.lt_trans hiR_lt hk')).clause = cR := by
                have h1 := (List.getElem?_eq_some_iff.mp hR).2
                simpa [← hprev_eq, List.getElem_map, List.getElem_take] using h1
              have hsubL : ∀ lt ∈ cL, lt = ⟨v, true⟩ ∨ lt ∈ c := hstep.1.2
              have hsubR : ∀ lt ∈ cR, lt = ⟨v, false⟩ ∨ lt ∈ c := hstep.2
              dsimp only [dagResLocalTree]
              by_cases hAv : v.val < nA
              · simp only [hAv, ↓reduceDIte, LocalRectOK]
                have hny : isVarY nA nB nZ v = false := by
                  dsimp only [isVarY]; rw [decide_eq_false (by omega), Bool.false_and]
                have hnz : isVarZ nA nB nZ v = false := decide_eq_false (by omega)
                refine ⟨⟨hiL_lt, fun a ⟨⟨hA, hAF⟩, hav⟩ => ⟨hA, fun hi => ?_⟩,
                    fun b ⟨hB, hBF⟩ => ⟨hB, fun hi => ?_⟩⟩,
                  ⟨hiR_lt, fun a ⟨⟨hA, hAF⟩, hav⟩ => ⟨hA, fun hi => ?_⟩,
                    fun b ⟨hB, hBF⟩ => ⟨hB, fun hi => ?_⟩⟩⟩
                · have hAF' : resAliceFalse c a := by have h1 := hAF hk'; rw [hs] at h1; exact h1
                  rw [hcL_eq]; intro l hl hrel
                  rcases hsubL l hl with rfl | hmc
                  · simp [Lit.eval, splitAssign, hAv, hav]
                  · exact hAF' l hmc hrel
                · have hBF' : resBobFalse c b := by have h1 := hBF hk'; rw [hs] at h1; exact h1
                  rw [hcL_eq]; intro l hl hrel
                  rcases hsubL l hl with rfl | hmc
                  · rcases hrel with h1 | h2
                    · rw [hny] at h1; cases h1
                    · rw [hnz] at h2; cases h2
                  · exact hBF' l hmc hrel
                · have hAF' : resAliceFalse c a := by have h1 := hAF hk'; rw [hs] at h1; exact h1
                  rw [hcR_eq]; intro l hl hrel
                  rcases hsubR l hl with rfl | hmc
                  · simp [Lit.eval, splitAssign, hAv, hav]
                  · exact hAF' l hmc hrel
                · have hBF' : resBobFalse c b := by have h1 := hBF hk'; rw [hs] at h1; exact h1
                  rw [hcR_eq]; intro l hl hrel
                  rcases hsubR l hl with rfl | hmc
                  · rcases hrel with h1 | h2
                    · rw [hny] at h1; cases h1
                    · rw [hnz] at h2; cases h2
                  · exact hBF' l hmc hrel
              · by_cases hBv : v.val < nA + nB
                · simp only [hAv, hBv, ↓reduceDIte, LocalRectOK]
                  have hnx : isVarX nA nB nZ v = false := decide_eq_false hAv
                  have hnz : isVarZ nA nB nZ v = false := decide_eq_false (by omega)
                  refine ⟨⟨hiL_lt, fun a ⟨hA, hAF⟩ => ⟨hA, fun hi => ?_⟩,
                      fun b ⟨⟨hB, hBF⟩, hbv⟩ => ⟨hB, fun hi => ?_⟩⟩,
                    ⟨hiR_lt, fun a ⟨hA, hAF⟩ => ⟨hA, fun hi => ?_⟩,
                      fun b ⟨⟨hB, hBF⟩, hbv⟩ => ⟨hB, fun hi => ?_⟩⟩⟩
                  · have hAF' : resAliceFalse c a := by have h1 := hAF hk'; rw [hs] at h1; exact h1
                    rw [hcL_eq]; intro l hl hrel
                    rcases hsubL l hl with rfl | hmc
                    · rcases hrel with h1 | ⟨h21, _⟩
                      · rw [hnx] at h1; cases h1
                      · rw [hnz] at h21; cases h21
                    · exact hAF' l hmc hrel
                  · have hBF' : resBobFalse c b := by have h1 := hBF hk'; rw [hs] at h1; exact h1
                    rw [hcL_eq]; intro l hl hrel
                    rcases hsubL l hl with rfl | hmc
                    · simp [Lit.eval, splitAssign, hAv, hBv, hbv]
                    · exact hBF' l hmc hrel
                  · have hAF' : resAliceFalse c a := by have h1 := hAF hk'; rw [hs] at h1; exact h1
                    rw [hcR_eq]; intro l hl hrel
                    rcases hsubR l hl with rfl | hmc
                    · rcases hrel with h1 | ⟨h21, _⟩
                      · rw [hnx] at h1; cases h1
                      · rw [hnz] at h21; cases h21
                    · exact hAF' l hmc hrel
                  · have hBF' : resBobFalse c b := by have h1 := hBF hk'; rw [hs] at h1; exact h1
                    rw [hcR_eq]; intro l hl hrel
                    rcases hsubR l hl with rfl | hmc
                    · simp [Lit.eval, splitAssign, hAv, hBv, hbv]
                    · exact hBF' l hmc hrel
                · simp only [hAv, hBv, ↓reduceDIte, LocalRectOK]
                  have hnx : isVarX nA nB nZ v = false := decide_eq_false hAv
                  refine ⟨⟨⟨hiL_lt, fun a ⟨⟨hA, hAF⟩, hav⟩ => ⟨hA, fun hi => ?_⟩,
                      fun b ⟨⟨hB, hBF⟩, hbv⟩ => ⟨hB, fun hi => ?_⟩⟩,
                    ⟨fun a ha => ha.2, fun b hb => hb.2⟩⟩,
                    ⟨hiR_lt, fun a ⟨hA, hAF⟩ => ⟨hA, fun hi => ?_⟩,
                      fun b ⟨⟨hB, hBF⟩, hbv⟩ => ⟨hB, fun hi => ?_⟩⟩⟩
                  · have hAF' : resAliceFalse c a := by have h1 := hAF hk'; rw [hs] at h1; exact h1
                    rw [hcL_eq]; intro l hl hrel
                    rcases hsubL l hl with rfl | hmc
                    · simp [Lit.eval, splitAssign, hAv, hBv, hav]
                    · exact hAF' l hmc hrel
                  · have hBF' : resBobFalse c b := by have h1 := hBF hk'; rw [hs] at h1; exact h1
                    rw [hcL_eq]; intro l hl hrel
                    rcases hsubL l hl with rfl | hmc
                    · simp [Lit.eval, splitAssign, hAv, hBv, hbv]
                    · exact hBF' l hmc hrel
                  · have hAF' : resAliceFalse c a := by have h1 := hAF hk'; rw [hs] at h1; exact h1
                    rw [hcR_eq]; intro l hl hrel
                    rcases hsubR l hl with rfl | hmc
                    · rcases hrel with h1 | h2
                      · rw [hnx] at h1; cases h1
                      · cases h2.2
                    · exact hAF' l hmc hrel
                  · have hBF' : resBobFalse c b := by have h1 := hBF hk'; rw [hs] at h1; exact h1
                    rw [hcR_eq]; intro l hl hrel
                    rcases hsubR l hl with rfl | hmc
                    · simp [Lit.eval, splitAssign, hAv, hBv, hbv]
                    · exact hBF' l hmc hrel
  obtain ⟨hwf, hsz, _, hU, hV⟩ := commDAGProtocol_to_monotoneCircuit hsol
  exact ⟨G, by simp [G, CommDAGProtocol.size, DAGResProof.size], hbits, hgates, hsol,
    G.toMonotoneCircuit, hwf, hsz ▸ hgates,
    fun p ⟨q, hq⟩ => hU (p, q) hq, fun p ⟨r, hr⟩ => hV (p, r) hr⟩

/-! ### Theorem A2: Arbitrary `c`-Bit Line-Communication DAG Semantic Proofs → `CommDAGProtocol` -/

/-- Enumerate all leaves of a `DetCommProto X Y Ω` left-to-right as `(rectX, rectY, output)`
triples refining the starting rectangle `(A, B)`. -/
def protoLeafRects {X Y Ω : Type} :
    DetCommProto X Y Ω → (X → Prop) → (Y → Prop) → List ((X → Prop) × (Y → Prop) × Ω)
  | .out ω, A, B => [(A, B, ω)]
  | .alice bit l r, A, B =>
      protoLeafRects l (fun x => A x ∧ bit x = false) B ++
      protoLeafRects r (fun x => A x ∧ bit x = true) B
  | .bob bit l r, A, B =>
      protoLeafRects l A (fun y => B y ∧ bit y = false) ++
      protoLeafRects r A (fun y => B y ∧ bit y = true)

/-- Length of `protoLeafRects` equals `leafCount`. -/
theorem protoLeafRects_length {X Y Ω : Type} :
    ∀ (proto : DetCommProto X Y Ω) (A : X → Prop) (B : Y → Prop),
      (protoLeafRects proto A B).length = proto.leafCount
  | .out _, _, _ => rfl
  | .alice _ l r, A, B => by
      simp [protoLeafRects, DetCommProto.leafCount,
        protoLeafRects_length l, protoLeafRects_length r]
  | .bob _ l r, A, B => by
      simp [protoLeafRects, DetCommProto.leafCount,
        protoLeafRects_length l, protoLeafRects_length r]

/-- Every `(x, y)` in a leaf rectangle `(R_A, R_B, ω)` evaluates `proto.run x y = ω` and lies in
`(A, B)`. -/
theorem protoLeafRects_sound {X Y Ω : Type} :
    ∀ (proto : DetCommProto X Y Ω) (A : X → Prop) (B : Y → Prop)
      (m : Nat) (hm : m < (protoLeafRects proto A B).length),
      let entry := GetElem.getElem (protoLeafRects proto A B) m hm
      (∀ x, entry.1 x → A x) ∧ (∀ y, entry.2.1 y → B y) ∧
      (∀ x y, entry.1 x → entry.2.1 y → proto.run x y = entry.2.2)
  | .out ω, A, B, m, hm => by
      have hm0 : m = 0 := by simp [protoLeafRects] at hm; omega
      subst hm0
      exact ⟨fun _ hx => hx, fun _ hy => hy, fun _ _ _ _ => rfl⟩
  | .alice bit l r, A, B, m, hm => by
      dsimp only [protoLeafRects] at hm ⊢
      let lL := protoLeafRects l (fun x => A x ∧ bit x = false) B
      let lR := protoLeafRects r (fun x => A x ∧ bit x = true) B
      let lLR := lL ++ lR
      change (∀ x, (lLR[m]'hm).1 x → A x) ∧
        (∀ y, (lLR[m]'hm).2.1 y → B y) ∧
        (∀ x y, (lLR[m]'hm).1 x → (lLR[m]'hm).2.1 y →
          (if bit x then r.run x y else l.run x y) = (lLR[m]'hm).2.2)
      by_cases hlt : m < lL.length
      · have hget : lLR[m]'hm = lL[m]'hlt := List.getElem_append_left hlt
        rw [hget]
        obtain ⟨hA, hB, hrun⟩ := protoLeafRects_sound l _ B m hlt
        exact ⟨fun x hx => (hA x hx).1, hB, fun x y hx hy => by
          have hb := (hA x hx).2
          simp only [hb, Bool.false_eq_true, ↓reduceIte]
          exact hrun x y hx hy⟩
      · have hge : lL.length ≤ m := Nat.le_of_not_lt hlt
        have hmR : m - lL.length < lR.length := by
          dsimp only [lL, lR] at hge ⊢; rw [List.length_append] at hm; omega
        have hget : lLR[m]'hm = lR[m - lL.length]'hmR := List.getElem_append_right hge
        rw [hget]
        obtain ⟨hA, hB, hrun⟩ := protoLeafRects_sound r _ B (m - lL.length) hmR
        exact ⟨fun x hx => (hA x hx).1, hB, fun x y hx hy => by
          have hb := (hA x hx).2
          simp only [hb, ↓reduceIte]
          exact hrun x y hx hy⟩
  | .bob bit l r, A, B, m, hm => by
      dsimp only [protoLeafRects] at hm ⊢
      let lL := protoLeafRects l A (fun y => B y ∧ bit y = false)
      let lR := protoLeafRects r A (fun y => B y ∧ bit y = true)
      let lLR := lL ++ lR
      change (∀ x, (lLR[m]'hm).1 x → A x) ∧
        (∀ y, (lLR[m]'hm).2.1 y → B y) ∧
        (∀ x y, (lLR[m]'hm).1 x → (lLR[m]'hm).2.1 y →
          (if bit y then r.run x y else l.run x y) = (lLR[m]'hm).2.2)
      by_cases hlt : m < lL.length
      · have hget : lLR[m]'hm = lL[m]'hlt := List.getElem_append_left hlt
        rw [hget]
        obtain ⟨hA, hB, hrun⟩ := protoLeafRects_sound l A _ m hlt
        exact ⟨hA, fun y hy => (hB y hy).1, fun x y hx hy => by
          have hb := (hB y hy).2
          simp only [hb, Bool.false_eq_true, ↓reduceIte]
          exact hrun x y hx hy⟩
      · have hge : lL.length ≤ m := Nat.le_of_not_lt hlt
        have hmR : m - lL.length < lR.length := by
          dsimp only [lL, lR] at hge ⊢; rw [List.length_append] at hm; omega
        have hget : lLR[m]'hm = lR[m - lL.length]'hmR := List.getElem_append_right hge
        rw [hget]
        obtain ⟨hA, hB, hrun⟩ := protoLeafRects_sound r A _ (m - lL.length) hmR
        exact ⟨hA, fun y hy => (hB y hy).1, fun x y hx hy => by
          have hb := (hB y hy).2
          simp only [hb, ↓reduceIte]
          exact hrun x y hx hy⟩

/-- Convert a `DetCommProto` whose outputs are `Fin n` into a `CommDAGLeaf n` local tree that
returns `.const false` on empty Alice leaves, `.const true` on empty Bob leaves, and `.out i` on
nonempty leaves. -/
noncomputable def resolveLeafTree {n : Nat} {α β : Type} :
    DetCommProto (Assignment n × α) (Assignment n × β) (Fin n) →
      ((Assignment n × α) → Prop) → ((Assignment n × β) → Prop) →
      DetCommProto (Assignment n × α) (Assignment n × β) (CommDAGLeaf n)
  | .out i, A, B =>
      @ite _ (∃ a, A a) (Classical.propDecidable _)
        (@ite _ (∃ b, B b) (Classical.propDecidable _) (.out (.out i)) (.out (.const true)))
        (.out (.const false))
  | .alice bit l r, A, B =>
      .alice bit
        (resolveLeafTree l (fun a => A a ∧ bit a = false) B)
        (resolveLeafTree r (fun a => A a ∧ bit a = true) B)
  | .bob bit l r, A, B =>
      .bob bit
        (resolveLeafTree l A (fun b => B b ∧ bit b = false))
        (resolveLeafTree r A (fun b => B b ∧ bit b = true))

private theorem resolveLeafTree_depth {n : Nat} {α β : Type} :
    ∀ (proto : DetCommProto (Assignment n × α) (Assignment n × β) (Fin n))
      (A : Assignment n × α → Prop) (B : Assignment n × β → Prop),
      (resolveLeafTree proto A B).depth = proto.depth
  | .out _, _, _ => by
      dsimp only [resolveLeafTree, DetCommProto.depth]
      split_ifs <;> rfl
  | .alice _ l r, A, B => by
      simp [resolveLeafTree, DetCommProto.depth, resolveLeafTree_depth l, resolveLeafTree_depth r]
  | .bob _ l r, A, B => by
      simp [resolveLeafTree, DetCommProto.depth, resolveLeafTree_depth l, resolveLeafTree_depth r]

private theorem resolveLeafTree_ok {n : Nat} {α β : Type}
    {X : Nat → Assignment n × α → Prop} {Y : Nat → Assignment n × β → Prop} {k : Nat} :
    ∀ (proto : DetCommProto (Assignment n × α) (Assignment n × β) (Fin n))
      (A : Assignment n × α → Prop) (B : Assignment n × β → Prop),
      (∀ a b, A a → B b → a.1 (proto.run a b) = true ∧ b.1 (proto.run a b) = false) →
      LocalRectOK Prod.fst Prod.fst X Y k (resolveLeafTree proto A B) A B
  | .out i, A, B, h => by
      dsimp only [resolveLeafTree]
      split_ifs with hA hB
      · obtain ⟨a₀, ha₀⟩ := hA
        obtain ⟨b₀, hb₀⟩ := hB
        exact ⟨fun a ha => (h a b₀ ha hb₀).1, fun b hb => (h a₀ b ha₀ hb).2⟩
      · intro b hb; exact hB ⟨b, hb⟩
      · intro a ha; exact hA ⟨a, ha⟩
  | .alice bit l r, A, B, h => by
      dsimp only [resolveLeafTree, LocalRectOK]
      refine ⟨resolveLeafTree_ok l _ B (fun a b ⟨ha, hbit⟩ hb => ?_),
        resolveLeafTree_ok r _ B (fun a b ⟨ha, hbit⟩ hb => ?_)⟩
      · have := h a b ha hb; simpa [DetCommProto.run, hbit] using this
      · have := h a b ha hb; simpa [DetCommProto.run, hbit] using this
  | .bob bit l r, A, B, h => by
      dsimp only [resolveLeafTree, LocalRectOK]
      refine ⟨resolveLeafTree_ok l A _ (fun a b ha ⟨hb, hbit⟩ => ?_),
        resolveLeafTree_ok r A _ (fun a b ha ⟨hb, hbit⟩ => ?_)⟩
      · have := h a b ha hb; simpa [DetCommProto.run, hbit] using this
      · have := h a b ha hb; simpa [DetCommProto.run, hbit] using this

/-- Build a rectangle-sound local tree by running `proto` (tracking its leaf index `m`), then
applying continuation `cont m ω A_leaf B_leaf` on every refined leaf rectangle `(A_leaf, B_leaf)`. -/
noncomputable def dispatchByLeaves {n : Nat} {α β : Type}
    (cont : Nat → Bool → (Assignment n × α → Prop) → (Assignment n × β → Prop) →
      DetCommProto (Assignment n × α) (Assignment n × β) (CommDAGLeaf n)) :
    Nat → DetCommProto α (Assignment n × β) Bool →
      (Assignment n × α → Prop) → (Assignment n × β → Prop) →
      DetCommProto (Assignment n × α) (Assignment n × β) (CommDAGLeaf n)
  | off, .out ω, A, B => cont off ω A B
  | off, .alice bit l r, A, B =>
      .alice (fun a => bit a.2)
        (dispatchByLeaves cont off l (fun a => A a ∧ bit a.2 = false) B)
        (dispatchByLeaves cont (off + l.leafCount) r (fun a => A a ∧ bit a.2 = true) B)
  | off, .bob bit l r, A, B =>
      .bob bit
        (dispatchByLeaves cont off l A (fun b => B b ∧ bit b = false))
        (dispatchByLeaves cont (off + l.leafCount) r A (fun b => B b ∧ bit b = true))

private theorem dispatchByLeaves_depth {n : Nat} {α β : Type}
    (cont : Nat → Bool → (Assignment n × α → Prop) → (Assignment n × β → Prop) →
      DetCommProto (Assignment n × α) (Assignment n × β) (CommDAGLeaf n))
    (d : Nat) (hcont : ∀ m ω A B, (cont m ω A B).depth ≤ d) :
    ∀ (off : Nat) (proto : DetCommProto α (Assignment n × β) Bool) A B,
      (dispatchByLeaves cont off proto A B).depth ≤ proto.depth + d
  | off, .out ω, A, B => by simpa [dispatchByLeaves, DetCommProto.depth] using hcont off ω A B
  | off, .alice bit l r, A, B => by
      dsimp only [dispatchByLeaves, DetCommProto.depth]
      have h1 := dispatchByLeaves_depth cont d hcont off l (fun a => A a ∧ bit a.2 = false) B
      have h2 := dispatchByLeaves_depth cont d hcont (off + l.leafCount) r
        (fun a => A a ∧ bit a.2 = true) B
      omega
  | off, .bob bit l r, A, B => by
      dsimp only [dispatchByLeaves, DetCommProto.depth]
      have h1 := dispatchByLeaves_depth cont d hcont off l A (fun b => B b ∧ bit b = false)
      have h2 := dispatchByLeaves_depth cont d hcont (off + l.leafCount) r A
        (fun b => B b ∧ bit b = true)
      omega

private theorem dispatchByLeaves_ok {n : Nat} {α β : Type}
    {X : Nat → Assignment n × α → Prop} {Y : Nat → Assignment n × β → Prop} {k : Nat}
    (cont : Nat → Bool → (Assignment n × α → Prop) → (Assignment n × β → Prop) →
      DetCommProto (Assignment n × α) (Assignment n × β) (CommDAGLeaf n)) :
    ∀ (off : Nat) (proto : DetCommProto α (Assignment n × β) Bool)
      (R_A : α → Prop) (R_B : Assignment n × β → Prop)
      (A : Assignment n × α → Prop) (B : Assignment n × β → Prop),
      (∀ a, A a → R_A a.2) →
      (∀ b, B b → R_B b) →
      (∀ (m : Nat) (hm : m < (protoLeafRects proto R_A R_B).length)
          (A' : Assignment n × α → Prop) (B' : Assignment n × β → Prop),
        (∀ a, A' a → A a ∧ (GetElem.getElem (protoLeafRects proto R_A R_B) m hm).1 a.2) →
        (∀ b, B' b → B b ∧ (GetElem.getElem (protoLeafRects proto R_A R_B) m hm).2.1 b) →
        LocalRectOK Prod.fst Prod.fst X Y k
          (cont (off + m) (GetElem.getElem (protoLeafRects proto R_A R_B) m hm).2.2 A' B') A' B') →
      LocalRectOK Prod.fst Prod.fst X Y k (dispatchByLeaves cont off proto A B) A B := by
  intro off proto
  induction proto generalizing off with
  | out ω =>
      intro R_A R_B A B hA hB hcont
      dsimp only [dispatchByLeaves]
      have h0 := hcont 0 (by simp [protoLeafRects]) A B
        (fun a ha => ⟨ha, hA a ha⟩) (fun b hb => ⟨hb, hB b hb⟩)
      simpa [protoLeafRects] using h0
  | alice bit l r ihl ihr =>
      intro R_A R_B A B hA hB hcont
      dsimp only [dispatchByLeaves, LocalRectOK]
      let lL := protoLeafRects l (fun x => R_A x ∧ bit x = false) R_B
      let lR := protoLeafRects r (fun x => R_A x ∧ bit x = true) R_B
      have hlenL : lL.length = l.leafCount := protoLeafRects_length l _ _
      refine ⟨ihl off (fun x => R_A x ∧ bit x = false) R_B
          (fun a => A a ∧ bit a.2 = false) B (fun a ⟨ha, hb⟩ => ⟨hA a ha, hb⟩) hB ?_,
        ihr (off + l.leafCount) (fun x => R_A x ∧ bit x = true) R_B
          (fun a => A a ∧ bit a.2 = true) B (fun a ⟨ha, hb⟩ => ⟨hA a ha, hb⟩) hB ?_⟩
      · intro m hm A' B' hA' hB'
        have hm' : m < (protoLeafRects (DetCommProto.alice bit l r) R_A R_B).length := by
          simp only [protoLeafRects, List.length_append]; omega
        have heq : GetElem.getElem (protoLeafRects (DetCommProto.alice bit l r) R_A R_B) m hm' =
            GetElem.getElem lL m hm := List.getElem_append_left hm
        have hstep := hcont m hm' A' B'
          (fun a ha => by rw [heq]; exact ⟨(hA' a ha).1.1, (hA' a ha).2⟩)
          (fun b hb => by rw [heq]; exact hB' b hb)
        rwa [heq] at hstep
      · intro m hm A' B' hA' hB'
        have hmR : m < lR.length := hm
        have hm' : l.leafCount + m < (protoLeafRects (DetCommProto.alice bit l r) R_A R_B).length := by
          change l.leafCount + m < (lL ++ lR).length; rw [List.length_append, hlenL]; omega
        have hge : lL.length ≤ l.leafCount + m := by rw [hlenL]; omega
        have heq : GetElem.getElem (protoLeafRects (DetCommProto.alice bit l r) R_A R_B)
            (l.leafCount + m) hm' = GetElem.getElem lR m hmR := by
          have hm'' : l.leafCount + m < (lL ++ lR).length := hm'
          exact (@List.getElem_append_right _ lL lR (l.leafCount + m) hge hm'').trans
            (by congr 1; omega)
        have hstep := hcont (l.leafCount + m) hm' A' B'
          (fun a ha => by rw [heq]; exact ⟨(hA' a ha).1.1, (hA' a ha).2⟩)
          (fun b hb => by rw [heq]; exact hB' b hb)
        rw [heq, ← Nat.add_assoc] at hstep; exact hstep
  | bob bit l r ihl ihr =>
      intro R_A R_B A B hA hB hcont
      dsimp only [dispatchByLeaves, LocalRectOK]
      let lL := protoLeafRects l R_A (fun y => R_B y ∧ bit y = false)
      let lR := protoLeafRects r R_A (fun y => R_B y ∧ bit y = true)
      have hlenL : lL.length = l.leafCount := protoLeafRects_length l _ _
      refine ⟨ihl off R_A (fun y => R_B y ∧ bit y = false)
          A (fun b => B b ∧ bit b = false) hA (fun b ⟨hb, hbt⟩ => ⟨hB b hb, hbt⟩) ?_,
        ihr (off + l.leafCount) R_A (fun y => R_B y ∧ bit y = true)
          A (fun b => B b ∧ bit b = true) hA (fun b ⟨hb, hbt⟩ => ⟨hB b hb, hbt⟩) ?_⟩
      · intro m hm A' B' hA' hB'
        have hm' : m < (protoLeafRects (DetCommProto.bob bit l r) R_A R_B).length := by
          simp only [protoLeafRects, List.length_append]; omega
        have heq : GetElem.getElem (protoLeafRects (DetCommProto.bob bit l r) R_A R_B) m hm' =
            GetElem.getElem lL m hm := List.getElem_append_left hm
        have hstep := hcont m hm' A' B'
          (fun a ha => by rw [heq]; exact hA' a ha)
          (fun b hb => by rw [heq]; exact ⟨(hB' b hb).1.1, (hB' b hb).2⟩)
        rwa [heq] at hstep
      · intro m hm A' B' hA' hB'
        have hmR : m < lR.length := hm
        have hm' : l.leafCount + m < (protoLeafRects (DetCommProto.bob bit l r) R_A R_B).length := by
          change l.leafCount + m < (lL ++ lR).length; rw [List.length_append, hlenL]; omega
        have hge : lL.length ≤ l.leafCount + m := by rw [hlenL]; omega
        have heq : GetElem.getElem (protoLeafRects (DetCommProto.bob bit l r) R_A R_B)
            (l.leafCount + m) hm' = GetElem.getElem lR m hmR := by
          have hm'' : l.leafCount + m < (lL ++ lR).length := hm'
          exact (@List.getElem_append_right _ lL lR (l.leafCount + m) hge hm'').trans
            (by congr 1; omega)
        have hstep := hcont (l.leafCount + m) hm' A' B'
          (fun a ha => by rw [heq]; exact hA' a ha)
          (fun b hb => by rw [heq]; exact ⟨(hB' b hb).1.1, (hB' b hb).2⟩)
        rw [heq, ← Nat.add_assoc] at hstep; exact hstep

/-- **Theorem A2 (Arbitrary `c`-Bit Line-Communication DAG Semantic Proof → `CommDAGProtocol` &
Monotone Boolean Circuit):**
Every size-`S` general DAG semantic proof `π` in which every line has arbitrary communication cost
`≤ c` (`HasCommCost L c`) and every `axA` line has a `c_ax`-bit monotone KW leaf resolver compiles
into a certified `CommDAGProtocol` of size `S * 2 ^ c + 1` and max bits `max (2 * c) c_ax`, and
hence into a well-formed `MonotoneCircuit n` of size
`≤ (S * 2 ^ c + 1) * 2 ^ (max (2 * c) c_ax)` separating `U_A` from `V_B`. -/
theorem krajicek_general_dag_semantic_to_monotoneCircuit {n : Nat} {α β : Type}
    {P : SplitPred n α β} (π : SemanticProof P) (c c_ax : Nat)
    (hcomm : ∀ (k : Nat) (hk : k < π.lines.length), HasCommCost (π.lines[k]'hk) c)
    (hax : ∀ (k : Nat) (hk : k < π.lines.length),
      (π.steps[k]'(π.len_eq.symm ▸ hk)) = .axA → HasMonoKWLeafResolver P (π.lines[k]'hk) c_ax) :
    ∃ G : CommDAGProtocol (Assignment n × α) (Assignment n × β) n,
      G.size = π.size * 2 ^ c + 1 ∧
      G.MaxBits (max (2 * c) c_ax) ∧
      G.SolvesDisjointMono Prod.fst Prod.fst
        (fun a => P.A a.1 a.2 = true) (fun b => P.B b.1 b.2 = true) ∧
      ∃ I : MonotoneCircuit n, I.WellFormed ∧
        I.size ≤ (π.size * 2 ^ c + 1) * 2 ^ (max (2 * c) c_ax) ∧
        (∀ p, P.U p → I.eval p = true) ∧ (∀ p, P.V p → I.eval p = false) := by
  classical
  let B := 2 ^ c
  have hB_pos : 0 < B := Nat.pow_pos (by decide)
  let lineProto : Nat → DetCommProto α (Assignment n × β) Bool := fun k =>
    if hk : k < π.lines.length then Classical.choose (hcomm k hk) else .out false
  have hlineProto_depth : ∀ k, (lineProto k).depth ≤ c := by
    intro k; dsimp only [lineProto]
    split_ifs with hk
    · exact (Classical.choose_spec (hcomm k hk)).1
    · exact Nat.zero_le c
  have hlineProto_run : ∀ (k : Nat) (hk : k < π.lines.length) p q r,
      (lineProto k).run q (p, r) = (π.lines[k]'hk) p q r := by
    intro k hk p q r; dsimp only [lineProto]
    simp only [hk, ↓reduceDIte]
    exact (Classical.choose_spec (hcomm k hk)).2 p q r
  have hlineProto_leaves : ∀ k, (lineProto k).leafCount ≤ B := by
    intro k
    exact Nat.le_trans (lineProto k).leafCount_le_two_pow
      (Nat.pow_le_pow_right (by decide) (hlineProto_depth k))
  let allRects : Nat → List ((α → Prop) × (Assignment n × β → Prop) × Bool) :=
    fun k => protoLeafRects (lineProto k) (fun _ => True) (fun _ => True)
  have hallRects_len : ∀ k, (allRects k).length = (lineProto k).leafCount :=
    fun k => protoLeafRects_length (lineProto k) _ _
  -- Feasible rectangle for node `idx`: for `idx < π.size * B`, decode `k = idx / B, m = idx % B`.
  -- For `idx = π.size * B` (root), use the full `(U, V)` rectangle.
  let X : Nat → Assignment n × α → Prop := fun idx a =>
    if idx = π.size * B then P.A a.1 a.2 = true
    else
      let k := idx / B
      let m := idx % B
      if hm : m < (allRects k).length then
        (GetElem.getElem (allRects k) m hm).2.2 = false ∧ P.A a.1 a.2 = true ∧ (GetElem.getElem (allRects k) m hm).1 a.2
      else False
  let Y : Nat → Assignment n × β → Prop := fun idx b =>
    if idx = π.size * B then P.B b.1 b.2 = true
    else
      let k := idx / B
      let m := idx % B
      if hm : m < (allRects k).length then
        (GetElem.getElem (allRects k) m hm).2.2 = false ∧ P.B b.1 b.2 = true ∧ (GetElem.getElem (allRects k) m hm).2.1 b
      else False
  -- Empty-rectangle constant chooser (`0` bits).
  let emptyConst : (Assignment n × α → Prop) → (Assignment n × β → Prop) →
      DetCommProto (Assignment n × α) (Assignment n × β) (CommDAGLeaf n) := fun A' _ =>
    @ite _ (∃ a, A' a) (Classical.propDecidable _) (.out (.const true)) (.out (.const false))
  have hemptyConst_ok : ∀ (nodeIdx : Nat) (A' : Assignment n × α → Prop)
      (B' : Assignment n × β → Prop),
      (∀ a b, A' a → B' b → False) →
      LocalRectOK Prod.fst Prod.fst X Y nodeIdx (emptyConst A' B') A' B' := by
    intro nodeIdx A' B' hdisj
    dsimp only [emptyConst]
    split_ifs with hA'
    · obtain ⟨a₀, ha₀⟩ := hA'
      exact fun b hb => hdisj a₀ b ha₀ hb
    · exact fun a ha => hA' ⟨a, ha⟩
  -- Local tree builder for node `idx < π.size * B`.
  let buildLineNode : Nat →
      DetCommProto (Assignment n × α) (Assignment n × β) (CommDAGLeaf n) := fun idx =>
    let k := idx / B
    let m := idx % B
    if hk : k < π.lines.length then
      if hm : m < (allRects k).length then
        if (GetElem.getElem (allRects k) m hm).2.2 = false then
          match hst : π.steps[k]'(π.len_eq.symm ▸ hk) with
          | .axB => emptyConst (X idx) (Y idx)
          | .axA =>
              let protoRes := Classical.choose (hax k hk hst)
              resolveLeafTree protoRes (X idx) (Y idx)
          | .unary i =>
              dispatchByLeaves
                (fun target out A' B' =>
                  if out = false then .out (.goto target) else emptyConst A' B')
                (i * B) (lineProto i) (X idx) (Y idx)
          | .binary i j =>
              dispatchByLeaves
                (fun targetI outI A' B' =>
                  if outI = false then .out (.goto targetI)
                  else
                    dispatchByLeaves
                      (fun targetJ outJ A'' B'' =>
                        if outJ = false then .out (.goto targetJ) else emptyConst A'' B'')
                      (j * B) (lineProto j) A' B')
                (i * B) (lineProto i) (X idx) (Y idx)
        else .out (.const false)
      else .out (.const false)
    else .out (.const false)
  let rootNode : DetCommProto (Assignment n × α) (Assignment n × β) (CommDAGLeaf n) :=
    dispatchByLeaves
      (fun target out A' B' => if out = false then .out (.goto target) else emptyConst A' B')
      ((π.size - 1) * B) (lineProto (π.size - 1))
      (X (π.size * B)) (Y (π.size * B))
  let allNodes : List (DetCommProto (Assignment n × α) (Assignment n × β) (CommDAGLeaf n)) :=
    (List.range (π.size * B)).map buildLineNode ++ [rootNode]
  let G : CommDAGProtocol (Assignment n × α) (Assignment n × β) n :=
    { nodes := allNodes
      root := π.size * B
      root_lt := by simp [allNodes] }
  have hbits : G.MaxBits (max (2 * c) c_ax) := by
    intro t ht
    rcases List.mem_append.mp ht with hline | hroot
    · obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hline
      dsimp only [buildLineNode]
      split_ifs with hk hm hout
      · split
        · dsimp only [emptyConst]; split_ifs <;> exact Nat.zero_le _
        · rename_i hst_gen
          rw [resolveLeafTree_depth]
          exact Nat.le_trans (Classical.choose_spec (hax (idx / B) hk hst_gen)).1
            (Nat.le_max_right _ _)
        · rename_i i hst_gen
          have hd := dispatchByLeaves_depth
            (fun target out A' B' =>
              if out = false then .out (.goto target) else emptyConst A' B')
            0 (fun _ _ _ _ => by dsimp only [emptyConst]; split_ifs <;> exact Nat.le_refl 0)
            (i * B) (lineProto i) (X idx) (Y idx)
          have hi := hlineProto_depth i
          omega
        · rename_i i j hst_gen
          have hd := dispatchByLeaves_depth
            (fun targetI outI A' B' =>
              if outI = false then .out (.goto targetI)
              else dispatchByLeaves
                (fun targetJ outJ A'' B'' =>
                  if outJ = false then .out (.goto targetJ) else emptyConst A'' B'')
                (j * B) (lineProto j) A' B')
            c (fun _ outI A' B' => by
              split_ifs
              · exact Nat.zero_le _
              · have hj := dispatchByLeaves_depth
                  (fun targetJ outJ A'' B'' =>
                    if outJ = false then .out (.goto targetJ) else emptyConst A'' B'')
                  0 (fun _ _ _ _ => by dsimp only [emptyConst]; split_ifs <;> exact Nat.le_refl 0)
                  (j * B) (lineProto j) A' B'
                have hdj := hlineProto_depth j
                omega)
            (i * B) (lineProto i) (X idx) (Y idx)
          have hdi := hlineProto_depth i
          omega
      · exact Nat.zero_le _
      · exact Nat.zero_le _
      · exact Nat.zero_le _
    · obtain rfl := List.mem_singleton.mp hroot
      have hd := dispatchByLeaves_depth
        (fun target out A' B' => if out = false then .out (.goto target) else emptyConst A' B')
        0 (fun _ _ _ _ => by dsimp only [emptyConst]; split_ifs <;> exact Nat.le_refl 0)
        ((π.size - 1) * B) (lineProto (π.size - 1)) (X (π.size * B)) (Y (π.size * B))
      have hds := hlineProto_depth (π.size - 1)
      dsimp only [rootNode]; omega
  -- Helper: any `(a, b) ∈ X idx × Y idx` for `idx < π.size * B` falsifies `π.lines[idx / B]`.
  have hXY_false : ∀ (idx : Nat) (hidx : idx < π.size * B) a b,
      X idx a → Y idx b →
      P.A a.1 a.2 = true ∧ P.B b.1 b.2 = true ∧
      (π.lines[idx / B]'(Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])) ) b.1 a.2 b.2 = false := by
    intro idx hidx a b hXa hYb
    have hne : idx ≠ π.size * B := Nat.ne_of_lt hidx
    dsimp only [X, Y] at hXa hYb
    simp only [hne, ↓reduceIte] at hXa hYb
    split_ifs at hXa with hm
    simp only [hm, ↓reduceDIte] at hYb
    have hk : idx / B < π.lines.length := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hrun := (protoLeafRects_sound (lineProto (idx / B))
      (fun _ => True) (fun _ => True) (idx % B) hm).2.2 a.2 b hXa.2.2 hYb.2.2
    rw [hlineProto_run (idx / B) hk b.1 a.2 b.2] at hrun
    exact ⟨hXa.2.1, hYb.2.1, hrun.trans hXa.1⟩
  -- Helper: jumping to `i * B + m` when `i < k` and `entry.2.2 = false` is valid.
  have hgoto_ok : ∀ (nodeIdx i m : Nat) (hm : m < (allRects i).length)
      (A' : Assignment n × α → Prop) (B' : Assignment n × β → Prop),
      i * B + m < nodeIdx →
      i < π.size →
      (GetElem.getElem (allRects i) m hm).2.2 = false →
      (∀ a, A' a → P.A a.1 a.2 = true ∧ (GetElem.getElem (allRects i) m hm).1 a.2) →
      (∀ b, B' b → P.B b.1 b.2 = true ∧ (GetElem.getElem (allRects i) m hm).2.1 b) →
      LocalRectOK Prod.fst Prod.fst X Y nodeIdx (.out (.goto (i * B + m))) A' B' := by
    intro nodeIdx i m hm A' B' hlt hi hout hA' hB'
    have hmB : m < B := Nat.lt_of_lt_of_le (by rwa [hallRects_len] at hm) (hlineProto_leaves i)
    have hdiv : (i * B + m) / B = i := by
      rw [Nat.mul_comm, Nat.mul_add_div hB_pos, Nat.div_eq_of_lt hmB, Nat.add_zero]
    have hmod : (i * B + m) % B = m := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hmB]
    have hne : i * B + m ≠ π.size * B := by
      have hle : (i + 1) * B ≤ π.size * B := Nat.mul_le_mul_right B hi
      rw [Nat.succ_mul] at hle; omega
    refine ⟨hlt, fun a ha => ?_, fun b hb => ?_⟩
    · dsimp only [X]; simp only [hne, ↓reduceIte, hdiv, hmod, hm, ↓reduceDIte]
      exact ⟨hout, (hA' a ha).1, (hA' a ha).2⟩
    · dsimp only [Y]; simp only [hne, ↓reduceIte, hdiv, hmod, hm, ↓reduceDIte]
      exact ⟨hout, (hB' b hb).1, (hB' b hb).2⟩
  have hsol : G.SolvesDisjointMono Prod.fst Prod.fst
      (fun a => P.A a.1 a.2 = true) (fun b => P.B b.1 b.2 = true) := by
    refine ⟨X, Y, fun a hA => by simp [X, G, hA], fun b hB => by simp [Y, G, hB], ?_⟩
    intro idx hidx
    by_cases hlt : idx < π.size * B
    · have hlen_map : ((List.range (π.size * B)).map buildLineNode).length = π.size * B := by
        simp
      have hget : G.nodes[idx]'hidx = buildLineNode idx := by
        dsimp only [G, allNodes]
        rw [List.getElem_append_left (by omega), List.getElem_map, List.getElem_range]
      rw [hget]
      have hk : idx / B < π.lines.length := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      have hne : idx ≠ π.size * B := Nat.ne_of_lt hlt
      dsimp only [buildLineNode]
      simp only [hk, ↓reduceDIte]
      by_cases hm : idx % B < (allRects (idx / B)).length
      · simp only [hm, ↓reduceDIte]
        by_cases hout : (GetElem.getElem (allRects (idx / B)) (idx % B) hm).2.2 = false
        · simp only [hout, ↓reduceIte]
          have hval := π.valid (idx / B) hk
          have hlt_sub : ∀ {i m : Nat}, i < idx / B → m < (allRects i).length → i * B + m < idx := by
            intro i m hik hmI
            have hmB : m < B := Nat.lt_of_lt_of_le (by rwa [hallRects_len] at hmI) (hlineProto_leaves i)
            have hdiv := Nat.div_add_mod idx B
            have hmul : (i + 1) * B ≤ (idx / B) * B := Nat.mul_le_mul_right B hik
            rw [Nat.succ_mul] at hmul; rw [Nat.mul_comm] at hdiv; omega
          have hXA : ∀ a, X idx a → P.A a.1 a.2 = true := fun a hXa => by
            dsimp only [X] at hXa; simp only [hne, ↓reduceIte, hm, ↓reduceDIte] at hXa; exact hXa.2.1
          have hYB : ∀ b, Y idx b → P.B b.1 b.2 = true := fun b hYb => by
            dsimp only [Y] at hYb; simp only [hne, ↓reduceIte, hm, ↓reduceDIte] at hYb; exact hYb.2.1
          have hlineT : ∀ {i m : Nat} (hi : i < π.lines.length) (hmI : m < (allRects i).length),
              ¬((GetElem.getElem (allRects i) m hmI).2.2 = false) →
              ∀ (a : Assignment n × α) (b : Assignment n × β),
                (GetElem.getElem (allRects i) m hmI).1 a.2 →
                (GetElem.getElem (allRects i) m hmI).2.1 b →
                (π.lines[i]'hi) b.1 a.2 b.2 = true := by
            intro i m hi hmI houtI a b h1 h2
            have hrun := (protoLeafRects_sound (lineProto i) (fun _ => True) (fun _ => True) m hmI).2.2 a.2 b h1 h2
            rw [hlineProto_run i hi b.1 a.2 b.2] at hrun
            rw [hrun]; cases h : (GetElem.getElem (allRects i) m hmI).2.2 with
            | true => rfl | false => exact False.elim (houtI h)
          split
          · rename_i hst_gen; rw [hst_gen] at hval
            apply hemptyConst_ok; intro a b hXa hYb
            obtain ⟨_, hBb, hLF⟩ := hXY_false idx hlt a b hXa hYb
            rw [hval b.1 a.2 b.2 hBb] at hLF; cases hLF
          · rename_i hst_gen
            apply resolveLeafTree_ok; intro a b hXa hYb
            obtain ⟨hAa, hBb, hLF⟩ := hXY_false idx hlt a b hXa hYb
            exact (Classical.choose_spec (hax (idx / B) hk hst_gen)).2 a.1 b.1 a.2 b.2 hAa hBb hLF
          · rename_i i hst_gen; rw [hst_gen] at hval
            obtain ⟨hik, himp⟩ := hval
            have hi_lt : i < π.lines.length := Nat.lt_trans hik hk
            apply dispatchByLeaves_ok _ (i * B) (lineProto i) (fun _ => True) (fun _ => True)
              (X idx) (Y idx) (fun _ _ => trivial) (fun _ _ => trivial)
            intro m hmI A' B' hA' hB'
            split_ifs with houtI
            · exact hgoto_ok idx i m hmI A' B' (hlt_sub hik hmI) hi_lt houtI
                (fun a ha => ⟨hXA a (hA' a ha).1, (hA' a ha).2⟩)
                (fun b hb => ⟨hYB b (hB' b hb).1, (hB' b hb).2⟩)
            · apply hemptyConst_ok; intro a b ha hb
              obtain ⟨_, _, hLF⟩ := hXY_false idx hlt a b (hA' a ha).1 (hB' b hb).1
              rw [himp hi_lt b.1 a.2 b.2 (hlineT hi_lt hmI houtI a b (hA' a ha).2 (hB' b hb).2)] at hLF
              cases hLF
          · rename_i i j hst_gen; rw [hst_gen] at hval
            obtain ⟨hik, hjk, himp⟩ := hval
            have hi_lt : i < π.lines.length := Nat.lt_trans hik hk
            have hj_lt : j < π.lines.length := Nat.lt_trans hjk hk
            apply dispatchByLeaves_ok _ (i * B) (lineProto i) (fun _ => True) (fun _ => True)
              (X idx) (Y idx) (fun _ _ => trivial) (fun _ _ => trivial)
            intro mI hmI A' B' hA' hB'
            split_ifs with houtI
            · exact hgoto_ok idx i mI hmI A' B' (hlt_sub hik hmI) hi_lt houtI
                (fun a ha => ⟨hXA a (hA' a ha).1, (hA' a ha).2⟩)
                (fun b hb => ⟨hYB b (hB' b hb).1, (hB' b hb).2⟩)
            · apply dispatchByLeaves_ok _ (j * B) (lineProto j) (fun _ => True) (fun _ => True)
                A' B' (fun _ _ => trivial) (fun _ _ => trivial)
              intro mJ hmJ A'' B'' hA'' hB''
              split_ifs with houtJ
              · exact hgoto_ok idx j mJ hmJ A'' B'' (hlt_sub hjk hmJ) hj_lt houtJ
                  (fun a ha => ⟨hXA a (hA' a (hA'' a ha).1).1, (hA'' a ha).2⟩)
                  (fun b hb => ⟨hYB b (hB' b (hB'' b hb).1).1, (hB'' b hb).2⟩)
              · apply hemptyConst_ok; intro a b ha hb
                obtain ⟨_, _, hLF⟩ := hXY_false idx hlt a b
                  (hA' a (hA'' a ha).1).1 (hB' b (hB'' b hb).1).1
                have hIT := hlineT hi_lt hmI houtI a b
                  (hA' a (hA'' a ha).1).2 (hB' b (hB'' b hb).1).2
                have hJT := hlineT hj_lt hmJ houtJ a b (hA'' a ha).2 (hB'' b hb).2
                rw [himp hi_lt hj_lt b.1 a.2 b.2 hIT hJT] at hLF; cases hLF
        · simp only [hout, ↓reduceIte, LocalRectOK]
          intro a hXa
          dsimp only [X] at hXa; simp only [hne, ↓reduceIte, hm, ↓reduceDIte] at hXa
          exact hout hXa.1
      · simp only [hm, ↓reduceDIte, LocalRectOK]
        intro a hXa; dsimp only [X] at hXa; simp only [hne, ↓reduceIte, hm, ↓reduceDIte] at hXa
    · have hidx_eq : idx = π.size * B := by
        dsimp only [G, allNodes] at hidx
        simp only [List.length_append, List.length_map, List.length_range, List.length_singleton]
          at hidx
        omega
      subst hidx_eq
      have hget : G.nodes[π.size * B]'hidx = rootNode := by
        dsimp only [G, allNodes]
        rw [List.getElem_append_right (by simp)]
        simp
      rw [hget]
      have hs_lt : π.lines.length - 1 < π.lines.length := Nat.sub_lt π.nonempty Nat.one_pos
      apply dispatchByLeaves_ok _ ((π.size - 1) * B) (lineProto (π.size - 1))
        (fun _ => True) (fun _ => True) (X (π.size * B)) (Y (π.size * B))
        (fun _ _ => trivial) (fun _ _ => trivial)
      intro m hm A' B' hA' hB'
      have hlt_root : (π.size - 1) * B + m < π.size * B := by
        have hmB : m < B :=
          Nat.lt_of_lt_of_le (by rwa [hallRects_len] at hm) (hlineProto_leaves (π.size - 1))
        have h1 : π.size = (π.size - 1) + 1 := by have := π.nonempty; dsimp only [SemanticProof.size]; omega
        conv_rhs => rw [h1, Nat.succ_mul]
        omega
      split_ifs with hout
      · exact hgoto_ok (π.size * B) (π.size - 1) m hm A' B' hlt_root hs_lt hout
          (fun a ha => ⟨by simpa [X] using (hA' a ha).1, (hA' a ha).2⟩)
          (fun b hb => ⟨by simpa [Y] using (hB' b hb).1, (hB' b hb).2⟩)
      · apply hemptyConst_ok
        intro a b ha hb
        have hrun := (protoLeafRects_sound (lineProto (π.size - 1))
          (fun _ => True) (fun _ => True) m hm).2.2 a.2 b (hA' a ha).2 (hB' b hb).2
        dsimp only [SemanticProof.size] at hrun
        have hb_eta : b = (b.1, b.2) := rfl
        rw [hb_eta, hlineProto_run (π.lines.length - 1) hs_lt b.1 a.2 b.2, π.sink_false] at hrun
        exact hout hrun.symm
  obtain ⟨hwf, _, hsz_le, hU, hV⟩ := commDAGProtocol_to_monotoneCircuit hsol
  have hGsz : G.size = π.size * 2 ^ c + 1 := by simp [G, allNodes, CommDAGProtocol.size, B]
  exact ⟨G, hGsz, hbits, hsol, G.toMonotoneCircuit, hwf,
    hGsz ▸ hsz_le (max (2 * c) c_ax) hbits,
    fun p ⟨q, hq⟩ => hU (p, q) hq, fun p ⟨r, hr⟩ => hV (p, r) hr⟩

/-! ## Section 4: Theorem B2 — Krajíček's `CP*` Monotone Boolean Circuit Interpolation -/

/-! ### Self-Contained Batcher Bitonic Merge over `MonotoneCircuit` Wires (`O(L log L)` Gates) -/

/-- A Boolean list is ascending-sorted (`false`s followed by `true`s) with `u` `false` entries. -/
def IsSorted01 (u : Nat) (xs : List Bool) : Prop :=
  xs = List.replicate u false ++ List.replicate (xs.length - u) true ∧ u ≤ xs.length

/-- A Boolean list is bitonic (`0^a 1^b 0^c` or `1^a 0^b 1^c`). -/
def IsBitonic01 (xs : List Bool) : Prop :=
  (∃ a b c : Nat, xs = List.replicate a false ++ List.replicate b true ++ List.replicate c false) ∨
  (∃ a b c : Nat, xs = List.replicate a true ++ List.replicate b false ++ List.replicate c true)

/-- Count the number of `false` entries in a Boolean list. -/
def countFalse (xs : List Bool) : Nat :=
  xs.count false

/-- One compare-swap layer of Batcher bitonic merge on a list of length `2 * m` (`2 * m` gates):
returns `(newGates, lo', hi')` where `lo'[i] = lo[i] ∧ hi[i]` and `hi'[i] = lo[i] ∨ hi[i]`. -/
def bitonicCompareLayer {n : Nat} :
    List (MonoWire n) → List (MonoWire n) → List (MonoGate n) →
      List (MonoGate n) × List (MonoWire n) × List (MonoWire n)
  | [], _, gs => (gs, [], [])
  | _, [], gs => (gs, [], [])
  | x :: xs, y :: ys, gs =>
      let idxAnd := gs.length
      let idxOr := gs.length + 1
      let gs1 := gs ++ [.and x y, .or x y]
      let (gs2, lo, hi) := bitonicCompareLayer xs ys gs1
      (gs2, .gate idxAnd :: lo, .gate idxOr :: hi)

/-- Recursive `r`-layer Batcher bitonic merge network over `2 ^ r` `MonoWire n` wires. -/
def monoBitonicMerge {n : Nat} :
    Nat → List (MonoWire n) → List (MonoGate n) → List (MonoGate n) × List (MonoWire n)
  | 0, ws, gs => (gs, ws)
  | r + 1, ws, gs =>
      let half := 2 ^ r
      let (gs1, lo, hi) := bitonicCompareLayer (ws.take half) (ws.drop half) gs
      let (gs2, loSorted) := monoBitonicMerge r lo gs1
      let (gs3, hiSorted) := monoBitonicMerge r hi gs2
      (gs3, loSorted ++ hiSorted)

private theorem bitonicCompareLayer_spec {n : Nat} :
    ∀ (xs ys : List (MonoWire n)) (gs : List (MonoGate n)),
      xs.length = ys.length →
      (∀ w ∈ xs, w.valid gs.length = true) →
      (∀ w ∈ ys, w.valid gs.length = true) →
      (∀ (i : Nat) (hi : i < gs.length), gs[i].valid i = true) →
      let res := bitonicCompareLayer xs ys gs
      (∃ extra, res.1 = gs ++ extra ∧ extra.length = 2 * xs.length) ∧
      res.2.1.length = xs.length ∧ res.2.2.length = xs.length ∧
      (∀ w ∈ res.2.1, w.valid res.1.length = true) ∧
      (∀ w ∈ res.2.2, w.valid res.1.length = true) ∧
      (∀ (i : Nat) (hi : i < res.1.length), res.1[i].valid i = true) ∧
      (∀ z,
        res.2.1.map (fun w => w.eval z (evalMonoGates z res.1 [])) =
          List.zipWith (· && ·)
            (xs.map (fun w => w.eval z (evalMonoGates z gs [])))
            (ys.map (fun w => w.eval z (evalMonoGates z gs []))) ∧
        res.2.2.map (fun w => w.eval z (evalMonoGates z res.1 [])) =
          List.zipWith (· || ·)
            (xs.map (fun w => w.eval z (evalMonoGates z gs [])))
            (ys.map (fun w => w.eval z (evalMonoGates z gs [])))) := by
  intro xs
  induction xs with
  | nil =>
      intro ys gs hlen _ _ hG
      cases ys with
      | nil => exact ⟨⟨[], (List.append_nil _).symm, rfl⟩, rfl, rfl,
          (fun _ h => by cases h), (fun _ h => by cases h), hG, fun _ => ⟨rfl, rfl⟩⟩
      | cons _ _ => simp at hlen
  | cons x xs ih =>
      intro ys gs hlen hX hY hG
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
          dsimp only [bitonicCompareLayer]
          have hlen' : xs.length = ys.length := by simpa using hlen
          have hx : x.valid gs.length = true := hX x List.mem_cons_self
          have hy : y.valid gs.length = true := hY y List.mem_cons_self
          let gs0 := gs ++ [.and x y]
          let gs1 := gs ++ [.and x y, .or x y]
          have hgs1_eq : gs1 = gs0 ++ [.or x y] := by simp [gs0, gs1]
          have hG0 := append1_monoGates_valid (g := .and x y) hG (by simp [MonoGate.valid, hx, hy])
          have hG1 : ∀ (i : Nat) (hi : i < gs1.length), gs1[i].valid i = true := by
            rw [hgs1_eq]
            apply append1_monoGates_valid hG0
            have hle : gs.length ≤ gs.length + 1 := Nat.le_succ _
            simp [MonoGate.valid, gs0, MonoWire.valid_mono hle hx, MonoWire.valid_mono hle hy]
          have hle1 : gs.length ≤ gs1.length := by simp [gs1]
          have hX1 : ∀ w ∈ xs, w.valid gs1.length = true :=
            fun w hw => MonoWire.valid_mono hle1 (hX w (List.mem_cons_of_mem _ hw))
          have hY1 : ∀ w ∈ ys, w.valid gs1.length = true :=
            fun w hw => MonoWire.valid_mono hle1 (hY w (List.mem_cons_of_mem _ hw))
          obtain ⟨⟨e2, he2, hlen_e2⟩, hloL, hhiL, hWlo, hWhi, hG2, hev⟩ :=
            ih ys gs1 hlen' hX1 hY1 hG1
          have hlen_gs1 : gs1.length = gs.length + 2 := by simp [gs1]
          have hlen_res : (bitonicCompareLayer xs ys gs1).1.length = gs1.length + e2.length := by
            rw [he2, List.length_append]
          refine ⟨⟨[.and x y, .or x y] ++ e2,
              by change (bitonicCompareLayer xs ys gs1).1 = _; rw [he2]; dsimp only [gs1]; rw [List.append_assoc],
              by simp [hlen_e2]; omega⟩,
            by change ((MonoWire.gate gs.length) :: (bitonicCompareLayer xs ys gs1).2.1).length = _; simp [hloL],
            by change ((MonoWire.gate (gs.length + 1)) :: (bitonicCompareLayer xs ys gs1).2.2).length = _; simp [hhiL],
            ?_, ?_, hG2, ?_⟩
          · intro w hw
            rcases List.mem_cons.mp hw with rfl | hmem
            · exact decide_eq_true (by change gs.length < (bitonicCompareLayer xs ys gs1).1.length; omega)
            · exact hWlo w hmem
          · intro w hw
            rcases List.mem_cons.mp hw with rfl | hmem
            · exact decide_eq_true (by change gs.length + 1 < (bitonicCompareLayer xs ys gs1).1.length; omega)
            · exact hWhi w hmem
          · intro z
            have hvalAnd : (MonoWire.gate gs.length).eval z
                (evalMonoGates z (bitonicCompareLayer xs ys gs1).1 []) =
                (x.eval z (evalMonoGates z gs []) && y.eval z (evalMonoGates z gs [])) := by
              have hw_and : (MonoWire.gate gs.length : MonoWire n).valid gs0.length = true := by
                simp [MonoWire.valid, gs0]
              have hpre : (bitonicCompareLayer xs ys gs1).1 = gs0 ++ ([MonoGate.or x y] ++ e2) := by
                rw [he2, hgs1_eq, List.append_assoc]
              rw [hpre, MonoWire.eval_append z gs0 ([MonoGate.or x y] ++ e2) hw_and]
              change (evalMonoGates z (gs ++ [.and x y]) []).getD gs.length false = _
              rw [evalMonoGates_snoc_getD]; rfl
            have hvalOr : (MonoWire.gate (gs.length + 1)).eval z
                (evalMonoGates z (bitonicCompareLayer xs ys gs1).1 []) =
                (x.eval z (evalMonoGates z gs []) || y.eval z (evalMonoGates z gs [])) := by
              have hw_or : (MonoWire.gate (gs.length + 1) : MonoWire n).valid gs1.length = true := by
                simp [MonoWire.valid, gs1]
              rw [he2, MonoWire.eval_append z gs1 e2 hw_or, hgs1_eq]
              have hlen0 : gs0.length = gs.length + 1 := by simp [gs0]
              rw [← hlen0]
              change (evalMonoGates z (gs0 ++ [.or x y]) []).getD gs0.length false = _
              rw [evalMonoGates_snoc_getD]
              dsimp only [MonoGate.eval, gs0]
              rw [MonoWire.eval_append z gs [.and x y] hx, MonoWire.eval_append z gs [.and x y] hy]
            have hxs_eq : xs.map (fun w => w.eval z (evalMonoGates z gs1 [])) =
                xs.map (fun w => w.eval z (evalMonoGates z gs [])) :=
              List.map_congr_left fun w hw =>
                MonoWire.eval_append z gs [.and x y, .or x y] (hX w (List.mem_cons_of_mem _ hw))
            have hys_eq : ys.map (fun w => w.eval z (evalMonoGates z gs1 [])) =
                ys.map (fun w => w.eval z (evalMonoGates z gs [])) :=
              List.map_congr_left fun w hw =>
                MonoWire.eval_append z gs [.and x y, .or x y] (hY w (List.mem_cons_of_mem _ hw))
            have ⟨h1, h2⟩ := hev z
            rw [hxs_eq, hys_eq] at h1 h2
            refine ⟨?_, ?_⟩
            · change ((MonoWire.gate gs.length) :: (bitonicCompareLayer xs ys gs1).2.1).map _ = _
              rw [List.map_cons, List.map_cons, List.map_cons, List.zipWith_cons_cons, hvalAnd, h1]
            · change ((MonoWire.gate (gs.length + 1)) :: (bitonicCompareLayer xs ys gs1).2.2).map _ = _
              rw [List.map_cons, List.map_cons, List.map_cons, List.zipWith_cons_cons, hvalOr, h2]

/-- Pure Boolean bitonic merge on `List Bool` matching `monoBitonicMerge` gate-for-gate. -/
def evalBitonicMerge : Nat → List Bool → List Bool
  | 0, xs => xs
  | r + 1, xs =>
      let half := 2 ^ r
      let lo := List.zipWith (· && ·) (xs.take half) (xs.drop half)
      let hi := List.zipWith (· || ·) (xs.take half) (xs.drop half)
      evalBitonicMerge r lo ++ evalBitonicMerge r hi

private theorem monoBitonicMerge_spec {n : Nat} :
    ∀ (r : Nat) (ws : List (MonoWire n)) (gs : List (MonoGate n)),
      ws.length = 2 ^ r →
      (∀ w ∈ ws, w.valid gs.length = true) →
      (∀ (i : Nat) (hi : i < gs.length), gs[i].valid i = true) →
      let res := monoBitonicMerge r ws gs
      (∃ extra, res.1 = gs ++ extra ∧ extra.length = r * 2 ^ r) ∧
      res.2.length = 2 ^ r ∧
      (∀ w ∈ res.2, w.valid res.1.length = true) ∧
      (∀ (i : Nat) (hi : i < res.1.length), res.1[i].valid i = true) ∧
      (∀ z, res.2.map (fun w => w.eval z (evalMonoGates z res.1 [])) =
        evalBitonicMerge r (ws.map (fun w => w.eval z (evalMonoGates z gs [])))) := by
  intro r
  induction r with
  | zero =>
      intro ws gs hlen hW hG
      exact ⟨⟨[], (List.append_nil _).symm, rfl⟩, hlen, hW, hG, fun _ => rfl⟩
  | succ r ih =>
      intro ws gs hlen hW hG
      dsimp only [monoBitonicMerge]
      have hlen_take : (ws.take (2 ^ r)).length = 2 ^ r := by
        rw [List.length_take, hlen, Nat.pow_succ]; omega
      have hlen_drop : (ws.drop (2 ^ r)).length = 2 ^ r := by
        rw [List.length_drop, hlen, Nat.pow_succ]; omega
      have hW_take : ∀ w ∈ ws.take (2 ^ r), w.valid gs.length = true :=
        fun w hw => hW w (List.mem_of_mem_take hw)
      have hW_drop : ∀ w ∈ ws.drop (2 ^ r), w.valid gs.length = true :=
        fun w hw => hW w (List.mem_of_mem_drop hw)
      obtain ⟨⟨e1, he1, hlen_e1⟩, hloL, hhiL, hWlo, hWhi, hG1, hev1⟩ :=
        bitonicCompareLayer_spec (ws.take (2 ^ r)) (ws.drop (2 ^ r)) gs
          (by omega) hW_take hW_drop hG
      let gs1 := (bitonicCompareLayer (ws.take (2 ^ r)) (ws.drop (2 ^ r)) gs).1
      let lo := (bitonicCompareLayer (ws.take (2 ^ r)) (ws.drop (2 ^ r)) gs).2.1
      let hi := (bitonicCompareLayer (ws.take (2 ^ r)) (ws.drop (2 ^ r)) gs).2.2
      obtain ⟨⟨e2, he2, hlen_e2⟩, hloS_len, hWloS, hG2, hev2⟩ :=
        ih lo gs1 (by dsimp only [lo]; omega) hWlo hG1
      let gs2 := (monoBitonicMerge r lo gs1).1
      let loS := (monoBitonicMerge r lo gs1).2
      have hlen12 : gs1.length ≤ gs2.length := by dsimp only [gs2]; rw [he2, List.length_append]; omega
      have hWhi2 : ∀ w ∈ hi, w.valid gs2.length = true :=
        fun w hw => MonoWire.valid_mono hlen12 (hWhi w hw)
      obtain ⟨⟨e3, he3, hlen_e3⟩, hhiS_len, hWhiS, hG3, hev3⟩ :=
        ih hi gs2 (by dsimp only [hi]; omega) hWhi2 hG2
      let gs3 := (monoBitonicMerge r hi gs2).1
      let hiS := (monoBitonicMerge r hi gs2).2
      have hlen23 : gs2.length ≤ gs3.length := by dsimp only [gs3]; rw [he3, List.length_append]; omega
      refine ⟨⟨e1 ++ e2 ++ e3,
          by change gs3 = _; dsimp only [gs3]; rw [he3]; dsimp only [gs2]; rw [he2]; dsimp only [gs1]; rw [he1]
             simp [List.append_assoc], ?_⟩,
        by rw [List.length_append, hloS_len, hhiS_len, Nat.pow_succ]; omega,
        fun w hw => ?_, hG3, fun z => ?_⟩
      · rw [List.length_append, List.length_append, hlen_e1, hlen_e2, hlen_e3, hlen_take,
          Nat.pow_succ, Nat.succ_mul]
        ring
      · rcases List.mem_append.mp hw with h | h
        · exact MonoWire.valid_mono hlen23 (hWloS w h)
        · exact hWhiS w h
      · rw [List.map_append]
        have hlo_eq : loS.map (fun w => w.eval z (evalMonoGates z gs3 [])) =
            loS.map (fun w => w.eval z (evalMonoGates z gs2 [])) :=
          List.map_congr_left fun w hw => by
            dsimp only [gs3]; rw [he3]; exact MonoWire.eval_append z gs2 e3 (hWloS w hw)
        have hhi_eq : hi.map (fun w => w.eval z (evalMonoGates z gs2 [])) =
            hi.map (fun w => w.eval z (evalMonoGates z gs1 [])) :=
          List.map_congr_left fun w hw => by
            dsimp only [gs2]; rw [he2]; exact MonoWire.eval_append z gs1 e2 (hWhi w hw)
        rw [hlo_eq, hev2 z, hev3 z, hhi_eq, (hev1 z).1, (hev1 z).2]
        simp only [evalBitonicMerge, List.map_take, List.map_drop]

/-- Characterization of a 0–1 bitonic sequence via indicator intervals (`0^a 1^b 0^c` or `1^a 0^b 1^c`). -/
private theorem isBitonic01_iff_getElem (xs : List Bool) :
    IsBitonic01 xs ↔
      (∃ a b : Nat, a + b ≤ xs.length ∧
        ∀ (i : Nat) (hi : i < xs.length), xs[i]'hi = decide (a ≤ i ∧ i < a + b)) ∨
      (∃ a b : Nat, a + b ≤ xs.length ∧
        ∀ (i : Nat) (hi : i < xs.length), xs[i]'hi = decide (i < a ∨ a + b ≤ i)) := by
  constructor
  · rintro (⟨a, b, c, heq⟩ | ⟨a, b, c, heq⟩)
    · left
      have hlen : xs.length = a + b + c := by rw [heq]; simp; omega
      refine ⟨a, b, by omega, fun i hi => ?_⟩
      let ys := List.replicate a false ++ List.replicate b true ++ List.replicate c false
      have hi' : i < ys.length := by dsimp only [ys]; rwa [← heq]
      have heq_i : xs[i]'hi = ys[i]'hi' := by subst heq; rfl
      rw [heq_i]; dsimp only [ys]
      by_cases h1 : i < a
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_replicate]
        exact (decide_eq_false (by omega)).symm
      · by_cases h2 : i < a + b
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega),
            List.getElem_replicate]
          exact (decide_eq_true (by omega)).symm
        · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
          exact (decide_eq_false (by omega)).symm
    · right
      have hlen : xs.length = a + b + c := by rw [heq]; simp; omega
      refine ⟨a, b, by omega, fun i hi => ?_⟩
      let ys := List.replicate a true ++ List.replicate b false ++ List.replicate c true
      have hi' : i < ys.length := by dsimp only [ys]; rwa [← heq]
      have heq_i : xs[i]'hi = ys[i]'hi' := by subst heq; rfl
      rw [heq_i]; dsimp only [ys]
      by_cases h1 : i < a
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_replicate]
        exact (decide_eq_true (by omega)).symm
      · by_cases h2 : i < a + b
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega),
            List.getElem_replicate]
          exact (decide_eq_false (by omega)).symm
        · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
          exact (decide_eq_true (by omega)).symm
  · rintro (⟨a, b, hab, h⟩ | ⟨a, b, hab, h⟩)
    · left
      refine ⟨a, b, xs.length - (a + b), ?_⟩
      apply List.ext_getElem
      · simp; omega
      · intro i hi1 hi2
        rw [h i hi1]
        by_cases h1 : i < a
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
            List.getElem_replicate]
          exact decide_eq_false (by omega)
        · by_cases h2 : i < a + b
          · rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_right (by simp; omega), List.getElem_replicate]
            exact decide_eq_true (by omega)
          · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
            exact decide_eq_false (by omega)
    · right
      refine ⟨a, b, xs.length - (a + b), ?_⟩
      apply List.ext_getElem
      · simp; omega
      · intro i hi1 hi2
        rw [h i hi1]
        by_cases h1 : i < a
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
            List.getElem_replicate]
          exact decide_eq_true (by omega)
        · by_cases h2 : i < a + b
          · rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_right (by simp; omega), List.getElem_replicate]
            exact decide_eq_false (by omega)
          · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
            exact decide_eq_true (by omega)

private theorem countFalse_zipWith_and_or :
    ∀ (xs ys : List Bool), xs.length = ys.length →
      countFalse (List.zipWith (· && ·) xs ys) + countFalse (List.zipWith (· || ·) xs ys) =
        countFalse xs + countFalse ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, hlen => by
      have ih := countFalse_zipWith_and_or xs ys (by simpa using hlen)
      dsimp only [countFalse] at ih ⊢
      cases x <;> cases y <;> simp [List.zipWith_cons_cons, List.count_cons] <;> omega

private theorem countFalse_eq_length_iff (xs : List Bool) :
    countFalse xs = xs.length ↔ xs = List.replicate xs.length false := by
  induction xs with
  | nil => simp [countFalse]
  | cons x xs ih =>
      dsimp only [countFalse] at ih ⊢
      cases x
      · simp [List.count_cons, List.replicate_succ, ih]
      · have h0 : List.count false (true :: xs) = List.count false xs := by simp [List.count_cons]
        rw [h0]
        constructor
        · intro h; have hle := List.count_le_length (a := false) (l := xs)
          simp only [List.length_cons] at h; omega
        · intro h; simp only [List.length_cons, List.replicate_succ] at h; cases h

private theorem countFalse_eq_zero_iff (xs : List Bool) :
    countFalse xs = 0 ↔ xs = List.replicate xs.length true := by
  induction xs with
  | nil => simp [countFalse]
  | cons x xs ih =>
      dsimp only [countFalse] at ih ⊢
      cases x
      · simp [List.count_cons, List.replicate_succ]
      · simp [List.count_cons, List.replicate_succ, ih]

/-- **One-Pass 0–1 Bitonic Halving Lemma:**
On any bitonic `xs` of length `2 * N`, `lo = xs.take N ∧ xs.drop N` and `hi = xs.take N ∨ xs.drop N`
are both bitonic of length `N`, preserve total `countFalse`, and satisfy either `lo = 0^N` or
`hi = 1^N`. -/
private theorem bitonic_halving_step (N : Nat) (xs : List Bool) (hlen : xs.length = 2 * N)
    (hbit : IsBitonic01 xs) :
    let lo := List.zipWith (· && ·) (xs.take N) (xs.drop N)
    let hi := List.zipWith (· || ·) (xs.take N) (xs.drop N)
    lo.length = N ∧ hi.length = N ∧
    countFalse lo + countFalse hi = countFalse xs ∧
    IsBitonic01 lo ∧ IsBitonic01 hi ∧
    (lo = List.replicate N false ∨ hi = List.replicate N true) := by
  have hlt : (xs.take N).length = N := by rw [List.length_take]; omega
  have hld : (xs.drop N).length = N := by rw [List.length_drop]; omega
  have hlo_len : (List.zipWith (· && ·) (xs.take N) (xs.drop N)).length = N := by
    rw [List.length_zipWith, hlt, hld, Nat.min_self]
  have hhi_len : (List.zipWith (· || ·) (xs.take N) (xs.drop N)).length = N := by
    rw [List.length_zipWith, hlt, hld, Nat.min_self]
  have hcf : countFalse (List.zipWith (· && ·) (xs.take N) (xs.drop N)) +
      countFalse (List.zipWith (· || ·) (xs.take N) (xs.drop N)) = countFalse xs := by
    rw [countFalse_zipWith_and_or _ _ (by omega)]
    have hsp : xs = xs.take N ++ xs.drop N := (List.take_append_drop N xs).symm
    dsimp only [countFalse]
    conv_rhs => rw [hsp]
    rw [List.count_append]
  refine ⟨hlo_len, hhi_len, hcf, ?_⟩
  have hcase_010 : ∀ (ys : List Bool), ys.length = 2 * N →
      (∃ a b : Nat, a + b ≤ ys.length ∧
        ∀ (i : Nat) (hi : i < ys.length), ys[i]'hi = decide (a ≤ i ∧ i < a + b)) →
      let loY := List.zipWith (· && ·) (ys.take N) (ys.drop N)
      let hiY := List.zipWith (· || ·) (ys.take N) (ys.drop N)
      IsBitonic01 loY ∧ IsBitonic01 hiY ∧
      (loY = List.replicate N false ∨ hiY = List.replicate N true) := by
    intro ys hylen ⟨a, b, hab, hget⟩
    have hltY : (ys.take N).length = N := by rw [List.length_take]; omega
    have hldY : (ys.drop N).length = N := by rw [List.length_drop]; omega
    have hloL : (List.zipWith (· && ·) (ys.take N) (ys.drop N)).length = N := by
      rw [List.length_zipWith, hltY, hldY, Nat.min_self]
    have hhiL : (List.zipWith (· || ·) (ys.take N) (ys.drop N)).length = N := by
      rw [List.length_zipWith, hltY, hldY, Nat.min_self]
    have hgl : ∀ (i : Nat) (hi : i < N),
        GetElem.getElem (List.zipWith (· && ·) (ys.take N) (ys.drop N)) i (by omega) =
          (ys[i]'(by omega) && ys[N + i]'(by omega)) := fun i hi => by
      simp [List.getElem_zipWith, List.getElem_take, List.getElem_drop]
    have hgh : ∀ (i : Nat) (hi : i < N),
        GetElem.getElem (List.zipWith (· || ·) (ys.take N) (ys.drop N)) i (by omega) =
          (ys[i]'(by omega) || ys[N + i]'(by omega)) := fun i hi => by
      simp [List.getElem_zipWith, List.getElem_take, List.getElem_drop]
    by_cases hbN : b ≤ N
    · have hlo0 : List.zipWith (· && ·) (ys.take N) (ys.drop N) = List.replicate N false := by
        apply List.ext_getElem (by simp [hloL]); intro i hi1 _
        have hiN : i < N := by omega
        rw [hgl i hiN, hget i (by omega), hget (N + i) (by omega), List.getElem_replicate]
        by_cases h1 : a ≤ i ∧ i < a + b
        · have h2 : ¬(a ≤ N + i ∧ N + i < a + b) := by omega
          simp [h1, h2]
        · simp [h1]
      refine ⟨Or.inl ⟨N, 0, 0, by simp [hlo0]⟩, ?_, Or.inl hlo0⟩
      rw [isBitonic01_iff_getElem]
      by_cases haN : a + b ≤ N
      · left; refine ⟨a, b, by omega, fun i hi => ?_⟩
        have hiN : i < N := by omega
        rw [hgh i hiN, hget i (by omega), hget (N + i) (by omega)]
        have h2 : ¬(a ≤ N + i ∧ N + i < a + b) := by omega
        simp [h2]
      · by_cases ha_ge : N ≤ a
        · left; refine ⟨a - N, b, by omega, fun i hi => ?_⟩
          have hiN : i < N := by omega
          rw [hgh i hiN, hget i (by omega), hget (N + i) (by omega)]
          have h1 : ¬(a ≤ i ∧ i < a + b) := by omega
          have hiff : (a ≤ N + i ∧ N + i < a + b) ↔ (a - N ≤ i ∧ i < a - N + b) := by omega
          simp [h1, hiff]
        · right; refine ⟨a + b - N, N - b, by omega, fun i hi => ?_⟩
          have hiN : i < N := by omega
          rw [hgh i hiN, hget i (by omega), hget (N + i) (by omega)]
          by_cases h1 : i < a + b - N
          · have h2 : a ≤ N + i ∧ N + i < a + b := by omega
            simp [h1, h2]
          · by_cases h2 : a ≤ i
            · have h3 : a ≤ i ∧ i < a + b := by omega
              have h4 : a + b - N + (N - b) ≤ i := by omega
              simp [h3, h4]
            · have h3 : ¬(a ≤ i ∧ i < a + b) := by omega
              have h4 : ¬(a ≤ N + i ∧ N + i < a + b) := by omega
              have h5 : ¬(i < a + b - N ∨ a + b - N + (N - b) ≤ i) := by omega
              simp [h3, h4, h5]
    · have hhi1 : List.zipWith (· || ·) (ys.take N) (ys.drop N) = List.replicate N true := by
        apply List.ext_getElem (by simp [hhiL]); intro i hi1 _
        have hiN : i < N := by omega
        rw [hgh i hiN, hget i (by omega), hget (N + i) (by omega), List.getElem_replicate]
        by_cases h1 : a ≤ i
        · have h2 : a ≤ i ∧ i < a + b := by omega
          simp [h2]
        · have h2 : a ≤ N + i ∧ N + i < a + b := by omega
          simp [h2]
      refine ⟨?_, Or.inr ⟨N, 0, 0, by simp [hhi1]⟩, Or.inr hhi1⟩
      rw [isBitonic01_iff_getElem]
      left; refine ⟨a, b - N, by omega, fun i hi => ?_⟩
      have hiN : i < N := by omega
      rw [hgl i hiN, hget i (by omega), hget (N + i) (by omega)]
      by_cases h1 : a ≤ i ∧ i < a + (b - N)
      · have h2 : a ≤ i ∧ i < a + b := by omega
        have h3 : a ≤ N + i ∧ N + i < a + b := by omega
        simp [h1, h2, h3]
      · by_cases h2 : a ≤ i ∧ i < a + b
        · have h3 : ¬(a ≤ N + i ∧ N + i < a + b) := by omega
          rw [decide_eq_false h3, decide_eq_false h1, Bool.and_false]
        · rw [decide_eq_false h2, decide_eq_false h1, Bool.false_and]
  rcases (isBitonic01_iff_getElem xs).mp hbit with h010 | ⟨a, b, hab, hget⟩
  · exact hcase_010 xs hlen h010
  · -- Case `1^a 0^b 1^c` follows by Boolean negation duality from `0^a 1^b 0^c`!
    let ys := xs.map (!·)
    have hylen : ys.length = 2 * N := by simp [ys, hlen]
    have hy010 : ∃ a b : Nat, a + b ≤ ys.length ∧
        ∀ (i : Nat) (hi : i < ys.length), ys[i]'hi = decide (a ≤ i ∧ i < a + b) := by
      refine ⟨a, b, by simpa [ys] using hab, fun i hi => ?_⟩
      have hi' : i < xs.length := by simpa [ys] using hi
      simp only [ys, List.getElem_map, hget i hi']
      by_cases h1 : i < a ∨ a + b ≤ i
      · have h2 : ¬(a ≤ i ∧ i < a + b) := by omega
        simp [h1, h2]
      · have h2 : a ≤ i ∧ i < a + b := by omega
        simp [h1, h2]
    obtain ⟨hloY_bit, hhiY_bit, hpureY⟩ := hcase_010 ys hylen hy010
    have hneg_bit : ∀ zs : List Bool, IsBitonic01 zs → IsBitonic01 (zs.map (!·)) := by
      rintro zs (⟨p, q, r, rfl⟩ | ⟨p, q, r, rfl⟩)
      · exact Or.inr ⟨p, q, r, by simp [List.map_append, List.map_replicate]⟩
      · exact Or.inl ⟨p, q, r, by simp [List.map_append, List.map_replicate]⟩
    have hlo_eq : List.zipWith (· && ·) (xs.take N) (xs.drop N) =
        (List.zipWith (· || ·) (ys.take N) (ys.drop N)).map (!·) := by
      apply List.ext_getElem (by simp [hlo_len, ys, hlen]; omega)
      intro i hi1 hi2
      have hiN : i < N := by omega
      simp [ys, List.getElem_zipWith, List.getElem_take, List.getElem_drop, Bool.not_or]
    have hhi_eq : List.zipWith (· || ·) (xs.take N) (xs.drop N) =
        (List.zipWith (· && ·) (ys.take N) (ys.drop N)).map (!·) := by
      apply List.ext_getElem (by simp [hhi_len, ys, hlen]; omega)
      intro i hi1 hi2
      have hiN : i < N := by omega
      simp [ys, List.getElem_zipWith, List.getElem_take, List.getElem_drop, Bool.not_and]
    refine ⟨hlo_eq ▸ hneg_bit _ hhiY_bit, hhi_eq ▸ hneg_bit _ hloY_bit, ?_⟩
    rcases hpureY with h0 | h1
    · right; rw [hhi_eq, h0, List.map_replicate]; rfl
    · left; rw [hlo_eq, h1, List.map_replicate]; rfl

/-- **Batcher 0–1 Bitonic Merge Correctness:** on any bitonic Boolean list of length `2 ^ r`,
`evalBitonicMerge r xs` produces `0^(countFalse xs) 1^(2 ^ r - countFalse xs)`. -/
theorem evalBitonicMerge_sorted :
    ∀ (r : Nat) (xs : List Bool), xs.length = 2 ^ r → IsBitonic01 xs →
      evalBitonicMerge r xs =
        List.replicate (countFalse xs) false ++ List.replicate (2 ^ r - countFalse xs) true := by
  intro r
  induction r with
  | zero =>
      intro xs hlen _
      cases xs with
      | nil => simp at hlen
      | cons x xs =>
          cases xs with
          | nil => cases x <;> rfl
          | cons _ _ => simp at hlen
  | succ r ih =>
      intro xs hlen hbit
      have hstep := bitonic_halving_step (2 ^ r) xs (by rw [hlen, Nat.pow_succ]; omega) hbit
      obtain ⟨hlo_len, hhi_len, hcf, hlo_bit, hhi_bit, hpure⟩ := hstep
      let lo := List.zipWith (· && ·) (xs.take (2 ^ r)) (xs.drop (2 ^ r))
      let hi := List.zipWith (· || ·) (xs.take (2 ^ r)) (xs.drop (2 ^ r))
      dsimp only [evalBitonicMerge]
      rw [ih lo hlo_len hlo_bit, ih hi hhi_len hhi_bit]
      rcases hpure with hlo0 | hhi1
      · have hcf_lo : countFalse lo = 2 ^ r := by
          rw [(countFalse_eq_length_iff lo).mpr (by rwa [hlo_len]), hlo_len]
        have hcf_hi_le : countFalse hi ≤ 2 ^ r := hhi_len ▸ List.count_le_length
        have hcf_eq : 2 ^ r + countFalse hi = countFalse xs := by
          dsimp only [lo, hi] at hcf_lo ⊢; omega
        rw [hcf_lo, Nat.sub_self, List.replicate_zero, List.append_nil, ← List.append_assoc,
          ← List.replicate_add, hcf_eq]
        congr 2; rw [Nat.pow_succ]; omega
      · have hcf_hi : countFalse hi = 0 := by
          rw [(countFalse_eq_zero_iff hi).mpr (by rwa [hhi_len])]
        have hcf_lo_le : countFalse lo ≤ 2 ^ r := hlo_len ▸ List.count_le_length
        rw [hcf_hi, Nat.sub_zero, List.replicate_zero, List.nil_append, List.append_assoc,
          ← List.replicate_add]
        have hcf_eq : countFalse lo = countFalse xs := by
          dsimp only [lo, hi] at hcf_hi ⊢; omega
        rw [hcf_eq]
        congr 2; rw [Nat.pow_succ]; omega

/-- Reversing one sorted 0–1 vector of length `L` and appending another produces a bitonic vector
of length `2 * L` whose `countFalse` equals `u + v`. -/
theorem sorted_rev_append_bitonic {L u v : Nat} (_hu : u ≤ L) (_hv : v ≤ L) :
    let a := List.replicate u false ++ List.replicate (L - u) true
    let b := List.replicate v false ++ List.replicate (L - v) true
    IsBitonic01 (a.reverse ++ b) ∧ countFalse (a.reverse ++ b) = u + v := by
  dsimp only
  rw [List.reverse_append, List.reverse_replicate, List.reverse_replicate]
  refine ⟨Or.inr ⟨L - u, u + v, L - v, ?_⟩, ?_⟩
  · rw [List.append_assoc, ← List.append_assoc (List.replicate u false), ← List.replicate_add,
      List.append_assoc]
  · simp [countFalse, List.count_append, List.count_replicate]

/-! ### Krajíček's `CP*` Monotone Boolean Circuit Compiler -/

/-- Build a monotone `OR` over all positive shared `z`-variables appearing in clause `c`, adding at
most `(clausePosZVars c).length ≤ nZ` gates. -/
def compileClausePosZOr {nZ : Nat} :
    List (Fin nZ) → List (MonoGate nZ) → List (MonoGate nZ) × MonoWire nZ
  | [], gs => (gs, .const false)
  | [i], gs => (gs, .var i)
  | i :: is, gs =>
      let (gs1, w1) := compileClausePosZOr is gs
      (gs1 ++ [.or (.var i) w1], .gate gs1.length)

private theorem compileClausePosZOr_spec {nZ : Nat} :
    ∀ (vs : List (Fin nZ)) (gs : List (MonoGate nZ)),
      (∀ (i : Nat) (hi : i < gs.length), gs[i].valid i = true) →
      let res := compileClausePosZOr vs gs
      (∃ extra, res.1 = gs ++ extra ∧ extra.length ≤ vs.length) ∧
      res.2.valid res.1.length = true ∧
      (∀ (i : Nat) (hi : i < res.1.length), res.1[i].valid i = true) ∧
      (∀ p : Assignment nZ,
        res.2.eval p (evalMonoGates p res.1 []) = vs.any (fun v => p v)) := by
  intro vs
  induction vs with
  | nil => intro gs hG; exact ⟨⟨[], (List.append_nil _).symm, Nat.le_refl 0⟩, rfl, hG, fun _ => rfl⟩
  | cons i is ih =>
      intro gs hG
      cases is with
      | nil =>
          exact ⟨⟨[], (List.append_nil _).symm, Nat.zero_le _⟩, rfl, hG,
            fun p => by simp [compileClausePosZOr, MonoWire.eval]⟩
      | cons j js =>
          dsimp only [compileClausePosZOr]
          obtain ⟨⟨e1, he1, hlen1⟩, hw1, hG1, hev1⟩ := ih gs hG
          let gs1 := (compileClausePosZOr (j :: js) gs).1
          let w1 := (compileClausePosZOr (j :: js) gs).2
          refine ⟨⟨e1 ++ [.or (.var i) w1], by rw [he1, List.append_assoc],
              by simp only [List.length_append, List.length_cons, List.length_nil] at hlen1 ⊢; omega⟩,
            by simp [MonoWire.valid],
            append1_monoGates_valid hG1 (by simp only [MonoGate.valid, MonoWire.valid, Bool.true_and]; exact hw1),
            fun p => ?_⟩
          change (evalMonoGates p (gs1 ++ [.or (.var i) w1]) []).getD gs1.length false = _
          rw [evalMonoGates_snoc_getD]
          dsimp only [MonoGate.eval]
          rw [hev1 p, List.any_cons]; rfl

/-- Deduplicated positive `z`-variables of a clause (length `≤ nZ`). -/
def clausePosZVarsDedup {nA nB nZ : Nat} (c : Clause (nA + nB + nZ)) : List (Fin nZ) :=
  (List.finRange nZ).filter (fun i => decide (i ∈ clausePosZVars c))

private theorem clausePosZVarsDedup_len {nA nB nZ : Nat} (c : Clause (nA + nB + nZ)) :
    (clausePosZVarsDedup c).length ≤ nZ := by
  have h := List.length_filter_le (fun i => decide (i ∈ clausePosZVars c)) (List.finRange nZ)
  rwa [List.length_finRange] at h

private theorem clausePosZVarsDedup_any {nA nB nZ : Nat} (c : Clause (nA + nB + nZ))
    (p : Assignment nZ) :
    (clausePosZVarsDedup c).any (fun i => p i) = (clausePosZVars c).any (fun i => p i) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, clausePosZVarsDedup, List.mem_filter, List.mem_finRange,
    decide_eq_true_eq, true_and]

/-- **Thermometer-Wire Representation of a Cutting Planes Line:**
For Alice partial-sum radius `R : Nat`, a line `l` is encoded by `2 * R + 1` monotone wires
`w[m]` (`0 ≤ m ≤ 2 * R`, threshold `t = (m : Int) - (R : Int)`), sorted ascending in `m`, such that:
- For Alice (`S.evalA q p₀ = true`, `cpAliceSum l q ≤ t`): `w[m](p₀) = true`.
- For Bob (`S.evalB r p₁ = true`, `t + cpBobSum l (p₁, r) < l.rhs`): `w[m](p₁) = false`. -/
def CPThermoInv {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) (R : Nat)
    (gs : List (MonoGate nZ)) (l : CPLineq (nA + nB + nZ)) (ws : List (MonoWire nZ)) : Prop :=
  ∃ hlen : ws.length = 2 * R + 1,
    (∀ w ∈ ws, w.valid gs.length = true) ∧
    (∀ p : Assignment nZ, ∃ u : Nat, IsSorted01 u (ws.map (fun w => w.eval p (evalMonoGates p gs [])))) ∧
    (∀ (m : Nat) (hm : m < 2 * R + 1) (p₀ : Assignment nZ) (q : Assignment nA),
      S.evalA q p₀ = true → cpAliceSum l q ≤ (m : Int) - (R : Int) →
      (ws[m]'(hlen ▸ hm)).eval p₀ (evalMonoGates p₀ gs []) = true) ∧
    (∀ (m : Nat) (hm : m < 2 * R + 1) (p₁ : Assignment nZ) (r : Assignment nB),
      S.evalB r p₁ = true → ((m : Int) - (R : Int)) + cpBobSum l (p₁, r) < l.rhs →
      (ws[m]'(hlen ▸ hm)).eval p₁ (evalMonoGates p₁ gs []) = false)

/-- Pad a length-`2 * R + 1` thermometer wire vector to length `L` by repeating its top wire `w[2 * R]`. -/
def padThermoWires {nZ : Nat} (R L : Nat) (ws : List (MonoWire nZ)) : List (MonoWire nZ) :=
  ws ++ List.replicate (L - (2 * R + 1)) (ws.getD (2 * R) (.const false))

/-- Compile one `CPStep` into updated `(gates, lineWireTable)` using Batcher bitonic merge for `.add`. -/
def compileCPStepThermo {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) (R rPow : Nat)
    (st : List (MonoGate nZ) × List (List (MonoWire nZ)))
    (s : CPStep (nA + nB + nZ)) : List (MonoGate nZ) × List (List (MonoWire nZ)) :=
  let gs := st.1
  let tbl := st.2
  let M := 2 * R + 1
  let L := 2 ^ rPow
  let allConst (b : Bool) : List (MonoWire nZ) := List.replicate M (.const b)
  match s with
  | .axiomNonneg _ =>
      let ws := (List.range M).map fun (m : Nat) =>
        if (m : Int) - (R : Int) < 0 then .const false else .const true
      (gs, tbl ++ [ws])
  | .axiomUpper v =>
      let thresh : Int := if isVarX nA nB nZ v then -1 else 0
      let ws := (List.range M).map fun (m : Nat) =>
        if (m : Int) - (R : Int) < thresh then .const false else .const true
      (gs, tbl ++ [ws])
  | .axiomClause c =>
      if decide (c ∈ S.clausesA) then
        let (gs1, wOr) := compileClausePosZOr (clausePosZVarsDedup c) gs
        let l := clauseToCPLineq c
        let ws := (List.range M).map fun (m : Nat) =>
          let t : Int := (m : Int) - (R : Int)
          if t < l.rhs - 1 then .const false
          else if t == l.rhs - 1 then wOr
          else .const true
        (gs1, tbl ++ [ws])
      else
        -- `B`-clause has `cpAliceSum = 0` and `cpBobSum ≥ l.rhs` whenever `S.evalB r p₁ = true`.
        let ws := (List.range M).map fun (m : Nat) =>
          if (m : Int) - (R : Int) < 0 then .const false else .const true
        (gs, tbl ++ [ws])
  | .scale k i =>
      let wi := tbl.getD i (allConst false)
      let ws :=
        if k == 0 then
          (List.range M).map fun (m : Nat) =>
            if (m : Int) - (R : Int) < 0 then .const false else .const true
        else
          (List.range M).map fun (m : Nat) =>
            let t : Int := (m : Int) - (R : Int)
            let tPrev : Int := t / (k : Int)
            if tPrev < -(R : Int) then .const false
            else if (R : Int) < tPrev then wi.getD (2 * R) (.const false)
            else wi.getD (tPrev + (R : Int)).toNat (.const false)
      (gs, tbl ++ [ws])
  | .div d i =>
      let wi := tbl.getD i (allConst false)
      let ws := (List.range M).map fun (m : Nat) =>
        let t : Int := (m : Int) - (R : Int)
        let tPrev : Int := (d : Int) * t
        if tPrev < -(R : Int) then .const false
        else if (R : Int) < tPrev then wi.getD (2 * R) (.const false)
        else wi.getD (tPrev + (R : Int)).toNat (.const false)
      (gs, tbl ++ [ws])
  | .add i j =>
      let wi := padThermoWires R L (tbl.getD i (allConst false))
      let wj := padThermoWires R L (tbl.getD j (allConst false))
      let (gs1, merged) := monoBitonicMerge (rPow + 1) (wi.reverse ++ wj) gs
      let ws := (List.range M).map fun (m : Nat) => merged.getD (m + R) (.const false)
      (gs1, tbl ++ [ws])

/-- Helper: monotonic wire table lookup preserves `IsSorted01` along any monotone index function. -/
private theorem sorted01_of_mono_bool (xs : List Bool)
    (hmono : ∀ i j (hi : i < xs.length) (hj : j < xs.length), i ≤ j → xs[i]'hi = true → xs[j]'hj = true) :
    ∃ u : Nat, IsSorted01 u xs := by
  induction xs with
  | nil => exact ⟨0, rfl, Nat.le_refl 0⟩
  | cons x xs ih =>
      have hmono' : ∀ i j (hi : i < xs.length) (hj : j < xs.length),
          i ≤ j → xs[i]'hi = true → xs[j]'hj = true := fun i j hi hj hij h =>
        hmono (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (Nat.succ_le_succ hij) h
      obtain ⟨u, hrec, hule⟩ := ih hmono'
      cases x with
      | false =>
          refine ⟨u + 1, ?_, Nat.succ_le_succ hule⟩
          simp only [List.length_cons, Nat.succ_sub_succ_eq_sub, List.replicate_succ]
          exact congrArg (false :: ·) hrec
      | true =>
          have hall : ∀ (j : Nat) (hj : j < xs.length), xs[j]'hj = true := fun j hj =>
            hmono 0 (j + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hj) (Nat.zero_le _) rfl
          have hxs : xs = List.replicate xs.length true := by
            apply List.ext_getElem (by simp)
            intro j hj1 _
            rw [hall j hj1, List.getElem_replicate]
          refine ⟨0, ?_, Nat.zero_le _⟩
          simp only [List.length_cons, Nat.sub_zero, List.replicate_zero, List.nil_append,
            List.replicate_succ]
          exact congrArg (true :: ·) hxs

private theorem intSum_eq_zero_of_forall {α : Type} (xs : List α) (f : α → Int)
    (h : ∀ x ∈ xs, f x = 0) : intSum xs f = 0 := by
  have h0 : intSum xs f = intSum xs (fun _ => (0 : Int)) := intSum_congr h
  rw [h0, intSum_const, Int.mul_zero]

private theorem clauseToCPLineq_alice_ge {nA nB nZ : Nat} (c : Clause (nA + nB + nZ))
    (_hAc : isAClause nA nB nZ c = true) (_hpos : ∀ l ∈ c, isVarZ nA nB nZ l.var = true → l.sign = true)
    (q : Assignment nA) :
    (clauseToCPLineq c).rhs - 1 ≤ cpAliceSum (clauseToCPLineq c) q := by
  have hlhs := cpLineq_lhs_eq_split (clauseToCPLineq c) (fun _ => false) q (fun _ => false)
  have hbob0 : cpBobSum (clauseToCPLineq c) (fun _ => false, fun _ => false) = 0 := by
    dsimp only [cpBobSum]
    simp only [Bool.false_eq_true, ↓reduceIte, intSum_const, Int.mul_zero, Int.add_zero]
  rw [hbob0, Int.add_zero] at hlhs; rw [← hlhs]
  let a : Assignment (nA + nB + nZ) := @splitAssign nA nB nZ q (fun _ => false) (fun _ => false)
  have hsum : (clauseToCPLineq c).lhs a - (clauseToCPLineq c).rhs + 1 =
      intSum c (fun l => if l.eval a then (1 : Int) else 0) := by
    dsimp only [CPLineq.lhs, clauseToCPLineq]
    have hswap : intSum (List.finRange (nA + nB + nZ))
        (fun i => if a i then intSum c (fun l => if l.var == i then if l.sign then 1 else -1 else 0) else 0) =
        intSum c (fun l => if a l.var then if l.sign then (1 : Int) else -1 else 0) := by
      have hpull : intSum (List.finRange (nA + nB + nZ))
          (fun i => if a i then intSum c (fun l => if l.var == i then if l.sign then 1 else -1 else 0) else 0) =
          intSum (List.finRange (nA + nB + nZ))
            (fun i => intSum c (fun l => if a i then if l.var == i then if l.sign then 1 else -1 else 0 else 0)) := by
        apply intSum_congr; intro i _
        cases a i
        · simp only [Bool.false_eq_true, ↓reduceIte]; rw [intSum_const, Int.mul_zero]
        · simp only [↓reduceIte]
      rw [hpull, PNP.ThresholdAndNaturalProofsFrontier.intSum_comm]
      apply intSum_congr; intro l _
      have hsingle : ∀ (xs : List (Fin (nA + nB + nZ))), xs.Nodup → l.var ∈ xs →
          intSum xs (fun i => if a i then if l.var == i then if l.sign then (1 : Int) else -1 else 0 else 0) =
            if a l.var then if l.sign then 1 else -1 else 0 := by
        intro xs hnd hmem; induction xs with
        | nil => cases hmem
        | cons x xs ih =>
            rw [intSum_cons]; have hnd' := List.nodup_cons.mp hnd
            rcases List.mem_cons.mp hmem with rfl | hrest
            · have hxs0 := intSum_eq_zero_of_forall xs
                (fun i => if a i then if l.var == i then if l.sign then (1 : Int) else -1 else 0 else 0)
                (fun w hw => by
                  have hne : (l.var == w) = false := beq_false_of_ne (fun h => hnd'.1 (h ▸ hw))
                  simp [hne])
              rw [hxs0, Int.add_zero]; simp
            · have hne : (l.var == x) = false := beq_false_of_ne (fun h => hnd'.1 (h ▸ hrest))
              simp only [hne, Bool.false_eq_true, ↓reduceIte, ite_self, Int.zero_add]; exact ih hnd'.2 hrest
      exact hsingle (List.finRange _) (List.nodup_finRange _) (List.mem_finRange _)
    rw [hswap]
    have hcomb : intSum c (fun l => if a l.var then if l.sign then (1 : Int) else -1 else 0) +
        intSum c (fun l => if l.sign then (0 : Int) else 1) =
        intSum c (fun l => if l.eval a then (1 : Int) else 0) := by
      rw [← intSum_add]; apply intSum_congr; intro l _; dsimp only [Lit.eval]
      by_cases h1 : a l.var = true <;> by_cases h2 : l.sign = true <;> simp [h1, h2]
    omega
  have hnn : (0 : Int) ≤ intSum c (fun l => if l.eval a then (1 : Int) else 0) :=
    PNP.ThresholdAndNaturalProofsFrontier.intSum_nonneg fun l _ => by cases l.eval a <;> decide
  dsimp only [a] at hsum hnn; omega

private theorem clauseToCPLineq_bob_of_AClause {nA nB nZ : Nat} (c : Clause (nA + nB + nZ))
    (hAc : isAClause nA nB nZ c = true)
    (hpos : ∀ l ∈ c, isVarZ nA nB nZ l.var = true → l.sign = true)
    (p : Assignment nZ) (r : Assignment nB) :
    (0 : Int) ≤ cpBobSum (clauseToCPLineq c) (p, r) ∧
    (cpBobSum (clauseToCPLineq c) (p, r) = 0 ↔ (clausePosZVars c).any (fun i => p i) = false) := by
  have hcoeffY : ∀ k : Fin nB, (clauseToCPLineq c).coeffs (splitVarY nA nB nZ k) = 0 := fun k => by
    dsimp only [clauseToCPLineq]
    refine intSum_eq_zero_of_forall c _ fun l hl => ?_
    have hny : isVarY nA nB nZ l.var = false := by
      have := List.all_eq_true.mp hAc l hl; simpa using this
    have hne : (l.var == splitVarY nA nB nZ k) = false := beq_false_of_ne fun heq => by
      rw [heq] at hny; dsimp only [isVarY, splitVarY] at hny
      have h1 : decide (nA ≤ nA + k.val) = true := decide_eq_true (by omega)
      have h2 : decide (nA + k.val < nA + nB) = true := decide_eq_true (by omega)
      rw [h1, h2] at hny; cases hny
    simp [hne]
  have hcoeffZ : ∀ i : Fin nZ, (clauseToCPLineq c).coeffs (splitVarZ nA nB nZ i) =
      intSum c (fun l => if l.var == splitVarZ nA nB nZ i then (1 : Int) else 0) := fun i => by
    dsimp only [clauseToCPLineq]
    refine intSum_congr fun l hl => ?_
    by_cases heq : l.var = splitVarZ nA nB nZ i
    · have hz : isVarZ nA nB nZ l.var = true := by
        rw [heq]; dsimp only [isVarZ, splitVarZ]; exact decide_eq_true (by omega)
      simp [heq, hpos l hl hz]
    · simp [beq_false_of_ne heq]
  have hbobY : intSum (List.finRange nB)
      (fun k => if r k then (clauseToCPLineq c).coeffs (splitVarY nA nB nZ k) else 0) = 0 :=
    intSum_eq_zero_of_forall _ _ fun k _ => by rw [hcoeffY k]; simp
  have hbob_eq : cpBobSum (clauseToCPLineq c) (p, r) =
      intSum (List.finRange nZ) (fun i => if p i then
        intSum c (fun l => if l.var == splitVarZ nA nB nZ i then (1 : Int) else 0) else 0) := by
    dsimp only [cpBobSum]; rw [hbobY, Int.zero_add]
    exact intSum_congr fun i _ => by by_cases h : p i = true <;> simp [h, hcoeffZ i]
  have hnn_inner : ∀ (cs : Clause (nA + nB + nZ)) (i : Fin nZ),
      (0 : Int) ≤ intSum cs (fun l => if l.var == splitVarZ nA nB nZ i then (1 : Int) else 0) := by
    intro cs i; induction cs with
    | nil => simp [intSum_nil]
    | cons l ls ih => rw [intSum_cons]; split_ifs <;> omega
  have hpos_inner : ∀ (cs : Clause (nA + nB + nZ)) (i : Fin nZ),
      intSum cs (fun l => if l.var == splitVarZ nA nB nZ i then (1 : Int) else 0) = 0 ↔
      ∀ l ∈ cs, l.var ≠ splitVarZ nA nB nZ i := by
    intro cs i; induction cs with
    | nil => simp [intSum_nil]
    | cons l ls ih =>
        rw [intSum_cons]; have hnn_ls := hnn_inner ls i
        by_cases heq : l.var = splitVarZ nA nB nZ i
        · simp only [heq, beq_self_eq_true, ↓reduceIte, List.mem_cons]
          exact ⟨fun h => by omega, fun h => False.elim (h l (Or.inl rfl) heq)⟩
        · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte, Int.zero_add,
            List.mem_cons, forall_eq_or_imp, ih]
          exact ⟨fun h => ⟨heq, h⟩, fun h => h.2⟩
  have hnn_outer : ∀ (is : List (Fin nZ)),
      (0 : Int) ≤ intSum is (fun i => if p i then
        intSum c (fun l => if l.var == splitVarZ nA nB nZ i then (1 : Int) else 0) else 0) := by
    intro is; induction is with
    | nil => simp [intSum_nil]
    | cons i is ih =>
        rw [intSum_cons]; have := hnn_inner c i
        by_cases h : p i = true
        · simp only [h, ↓reduceIte]; omega
        · simp only [h, Bool.false_eq_true, ↓reduceIte, Int.zero_add]; exact ih
  have hzero_outer : ∀ (is : List (Fin nZ)),
      intSum is (fun i => if p i then
        intSum c (fun l => if l.var == splitVarZ nA nB nZ i then (1 : Int) else 0) else 0) = 0 ↔
      ∀ i ∈ is, p i = true → ∀ l ∈ c, l.var ≠ splitVarZ nA nB nZ i := by
    intro is; induction is with
    | nil => simp [intSum_nil]
    | cons i is ih =>
        rw [intSum_cons]; have h1 := hnn_inner c i; have h2 := hnn_outer is
        cases hpi : p i with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_add, List.mem_cons,
              forall_eq_or_imp, ih]
            exact ⟨fun h => ⟨fun hc => (by rw [hpi] at hc; cases hc), h⟩, fun h => h.2⟩
        | true =>
            simp only [↓reduceIte, List.mem_cons, forall_eq_or_imp]
            refine ⟨fun hsum => ?_, fun ⟨ha, hb⟩ => by rw [(hpos_inner c i).mpr (ha hpi), ih.mpr hb]; rfl⟩
            exact ⟨fun _ => (hpos_inner c i).mp (by omega), ih.mp (by omega)⟩
  rw [hbob_eq]; refine ⟨hnn_outer _, ?_⟩; rw [hzero_outer]
  constructor
  · intro h; apply Bool.eq_false_iff.mpr; intro hany
    obtain ⟨i, hi, hpi⟩ := List.any_eq_true.mp hany
    dsimp only [clausePosZVars] at hi
    obtain ⟨l, hl, hsome⟩ := List.mem_filterMap.mp hi
    split_ifs at hsome with hz hs
    · injection hsome with hi_eq
      exact h i (List.mem_finRange i) hpi l hl (by rw [← hi_eq]; ext; dsimp only [splitVarZ]; omega)
  · intro hany i _ hpi l hl hveq
    have hz : nA + nB ≤ l.var.val := by rw [hveq]; dsimp only [splitVarZ]; omega
    have hs : l.sign = true := hpos l hl (decide_eq_true hz)
    have himem : i ∈ clausePosZVars c := List.mem_filterMap.mpr ⟨l, hl, by
      simp only [hz, ↓reduceDIte, hs, ↓reduceIte]; congr 1; ext; dsimp only; rw [hveq]; dsimp only [splitVarZ]; omega⟩
    have hpf := List.any_eq_false.mp hany i himem; simp [hpi] at hpf

private theorem cpLineq_alice_zero_of_BClause {nA nB nZ : Nat} (c : Clause (nA + nB + nZ))
    (hBc : isBClause nA nB nZ c = true) (q : Assignment nA) :
    cpAliceSum (clauseToCPLineq c) q = 0 := by
  dsimp only [cpAliceSum]
  refine intSum_eq_zero_of_forall _ _ fun j _ => ?_
  have hcj : (clauseToCPLineq c).coeffs (splitVarX nA nB nZ j) = 0 := by
    dsimp only [clauseToCPLineq]
    refine intSum_eq_zero_of_forall c _ fun l hl => ?_
    have hnx : isVarX nA nB nZ l.var = false := by
      have := List.all_eq_true.mp hBc l hl; simpa using this
    have hne : (l.var == splitVarX nA nB nZ j) = false := beq_false_of_ne fun heq => by
      rw [heq] at hnx; dsimp only [isVarX, splitVarX] at hnx
      rw [decide_eq_true j.isLt] at hnx; cases hnx
    simp [hne]
  rw [hcj]; simp

/-- **Alice Partial-Sum Radius Bound for Cutting Planes (`CPAliceRadius π R`):**
Every derived inequality `l` of `π` has `|cpAliceSum l q| ≤ R` for all `q : Assignment nA`.
Automatically holds with `R = W * nA` whenever `CPStarBound π W`. -/
def CPAliceRadius {nA nB nZ : Nat} {cnf : CNF (nA + nB + nZ)}
    (π : CPProof cnf) (R : Nat) : Prop :=
  ∀ (k : Nat), k < π.steps.length → ∀ (q : Assignment nA),
    -(R : Int) ≤ @cpAliceSum nA nB nZ ((cpRun [] π.steps).getD k (.zero _)) q ∧
    @cpAliceSum nA nB nZ ((cpRun [] π.steps).getD k (.zero _)) q ≤ (R : Int)

/-- `CPStarBound π W` (`|coeffs| ≤ W`) implies `CPAliceRadius π (W * nA)`. -/
theorem cpAliceRadius_of_coeffBound {nA nB nZ : Nat} {cnf : CNF (nA + nB + nZ)}
    (π : CPProof cnf) (W : Nat)
    (hW : ∀ (k : Nat), k < π.steps.length → ∀ v : Fin (nA + nB + nZ),
      -(W : Int) ≤ ((cpRun [] π.steps).getD k (.zero _)).coeffs v ∧
      ((cpRun [] π.steps).getD k (.zero _)).coeffs v ≤ (W : Int)) :
    CPAliceRadius (nA := nA) (nB := nB) (nZ := nZ) π (W * nA) := by
  intro k hk q
  exact @cpAliceSum_bound_of_maxWeight nA nB nZ _ W (fun j => hW k hk (splitVarX nA nB nZ j)) q

private theorem isSorted01_getElem_decide {xs : List Bool} {u L : Nat}
    (hrec : xs = List.replicate u false ++ List.replicate (L - u) true)
    {idx : Nat} (hidx : idx < xs.length) :
    xs[idx]'hidx = decide (u ≤ idx) := by
  subst hrec
  by_cases hlt : idx < u
  · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
    exact (decide_eq_false (by omega)).symm
  · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
    exact (decide_eq_true (by omega)).symm

private theorem wireList_eval_getElem_decide {nZ : Nat} (ws : List (MonoWire nZ))
    (gs : List (MonoGate nZ)) (p : Assignment nZ) {u L : Nat}
    (hrec : ws.map (fun w => w.eval p (evalMonoGates p gs [])) =
      List.replicate u false ++ List.replicate (L - u) true)
    {idx : Nat} (hidx : idx < ws.length) :
    (ws[idx]'hidx).eval p (evalMonoGates p gs []) = decide (u ≤ idx) := by
  let ys := ws.map (fun w => w.eval p (evalMonoGates p gs []))
  have hidx' : idx < ys.length := by rw [List.length_map]; exact hidx
  have h1 : ys[idx]'hidx' = (ws[idx]'hidx).eval p (evalMonoGates p gs []) := List.getElem_map _
  rw [← h1]
  exact isSorted01_getElem_decide hrec hidx'

private theorem cpRun_step_spec_local {m : Nat} (cnf : CNF m) :
    ∀ (steps : List (CPStep m)) (prev : List (CPLineq m)),
      cpStepsValid cnf prev steps = true →
      ∀ (k : Nat) (hk : k < steps.length),
        (cpRun prev steps).getD (prev.length + k) (.zero _) =
          (steps[k]'hk).ineq ((cpRun prev steps).take (prev.length + k)) ∧
        (steps[k]'hk).isValid cnf ((cpRun prev steps).take (prev.length + k)) = true := by
  have hpref : ∀ (ss : List (CPStep m)) (p : List (CPLineq m)),
      ∃ e, cpRun p ss = p ++ e := by
    intro ss; induction ss with
    | nil => intro p; exact ⟨[], (List.append_nil _).symm⟩
    | cons s' ss' ih' =>
        intro p; obtain ⟨e, he⟩ := ih' (p ++ [s'.ineq p])
        exact ⟨s'.ineq p :: e, by simp [cpRun, he, List.append_assoc]⟩
  intro steps; induction steps with
  | nil => intro _ _ _ hk; exact absurd hk (Nat.not_lt_zero _)
  | cons s ss ihs =>
      intro prev hv k hk
      simp only [cpStepsValid, Bool.and_eq_true] at hv
      cases k with
      | zero =>
          obtain ⟨e, he⟩ := hpref ss (prev ++ [s.ineq prev])
          have htake : (cpRun prev (s :: ss)).take (prev.length + 0) = prev := by
            simp [cpRun, he]
          have hget : (cpRun prev (s :: ss)).getD (prev.length + 0) (.zero _) = s.ineq prev := by
            simp [cpRun, he, List.getD_eq_getElem?_getD]
          rw [htake]; exact ⟨hget, hv.1⟩
      | succ k =>
          have ih' := ihs (prev ++ [s.ineq prev]) hv.2 k (Nat.lt_of_succ_lt_succ hk)
          have hl : (prev ++ [s.ineq prev]).length + k = prev.length + (k + 1) := by simp; omega
          rw [cpRun, ← hl]; exact ih'

private theorem cpThermo_remap_inv {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) (R : Nat)
    (gs : List (MonoGate nZ)) (lPrev lNew : CPLineq (nA + nB + nZ)) (wi : List (MonoWire nZ))
    (f : Int → Int) (hf_mono : ∀ a b, a ≤ b → f a ≤ f b)
    (hprev : CPThermoInv S R gs lPrev wi)
    (hA_map : ∀ p₀ q, S.evalA q p₀ = true →
      -(R : Int) ≤ cpAliceSum lPrev q ∧ cpAliceSum lPrev q ≤ (R : Int))
    (hA_step : ∀ (t : Int) q, cpAliceSum lNew q ≤ t → cpAliceSum lPrev q ≤ f t)
    (hB_step : ∀ (t : Int) p₁ r,
      t + cpBobSum lNew (p₁, r) < lNew.rhs → f t + cpBobSum lPrev (p₁, r) < lPrev.rhs) :
    CPThermoInv S R gs lNew ((List.range (2 * R + 1)).map fun (m : Nat) =>
      let tPrev := f ((m : Int) - (R : Int))
      if tPrev < -(R : Int) then .const false
      else if (R : Int) < tPrev then wi.getD (2 * R) (.const false)
      else wi.getD (tPrev + (R : Int)).toNat (.const false)) := by
  obtain ⟨hlw_i, hvw_i, hsort_i, hA_i, hB_i⟩ := hprev
  let gWire : Nat → MonoWire nZ := fun m =>
    let tPrev := f ((m : Int) - (R : Int))
    if tPrev < -(R : Int) then .const false
    else if (R : Int) < tPrev then wi.getD (2 * R) (.const false)
    else wi.getD (tPrev + (R : Int)).toNat (.const false)
  change CPThermoInv S R gs lNew ((List.range (2 * R + 1)).map gWire)
  have hgetG : ∀ (m : Nat) (hm : m < ((List.range (2 * R + 1)).map gWire).length),
      GetElem.getElem ((List.range (2 * R + 1)).map gWire) m hm = gWire m := fun m hm => by
    rw [List.getElem_map, List.getElem_range]
  have hwi_get : ∀ u (hu : u < 2 * R + 1), wi.getD u (.const false) = wi[u]'(by omega) := by
    intro u hu; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  have hwi_mono : ∀ p u₁ u₂ (hu₁ : u₁ < 2 * R + 1) (hu₂ : u₂ < 2 * R + 1), u₁ ≤ u₂ →
      (wi[u₁]'(by omega)).eval p (evalMonoGates p gs []) = true →
      (wi[u₂]'(by omega)).eval p (evalMonoGates p gs []) = true := by
    intro p u₁ u₂ hu₁ hu₂ hle h1
    obtain ⟨u0, hrec, _⟩ := hsort_i p
    rw [wireList_eval_getElem_decide wi gs p hrec (by omega)] at h1
    rw [wireList_eval_getElem_decide wi gs p hrec (by omega)]
    exact decide_eq_true (Nat.le_trans (of_decide_eq_true h1) hle)
  refine ⟨by simp, fun w hw => ?_, fun p => ?_, fun m hm p₀ q hAq hle => ?_,
    fun m hm p₁ r hBr hltB => ?_⟩
  · obtain ⟨m, _, rfl⟩ := List.mem_map.mp hw
    dsimp only [gWire]; split_ifs with h1 h2
    · rfl
    · rw [hwi_get (2 * R) (by omega)]; exact hvw_i _ (List.getElem_mem _)
    · rw [hwi_get _ (by omega)]; exact hvw_i _ (List.getElem_mem _)
  · apply sorted01_of_mono_bool
    intro a b ha hb hab hta
    simp only [List.length_map, List.length_range] at ha hb
    rw [List.getElem_map, hgetG a (by simp; omega)] at hta
    rw [List.getElem_map, hgetG b (by simp; omega)]
    dsimp only [gWire] at hta ⊢
    have hfm := hf_mono ((a : Int) - (R : Int)) ((b : Int) - (R : Int)) (by omega)
    split_ifs at hta ⊢ with h1 h2 h3 h4 <;> try (first | cases hta | exact hta | omega)
    · rw [hwi_get _ (by omega)] at hta; rw [hwi_get (2 * R) (by omega)]
      exact hwi_mono p _ (2 * R) (by omega) (by omega) (by omega) hta
    · rw [hwi_get _ (by omega)] at hta; rw [hwi_get _ (by omega)]
      exact hwi_mono p _ _ (by omega) (by omega) (by omega) hta
  · rw [hgetG m (by simp; omega)]; dsimp only [gWire]
    have ⟨hlo_a, hhi_a⟩ := hA_map p₀ q hAq
    have hfA := hA_step ((m : Int) - (R : Int)) q hle
    have hnot1 : ¬(f ((m : Int) - (R : Int)) < -(R : Int)) := by omega
    simp only [hnot1, ↓reduceIte]
    split_ifs with hhi
    · rw [hwi_get (2 * R) (by omega)]; exact hA_i (2 * R) (by omega) p₀ q hAq (by omega)
    · rw [hwi_get _ (by omega)]; exact hA_i _ (by omega) p₀ q hAq (by omega)
  · rw [hgetG m (by simp; omega)]; dsimp only [gWire]
    have hfB := hB_step ((m : Int) - (R : Int)) p₁ r hltB
    split_ifs with h1 h2
    · rfl
    · rw [hwi_get (2 * R) (by omega)]; exact hB_i (2 * R) (by omega) p₁ r hBr (by omega)
    · rw [hwi_get _ (by omega)]; exact hB_i _ (by omega) p₁ r hBr (by omega)

/-- **Theorem B2 (Krajíček's `CP*` Monotone Boolean Circuit Interpolation via Batcher Bitonic Merge):**
For any Cutting Planes refutation `π : CPProof S.toCNF` of a monotone split CNF (`S.zPosOnlyInA`)
with Alice partial-sum radius `R` (`CPAliceRadius π R`), setting `r = Nat.clog 2 (3 * R + 1)`
(`2 ^ r ≤ 6 * R + 2`), there exists a well-formed Boolean `MonotoneCircuit nZ` separating `U_A`
from `V_B` of size at most
`π.size * (2 * (r + 1) * 2 ^ r + nZ)` — i.e., **`O(S · ((R + 1) · log(R + 2) + nZ))`**! -/
theorem krajicek_cpStar_monotone_circuit_of_radius {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (hpos : S.zPosOnlyInA) (π : CPProof S.toCNF) (R : Nat) (hR : CPAliceRadius π R) :
    ∃ I : MonotoneCircuit nZ,
      I.WellFormed ∧
      I.size ≤ π.size * (2 * (Nat.clog 2 (3 * R + 1) + 1) * 2 ^ Nat.clog 2 (3 * R + 1) + nZ) ∧
      (∀ p, (splitCNFToPred S).U p → I.eval p = true) ∧
      (∀ p, (splitCNFToPred S).V p → I.eval p = false) := by
  dsimp only [CPAliceRadius] at hR
  let rPow := Nat.clog 2 (3 * R + 1)
  let L := 2 ^ rPow
  have hL_ge : 3 * R + 1 ≤ L := Nat.le_pow_clog (by decide) (3 * R + 1)
  have h2R_lt : 2 * R + 1 ≤ L := by omega
  let stepCost := 2 * (rPow + 1) * L + nZ
  let run := cpRun [] π.steps
  have hrun_len : run.length = π.steps.length := by
    dsimp only [run]; rw [cpRun_length, List.length_nil, Nat.zero_add]
  have hstep_inv : ∀ (k : Nat), k ≤ π.steps.length →
      let st := (π.steps.take k).foldl (compileCPStepThermo S R rPow) ([], [])
      st.1.length ≤ k * stepCost ∧
      st.2.length = k ∧
      (∀ (i : Nat) (hi : i < st.1.length), st.1[i].valid i = true) ∧
      (∀ (j : Nat) (hj : j < st.2.length),
        CPThermoInv S R st.1 (run.getD j (.zero _)) (st.2[j]'hj)) := by
    intro k
    induction k with
    | zero =>
        intro _
        exact ⟨by simp, by simp, fun _ hi => by simp at hi, fun _ hj => by simp at hj⟩
    | succ k ih =>
        intro hk_le
        have hk_lt : k < π.steps.length := by omega
        obtain ⟨hsz_prev, hlen_prev, hG_prev, hinv_prev⟩ := ih (by omega)
        have htake_succ : π.steps.take (k + 1) = π.steps.take k ++ [π.steps[k]'hk_lt] :=
          List.take_succ_eq_append_getElem hk_lt
        let stPrev := (π.steps.take k).foldl (compileCPStepThermo S R rPow) ([], [])
        let gs := stPrev.1
        let tbl := stPrev.2
        have hstep_spec : run.getD k (.zero _) = (π.steps[k]'hk_lt).ineq (run.take k) ∧
            (π.steps[k]'hk_lt).isValid S.toCNF (run.take k) = true := by
          simpa [run] using cpRun_step_spec_local S.toCNF π.steps [] π.valid k hk_lt
        have hlift_prev : ∀ (extra : List (MonoGate nZ)) (wsNew : List (MonoWire nZ)),
            extra.length ≤ stepCost →
            (∀ (i : Nat) (hi : i < (gs ++ extra).length), (GetElem.getElem (gs ++ extra) i hi).valid i = true) →
            CPThermoInv S R (gs ++ extra) (run.getD k (.zero _)) wsNew →
            let stNext := (gs ++ extra, tbl ++ [wsNew])
            stNext.1.length ≤ (k + 1) * stepCost ∧
            stNext.2.length = k + 1 ∧
            (∀ (i : Nat) (hi : i < stNext.1.length), stNext.1[i].valid i = true) ∧
            (∀ (j : Nat) (hj : j < stNext.2.length),
              CPThermoInv S R stNext.1 (run.getD j (.zero _)) (stNext.2[j]'hj)) := by
          intro extra wsNew hex_le hG_new hnew
          refine ⟨by dsimp only [gs, stPrev]; rw [List.length_append, Nat.succ_mul]; omega,
            by dsimp only [tbl, stPrev]; rw [List.length_append, List.length_singleton, hlen_prev], hG_new, ?_⟩
          intro j hj
          have hj_lt : j < k + 1 := by
            change j < (tbl ++ [wsNew]).length at hj
            dsimp only [tbl, stPrev] at hj
            rw [List.length_append, List.length_singleton, hlen_prev] at hj; exact hj
          by_cases hlt : j < k
          · have hlt_tbl : j < tbl.length := by dsimp only [tbl, stPrev]; omega
            let tblNext := tbl ++ [wsNew]
            have hget : tblNext[j]'hj = tbl[j]'hlt_tbl := List.getElem_append_left hlt_tbl
            change CPThermoInv S R (gs ++ extra) (run.getD j (.zero _)) (tblNext[j]'hj)
            rw [hget]
            obtain ⟨hlw, hvw, hsort, hA, hB⟩ := hinv_prev j hlt_tbl
            have heval_eq : ∀ p (w : MonoWire nZ), w ∈ tbl[j]'hlt_tbl →
                w.eval p (evalMonoGates p (gs ++ extra) []) = w.eval p (evalMonoGates p gs []) :=
              fun p w hw => MonoWire.eval_append p gs extra (hvw w hw)
            refine ⟨hlw, fun w hw => MonoWire.valid_mono (by dsimp only [gs, stPrev]; rw [List.length_append]; omega)
                (hvw w hw),
              fun p => by
                have hmap : (tbl[j]'hlt_tbl).map (fun w => w.eval p (evalMonoGates p (gs ++ extra) [])) =
                    (tbl[j]'hlt_tbl).map (fun w => w.eval p (evalMonoGates p gs [])) :=
                  List.map_congr_left fun w hw => heval_eq p w hw
                rw [hmap]; exact hsort p,
              fun m hm p₀ q hAq hle => by
                rw [heval_eq p₀ _ (List.getElem_mem _)]; exact hA m hm p₀ q hAq hle,
              fun m hm p₁ r hBr hltB => by
                rw [heval_eq p₁ _ (List.getElem_mem _)]; exact hB m hm p₁ r hBr hltB⟩
          · have heq : j = k := by omega
            subst j
            let tblNext := tbl ++ [wsNew]
            have hget : tblNext[k]'hj = wsNew := by
              dsimp only [tblNext]; rw [List.getElem_append_right (by dsimp only [tbl, stPrev]; omega)]
              simp [tbl, stPrev, hlen_prev]
            change CPThermoInv S R (gs ++ extra) (run.getD k (.zero _)) (tblNext[k]'hj)
            rw [hget]; exact hnew
        have hconst_thermo : ∀ (thresh : Int) (l : CPLineq (nA + nB + nZ)),
            (∀ p₀ q, S.evalA q p₀ = true → thresh ≤ cpAliceSum l q) →
            (∀ p₁ r, S.evalB r p₁ = true → l.rhs ≤ thresh + cpBobSum l (p₁, r)) →
            CPThermoInv S R gs l ((List.range (2 * R + 1)).map fun (m : Nat) =>
              if (m : Int) - (R : Int) < thresh then .const false else .const true) := by
          intro thresh l hA_th hB_th
          let gC : Nat → MonoWire nZ := fun m =>
            if (m : Int) - (R : Int) < thresh then .const false else .const true
          change CPThermoInv S R gs l ((List.range (2 * R + 1)).map gC)
          have hgetC : ∀ (m : Nat) (hm : m < ((List.range (2 * R + 1)).map gC).length),
              GetElem.getElem ((List.range (2 * R + 1)).map gC) m hm = gC m := fun m hm => by
            rw [List.getElem_map, List.getElem_range]
          refine ⟨by simp, fun w hw => by
              obtain ⟨m, _, rfl⟩ := List.mem_map.mp hw; dsimp only [gC]; split_ifs <;> rfl,
            fun p => sorted01_of_mono_bool _ (fun i j hi hj hij hti => by
              simp only [List.length_map, List.length_range] at hi hj
              rw [List.getElem_map, hgetC i (by simp; omega)] at hti
              rw [List.getElem_map, hgetC j (by simp; omega)]
              dsimp only [gC] at hti ⊢
              split_ifs at hti ⊢ with h1 h2
              · exact hti
              · omega
              · rfl
              · rfl),
            fun m hm p₀ q hAq hle => by
              rw [hgetC m (by simp; omega)]; dsimp only [gC]
              have h1 := hA_th p₀ q hAq
              have hnot : ¬((m : Int) - (R : Int) < thresh) := by omega
              simp [hnot, MonoWire.eval],
            fun m hm p₁ r hBr hltB => by
              rw [hgetC m (by simp; omega)]; dsimp only [gC]
              have h1 := hB_th p₁ r hBr
              have hlt : (m : Int) - (R : Int) < thresh := by omega
              simp [hlt, MonoWire.eval]⟩
        have htake_getD : ∀ (idx : Nat), idx < k →
            (run.take k).getD idx (.zero _) = run.getD idx (.zero _) := by
          intro idx hidx
          have hlt1 : idx < (run.take k).length := by rw [List.length_take, hrun_len]; omega
          have hlt2 : idx < run.length := by omega
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2,
            Option.getD_some, Option.getD_some, List.getElem_take]
        have hstep_fold : (π.steps.take (k + 1)).foldl (compileCPStepThermo S R rPow) ([], []) =
            compileCPStepThermo S R rPow stPrev (π.steps[k]'hk_lt) := by
          rw [htake_succ, List.foldl_append]; rfl
        rw [hstep_fold]
        cases hs : π.steps[k]'hk_lt with
        | axiomNonneg v =>
            rw [hs] at hstep_spec; dsimp only [compileCPStepThermo]
            have hnn_sum : ∀ {γ : Type} (xs : List γ) (f : γ → Int),
                (∀ x, 0 ≤ f x) → (0 : Int) ≤ intSum xs f := by
              intro γ xs f hf; induction xs with
              | nil => simp [intSum_nil]
              | cons x xs ihx => rw [intSum_cons]; have := hf x; omega
            have hinv_k : CPThermoInv S R (gs ++ []) (run.getD k (.zero _))
                ((List.range (2 * R + 1)).map fun (m : Nat) =>
                  if (m : Int) - (R : Int) < 0 then .const false else .const true) := by
              rw [List.append_nil, hstep_spec.1]
              apply hconst_thermo 0
              · intro _ q _; dsimp only [cpAliceSum, CPStep.ineq]
                exact hnn_sum _ _ (fun j => by split_ifs <;> omega)
              · intro p₁ r _
                have h1 := hnn_sum (List.finRange nB)
                  (fun j => if r j then if splitVarY nA nB nZ j == v then (1 : Int) else 0 else 0)
                  (fun _ => by split_ifs <;> omega)
                have h2 := hnn_sum (List.finRange nZ)
                  (fun j => if p₁ j then if splitVarZ nA nB nZ j == v then (1 : Int) else 0 else 0)
                  (fun _ => by split_ifs <;> omega)
                dsimp only [cpBobSum, CPStep.ineq]; omega
            have hres := hlift_prev [] _ (Nat.zero_le _) (by simpa using hG_prev) hinv_k
            rw [List.append_nil] at hres; exact hres
        | axiomUpper v =>
            rw [hs] at hstep_spec; dsimp only [compileCPStepThermo]
            let thresh : Int := if isVarX nA nB nZ v then -1 else 0
            have hneg_nodup : ∀ {γ : Type} [DecidableEq γ] (xs : List γ) (g : γ → Fin (nA + nB + nZ))
                (b : γ → Bool), xs.Nodup → (∀ a c, g a = g c → a = c) →
                (-1 : Int) ≤ intSum xs (fun x => if b x then if g x == v then (-1 : Int) else 0 else 0) := by
              intro γ _ xs g b hnd hinj
              induction xs with
              | nil => simp [intSum_nil]
              | cons x xs ihx =>
                  rw [intSum_cons]; have hnd' := List.nodup_cons.mp hnd
                  by_cases hxv : g x = v
                  · have hxs0 : intSum xs
                        (fun w => if b w then if g w == v then (-1 : Int) else 0 else 0) = 0 := by
                      apply intSum_eq_zero_of_forall; intro w hw
                      have hne : (g w == v) = false := beq_false_of_ne fun heq =>
                        hnd'.1 ((hinj w x (heq.trans hxv.symm)) ▸ hw)
                      simp [hne]
                    rw [hxs0, Int.add_zero]; split_ifs <;> omega
                  · have hne : (g x == v) = false := beq_false_of_ne hxv
                    simp only [hne, Bool.false_eq_true, ↓reduceIte, ite_self, Int.zero_add]
                    exact ihx hnd'.2
            have hinv_k : CPThermoInv S R (gs ++ []) (run.getD k (.zero _))
                ((List.range (2 * R + 1)).map fun (m : Nat) =>
                  if (m : Int) - (R : Int) < thresh then .const false else .const true) := by
              rw [List.append_nil, hstep_spec.1]
              apply hconst_thermo thresh
              · intro _ q _; dsimp only [cpAliceSum, CPStep.ineq, thresh]
                by_cases hX : isVarX nA nB nZ v = true
                · simp only [hX, ↓reduceIte]
                  exact hneg_nodup (List.finRange nA) (splitVarX nA nB nZ) q
                    (List.nodup_finRange nA) (fun a c h => by
                      ext; simpa [splitVarX] using congrArg Fin.val h)
                · simp only [hX, Bool.false_eq_true, ↓reduceIte]
                  have h0 : intSum (List.finRange nA) (fun j =>
                      if q j then if splitVarX nA nB nZ j == v then (-1 : Int) else 0 else 0) = 0 := by
                    apply intSum_eq_zero_of_forall; intro w _
                    have hne : (splitVarX nA nB nZ w == v) = false := beq_false_of_ne fun heq => by
                      apply hX; rw [← heq]; exact decide_eq_true w.isLt
                    simp [hne]
                  omega
              · intro p₁ r _; dsimp only [cpBobSum, CPStep.ineq, thresh]
                by_cases hX : isVarX nA nB nZ v = true
                · simp only [hX, ↓reduceIte]
                  have hltA : v.val < nA := of_decide_eq_true hX
                  have hB0 : intSum (List.finRange nB) (fun j =>
                      if r j then if splitVarY nA nB nZ j == v then (-1 : Int) else 0 else 0) = 0 := by
                    apply intSum_eq_zero_of_forall; intro w _
                    have hne : (splitVarY nA nB nZ w == v) = false := beq_false_of_ne fun heq => by
                      have := congrArg Fin.val heq; dsimp only [splitVarY] at this; omega
                    simp [hne]
                  have hZ0 : intSum (List.finRange nZ) (fun j =>
                      if p₁ j then if splitVarZ nA nB nZ j == v then (-1 : Int) else 0 else 0) = 0 := by
                    apply intSum_eq_zero_of_forall; intro w _
                    have hne : (splitVarZ nA nB nZ w == v) = false := beq_false_of_ne fun heq => by
                      have := congrArg Fin.val heq; dsimp only [splitVarZ] at this; omega
                    simp [hne]
                  rw [hB0, hZ0]; omega
                · simp only [hX, Bool.false_eq_true, ↓reduceIte, Int.zero_add]
                  have h1 := hneg_nodup (List.finRange (nA + nB + nZ)) (fun x => x)
                    (splitAssign (fun _ => false) r p₁) (List.nodup_finRange _) (fun _ _ h => h)
                  have hsp := cpLineq_lhs_eq_split
                    (⟨fun w => if w == v then (-1 : Int) else 0, -1⟩ : CPLineq (nA + nB + nZ))
                    p₁ (fun _ => false) r
                  have ha0 : cpAliceSum
                      (⟨fun w => if w == v then (-1 : Int) else 0, -1⟩ : CPLineq (nA + nB + nZ))
                      (fun _ => false) = 0 :=
                    intSum_eq_zero_of_forall _ _ fun _ _ => rfl
                  dsimp only [CPLineq.lhs, cpBobSum] at hsp
                  rw [ha0, Int.zero_add] at hsp; rwa [hsp] at h1
            have hres := hlift_prev [] _ (Nat.zero_le _) (by simpa using hG_prev) hinv_k
            rw [List.append_nil] at hres; exact hres
        | axiomClause c =>
            rw [hs] at hstep_spec
            have hc : c ∈ S.toCNF := of_decide_eq_true hstep_spec.2
            dsimp only [compileCPStepThermo]
            by_cases hcA : c ∈ S.clausesA
            · simp only [decide_eq_true hcA, ↓reduceIte]
              obtain ⟨⟨ex, hex, hlen_ex⟩, hwOr, hG_new, hevOr⟩ :=
                compileClausePosZOr_spec (clausePosZVarsDedup c) gs hG_prev
              let gs1 := (compileClausePosZOr (clausePosZVarsDedup c) gs).1
              let wOr := (compileClausePosZOr (clausePosZVarsDedup c) gs).2
              let l := clauseToCPLineq c
              let gCl : Nat → MonoWire nZ := fun m =>
                let t : Int := (m : Int) - (R : Int)
                if t < l.rhs - 1 then .const false
                else if t == l.rhs - 1 then wOr
                else .const true
              let ws := (List.range (2 * R + 1)).map gCl
              have hgetCl : ∀ (m : Nat) (hm : m < ws.length), ws[m]'hm = gCl m := fun m hm => by
                dsimp only [ws]; rw [List.getElem_map, List.getElem_range]
              have hex_le : ex.length ≤ stepCost :=
                Nat.le_trans hlen_ex (Nat.le_trans (clausePosZVarsDedup_len c) (Nat.le_add_left _ _))
              have hinv_k : CPThermoInv S R (gs ++ ex) (run.getD k (.zero _)) ws := by
                rw [← hex, hstep_spec.1]; change CPThermoInv S R gs1 l ws
                refine ⟨by simp [ws], fun w hw => by
                    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hw
                    dsimp only [gCl]; split_ifs <;> first | rfl | exact hwOr,
                  fun p => sorted01_of_mono_bool _ (fun i j hi hj hij hti => by
                    simp only [ws, List.length_map, List.length_range] at hi hj
                    rw [List.getElem_map, hgetCl i (by simp [ws]; omega)] at hti
                    rw [List.getElem_map, hgetCl j (by simp [ws]; omega)]
                    dsimp only [gCl] at hti ⊢
                    by_cases hi1 : (i : Int) - (R : Int) < l.rhs - 1
                    · simp [hi1, MonoWire.eval] at hti
                    · simp only [hi1, ↓reduceIte] at hti
                      have hj1 : ¬((j : Int) - (R : Int) < l.rhs - 1) := by omega
                      simp only [hj1, ↓reduceIte]
                      by_cases hi2 : (i : Int) - (R : Int) = l.rhs - 1
                      · by_cases hj2 : (j : Int) - (R : Int) = l.rhs - 1
                        · simpa [hi2, hj2] using hti
                        · simp [beq_false_of_ne hj2, MonoWire.eval]
                      · have hj2 : (j : Int) - (R : Int) ≠ l.rhs - 1 := by omega
                        simp [beq_false_of_ne hj2, MonoWire.eval]),
                  fun m hm p₀ q hAq hle => by
                    rw [hgetCl m (by simp [ws]; omega)]; dsimp only [gCl, l] at hle ⊢
                    have hge := clauseToCPLineq_alice_ge c (S.onlyXZ c hcA) (hpos c hcA) q
                    have hnotlt : ¬((m : Int) - (R : Int) < (clauseToCPLineq c).rhs - 1) := by omega
                    simp only [hnotlt, ↓reduceIte]
                    by_cases heq : (m : Int) - (R : Int) = (clauseToCPLineq c).rhs - 1
                    · simp only [heq, beq_self_eq_true, ↓reduceIte]
                      rw [hevOr p₀, clausePosZVarsDedup_any]
                      have hcT : c.eval (splitAssign q (fun _ => false) p₀) = true :=
                        (CNF.eval_eq_true_iff S.clausesA _).mp hAq c hcA
                      have hlT := clauseToCPLineq_sound c _ hcT
                      rw [CPLineq.eval_eq_true_iff, cpLineq_lhs_eq_split] at hlT
                      have ⟨_, hzero⟩ := clauseToCPLineq_bob_of_AClause c (S.onlyXZ c hcA)
                        (hpos c hcA) p₀ (fun _ => false)
                      cases hany : (clausePosZVars c).any (fun i => p₀ i) with
                      | true => rfl
                      | false => have := hzero.mpr hany; omega
                    · simp [beq_false_of_ne heq, MonoWire.eval],
                  fun m hm p₁ r _ hltB => by
                    rw [hgetCl m (by simp [ws]; omega)]; dsimp only [gCl, l] at hltB ⊢
                    have ⟨hbob_nn, hzero⟩ := clauseToCPLineq_bob_of_AClause c (S.onlyXZ c hcA)
                      (hpos c hcA) p₁ r
                    by_cases hlt1 : (m : Int) - (R : Int) < (clauseToCPLineq c).rhs - 1
                    · simp [hlt1, MonoWire.eval]
                    · simp only [hlt1, ↓reduceIte]
                      have heq : (m : Int) - (R : Int) = (clauseToCPLineq c).rhs - 1 := by omega
                      have hbob0 : cpBobSum (clauseToCPLineq c) (p₁, r) = 0 := by omega
                      simp only [heq, beq_self_eq_true, ↓reduceIte]
                      rw [hevOr p₁, clausePosZVarsDedup_any]; exact hzero.mp hbob0⟩
              have hres := hlift_prev ex ws hex_le (hex ▸ hG_new) hinv_k
              rw [← hex] at hres; dsimp only [ws, gCl, gs1, wOr, l, gs, tbl] at hres ⊢; exact hres
            · have hcB : c ∈ S.clausesB := (List.mem_append.mp hc).resolve_left hcA
              simp only [decide_eq_false hcA, Bool.false_eq_true, ↓reduceIte]
              have hinv_k : CPThermoInv S R (gs ++ []) (run.getD k (.zero _))
                  ((List.range (2 * R + 1)).map fun (m : Nat) =>
                    if (m : Int) - (R : Int) < 0 then .const false else .const true) := by
                rw [List.append_nil, hstep_spec.1]
                apply hconst_thermo 0
                · intro _ q _; dsimp only [CPStep.ineq]
                  rw [cpLineq_alice_zero_of_BClause c (S.onlyYZ c hcB) q]
                · intro p₁ r hBr; dsimp only [CPStep.ineq]
                  have hcT : c.eval (splitAssign (fun _ => false) r p₁) = true :=
                    (CNF.eval_eq_true_iff S.clausesB _).mp hBr c hcB
                  have hlT := clauseToCPLineq_sound c _ hcT
                  rw [CPLineq.eval_eq_true_iff, cpLineq_lhs_eq_split,
                    cpLineq_alice_zero_of_BClause c (S.onlyYZ c hcB) (fun _ => false)] at hlT
                  exact hlT
              have hres := hlift_prev [] _ (Nat.zero_le _) (by simpa using hG_prev) hinv_k
              rw [List.append_nil] at hres; exact hres
        | scale mScale idx =>
            rw [hs] at hstep_spec; have hval := hstep_spec.2
            simp only [CPStep.isValid, decide_eq_true_eq, List.length_take, hrun_len] at hval
            have hidx_k : idx < k := by omega
            have hidx_tbl : idx < tbl.length := by dsimp only [tbl, stPrev]; omega
            have hline_eq : run.getD k (.zero _) = (run.getD idx (.zero _)).scale mScale := by
              rw [hstep_spec.1]; dsimp only [CPStep.ineq]; rw [htake_getD idx hidx_k]
            have hwi_eq : stPrev.2.getD idx (List.replicate (2 * R + 1) (.const false)) =
                tbl[idx]'hidx_tbl := by
              change tbl.getD idx (List.replicate (2 * R + 1) (.const false)) = tbl[idx]'hidx_tbl
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_tbl, Option.getD_some]
            have hscale_A : ∀ q, cpAliceSum ((run.getD idx (.zero _)).scale mScale) q =
                (mScale : Int) * cpAliceSum (run.getD idx (.zero _)) q := by
              intro q; dsimp only [cpAliceSum, CPLineq.scale]
              rw [PNP.ThresholdAndNaturalProofsFrontier.intSum_mul_left]
              exact intSum_congr fun j _ => by by_cases h : q j = true <;> simp [h]
            have hscale_B : ∀ p₁ r, cpBobSum ((run.getD idx (.zero _)).scale mScale) (p₁, r) =
                (mScale : Int) * cpBobSum (run.getD idx (.zero _)) (p₁, r) := by
              intro p₁ r; dsimp only [cpBobSum, CPLineq.scale]
              rw [Int.mul_add, PNP.ThresholdAndNaturalProofsFrontier.intSum_mul_left,
                PNP.ThresholdAndNaturalProofsFrontier.intSum_mul_left]
              congr 1
              · exact intSum_congr fun j _ => by by_cases h : r j = true <;> simp [h]
              · exact intSum_congr fun j _ => by by_cases h : p₁ j = true <;> simp [h]
            dsimp only [compileCPStepThermo]
            by_cases hm0 : mScale = 0
            · subst hm0; simp only [beq_self_eq_true, ↓reduceIte]
              have hinv_k : CPThermoInv S R (gs ++ []) (run.getD k (.zero _))
                  ((List.range (2 * R + 1)).map fun (m : Nat) =>
                    if (m : Int) - (R : Int) < 0 then .const false else .const true) := by
                rw [List.append_nil, hline_eq]; apply hconst_thermo 0
                · intro _ q _; rw [hscale_A]; simp
                · intro p₁ r _; rw [hscale_B]; simp [CPLineq.scale]
              have hres := hlift_prev [] _ (Nat.zero_le _) (by simpa using hG_prev) hinv_k
              rw [List.append_nil] at hres; exact hres
            · have hm_pos : 0 < mScale := Nat.pos_of_ne_zero hm0
              have hm_posI : (0 : Int) < (mScale : Int) := Int.ofNat_lt.mpr hm_pos
              simp only [beq_false_of_ne hm0, Bool.false_eq_true, ↓reduceIte, hwi_eq]
              have hinv_k : CPThermoInv S R (gs ++ []) (run.getD k (.zero _))
                  ((List.range (2 * R + 1)).map fun (m : Nat) =>
                    let tPrev := ((m : Int) - (R : Int)) / (mScale : Int)
                    if tPrev < -(R : Int) then .const false
                    else if (R : Int) < tPrev then (tbl[idx]'hidx_tbl).getD (2 * R) (.const false)
                    else (tbl[idx]'hidx_tbl).getD (tPrev + (R : Int)).toNat (.const false)) := by
                rw [List.append_nil, hline_eq]
                refine cpThermo_remap_inv S R gs (run.getD idx (.zero _)) _ (tbl[idx]'hidx_tbl)
                  (fun t => t / (mScale : Int))
                  (fun a b hab => Int.ediv_le_ediv hm_posI hab)
                  (hinv_prev idx hidx_tbl) (fun _ q _ => hR idx (Nat.lt_trans hidx_k hk_lt) q)
                  (fun t q hle => by
                    rw [hscale_A] at hle
                    have hdm := Int.mul_ediv_add_emod t (mScale : Int)
                    have hlt_m := Int.emod_lt_of_pos t hm_posI
                    by_contra hgt
                    have hstep : t / (mScale : Int) + 1 ≤ cpAliceSum (run.getD idx (.zero _)) q := by omega
                    have hmul := Int.mul_le_mul_of_nonneg_left hstep (Int.le_of_lt hm_posI)
                    rw [Int.mul_add, Int.mul_one] at hmul; omega)
                  (fun t p₁ r hltB => by
                    rw [hscale_B] at hltB; dsimp only [CPLineq.scale] at hltB
                    have hdm := Int.mul_ediv_add_emod t (mScale : Int)
                    have hmod_nn := Int.emod_nonneg t (Int.ne_of_gt hm_posI)
                    by_contra hge
                    have hstep : (run.getD idx (.zero _)).rhs ≤
                        t / (mScale : Int) + cpBobSum (run.getD idx (.zero _)) (p₁, r) := by omega
                    have hmul := Int.mul_le_mul_of_nonneg_left hstep (Int.le_of_lt hm_posI)
                    rw [Int.mul_add] at hmul; omega)
              have hres := hlift_prev [] _ (Nat.zero_le _) (by simpa using hG_prev) hinv_k
              rw [List.append_nil] at hres; exact hres
        | div dDiv idx =>
            rw [hs] at hstep_spec; have hval := hstep_spec.2
            simp only [CPStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.length_take,
              hrun_len, List.all_eq_true, beq_iff_eq] at hval
            have hidx_k : idx < k := by omega
            have hd_pos : 0 < dDiv := hval.1.2
            have hidx_tbl : idx < tbl.length := by dsimp only [tbl, stPrev]; omega
            have hline_eq : run.getD k (.zero _) = (run.getD idx (.zero _)).div dDiv := by
              rw [hstep_spec.1]; dsimp only [CPStep.ineq]; rw [htake_getD idx hidx_k]
            have hdiv_all : ∀ v : Fin (nA + nB + nZ),
                (run.getD idx (.zero _)).coeffs v % (dDiv : Int) = 0 := fun v => by
              have := hval.2 v (List.mem_finRange v); rwa [htake_getD idx hidx_k] at this
            have hmul_div_c : ∀ v, (dDiv : Int) * ((run.getD idx (.zero _)).coeffs v / (dDiv : Int)) =
                (run.getD idx (.zero _)).coeffs v := fun v => by
              have hrem := hdiv_all v
              have hdm := Int.mul_ediv_add_emod ((run.getD idx (.zero _)).coeffs v) (dDiv : Int)
              omega
            have hdiv_A : ∀ q, (dDiv : Int) * cpAliceSum ((run.getD idx (.zero _)).div dDiv) q =
                cpAliceSum (run.getD idx (.zero _)) q := by
              intro q; dsimp only [cpAliceSum, CPLineq.div]
              rw [PNP.ThresholdAndNaturalProofsFrontier.intSum_mul_left]
              refine intSum_congr fun j _ => ?_
              by_cases h : q j = true
              · simp only [h, ↓reduceIte]; exact hmul_div_c (splitVarX nA nB nZ j)
              · simp only [h, Bool.false_eq_true, ↓reduceIte, Int.mul_zero]
            have hdiv_B : ∀ p₁ r, (dDiv : Int) * cpBobSum ((run.getD idx (.zero _)).div dDiv) (p₁, r) =
                cpBobSum (run.getD idx (.zero _)) (p₁, r) := by
              intro p₁ r; dsimp only [cpBobSum, CPLineq.div]
              rw [Int.mul_add, PNP.ThresholdAndNaturalProofsFrontier.intSum_mul_left,
                PNP.ThresholdAndNaturalProofsFrontier.intSum_mul_left]
              congr 1
              · refine intSum_congr fun j _ => ?_
                by_cases h : r j = true
                · simp only [h, ↓reduceIte]; exact hmul_div_c (splitVarY nA nB nZ j)
                · simp only [h, Bool.false_eq_true, ↓reduceIte, Int.mul_zero]
              · refine intSum_congr fun j _ => ?_
                by_cases h : p₁ j = true
                · simp only [h, ↓reduceIte]; exact hmul_div_c (splitVarZ nA nB nZ j)
                · simp only [h, Bool.false_eq_true, ↓reduceIte, Int.mul_zero]
            have hwi_eq : stPrev.2.getD idx (List.replicate (2 * R + 1) (.const false)) =
                tbl[idx]'hidx_tbl := by
              change tbl.getD idx (List.replicate (2 * R + 1) (.const false)) = tbl[idx]'hidx_tbl
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_tbl, Option.getD_some]
            dsimp only [compileCPStepThermo]; rw [hwi_eq]
            have hinv_k : CPThermoInv S R (gs ++ []) (run.getD k (.zero _))
                ((List.range (2 * R + 1)).map fun (m : Nat) =>
                  let tPrev := (dDiv : Int) * ((m : Int) - (R : Int))
                  if tPrev < -(R : Int) then .const false
                  else if (R : Int) < tPrev then (tbl[idx]'hidx_tbl).getD (2 * R) (.const false)
                  else (tbl[idx]'hidx_tbl).getD (tPrev + (R : Int)).toNat (.const false)) := by
              rw [List.append_nil, hline_eq]
              refine cpThermo_remap_inv S R gs (run.getD idx (.zero _)) _ (tbl[idx]'hidx_tbl)
                (fun t => (dDiv : Int) * t)
                (fun a b hab => Int.mul_le_mul_of_nonneg_left hab (Int.natCast_nonneg dDiv))
                (hinv_prev idx hidx_tbl) (fun _ q _ => hR idx (Nat.lt_trans hidx_k hk_lt) q)
                (fun t q hle => by
                  rw [← hdiv_A q]; exact Int.mul_le_mul_of_nonneg_left hle (Int.natCast_nonneg dDiv))
                (fun t p₁ r hltB => by
                  change t + cpBobSum ((run.getD idx (.zero _)).div dDiv) (p₁, r) <
                    ceilDiv (run.getD idx (.zero _)).rhs dDiv at hltB
                  by_contra hge
                  have hge' : (run.getD idx (.zero _)).rhs ≤
                      (dDiv : Int) * (t + cpBobSum ((run.getD idx (.zero _)).div dDiv) (p₁, r)) := by
                    rw [Int.mul_add, hdiv_B p₁ r]; omega
                  have hceil := ceilDiv_le_of_le_mul hd_pos hge'; omega)
            have hres := hlift_prev [] _ (Nat.zero_le _) (by simpa using hG_prev) hinv_k
            rw [List.append_nil] at hres; exact hres
        | add iIdx jIdx =>
            rw [hs] at hstep_spec; have hval := hstep_spec.2
            simp only [CPStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.length_take,
              hrun_len] at hval
            have hi_k : iIdx < k := by omega
            have hj_k : jIdx < k := by omega
            have hi_tbl : iIdx < tbl.length := by dsimp only [tbl, stPrev]; omega
            have hj_tbl : jIdx < tbl.length := by dsimp only [tbl, stPrev]; omega
            let lI := run.getD iIdx (.zero _)
            let lJ := run.getD jIdx (.zero _)
            have hline_eq : run.getD k (.zero _) = lI.add lJ := by
              rw [hstep_spec.1]; dsimp only [CPStep.ineq, lI, lJ]
              rw [htake_getD iIdx hi_k, htake_getD jIdx hj_k]
            have hadd_A : ∀ q, cpAliceSum (lI.add lJ) q = cpAliceSum lI q + cpAliceSum lJ q := by
              intro q; dsimp only [cpAliceSum, CPLineq.add]
              rw [← intSum_add]; exact intSum_congr fun v _ => by by_cases h : q v = true <;> simp [h]
            have hadd_B : ∀ p₁ r, cpBobSum (lI.add lJ) (p₁, r) =
                cpBobSum lI (p₁, r) + cpBobSum lJ (p₁, r) := by
              intro p₁ r; dsimp only [cpBobSum, CPLineq.add]
              have h1 : intSum (List.finRange nB) (fun v =>
                  if r v then lI.coeffs (splitVarY nA nB nZ v) + lJ.coeffs (splitVarY nA nB nZ v) else 0) =
                  intSum (List.finRange nB) (fun v => if r v then lI.coeffs (splitVarY nA nB nZ v) else 0) +
                  intSum (List.finRange nB) (fun v => if r v then lJ.coeffs (splitVarY nA nB nZ v) else 0) := by
                rw [← intSum_add]; exact intSum_congr fun v _ => by by_cases h : r v = true <;> simp [h]
              have h2 : intSum (List.finRange nZ) (fun v =>
                  if p₁ v then lI.coeffs (splitVarZ nA nB nZ v) + lJ.coeffs (splitVarZ nA nB nZ v) else 0) =
                  intSum (List.finRange nZ) (fun v => if p₁ v then lI.coeffs (splitVarZ nA nB nZ v) else 0) +
                  intSum (List.finRange nZ) (fun v => if p₁ v then lJ.coeffs (splitVarZ nA nB nZ v) else 0) := by
                rw [← intSum_add]; exact intSum_congr fun v _ => by by_cases h : p₁ v = true <;> simp [h]
              rw [h1, h2]; omega
            have hwi_eq : tbl.getD iIdx (List.replicate (2 * R + 1) (.const false)) =
                tbl[iIdx]'hi_tbl := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_tbl, Option.getD_some]
            have hwj_eq : tbl.getD jIdx (List.replicate (2 * R + 1) (.const false)) =
                tbl[jIdx]'hj_tbl := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_tbl, Option.getD_some]
            obtain ⟨hlw_i, hvw_i, hsort_i, hA_i, hB_i⟩ := hinv_prev iIdx hi_tbl
            obtain ⟨hlw_j, hvw_j, hsort_j, hA_j, hB_j⟩ := hinv_prev jIdx hj_tbl
            dsimp only [compileCPStepThermo]; rw [hwi_eq, hwj_eq]
            let wiRaw := tbl[iIdx]'hi_tbl
            let wjRaw := tbl[jIdx]'hj_tbl
            let wi := padThermoWires R L wiRaw
            let wj := padThermoWires R L wjRaw
            have hwi_len : wi.length = L := by
              dsimp only [wi, padThermoWires]; rw [List.length_append, List.length_replicate, hlw_i]; omega
            have hwj_len : wj.length = L := by
              dsimp only [wj, padThermoWires]; rw [List.length_append, List.length_replicate, hlw_j]; omega
            have hpad_valid : ∀ (ws0 : List (MonoWire nZ)),
                ws0.length = 2 * R + 1 → (∀ w ∈ ws0, w.valid gs.length = true) →
                ∀ w ∈ padThermoWires R L ws0, w.valid gs.length = true := by
              intro ws0 hl0 hv0 w hw
              rcases List.mem_append.mp hw with h1 | h2
              · exact hv0 w h1
              · obtain rfl := (List.mem_replicate.mp h2).2
                have h2R : 2 * R < ws0.length := by omega
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2R, Option.getD_some]
                exact hv0 _ (List.getElem_mem h2R)
            have hW_in : ∀ w ∈ wi.reverse ++ wj, w.valid gs.length = true := by
              intro w hw; rcases List.mem_append.mp hw with h1 | h2
              · exact hpad_valid wiRaw hlw_i hvw_i w (List.mem_reverse.mp h1)
              · exact hpad_valid wjRaw hlw_j hvw_j w h2
            have hin_len : (wi.reverse ++ wj).length = 2 ^ (rPow + 1) := by
              rw [List.length_append, List.length_reverse, hwi_len, hwj_len, Nat.pow_succ]; omega
            obtain ⟨⟨ex, hex, hlen_ex⟩, hmer_len, hW_mer, hG_mer, hev_mer⟩ :=
              monoBitonicMerge_spec (rPow + 1) (wi.reverse ++ wj) gs hin_len hW_in hG_prev
            let gs1 := (monoBitonicMerge (rPow + 1) (wi.reverse ++ wj) gs).1
            let merged := (monoBitonicMerge (rPow + 1) (wi.reverse ++ wj) gs).2
            let ws := (List.range (2 * R + 1)).map fun m => merged.getD (m + R) (.const false)
            have hex_le : ex.length ≤ stepCost := by
              dsimp only [stepCost, L]; rw [hlen_ex, Nat.pow_succ]
              have : (rPow + 1) * (2 ^ rPow * 2) = 2 * (rPow + 1) * 2 ^ rPow := by ring
              omega
            have hpad_eval : ∀ (ws0 : List (MonoWire nZ)) (p : Assignment nZ)
                (hl0 : ws0.length = 2 * R + 1),
                (∃ u : Nat, IsSorted01 u (ws0.map (fun w => w.eval p (evalMonoGates p gs [])))) →
                ∃ uPad : Nat, uPad ≤ L ∧
                  (padThermoWires R L ws0).map (fun w => w.eval p (evalMonoGates p gs [])) =
                    List.replicate uPad false ++ List.replicate (L - uPad) true ∧
                  (∀ m (hm : m < 2 * R + 1),
                    (ws0[m]'(by omega)).eval p (evalMonoGates p gs []) = true → uPad ≤ m) ∧
                  (uPad < L → ∃ hu : uPad < 2 * R + 1,
                    (ws0[uPad]'(by omega)).eval p (evalMonoGates p gs []) = true) := by
              intro ws0 p hl0 ⟨u, hrec, hule⟩
              have hlen_m : (ws0.map (fun w => w.eval p (evalMonoGates p gs []))).length = 2 * R + 1 := by
                rw [List.length_map, hl0]
              have hget_m : ∀ m (hm : m < 2 * R + 1),
                  (ws0[m]'(by omega)).eval p (evalMonoGates p gs []) = decide (u ≤ m) :=
                fun m hm => wireList_eval_getElem_decide ws0 gs p hrec (by omega)
              have htop : (ws0.getD (2 * R) (.const false)).eval p (evalMonoGates p gs []) =
                  decide (u ≤ 2 * R) := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
                exact hget_m (2 * R) (by omega)
              by_cases hu_lt : u ≤ 2 * R
              · refine ⟨u, by omega, ?_, fun m hm hmt => by
                    rw [hget_m m hm] at hmt; exact of_decide_eq_true hmt,
                  fun _ => ⟨by omega, by rw [hget_m u (by omega)]; exact decide_eq_true (Nat.le_refl u)⟩⟩
                dsimp only [padThermoWires]
                rw [List.map_append, List.map_replicate, htop, decide_eq_true hu_lt, hrec, hlen_m,
                  List.append_assoc, ← List.replicate_add]
                congr 2; omega
              · have hu_eq : u = 2 * R + 1 := by omega
                refine ⟨L, Nat.le_refl L, ?_, fun m hm hmt => by
                    rw [hget_m m hm] at hmt; have := of_decide_eq_true hmt; omega,
                  fun hltL => False.elim (Nat.lt_irrefl L hltL)⟩
                dsimp only [padThermoWires]
                rw [List.map_append, List.map_replicate, htop, decide_eq_false hu_lt, hrec, hlen_m,
                  hu_eq, Nat.sub_self, List.replicate_zero, List.append_nil, ← List.replicate_add,
                  Nat.sub_self, List.replicate_zero, List.append_nil]
                congr 1; omega
            have hwiRaw_len : wiRaw.length = 2 * R + 1 := hlw_i
            have hwjRaw_len : wjRaw.length = 2 * R + 1 := hlw_j
            have hmerged_eval : ∀ p : Assignment nZ,
                ∃ uI uJ : Nat, uI ≤ L ∧ uJ ≤ L ∧
                  merged.map (fun w => w.eval p (evalMonoGates p gs1 [])) =
                    List.replicate (uI + uJ) false ++ List.replicate (2 * L - (uI + uJ)) true ∧
                  (∀ m (hm : m < 2 * R + 1),
                    (wiRaw[m]'(by omega)).eval p (evalMonoGates p gs []) = true → uI ≤ m) ∧
                  (∀ m (hm : m < 2 * R + 1),
                    (wjRaw[m]'(by omega)).eval p (evalMonoGates p gs []) = true → uJ ≤ m) ∧
                  (uI < L → ∃ hu : uI < 2 * R + 1,
                    (wiRaw[uI]'(by omega)).eval p (evalMonoGates p gs []) = true) ∧
                  (uJ < L → ∃ hu : uJ < 2 * R + 1,
                    (wjRaw[uJ]'(by omega)).eval p (evalMonoGates p gs []) = true) := by
              intro p
              obtain ⟨uI, huI_le, hmapI, hI_le, hI_lt⟩ := hpad_eval wiRaw p hlw_i (hsort_i p)
              obtain ⟨uJ, huJ_le, hmapJ, hJ_le, hJ_lt⟩ := hpad_eval wjRaw p hlw_j (hsort_j p)
              refine ⟨uI, uJ, huI_le, huJ_le, ?_, hI_le, hJ_le, hI_lt, hJ_lt⟩
              rw [hev_mer p, List.map_append, List.map_reverse, hmapI, hmapJ]
              obtain ⟨hbit, hcf⟩ := sorted_rev_append_bitonic huI_le huJ_le
              have hlen_in : ((List.replicate uI false ++ List.replicate (L - uI) true).reverse ++
                  (List.replicate uJ false ++ List.replicate (L - uJ) true)).length = 2 ^ (rPow + 1) := by
                simp [L, Nat.pow_succ]; omega
              rw [evalBitonicMerge_sorted (rPow + 1) _ hlen_in hbit, hcf]
              congr 2; dsimp only [L]; rw [Nat.pow_succ]; omega
            have hinv_k : CPThermoInv S R (gs ++ ex) (run.getD k (.zero _)) ws := by
              rw [← hex, hline_eq]; change CPThermoInv S R gs1 _ ws
              refine ⟨by simp [ws], fun w hw => ?_, fun p => ?_, fun m hm p₀ q hAq hle => ?_,
                fun m hm p₁ r hBr hltB => ?_⟩
              · obtain ⟨m, hmR, rfl⟩ := List.mem_map.mp hw
                have hm_len : m + R < merged.length := by
                  have := List.mem_range.mp hmR; rw [hmer_len, Nat.pow_succ]; omega
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm_len, Option.getD_some]
                exact hW_mer _ (List.getElem_mem hm_len)
              · obtain ⟨uI, uJ, _, _, hmer_p, _, _, _, _⟩ := hmerged_eval p
                apply sorted01_of_mono_bool
                intro a b ha hb hab hta
                simp only [ws, List.length_map, List.length_range] at ha hb
                simp only [ws, List.getElem_map, List.getElem_range] at hta ⊢
                have hget_mer : ∀ idx (hidx : idx < 2 * L),
                    (merged.getD idx (.const false)).eval p (evalMonoGates p gs1 []) =
                      decide (uI + uJ ≤ idx) := fun idx hidx => by
                  have hlt_m : idx < merged.length := by rw [hmer_len, Nat.pow_succ]; omega
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_m, Option.getD_some]
                  exact wireList_eval_getElem_decide merged gs1 p hmer_p hlt_m
                rw [hget_mer (a + R) (by omega)] at hta
                rw [hget_mer (b + R) (by omega)]
                exact decide_eq_true (Nat.le_trans (of_decide_eq_true hta) (by omega))
              · simp only [ws, List.getElem_map, List.getElem_range]
                rw [hadd_A] at hle
                obtain ⟨uI, uJ, _, _, hmer_p, hI_le, hJ_le, _, _⟩ := hmerged_eval p₀
                have hRI : -(R : Int) ≤ cpAliceSum lI q ∧ cpAliceSum lI q ≤ (R : Int) :=
                  hR iIdx (Nat.lt_trans hi_k hk_lt) q
                have hRJ : -(R : Int) ≤ cpAliceSum lJ q ∧ cpAliceSum lJ q ≤ (R : Int) :=
                  hR jIdx (Nat.lt_trans hj_k hk_lt) q
                have hloI := hRI.1; have hhiI := hRI.2
                have hloJ := hRJ.1; have hhiJ := hRJ.2
                let mI := (cpAliceSum lI q + (R : Int)).toNat
                let mJ := (cpAliceSum lJ q + (R : Int)).toNat
                have hmI_lt : mI < 2 * R + 1 := by dsimp only [mI]; omega
                have hmJ_lt : mJ < 2 * R + 1 := by dsimp only [mJ]; omega
                have huI : uI ≤ mI :=
                  hI_le mI hmI_lt (hA_i mI hmI_lt p₀ q hAq (by dsimp only [mI, lI]; dsimp only [lI] at hloI; omega))
                have huJ : uJ ≤ mJ :=
                  hJ_le mJ hmJ_lt (hA_j mJ hmJ_lt p₀ q hAq (by dsimp only [mJ, lJ]; dsimp only [lJ] at hloJ; omega))
                have hlt_m : m + R < merged.length := by rw [hmer_len, Nat.pow_succ]; omega
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_m, Option.getD_some,
                  wireList_eval_getElem_decide merged gs1 p₀ hmer_p hlt_m]
                exact decide_eq_true (by dsimp only [mI, mJ] at huI huJ ⊢; omega)
              · simp only [ws, List.getElem_map, List.getElem_range]
                rw [hadd_B] at hltB
                change ((m : Int) - (R : Int)) + (cpBobSum lI (p₁, r) + cpBobSum lJ (p₁, r)) <
                  lI.rhs + lJ.rhs at hltB
                obtain ⟨uI, uJ, _, _, hmer_p, _, _, hI_lt, hJ_lt⟩ := hmerged_eval p₁
                have hlt_m : m + R < merged.length := by rw [hmer_len, Nat.pow_succ]; omega
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_m, Option.getD_some,
                  wireList_eval_getElem_decide merged gs1 p₁ hmer_p hlt_m]
                apply decide_eq_false; intro hsum_le
                obtain ⟨huI_2R, hti⟩ := hI_lt (by omega)
                obtain ⟨huJ_2R, htj⟩ := hJ_lt (by omega)
                have hgeI : lI.rhs ≤ ((uI : Int) - (R : Int)) + cpBobSum lI (p₁, r) := by
                  by_contra hltI; have hfI := hB_i uI huI_2R p₁ r hBr (by dsimp only [lI] at hltI; omega)
                  rw [hfI] at hti; cases hti
                have hgeJ : lJ.rhs ≤ ((uJ : Int) - (R : Int)) + cpBobSum lJ (p₁, r) := by
                  by_contra hltJ; have hfJ := hB_j uJ huJ_2R p₁ r hBr (by dsimp only [lJ] at hltJ; omega)
                  rw [hfJ] at htj; cases htj
                omega
            have hres := hlift_prev ex ws hex_le (hex ▸ hG_mer) hinv_k
            rw [← hex] at hres
            exact hres
  have hfinal := hstep_inv π.steps.length (Nat.le_refl _)
  rw [List.take_length] at hfinal
  obtain ⟨hsz_f, hlen_f, hG_f, hinv_f⟩ := hfinal
  have hpos_len : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlast_lt : π.steps.length - 1 < π.steps.length := Nat.sub_lt hpos_len Nat.one_pos
  let stFinal := π.steps.foldl (compileCPStepThermo S R rPow) ([], [])
  have hlast_st : π.steps.length - 1 < stFinal.2.length := by dsimp only [stFinal]; omega
  obtain ⟨hlw_last, hvw_last, _, hA_last, hB_last⟩ := hinv_f (π.steps.length - 1) hlast_st
  let wsLast := stFinal.2[π.steps.length - 1]'hlast_st
  let I : MonotoneCircuit nZ :=
    { gates := stFinal.1, output := wsLast[R]'(by dsimp only [wsLast, stFinal]; omega) }
  have hcontra := π.last_contra
  have hcontra_parts :
      (∀ v : Fin (nA + nB + nZ), (run.getD (π.steps.length - 1) (.zero _)).coeffs v = 0) ∧
      1 ≤ (run.getD (π.steps.length - 1) (.zero _)).rhs := by
    dsimp only [CPLineq.isContradiction] at hcontra
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hcontra
    exact ⟨fun v => hcontra.1 v (List.mem_finRange v), hcontra.2⟩
  have halice_zero : ∀ q, cpAliceSum (run.getD (π.steps.length - 1) (.zero _)) q = 0 := fun q => by
    dsimp only [cpAliceSum]
    exact intSum_eq_zero_of_forall _ _ (fun j _ => by rw [hcontra_parts.1]; simp)
  have hbob_zero : ∀ p₁ r, cpBobSum (run.getD (π.steps.length - 1) (.zero _)) (p₁, r) = 0 := fun p₁ r => by
    dsimp only [cpBobSum]
    rw [intSum_eq_zero_of_forall _ _ (fun j _ => by rw [hcontra_parts.1]; simp),
      intSum_eq_zero_of_forall _ _ (fun j _ => by rw [hcontra_parts.1]; simp)]; rfl
  refine ⟨I, ⟨hvw_last _ (List.getElem_mem _), hG_f⟩, hsz_f, ?_, ?_⟩
  · intro p ⟨q, hq⟩
    exact hA_last R (by omega) p q hq (by rw [halice_zero q]; omega)
  · intro p ⟨r, hr⟩
    exact hB_last R (by omega) p r hr (by rw [hbob_zero p r]; have := hcontra_parts.2; omega)

/-- **Krajíček's `CP*` Monotone Boolean Circuit Interpolation (Per-Variable Weight Bound `W`):**
Every Cutting Planes refutation `π` with coefficients bounded in `[-W, W]` (`CP*`) of a monotone
split CNF (`S.zPosOnlyInA`) yields a well-formed negation-free `MonotoneCircuit nZ` of size
`≤ π.size * (2 * (r + 1) * 2 ^ r + nZ)` where `r = Nat.clog 2 (3 * (W * nA) + 1)`. -/
theorem krajicek_cpStar_monotone_circuit {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (hpos : S.zPosOnlyInA) (π : CPProof S.toCNF) (W : Nat)
    (hW : ∀ (k : Nat), k < π.steps.length → ∀ v : Fin (nA + nB + nZ),
      -(W : Int) ≤ ((cpRun [] π.steps).getD k (.zero _)).coeffs v ∧
      ((cpRun [] π.steps).getD k (.zero _)).coeffs v ≤ (W : Int)) :
    ∃ I : MonotoneCircuit nZ,
      I.WellFormed ∧
      I.size ≤ π.size * (2 * (Nat.clog 2 (3 * (W * nA) + 1) + 1) *
        2 ^ Nat.clog 2 (3 * (W * nA) + 1) + nZ) ∧
      (∀ p, (splitCNFToPred S).U p → I.eval p = true) ∧
      (∀ p, (splitCNFToPred S).V p → I.eval p = false) :=
  krajicek_cpStar_monotone_circuit_of_radius S hpos π (W * nA) (cpAliceRadius_of_coeffBound π W hW)

/-! ## Section 5: Theorem C — Tree-Like vs. DAG Trade-Off (`O(c · log S)` Monotone Formula) -/

/-- Number of leaves of a `MonoFormula n`. -/
def monoFormulaLeaves {n : Nat} : MonoFormula n → Nat
  | .const _ => 1
  | .var _ => 1
  | .and l r => monoFormulaLeaves l + monoFormulaLeaves r
  | .or l r => monoFormulaLeaves l + monoFormulaLeaves r

/-- Compile a `DetCommProto (Assignment n × α) (Assignment n × β) (Fin n)` solving the monotone
KW game on rectangle `A × B` directly into a separating `MonoFormula n`. -/
noncomputable def detCommProtoToMonoFormula {n : Nat} {α β : Type} :
    DetCommProto (Assignment n × α) (Assignment n × β) (Fin n) →
      (Assignment n × α → Prop) → (Assignment n × β → Prop) → MonoFormula n
  | .out i, A, B =>
      @ite _ (∃ a, A a) (Classical.propDecidable _)
        (@ite _ (∃ b, B b) (Classical.propDecidable _) (.var i) (.const true))
        (.const false)
  | .alice bit l r, A, B =>
      .or (detCommProtoToMonoFormula l (fun a => A a ∧ bit a = false) B)
          (detCommProtoToMonoFormula r (fun a => A a ∧ bit a = true) B)
  | .bob bit l r, A, B =>
      .and (detCommProtoToMonoFormula l A (fun b => B b ∧ bit b = false))
           (detCommProtoToMonoFormula r A (fun b => B b ∧ bit b = true))

/-- Depth of `detCommProtoToMonoFormula` equals at most the communication depth of the protocol. -/
theorem detCommProtoToMonoFormula_depth {n : Nat} {α β : Type} :
    ∀ (proto : DetCommProto (Assignment n × α) (Assignment n × β) (Fin n)) A B,
      (detCommProtoToMonoFormula proto A B).depth ≤ proto.depth
  | .out _, _, _ => by
      dsimp only [detCommProtoToMonoFormula]
      split_ifs <;> exact Nat.le_refl 0
  | .alice bit l r, A, B => by
      dsimp only [detCommProtoToMonoFormula, MonoFormula.depth, DetCommProto.depth]
      have h1 := detCommProtoToMonoFormula_depth l (fun a => A a ∧ bit a = false) B
      have h2 := detCommProtoToMonoFormula_depth r (fun a => A a ∧ bit a = true) B
      omega
  | .bob bit l r, A, B => by
      dsimp only [detCommProtoToMonoFormula, MonoFormula.depth, DetCommProto.depth]
      have h1 := detCommProtoToMonoFormula_depth l A (fun b => B b ∧ bit b = false)
      have h2 := detCommProtoToMonoFormula_depth r A (fun b => B b ∧ bit b = true)
      omega

/-- Leaf count of `detCommProtoToMonoFormula` equals `proto.leafCount ≤ 2 ^ proto.depth`. -/
theorem detCommProtoToMonoFormula_leaves {n : Nat} {α β : Type} :
    ∀ (proto : DetCommProto (Assignment n × α) (Assignment n × β) (Fin n)) A B,
      monoFormulaLeaves (detCommProtoToMonoFormula proto A B) = proto.leafCount
  | .out _, _, _ => by
      dsimp only [detCommProtoToMonoFormula, DetCommProto.leafCount]
      split_ifs <;> rfl
  | .alice _ l r, A, B => by
      dsimp only [detCommProtoToMonoFormula, monoFormulaLeaves, DetCommProto.leafCount]
      rw [detCommProtoToMonoFormula_leaves l, detCommProtoToMonoFormula_leaves r]
  | .bob _ l r, A, B => by
      dsimp only [detCommProtoToMonoFormula, monoFormulaLeaves, DetCommProto.leafCount]
      rw [detCommProtoToMonoFormula_leaves l, detCommProtoToMonoFormula_leaves r]

/-- Separation soundness of `detCommProtoToMonoFormula`. -/
theorem detCommProtoToMonoFormula_separates {n : Nat} {α β : Type} :
    ∀ (proto : DetCommProto (Assignment n × α) (Assignment n × β) (Fin n))
      (A : Assignment n × α → Prop) (B : Assignment n × β → Prop),
      (∀ a b, A a → B b → a.1 (proto.run a b) = true ∧ b.1 (proto.run a b) = false) →
      (∀ a, A a → (detCommProtoToMonoFormula proto A B).eval a.1 = true) ∧
      (∀ b, B b → (detCommProtoToMonoFormula proto A B).eval b.1 = false)
  | .out i, A, B, h => by
      dsimp only [detCommProtoToMonoFormula]
      split_ifs with hA hB
      · obtain ⟨a₀, ha₀⟩ := hA
        obtain ⟨b₀, hb₀⟩ := hB
        exact ⟨fun a ha => (h a b₀ ha hb₀).1, fun b hb => (h a₀ b ha₀ hb).2⟩
      · exact ⟨fun _ _ => rfl, fun b hb => False.elim (hB ⟨b, hb⟩)⟩
      · exact ⟨fun a ha => False.elim (hA ⟨a, ha⟩), fun _ _ => rfl⟩
  | .alice bit l r, A, B, h => by
      have ⟨hlA, hlB⟩ := detCommProtoToMonoFormula_separates l
        (fun a => A a ∧ bit a = false) B (fun a b ⟨ha, hbit⟩ hb => by
          have := h a b ha hb; simpa [DetCommProto.run, hbit] using this)
      have ⟨hrA, hrB⟩ := detCommProtoToMonoFormula_separates r
        (fun a => A a ∧ bit a = true) B (fun a b ⟨ha, hbit⟩ hb => by
          have := h a b ha hb; simpa [DetCommProto.run, hbit] using this)
      refine ⟨fun a ha => ?_, fun b hb => ?_⟩
      · dsimp only [detCommProtoToMonoFormula, MonoFormula.eval]
        cases hbit : bit a with
        | false => rw [hlA a ⟨ha, hbit⟩, Bool.true_or]
        | true => rw [hrA a ⟨ha, hbit⟩, Bool.or_true]
      · dsimp only [detCommProtoToMonoFormula, MonoFormula.eval]
        rw [hlB b hb, hrB b hb]; rfl
  | .bob bit l r, A, B, h => by
      have ⟨hlA, hlB⟩ := detCommProtoToMonoFormula_separates l A
        (fun b => B b ∧ bit b = false) (fun a b ha ⟨hb, hbit⟩ => by
          have := h a b ha hb; simpa [DetCommProto.run, hbit] using this)
      have ⟨hrA, hrB⟩ := detCommProtoToMonoFormula_separates r A
        (fun b => B b ∧ bit b = true) (fun a b ha ⟨hb, hbit⟩ => by
          have := h a b ha hb; simpa [DetCommProto.run, hbit] using this)
      refine ⟨fun a ha => ?_, fun b hb => ?_⟩
      · dsimp only [detCommProtoToMonoFormula, MonoFormula.eval]
        rw [hlA a ha, hrA a ha]; rfl
      · dsimp only [detCommProtoToMonoFormula, MonoFormula.eval]
        cases hbit : bit b with
        | false => rw [hlB b ⟨hb, hbit⟩, Bool.false_and]
        | true => rw [hrB b ⟨hb, hbit⟩, Bool.and_false]

/-- **Theorem C (Tree-Like vs. DAG Trade-Off — `O(c · log S)` Depth & `S ^ O(c)` Size Monotone
Formula):**
Every size-`S` tree-like semantic proof `τ` with line communication cost `≤ c` and `c_ax`-bit
monotone KW leaf resolvers compiles into a separating `MonoFormula n` of:
- depth `φ.depth ≤ 4 * c * (Nat.log 2 S + 1) + c_ax`, and
- leaf count `monoFormulaLeaves φ ≤ 2 ^ (4 * c + c_ax) * S ^ (4 * c)`. -/
theorem krajicek_tree_semantic_monotone_formula {n : Nat} {α β : Type} {P : SplitPred n α β}
    (τ : TreeSemanticProof P) (c c_ax : Nat)
    (hcomm : τ.tree.AllLines (fun L => HasCommCost L c))
    (hax : τ.tree.AllAxA (fun L => HasMonoKWLeafResolver P L c_ax))
    (hn : 0 < n) :
    ∃ φ : MonoFormula n,
      φ.depth ≤ 4 * c * (Nat.log 2 τ.size + 1) + c_ax ∧
      monoFormulaLeaves φ ≤ 2 ^ (4 * c + c_ax) * τ.size ^ (4 * c) ∧
      (∀ p, P.U p → φ.eval p = true) ∧
      (∀ p, P.V p → φ.eval p = false) := by
  obtain ⟨proto, hd, hkw⟩ := krajicek_tree_monoKW_interp τ c c_ax hcomm hax hn
  let A : Assignment n × α → Prop := fun a => P.A a.1 a.2 = true
  let B : Assignment n × β → Prop := fun b => P.B b.1 b.2 = true
  let φ := detCommProtoToMonoFormula proto A B
  have hsep := detCommProtoToMonoFormula_separates proto A B
    (fun a b ha hb => hkw a.1 b.1 a.2 b.2 ha hb)
  have hdepth : φ.depth ≤ 4 * c * (Nat.log 2 τ.size + 1) + c_ax :=
    Nat.le_trans (detCommProtoToMonoFormula_depth proto A B) hd
  have hleaves : monoFormulaLeaves φ ≤ 2 ^ (4 * c + c_ax) * τ.size ^ (4 * c) := by
    rw [detCommProtoToMonoFormula_leaves]
    have h1 : proto.leafCount ≤ 2 ^ (4 * c * (Nat.log 2 τ.size + 1) + c_ax) :=
      Nat.le_trans proto.leafCount_le_two_pow (Nat.pow_le_pow_right (by decide) hd)
    have hlog : 2 ^ Nat.log 2 τ.size ≤ τ.size :=
      Nat.pow_log_le_self 2 (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one τ.tree.one_le_size))
    have hexp : 4 * c * (Nat.log 2 τ.size + 1) + c_ax =
        (4 * c + c_ax) + Nat.log 2 τ.size * (4 * c) := by ring
    calc proto.leafCount
        ≤ 2 ^ (4 * c * (Nat.log 2 τ.size + 1) + c_ax) := h1
      _ = 2 ^ (4 * c + c_ax) * (2 ^ Nat.log 2 τ.size) ^ (4 * c) := by
          rw [hexp, Nat.pow_add, Nat.pow_mul]
      _ ≤ 2 ^ (4 * c + c_ax) * τ.size ^ (4 * c) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlog (4 * c))
  exact ⟨φ, hdepth, hleaves, fun p ⟨q, hq⟩ => hsep.1 (p, q) hq, fun p ⟨r, hr⟩ => hsep.2 (p, r) hr⟩

end PNP.Krajicek97MonotoneFeasInterpCore
