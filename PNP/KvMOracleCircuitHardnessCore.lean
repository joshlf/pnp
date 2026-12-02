/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HardnessVsRandomnessNW

/-!
# Oracle Circuits, Composition, Relativized Next-Bit Prediction, and Existential Queries

This module sets up the circuit model behind Klivans and van Melkebeek, *Graph Nonisomorphism Has
Subexponential Size Proofs Unless the Polynomial-Time Hierarchy Collapses* (*STOC 1999*,
pp. 659–667; *SIAM J. Comput.* 31(5):1501–1526, 2002). Their observation is that the
Nisan–Wigderson hardness-versus-randomness argument never looks inside the distinguisher, so it
works for circuits with gates that query an arbitrary oracle `A`. Taking `A` to be a satisfiability
oracle handles the existential distinguishers that arise from Arthur–Merlin protocols.

1. **Oracle circuits (`OGate`, `OCircuit`).** A circuit is a straight-line list of gates (constant,
   `not`, `and`, `or`, and an oracle gate `query` of any fan-in) over wires `0, 1, ...`; the first
   wires are the inputs and each gate appends one wire. `OCircuit.eval A C x` evaluates `C` on the
   input list `x` relative to the oracle `A : List Bool → Bool`. Reads of missing wires return
   `false`, so evaluation is total and no well-formedness side condition is needed. The size
   `OCircuit.size` charges `1` per Boolean gate and `fan-in + 1` per oracle gate.

2. **Composition (`compose`, `compose_eval`, `compose_size`).** For circuits `F₁, ..., F_k` and `C`,
   `compose m [F₁, ..., F_k] C` computes `x ↦ C (x ++ [F₁ x, ..., F_k x])` on `m`-bit inputs with
   size `Σ size Fᵢ + k + size C`, for every oracle. All later constructions (constants,
   restrictions, negation, juntas, predictors, existential queries) are instances of it.

3. **Juntas (`juntaC`, `juntaC_eval`, `juntaC_size`).** A function of `m` input bits that depends
   only on `k` listed positions is computed by an oracle-free circuit of size `< 7 · 2^k`.

4. **Relativized Yao next-bit predictor (`relativized_yao_next_bit_predictor`).** If an `A`-oracle
   circuit `D` distinguishes `G(U_d)` from `U_M`, some `A`-oracle circuit `P` of size
   `≤ size D + 2M + 2` reads only the first `i` bits of its input and predicts bit `i` of `G z`
   with advantage `gap / M`. The counting statement is the published, oracle-agnostic
   `distinguisher_to_nextBit_predictor`; the new part is that the predictor is again an `A`-oracle
   circuit of the stated size, for every `A`.

5. **Circuit satisfiability as an oracle (`CSAT`).** Circuits have a prefix-free binary code
   (`encCircuit`, `decCircuit_enc`). `CSAT B` accepts the query `unary k ++ encCircuit V ++ r` iff
   some `y ∈ {0,1}^k` makes `V (r ++ y)` true relative to `B`. `existsC` asks this question with
   one oracle gate (`existential_verifier_is_sat_oracle_circuit`). So the existential predicate
   `r ↦ ∃ y, V (pre ++ r ++ y)` of a verifier circuit `V` is a one-query `CSAT`-oracle circuit
   whose size is linear in the length of the code of `V` plus `|pre| + |r| + k`.

6. **Single-valued nondeterministic circuits (`SVCircuit`).** A pair of circuits (validity, value)
   with guesses `y`. If it computes `f` (every input has a valid guess, and all valid guesses give
   value `f x`), then one `CSAT`-query circuit computes `f` (`sv_circuit_to_sat_oracle_circuit`).
   Conversely, a nondeterministic circuit for `f` and one for `¬ f` combine into a single-valued
   circuit for `f` (`ncircuit_pair_to_sv`).

The code of a circuit writes wire indices in unary, so its length is polynomial (in general
quadratic, not linear) in the circuit size. All size bounds below are stated exactly in terms of
`encCircuit`.
-/

namespace PNP.KvMOracleCircuitHardnessCore

open PNP.HardnessVsRandomnessNW

/-! ## Section 1: Gates, Circuits, and Evaluation -/

/-- An oracle is an arbitrary Boolean function on finite bit strings. -/
abbrev Oracle := List Bool → Bool

/-- The empty oracle, which rejects every query. Circuits relative to it are ordinary circuits. -/
def emptyOracle : Oracle := fun _ => false

/-- Total wire read: the value of wire `i`, or `false` if there is no such wire. -/
def rd (v : List Bool) (i : Nat) : Bool := v[i]?.getD false

/-- A gate of an oracle circuit. Indices refer to earlier wires. -/
inductive OGate where
  -- A constant gate.
  | const (b : Bool)
  -- Negation of wire `i`.
  | not (i : Nat)
  -- Conjunction of wires `i` and `j`.
  | and (i j : Nat)
  -- Disjunction of wires `i` and `j`.
  | or (i j : Nat)
  -- An oracle gate: queries the oracle on the word formed by the listed wires.
  | query (srcs : List Nat)

namespace OGate

/-- Value of a gate relative to oracle `A`, given the values `v` of all earlier wires. -/
def eval (A : Oracle) (v : List Bool) : OGate → Bool
  | const b => b
  | not i => !rd v i
  | and i j => rd v i && rd v j
  | or i j => rd v i || rd v j
  | query s => A (s.map (rd v))

/-- Cost of a gate: `1` for a Boolean gate and `fan-in + 1` for an oracle gate. -/
def cost : OGate → Nat
  | query s => s.length + 1
  | _ => 1

/-- Number of oracle queries made by a gate (`1` for an oracle gate, else `0`). -/
def queryCount : OGate → Nat
  | query _ => 1
  | _ => 0

/-- Rename every wire index of a gate by `σ`. -/
def mapIdx (σ : Nat → Nat) : OGate → OGate
  | const b => const b
  | not i => not (σ i)
  | and i j => and (σ i) (σ j)
  | or i j => or (σ i) (σ j)
  | query s => query (s.map σ)

/-- Renaming preserves the cost of a gate. -/
@[simp] theorem cost_mapIdx (σ : Nat → Nat) (g : OGate) : (g.mapIdx σ).cost = g.cost := by
  cases g <;> simp [mapIdx, cost]

/-- Renaming preserves the number of oracle queries of a gate. -/
@[simp] theorem queryCount_mapIdx (σ : Nat → Nat) (g : OGate) :
    (g.mapIdx σ).queryCount = g.queryCount := by
  cases g <;> simp [mapIdx, queryCount]

end OGate

/-- Values of the gates `gs`, evaluated in order starting from the wire values `v`; each gate sees
`v` followed by the values of the gates before it. -/
def outs (A : Oracle) : List OGate → List Bool → List Bool
  | [], _ => []
  | g :: gs, v => g.eval A v :: outs A gs (v ++ [g.eval A v])

/-- An oracle circuit: a list of gates and the index of the output wire. -/
structure OCircuit where
  -- The gates, in evaluation order. Gate `t` creates wire `n + t` on `n`-bit inputs.
  gates : List OGate
  -- The output wire.
  out : Nat

namespace OCircuit

/-- Evaluate `C` on the input list `x` relative to the oracle `A`. -/
def eval (A : Oracle) (C : OCircuit) (x : List Bool) : Bool := rd (x ++ outs A C.gates x) C.out

/-- Evaluate `C` on a fixed-length input vector. -/
def evalFin (A : Oracle) (C : OCircuit) {n : Nat} (x : Fin n → Bool) : Bool :=
  C.eval A (List.ofFn x)

/-- Size of a circuit: the total cost of its gates. -/
def size (C : OCircuit) : Nat := (C.gates.map OGate.cost).sum

/-- Number of oracle gates in a circuit. -/
def queries (C : OCircuit) : Nat := (C.gates.map OGate.queryCount).sum

end OCircuit

/-! ## Section 2: Basic Facts About Evaluation -/

/-- Each gate contributes exactly one value. -/
@[simp] theorem outs_length (A : Oracle) (gs : List OGate) (v : List Bool) :
    (outs A gs v).length = gs.length := by
  induction gs generalizing v with
  | nil => rfl
  | cons g gs ih => simp [outs, ih]

/-- Evaluating a concatenation of gate lists evaluates the second list after the first. -/
theorem outs_append (A : Oracle) (gs hs : List OGate) (v : List Bool) :
    outs A (gs ++ hs) v = outs A gs v ++ outs A hs (v ++ outs A gs v) := by
  induction gs generalizing v with
  | nil => simp [outs]
  | cons g gs ih => simp [outs, ih, List.append_assoc]

/-- Reading below the length of a list ignores whatever is appended to it. -/
theorem rd_append_of_lt {l : List Bool} {i : Nat} (r : List Bool) (h : i < l.length) :
    rd (l ++ r) i = rd l i := by
  simp [rd, List.getElem?_append_left h]

/-- Reading at or beyond the end of a list gives `false`. -/
theorem rd_of_le {l : List Bool} {i : Nat} (h : l.length ≤ i) : rd l i = false := by
  simp [rd, List.getElem?_eq_none h]

/-- Reading position `0` of `b :: l` gives `b`. -/
@[simp] theorem rd_cons_zero (b : Bool) (l : List Bool) : rd (b :: l) 0 = b := rfl

/-- Reading position `j + 1` of `b :: l` reads position `j` of `l`. -/
@[simp] theorem rd_cons_succ (b : Bool) (l : List Bool) (j : Nat) : rd (b :: l) (j + 1) = rd l j :=
  rfl

/-- Reading position `l.length` of `l ++ b :: r` gives `b`. -/
@[simp] theorem rd_append_cons (l r : List Bool) (b : Bool) : rd (l ++ b :: r) l.length = b := by
  simp [rd]

/-- Reading the positions `0, ..., |l| - 1` of `l` recovers `l`. -/
theorem map_rd_range (l : List Bool) : (List.range l.length).map (rd l) = l := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp [rd, List.getElem?_eq_getElem h₂]

/-- The index map used to relocate a circuit: inputs `i < m` stay, later wires move up by `Q`. -/
def sh (m Q i : Nat) : Nat := if i < m then i else i + Q

/-- Relocation is invisible when exactly `Q` extra wires sit between the inputs and the rest. -/
theorem rd_sh {x mid : List Bool} {m Q : Nat} (hx : x.length = m) (hmid : mid.length = Q)
    (v : List Bool) (i : Nat) : rd (x ++ (mid ++ v)) (sh m Q i) = rd (x ++ v) i := by
  unfold rd sh
  split_ifs with h
  · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
      List.getElem?_append_right (by omega)]
    congr 2
    omega

/-- A relocated gate computes the same value on the relocated wire list. -/
theorem eval_mapIdx_sh (A : Oracle) {x mid : List Bool} {m Q : Nat} (hx : x.length = m)
    (hmid : mid.length = Q) (v : List Bool) (g : OGate) :
    (g.mapIdx (sh m Q)).eval A (x ++ (mid ++ v)) = g.eval A (x ++ v) := by
  cases g <;> simp [OGate.mapIdx, OGate.eval, rd_sh hx hmid, Function.comp_def]

/-- A relocated gate list computes the same values on the relocated wire list. -/
theorem outs_mapIdx_sh (A : Oracle) {x mid : List Bool} {m Q : Nat} (hx : x.length = m)
    (hmid : mid.length = Q) (gs : List OGate) (v : List Bool) :
    outs A (gs.map (OGate.mapIdx (sh m Q))) (x ++ (mid ++ v)) = outs A gs (x ++ v) := by
  induction gs generalizing v with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.map_cons, outs, eval_mapIdx_sh A hx hmid]
      congr 1
      simpa [List.append_assoc] using ih (v ++ [g.eval A (x ++ v)])

/-- The size of a gate list after relocation is unchanged. -/
theorem sum_cost_map_mapIdx (σ : Nat → Nat) (gs : List OGate) :
    ((gs.map (OGate.mapIdx σ)).map OGate.cost).sum = (gs.map OGate.cost).sum := by
  simp [List.map_map, Function.comp_def]

/-- The number of oracle gates in a gate list is unchanged by relocation. -/
theorem sum_queryCount_map_mapIdx (σ : Nat → Nat) (gs : List OGate) :
    ((gs.map (OGate.mapIdx σ)).map OGate.queryCount).sum = (gs.map OGate.queryCount).sum := by
  simp [List.map_map, Function.comp_def]


/-! ## Section 3: Composition -/

/-- Gates of the blocks computing the circuits `Fs` one after another on `m`-bit inputs; the first
block starts `Q` wires after the inputs. -/
def blockGates (m : Nat) : List OCircuit → Nat → List OGate
  | [], _ => []
  | F :: Fs, Q => F.gates.map (OGate.mapIdx (sh m Q)) ++ blockGates m Fs (Q + F.gates.length)

/-- One gate per circuit of `Fs`, copying that circuit's output wire (or the constant `false` when
the output wire does not exist, matching `OCircuit.eval`). -/
def copyGates (m : Nat) : List OCircuit → Nat → List OGate
  | [], _ => []
  | F :: Fs, Q =>
      (if F.out < m + F.gates.length then OGate.or (sh m Q F.out) (sh m Q F.out)
        else OGate.const false) :: copyGates m Fs (Q + F.gates.length)

/-- Total number of gates in a list of circuits. -/
def totalLen : List OCircuit → Nat
  | [] => 0
  | F :: Fs => F.gates.length + totalLen Fs

/-- Composition: on `m`-bit inputs `x`, compute `C (x ++ [F₁ x, ..., F_k x])`. The blocks for the
`Fᵢ` come first, then one copy gate per block, then `C` relocated past the blocks. -/
def compose (m : Nat) (Fs : List OCircuit) (C : OCircuit) : OCircuit :=
  ⟨blockGates m Fs 0 ++ copyGates m Fs 0 ++ C.gates.map (OGate.mapIdx (sh m (totalLen Fs))),
    sh m (totalLen Fs) C.out⟩

/-- Invariant of the block construction: the blocks contribute `totalLen Fs` wires, and the copy
gates, read after the blocks, produce exactly the outputs of the circuits `Fs`. -/
theorem blocks_spec (A : Oracle) {x : List Bool} {m : Nat} (hx : x.length = m) :
    ∀ (Fs : List OCircuit) (mid : List Bool),
      (outs A (blockGates m Fs mid.length) (x ++ mid)).length = totalLen Fs ∧
      ∀ e : List Bool, outs A (copyGates m Fs mid.length)
        (x ++ (mid ++ (outs A (blockGates m Fs mid.length) (x ++ mid) ++ e))) =
          Fs.map (fun F => F.eval A x)
  | [], mid => by simp [blockGates, copyGates, totalLen, outs]
  | F :: Fs, mid => by
      have hB1 : outs A (F.gates.map (OGate.mapIdx (sh m mid.length))) (x ++ mid) =
          outs A F.gates x := by
        simpa using outs_mapIdx_sh A hx rfl F.gates []
      obtain ⟨ih1, ih2⟩ := blocks_spec A hx Fs (mid ++ outs A F.gates x)
      have hlen1 : (mid ++ outs A F.gates x).length = mid.length + F.gates.length := by simp
      rw [hlen1] at ih1 ih2
      have hB : outs A (blockGates m (F :: Fs) mid.length) (x ++ mid) =
          outs A F.gates x ++ outs A (blockGates m Fs (mid.length + F.gates.length))
            (x ++ (mid ++ outs A F.gates x)) := by
        simp only [blockGates]
        rw [outs_append, hB1]
        simp [List.append_assoc]
      refine ⟨by rw [hB]; simp [ih1, totalLen], ?_⟩
      intro e
      rw [hB]
      simp only [copyGates, outs, List.map_cons, List.append_assoc]
      have hhead : (if F.out < m + F.gates.length then
            OGate.or (sh m mid.length F.out) (sh m mid.length F.out) else OGate.const false).eval A
          (x ++ (mid ++ (outs A F.gates x ++ (outs A (blockGates m Fs (mid.length + F.gates.length))
            (x ++ (mid ++ outs A F.gates x)) ++ e)))) = F.eval A x := by
        split_ifs with h
        · simp only [OGate.eval, Bool.or_self]
          rw [rd_sh hx rfl, ← List.append_assoc, rd_append_of_lt _ (by simp; omega)]
          rfl
        · simp only [OGate.eval, OCircuit.eval]
          rw [rd_of_le (by simp; omega)]
      rw [hhead]
      congr 1
      simpa [List.append_assoc] using ih2 (e ++ [F.eval A x])

/-- **Composition law.** For every oracle `A` and every `m`-bit input `x`,
`compose m Fs C` evaluates to `C (x ++ [F₁ x, ..., F_k x])`. -/
theorem compose_eval (A : Oracle) {x : List Bool} {m : Nat} (hx : x.length = m)
    (Fs : List OCircuit) (C : OCircuit) :
    (compose m Fs C).eval A x = C.eval A (x ++ Fs.map (fun F => F.eval A x)) := by
  obtain ⟨h1, h2⟩ := blocks_spec A hx Fs []
  simp only [List.length_nil, List.append_nil, List.nil_append] at h1 h2
  have hc := h2 []
  simp only [List.append_nil] at hc
  unfold compose OCircuit.eval
  simp only
  rw [outs_append, outs_append, hc]
  have hC := outs_mapIdx_sh A hx h1 C.gates (Fs.map (fun F => F.eval A x))
  simp only [List.append_assoc] at hC ⊢
  rw [hC, rd_sh hx h1]
  rfl

/-- Gate cost of the blocks equals the total size of the composed circuits. -/
theorem blockGates_cost (m : Nat) :
    ∀ (Fs : List OCircuit) (Q : Nat),
      ((blockGates m Fs Q).map OGate.cost).sum = (Fs.map OCircuit.size).sum
  | [], _ => rfl
  | F :: Fs, Q => by
      simp only [blockGates, List.map_append, List.sum_append, sum_cost_map_mapIdx,
        blockGates_cost m Fs, List.map_cons, List.sum_cons, OCircuit.size]

/-- Each copy gate costs `1`. -/
theorem copyGates_cost (m : Nat) :
    ∀ (Fs : List OCircuit) (Q : Nat), ((copyGates m Fs Q).map OGate.cost).sum = Fs.length
  | [], _ => rfl
  | F :: Fs, Q => by
      simp only [copyGates, List.map_cons, List.sum_cons, copyGates_cost m Fs, List.length_cons]
      split_ifs <;> simp [OGate.cost] <;> omega

/-- Oracle gates of the blocks are exactly those of the composed circuits. -/
theorem blockGates_queries (m : Nat) :
    ∀ (Fs : List OCircuit) (Q : Nat),
      ((blockGates m Fs Q).map OGate.queryCount).sum = (Fs.map OCircuit.queries).sum
  | [], _ => rfl
  | F :: Fs, Q => by
      simp only [blockGates, List.map_append, List.sum_append, sum_queryCount_map_mapIdx,
        blockGates_queries m Fs, List.map_cons, List.sum_cons, OCircuit.queries]

/-- Copy gates make no oracle queries. -/
theorem copyGates_queries (m : Nat) :
    ∀ (Fs : List OCircuit) (Q : Nat), ((copyGates m Fs Q).map OGate.queryCount).sum = 0
  | [], _ => rfl
  | F :: Fs, Q => by
      simp only [copyGates, List.map_cons, List.sum_cons, copyGates_queries m Fs]
      split_ifs <;> rfl

/-- **Size of a composition:** `Σ size Fᵢ + k + size C`. -/
theorem compose_size (m : Nat) (Fs : List OCircuit) (C : OCircuit) :
    (compose m Fs C).size = (Fs.map OCircuit.size).sum + Fs.length + C.size := by
  simp only [compose, OCircuit.size, List.map_append, List.sum_append, blockGates_cost,
    copyGates_cost, sum_cost_map_mapIdx]

/-- **Queries of a composition:** the oracle gates of the parts, and no others. -/
theorem compose_queries (m : Nat) (Fs : List OCircuit) (C : OCircuit) :
    (compose m Fs C).queries = (Fs.map OCircuit.queries).sum + C.queries := by
  simp only [compose, OCircuit.queries, List.map_append, List.sum_append, blockGates_queries,
    copyGates_queries, sum_queryCount_map_mapIdx, Nat.add_zero]

/-! ## Section 4: Basic Gadgets -/

/-- The circuit that outputs input wire `i`. -/
def inC (i : Nat) : OCircuit := ⟨[], i⟩

/-- The constant circuit with value `b` on `m`-bit inputs. -/
def constC (m : Nat) (b : Bool) : OCircuit := ⟨[.const b], m⟩

/-- `liftC m D` runs `D` on the part of its input after the first `m` bits. -/
def liftC (m : Nat) (D : OCircuit) : OCircuit :=
  ⟨D.gates.map (OGate.mapIdx (sh 0 m)), sh 0 m D.out⟩

/-- Negation of wire `m` (the first wire after `m` inputs). -/
def notC (m : Nat) : OCircuit := ⟨[.not m], m + 1⟩

/-- Conjunction of wires `m` and `m + 1`. -/
def andC (m : Nat) : OCircuit := ⟨[.and m (m + 1)], m + 2⟩

/-- Multiplexer on `m + 2` wires: if input `t` is true output wire `m`, else wire `m + 1`. -/
def muxC (m t : Nat) : OCircuit :=
  ⟨[.not t, .and t m, .and (m + 2) (m + 1), .or (m + 3) (m + 4)], m + 5⟩

/-- Reading position `|l| + j` of `l ++ r` reads position `j` of `r`. -/
theorem rd_append_add (l r : List Bool) (j : Nat) : rd (l ++ r) (l.length + j) = rd r j := by
  simp [rd, List.getElem?_append_right]

/-- Reading an input-vector list at a coordinate. -/
@[simp] theorem rd_ofFn {n : Nat} (x : Fin n → Bool) (j : Fin n) : rd (List.ofFn x) j.val = x j := by
  simp [rd]

/-- The input circuit reads its wire. -/
@[simp] theorem inC_eval (A : Oracle) (x : List Bool) (i : Nat) : (inC i).eval A x = rd x i := by
  simp [inC, OCircuit.eval, outs]

/-- The input circuit has size `0`. -/
@[simp] theorem inC_size (i : Nat) : (inC i).size = 0 := rfl

/-- The input circuit makes no queries. -/
@[simp] theorem inC_queries (i : Nat) : (inC i).queries = 0 := rfl

/-- The constant circuit outputs its constant on `m`-bit inputs. -/
theorem constC_eval (A : Oracle) {x : List Bool} {m : Nat} (hx : x.length = m) (b : Bool) :
    (constC m b).eval A x = b := by
  subst hx
  simp [constC, OCircuit.eval, outs, OGate.eval]

/-- The constant circuit has size `1`. -/
@[simp] theorem constC_size (m : Nat) (b : Bool) : (constC m b).size = 1 := rfl

/-- The constant circuit makes no queries. -/
@[simp] theorem constC_queries (m : Nat) (b : Bool) : (constC m b).queries = 0 := rfl

/-- `liftC m D` on `x ++ y` with `|x| = m` computes `D y`, for every oracle. -/
theorem liftC_eval (A : Oracle) {x : List Bool} {m : Nat} (hx : x.length = m) (D : OCircuit)
    (y : List Bool) : (liftC m D).eval A (x ++ y) = D.eval A y := by
  have h := outs_mapIdx_sh A (x := []) (mid := x) rfl hx D.gates y
  simp only [List.nil_append, List.length_nil] at h
  unfold liftC OCircuit.eval
  simp only
  rw [h]
  simpa [List.append_assoc] using rd_sh (x := []) (mid := x) rfl hx (y ++ outs A D.gates y) D.out

/-- Lifting does not change size. -/
@[simp] theorem liftC_size (m : Nat) (D : OCircuit) : (liftC m D).size = D.size :=
  sum_cost_map_mapIdx _ _

/-- Lifting does not change the number of queries. -/
@[simp] theorem liftC_queries (m : Nat) (D : OCircuit) : (liftC m D).queries = D.queries :=
  sum_queryCount_map_mapIdx _ _

/-- The negation gadget negates the wire after the inputs. -/
theorem notC_eval (A : Oracle) {x : List Bool} {m : Nat} (hx : x.length = m) (b : Bool) :
    (notC m).eval A (x ++ [b]) = !b := by
  subst hx
  have h1 : rd (x ++ [b]) x.length = b := rd_append_cons x [] b
  simp only [notC, OCircuit.eval, outs, OGate.eval, h1, List.append_assoc, List.cons_append,
    List.nil_append]
  simpa using rd_append_add x [b, !b] 1

/-- The conjunction gadget takes the `and` of the two wires after the inputs. -/
theorem andC_eval (A : Oracle) {x : List Bool} {m : Nat} (hx : x.length = m) (a b : Bool) :
    (andC m).eval A (x ++ [a, b]) = (a && b) := by
  subst hx
  have h0 : rd (x ++ [a, b]) x.length = a := rd_append_cons x [b] a
  have h1 : rd (x ++ [a, b]) (x.length + 1) = b := by simpa using rd_append_add x [a, b] 1
  simp only [andC, OCircuit.eval, outs, OGate.eval, h0, h1, List.append_assoc, List.cons_append,
    List.nil_append]
  simpa using rd_append_add x [a, b, a && b] 2

/-- The multiplexer selects between the two wires after the inputs according to input `t`. -/
theorem muxC_eval (A : Oracle) {x : List Bool} {m t : Nat} (hx : x.length = m) (ht : t < m)
    (a c : Bool) : (muxC m t).eval A (x ++ [a, c]) = if rd x t then a else c := by
  subst hx
  have hrd : ∀ (r : List Bool), rd (x ++ r) t = rd x t := fun r => rd_append_of_lt r ht
  have hk : ∀ (r : List Bool) (j : Nat), rd (x ++ r) (x.length + j) = rd r j :=
    fun r j => rd_append_add x r j
  cases h : rd x t <;>
    simp [muxC, OCircuit.eval, outs, OGate.eval, List.append_assoc, hrd, hk, h]

/-- Size of the multiplexer. -/
@[simp] theorem muxC_size (m t : Nat) : (muxC m t).size = 4 := rfl

/-- The multiplexer makes no queries. -/
@[simp] theorem muxC_queries (m t : Nat) : (muxC m t).queries = 0 := rfl

/-- Substitution: on `m`-bit inputs `x`, compute `D [F₁ x, ..., F_k x]`. -/
def substC (m : Nat) (Fs : List OCircuit) (D : OCircuit) : OCircuit := compose m Fs (liftC m D)

/-- **Substitution law**, for every oracle. -/
theorem substC_eval (A : Oracle) {x : List Bool} {m : Nat} (hx : x.length = m)
    (Fs : List OCircuit) (D : OCircuit) :
    (substC m Fs D).eval A x = D.eval A (Fs.map (fun F => F.eval A x)) := by
  rw [substC, compose_eval A hx, liftC_eval A hx]

/-- Size of a substitution: `Σ size Fᵢ + k + size D`. -/
theorem substC_size (m : Nat) (Fs : List OCircuit) (D : OCircuit) :
    (substC m Fs D).size = (Fs.map OCircuit.size).sum + Fs.length + D.size := by
  rw [substC, compose_size, liftC_size]

/-- Queries of a substitution. -/
theorem substC_queries (m : Nat) (Fs : List OCircuit) (D : OCircuit) :
    (substC m Fs D).queries = (Fs.map OCircuit.queries).sum + D.queries := by
  rw [substC, compose_queries, liftC_queries]

/-- XOR of a circuit with a constant (a negation when `c = true`). -/
def xorConstC (m : Nat) (E : OCircuit) (c : Bool) : OCircuit :=
  if c then compose m [E] (notC m) else E

/-- The XOR-with-constant gadget computes `E x ⊕ c`. -/
theorem xorConstC_eval (A : Oracle) {x : List Bool} {m : Nat} (hx : x.length = m)
    (E : OCircuit) (c : Bool) : (xorConstC m E c).eval A x = xor (E.eval A x) c := by
  cases c
  · simp [xorConstC]
  · simp only [xorConstC, ↓reduceIte, compose_eval A hx, List.map_cons, List.map_nil,
      notC_eval A hx, Bool.xor_true]

/-- The XOR-with-constant gadget adds at most `2` to the size. -/
theorem xorConstC_size (m : Nat) (E : OCircuit) (c : Bool) : (xorConstC m E c).size ≤ E.size + 2 := by
  cases c
  · simp [xorConstC]
  · simp only [xorConstC, ↓reduceIte]
    rw [compose_size]
    simp [notC, OCircuit.size, OGate.cost]

/-- The XOR-with-constant gadget makes the same queries as `E`. -/
theorem xorConstC_queries (m : Nat) (E : OCircuit) (c : Bool) :
    (xorConstC m E c).queries = E.queries := by
  cases c
  · simp [xorConstC]
  · simp only [xorConstC, ↓reduceIte]
    rw [compose_queries]
    simp [notC, OCircuit.queries, OGate.queryCount]

/-! ## Section 5: Juntas -/

/-- `g` depends, on `m`-bit inputs, only on the positions listed in `idx`. -/
def DependsOn (m : Nat) (g : List Bool → Bool) (idx : List Nat) : Prop :=
  ∀ x y : List Bool, x.length = m → y.length = m → (∀ i ∈ idx, rd x i = rd y i) → g x = g y

/-- Shannon-expansion circuit for a function of the listed positions, splitting on the first
listed position and recursing on both restrictions. -/
def juntaC (m : Nat) : (List Bool → Bool) → List Nat → OCircuit
  | g, [] => constC m (g (List.replicate m false))
  | g, t :: ts =>
      compose m [juntaC m (fun x => g (x.set t true)) ts, juntaC m (fun x => g (x.set t false)) ts]
        (muxC m t)

/-- Reading a list after setting position `t < |x|`. -/
theorem rd_set {x : List Bool} {t : Nat} (ht : t < x.length) (b : Bool) (i : Nat) :
    rd (x.set t b) i = if i = t then b else rd x i := by
  by_cases h : i = t
  · subst h; simp [rd, ht]
  · simp [rd, Ne.symm h, h]

/-- **Junta law.** If `g` depends only on positions `idx` (all `< m`), then `juntaC m g idx`
computes `g` on every `m`-bit input, for every oracle. -/
theorem juntaC_eval (A : Oracle) {m : Nat} :
    ∀ (idx : List Nat) (g : List Bool → Bool), (∀ t ∈ idx, t < m) → DependsOn m g idx →
      ∀ x : List Bool, x.length = m → (juntaC m g idx).eval A x = g x
  | [], g, _, hg, x, hx => by
      rw [juntaC, constC_eval A hx]
      exact hg _ _ (by simp) hx (by simp)
  | t :: ts, g, hidx, hg, x, hx => by
      have ht : t < m := hidx t (by simp)
      have hts : ∀ u ∈ ts, u < m := fun u hu => hidx u (by simp [hu])
      have hsub : ∀ b : Bool, DependsOn m (fun x => g (x.set t b)) ts := by
        intro b x' y' hx' hy' hag
        apply hg _ _ (by simpa using hx') (by simpa using hy')
        intro i hi
        rw [rd_set (by omega) b i, rd_set (by omega) b i]
        split_ifs with hit
        · rfl
        · rcases List.mem_cons.mp hi with h | h
          · exact absurd h hit
          · exact hag i h
      rw [juntaC, compose_eval A hx]
      simp only [List.map_cons, List.map_nil]
      rw [muxC_eval A hx ht, juntaC_eval A ts _ hts (hsub true) x hx,
        juntaC_eval A ts _ hts (hsub false) x hx]
      have hself : ∀ b : Bool, rd x t = b → g (x.set t b) = g x := by
        intro b hb
        apply hg _ _ (by simp [hx]) hx
        intro i _
        rw [rd_set (by omega) b i]
        split_ifs with hit
        · rw [hit, hb]
        · rfl
      cases h : rd x t
      · exact hself false h
      · exact hself true h

/-- **Junta size bound:** `size (juntaC m g idx) + 6 ≤ 7 · 2^|idx|`. -/
theorem juntaC_size (m : Nat) :
    ∀ (idx : List Nat) (g : List Bool → Bool), (juntaC m g idx).size + 6 ≤ 7 * 2 ^ idx.length
  | [], g => by simp [juntaC]
  | t :: ts, g => by
      rw [juntaC, compose_size]
      have h1 := juntaC_size m ts (fun x => g (x.set t true))
      have h2 := juntaC_size m ts (fun x => g (x.set t false))
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
        List.length_nil, muxC_size, pow_succ]
      omega

/-- Junta circuits make no oracle queries. -/
theorem juntaC_queries (m : Nat) :
    ∀ (idx : List Nat) (g : List Bool → Bool), (juntaC m g idx).queries = 0
  | [], g => rfl
  | t :: ts, g => by
      rw [juntaC, compose_queries]
      simp [juntaC_queries m ts]

/-! ## Section 6: Fooling, Hardness, and the Relativized Next-Bit Predictor -/

/-- `G` fools every `A`-oracle circuit of size `≤ s` to within advantage `< 1 / invEps`. The
counting notions `DistinguishesWithInvAdv` and `distinguishGap` are those of the published
Nisan–Wigderson module, applied to `D.evalFin A`. -/
def FoolsOracleCircuits (A : Oracle) (d M : Nat) (G : (Fin d → Bool) → (Fin M → Bool))
    (s invEps : Nat) : Prop :=
  ∀ D : OCircuit, D.size ≤ s → ¬ DistinguishesWithInvAdv d M G (D.evalFin A) invEps

/-- `f` is `(s, invBias)`-average-case hard for `A`-oracle circuits: no `A`-oracle circuit of size
`≤ s` agrees with `f` on a `1/2 + 1/invBias` fraction of `{0,1}^ℓ`. -/
def AvgHardForOracle (A : Oracle) (ℓ s invBias : Nat) (f : (Fin ℓ → Bool) → Bool) : Prop :=
  ∀ C : OCircuit, C.size ≤ s →
    ¬ (invBias * 2 ^ ℓ + 2 * 2 ^ ℓ ≤ 2 * invBias * agreeCount ℓ (C.evalFin A) f)

/-- An oracle-free circuit computes the same function relative to every oracle. -/
theorem eval_oracle_indep_of_queries_zero {C : OCircuit} (hC : C.queries = 0) (A B : Oracle)
    (x : List Bool) : C.eval A x = C.eval B x := by
  have hg : ∀ g ∈ C.gates, g.queryCount = 0 := by
    intro g hg
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := OGate.queryCount) hg)
    unfold OCircuit.queries at hC
    omega
  have key : ∀ (gs : List OGate), (∀ g ∈ gs, g.queryCount = 0) → ∀ v,
      outs A gs v = outs B gs v := by
    intro gs
    induction gs with
    | nil => intro _ _; rfl
    | cons g gs ih =>
        intro h v
        have hgq : g.eval A v = g.eval B v := by
          have := h g (by simp)
          cases g <;> simp_all [OGate.eval, OGate.queryCount]
        simp only [outs, hgq, ih (fun g' hg' => h g' (by simp [hg']))]
  simp [OCircuit.eval, key C.gates hg x]

/-- Hardness for `A`-oracle circuits implies hardness for oracle-free circuits relative to any
oracle `B` (in particular for ordinary circuits, `B = emptyOracle`). -/
theorem avgHard_oracleFree (A B : Oracle) {ℓ s invBias : Nat} {f : (Fin ℓ → Bool) → Bool}
    (h : AvgHardForOracle A ℓ s invBias f) (C : OCircuit) (hC : C.queries = 0)
    (hs : C.size ≤ s) :
    ¬ (invBias * 2 ^ ℓ + 2 * 2 ^ ℓ ≤ 2 * invBias * agreeCount ℓ (C.evalFin B) f) := by
  have : @OCircuit.evalFin B C ℓ = @OCircuit.evalFin A C ℓ := by
    funext x; exact eval_oracle_indep_of_queries_zero hC B A _
  rw [this]; exact h C hs

/-- Generalized next-bit predictor circuit on `m`-bit inputs: input `j < i` of `D` is supplied by
the circuit `Fs j`, input `j ≥ i` is the constant `r₀ j`, and the answer is XORed with
`flip ⊕ ¬ r₀ i`. -/
def predGenC (m M : Nat) (Fs : Fin M → OCircuit) (D : OCircuit) (flip : Bool) (i : Fin M)
    (r₀ : Fin M → Bool) : OCircuit :=
  xorConstC m
    (substC m (List.ofFn (fun j : Fin M => if j.val < i.val then Fs j else constC m (r₀ j))) D)
    (xor flip (!(r₀ i)))

/-- `predGenC` computes the published `nextBitPred` of `D` on any prefix `pref` that the circuits
`Fs j` (`j < i`) reproduce, relative to every oracle. -/
theorem predGenC_eval (A : Oracle) {m M : Nat} (Fs : Fin M → OCircuit) (D : OCircuit) (flip : Bool)
    (i : Fin M) (r₀ : Fin M → Bool) {x : List Bool} (hx : x.length = m) (pref : Fin M → Bool)
    (hF : ∀ j : Fin M, j.val < i.val → (Fs j).eval A x = pref j) :
    (predGenC m M Fs D flip i r₀).eval A x = nextBitPred (D.evalFin A) flip i r₀ pref := by
  unfold predGenC
  rw [xorConstC_eval A hx, substC_eval A hx, List.map_ofFn]
  have hu : (List.ofFn ((fun F => F.eval A x) ∘
      (fun j : Fin M => if j.val < i.val then Fs j else constC m (r₀ j)))) =
      List.ofFn (fun j : Fin M => if j.val < i.val then pref j else r₀ j) := by
    congr 1
    funext j
    simp only [Function.comp_apply]
    split_ifs with hj
    · exact hF j hj
    · exact constC_eval A hx _
  rw [hu]
  unfold nextBitPred
  have key : ∀ a f r : Bool, xor a (xor f (!r)) = if xor a f then r else !r := by decide
  exact key _ _ _

/-- Size of the generalized predictor: if every used `Fs j` (`j < i`) has size `≤ c` with `c ≥ 1`,
at most `size D + M (c + 1) + 2`. -/
theorem predGenC_size {m M : Nat} (Fs : Fin M → OCircuit) (D : OCircuit) (flip : Bool) (i : Fin M)
    (r₀ : Fin M → Bool) {c : Nat} (hc : 1 ≤ c) (hF : ∀ j : Fin M, j.val < i.val → (Fs j).size ≤ c) :
    (predGenC m M Fs D flip i r₀).size ≤ D.size + M * (c + 1) + 2 := by
  unfold predGenC
  refine le_trans (xorConstC_size _ _ _) ?_
  rw [substC_size, List.length_ofFn]
  have hsum : ((List.ofFn (fun j : Fin M => if j.val < i.val then Fs j
      else constC m (r₀ j))).map OCircuit.size).sum ≤ M * c := by
    have := List.sum_le_length_nsmul ((List.ofFn (fun j : Fin M => if j.val < i.val then Fs j
      else constC m (r₀ j))).map OCircuit.size) c (by
        intro a ha
        obtain ⟨F, hF', rfl⟩ := List.mem_map.mp ha
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hF'
        split_ifs with hj
        · exact hF j hj
        · simpa using hc)
    simpa using this
  rw [Nat.mul_add]
  omega

/-- If the used circuits `Fs j` (`j < i`) make no queries, the generalized predictor makes exactly
the queries of `D`. -/
theorem predGenC_queries {m M : Nat} (Fs : Fin M → OCircuit) (D : OCircuit) (flip : Bool)
    (i : Fin M) (r₀ : Fin M → Bool) (hF : ∀ j : Fin M, j.val < i.val → (Fs j).queries = 0) :
    (predGenC m M Fs D flip i r₀).queries = D.queries := by
  unfold predGenC
  rw [xorConstC_queries, substC_queries]
  have : ((List.ofFn (fun j : Fin M => if j.val < i.val then Fs j
      else constC m (r₀ j))).map OCircuit.queries).sum = 0 := by
    apply List.sum_eq_zero
    intro a ha
    obtain ⟨F, hF', rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hF'
    split_ifs with hj
    · exact hF j hj
    · rfl
  omega

/-- The next-bit predictor circuit: feed `(pref_{<i}, r₀_{≥i})` to `D` and XOR the answer with
`flip ⊕ ¬ r₀ i`. -/
def predC (M : Nat) (D : OCircuit) (flip : Bool) (i : Fin M) (r₀ : Fin M → Bool) : OCircuit :=
  predGenC M M (fun j => inC j.val) D flip i r₀

/-- `predC` computes the published `nextBitPred` of `D`, relative to every oracle. -/
theorem predC_evalFin (A : Oracle) {M : Nat} (D : OCircuit) (flip : Bool) (i : Fin M)
    (r₀ pref : Fin M → Bool) :
    (predC M D flip i r₀).evalFin A pref = nextBitPred (D.evalFin A) flip i r₀ pref :=
  predGenC_eval A _ D flip i r₀ List.length_ofFn pref (fun j _ => by simp)

/-- Size of the predictor: at most `size D + 2M + 2`. -/
theorem predC_size {M : Nat} (D : OCircuit) (flip : Bool) (i : Fin M) (r₀ : Fin M → Bool) :
    (predC M D flip i r₀).size ≤ D.size + 2 * M + 2 := by
  have := predGenC_size (m := M) (fun j : Fin M => inC j.val) D flip i r₀ (c := 1) le_rfl
    (fun j _ => by simp)
  unfold predC
  omega

/-- The predictor makes exactly the oracle queries of `D`. -/
theorem predC_queries {M : Nat} (D : OCircuit) (flip : Bool) (i : Fin M) (r₀ : Fin M → Bool) :
    (predC M D flip i r₀).queries = D.queries :=
  predGenC_queries _ D flip i r₀ (fun _ _ => rfl)

/-- **Relativized Yao next-bit predictor.** For every oracle `A`, generator `G`, and `A`-oracle
circuit `D` on `M ≥ 1` inputs, there are an index `i` and an `A`-oracle circuit `P` with
`size P ≤ size D + 2M + 2`, the same oracle queries as `D`, reading only input bits `< i`, that
predicts bit `i` of `G z` from `G z` with advantage `distinguishGap / (M · 2^d · 2^M)` (that is,
`ε / M` for distinguishing advantage `ε`). -/
theorem relativized_yao_next_bit_predictor (A : Oracle) {d M : Nat} (hM : 1 ≤ M)
    (G : (Fin d → Bool) → (Fin M → Bool)) (D : OCircuit) :
    ∃ (i : Fin M) (P : OCircuit),
      P.size ≤ D.size + 2 * M + 2 ∧ P.queries = D.queries ∧
      (∀ pref pref' : Fin M → Bool, (∀ j : Fin M, j.val < i.val → pref j = pref' j) →
        P.evalFin A pref = P.evalFin A pref') ∧
      M * 2 ^ d * 2 ^ M + 2 * distinguishGap d M G (D.evalFin A) ≤
        2 * M * 2 ^ M * ((allFinVecs d).filter (fun z => P.evalFin A (G z) == G z i)).length := by
  obtain ⟨i, flip, r₀, h⟩ := distinguisher_to_nextBit_predictor hM G (D.evalFin A)
  refine ⟨i, predC M D flip i r₀, predC_size D flip i r₀, predC_queries D flip i r₀, ?_, ?_⟩
  · intro pref pref' hagree
    rw [predC_evalFin, predC_evalFin]
    unfold nextBitPred
    have : (fun j : Fin M => if j.val < i.val then pref j else r₀ j) =
        (fun j : Fin M => if j.val < i.val then pref' j else r₀ j) := by
      funext j
      split_ifs with hj
      · exact hagree j hj
      · rfl
    simp only [this]
  · simpa only [predC_evalFin] using h

/-! ## Section 7: A Prefix-Free Code for Circuits and the Circuit-Satisfiability Oracle -/

/-- Code of a gate: a 3-bit tag followed by unary-coded wire indices (and, for an oracle gate, its
unary-coded fan-in). Uses the published unary codec `PNP.OracleCircuit.unary`. -/
def encGate : OGate → List Bool
  | .const b => [false, false, b]
  | .not i => [false, true, false] ++ PNP.OracleCircuit.unary i
  | .and i j => [false, true, true] ++ PNP.OracleCircuit.unary i ++ PNP.OracleCircuit.unary j
  | .or i j => [true, false, false] ++ PNP.OracleCircuit.unary i ++ PNP.OracleCircuit.unary j
  | .query s => [true, false, true] ++ PNP.OracleCircuit.unary s.length ++ PNP.OracleCircuit.fields s

/-- Decoder for `encGate`, returning the gate and the unread suffix. -/
def decGate : List Bool → Option (OGate × List Bool)
  | false :: false :: b :: xs => some (.const b, xs)
  | false :: true :: false :: xs => (PNP.OracleCircuit.parseUnary xs).map fun p => (.not p.1, p.2)
  | false :: true :: true :: xs => do
      let (i, t) ← PNP.OracleCircuit.parseUnary xs
      let (j, r) ← PNP.OracleCircuit.parseUnary t
      pure (.and i j, r)
  | true :: false :: false :: xs => do
      let (i, t) ← PNP.OracleCircuit.parseUnary xs
      let (j, r) ← PNP.OracleCircuit.parseUnary t
      pure (.or i j, r)
  | true :: false :: true :: xs => do
      let (n, t) ← PNP.OracleCircuit.parseUnary xs
      let (s, r) ← PNP.OracleCircuit.parseFields n t
      pure (.query s, r)
  | _ => none

/-- Prefix-free round trip for gates. -/
@[simp] theorem decGate_enc (g : OGate) (rest : List Bool) :
    decGate (encGate g ++ rest) = some (g, rest) := by
  cases g <;> simp [encGate, decGate, List.append_assoc]

/-- Code of a gate list: the concatenated gate codes. -/
def encGates (gs : List OGate) : List Bool := gs.flatMap encGate

/-- Decode `n` consecutive gates. -/
def decGates : Nat → List Bool → Option (List OGate × List Bool)
  | 0, xs => some ([], xs)
  | n + 1, xs => do
      let (g, t) ← decGate xs
      let (gs, r) ← decGates n t
      pure (g :: gs, r)

/-- Prefix-free round trip for gate lists of known length. -/
@[simp] theorem decGates_enc (gs : List OGate) (rest : List Bool) :
    decGates gs.length (encGates gs ++ rest) = some (gs, rest) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
      simp only [encGates, List.flatMap_cons, List.length_cons, decGates, List.append_assoc,
        decGate_enc] at ih ⊢
      simp [ih]

/-- Code of a circuit: unary gate count, unary output index, then the gate codes. -/
def encCircuit (C : OCircuit) : List Bool :=
  PNP.OracleCircuit.unary C.gates.length ++ PNP.OracleCircuit.unary C.out ++ encGates C.gates

/-- Decoder for `encCircuit`, returning the circuit and the unread suffix. -/
def decCircuit (xs : List Bool) : Option (OCircuit × List Bool) := do
  let (n, t) ← PNP.OracleCircuit.parseUnary xs
  let (o, t) ← PNP.OracleCircuit.parseUnary t
  let (gs, r) ← decGates n t
  pure (⟨gs, o⟩, r)

/-- Prefix-free round trip for circuits. -/
@[simp] theorem decCircuit_enc (C : OCircuit) (rest : List Bool) :
    decCircuit (encCircuit C ++ rest) = some (C, rest) := by
  simp [encCircuit, decCircuit, List.append_assoc]

/-- The satisfiability query asking whether `V (r ++ y)` holds for some `y ∈ {0,1}^k`. -/
def satQuery (k : Nat) (V : OCircuit) (r : List Bool) : List Bool :=
  PNP.OracleCircuit.unary k ++ encCircuit V ++ r

/-- Parser for satisfiability queries. -/
def parseSatQuery (q : List Bool) : Option (Nat × OCircuit × List Bool) := do
  let (k, t) ← PNP.OracleCircuit.parseUnary q
  let (V, r) ← decCircuit t
  pure (k, V, r)

/-- Satisfiability queries are parsed back exactly. -/
@[simp] theorem parseSatQuery_satQuery (k : Nat) (V : OCircuit) (r : List Bool) :
    parseSatQuery (satQuery k V r) = some (k, V, r) := by
  simp [parseSatQuery, satQuery, List.append_assoc]

/-- **The circuit-satisfiability oracle relative to `B`.** It accepts `satQuery k V r` iff some
`y ∈ {0,1}^k` makes the `B`-oracle circuit `V` accept `r ++ y`, and rejects malformed queries. -/
def CSAT (B : Oracle) : Oracle := fun q =>
  match parseSatQuery q with
  | some (k, V, r) => decide (∃ y : Fin k → Bool, V.eval B (r ++ List.ofFn y) = true)
  | none => false

/-- The ordinary circuit-satisfiability oracle (inner circuits evaluated without an oracle). -/
abbrev circuitSAT : Oracle := CSAT emptyOracle

/-- `CSAT` answers satisfiability queries correctly. -/
@[simp] theorem CSAT_satQuery (B : Oracle) (k : Nat) (V : OCircuit) (r : List Bool) :
    CSAT B (satQuery k V r) = decide (∃ y : Fin k → Bool, V.eval B (r ++ List.ofFn y) = true) := by
  simp [CSAT]

/-- Hardwire the word `P` as constant gates after the `n` inputs, then ask one oracle query on
`P ++ x`. -/
def queryAfterC (n : Nat) (P : List Bool) : OCircuit :=
  ⟨P.map OGate.const ++ [OGate.query ((List.range P.length).map (n + ·) ++ List.range n)],
    n + P.length⟩

/-- Constant gates output their constants. -/
theorem outs_consts (A : Oracle) (P v : List Bool) : outs A (P.map OGate.const) v = P := by
  induction P generalizing v with
  | nil => rfl
  | cons b P ih => simp [outs, OGate.eval, ih]

/-- `queryAfterC n P` on an `n`-bit input `x` returns the oracle's answer on `P ++ x`. -/
theorem queryAfterC_eval (O : Oracle) {x : List Bool} {n : Nat} (hx : x.length = n)
    (P : List Bool) : (queryAfterC n P).eval O x = O (P ++ x) := by
  subst hx
  have h1 : (List.range P.length).map (fun t => rd (x ++ P) (x.length + t)) = P := by
    simp only [rd_append_add]; exact map_rd_range P
  have h2 : (List.range x.length).map (rd (x ++ P)) = x := by
    rw [List.map_congr_left (fun i hi => rd_append_of_lt P (List.mem_range.mp hi))]
    exact map_rd_range x
  unfold queryAfterC OCircuit.eval
  simp only
  rw [outs_append, outs_consts]
  simp only [outs, OGate.eval, List.map_append, List.map_map, Function.comp_def]
  rw [h1, h2, ← List.append_assoc, ← List.length_append]
  simpa using rd_append_cons (x ++ P) [] (O (P ++ x))

/-- Size of `queryAfterC`: `2|P| + n + 1`. -/
theorem queryAfterC_size (n : Nat) (P : List Bool) :
    (queryAfterC n P).size = 2 * P.length + n + 1 := by
  simp only [queryAfterC, OCircuit.size, List.map_append, List.map_map, List.sum_append,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have : (List.map (OGate.cost ∘ OGate.const) P).sum = P.length := by
    have : (OGate.cost ∘ OGate.const) = fun _ => 1 := rfl
    simp [this]
  simp [this, OGate.cost]
  omega

/-- `queryAfterC` makes exactly one oracle query. -/
theorem queryAfterC_queries (n : Nat) (P : List Bool) : (queryAfterC n P).queries = 1 := by
  simp only [queryAfterC, OCircuit.queries, List.map_append, List.map_map, List.sum_append,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have : (OGate.queryCount ∘ OGate.const) = fun _ => 0 := rfl
  simp [this, OGate.queryCount]

/-- The existential-verifier circuit on `n`-bit inputs `r`: one `CSAT` query asking whether some
`y ∈ {0,1}^k` makes `V` accept `pre ++ r ++ y`. -/
def existsC (n : Nat) (V : OCircuit) (k : Nat) (pre : List Bool) : OCircuit :=
  queryAfterC n (PNP.OracleCircuit.unary k ++ encCircuit V ++ pre)

/-- **Existential verifiers are one-query `CSAT`-oracle circuits.** For every oracle `B`, every
`B`-oracle verifier circuit `V`, hardwired prefix `pre`, and input `r`,
`existsC |r| V k pre` evaluates relative to `CSAT B` to `∃ y ∈ {0,1}^k, V (pre ++ r ++ y)`. -/
theorem existential_verifier_is_sat_oracle_circuit (B : Oracle) (V : OCircuit) (k : Nat)
    (pre r : List Bool) :
    (existsC r.length V k pre).eval (CSAT B) r =
      decide (∃ y : Fin k → Bool, V.eval B (pre ++ r ++ List.ofFn y) = true) := by
  rw [existsC, queryAfterC_eval (CSAT B) rfl]
  have : PNP.OracleCircuit.unary k ++ encCircuit V ++ pre ++ r = satQuery k V (pre ++ r) := by
    simp [satQuery, List.append_assoc]
  rw [this, CSAT_satQuery]

/-- **Size of the existential-verifier circuit:** exactly
`2 (k + 1 + |encCircuit V| + |pre|) + n + 1`, with one oracle query. -/
theorem existential_verifier_oracle_circuit_size (n : Nat) (V : OCircuit) (k : Nat)
    (pre : List Bool) :
    (existsC n V k pre).size = 2 * (k + 1 + (encCircuit V).length + pre.length) + n + 1 ∧
      (existsC n V k pre).queries = 1 := by
  refine ⟨?_, queryAfterC_queries _ _⟩
  rw [existsC, queryAfterC_size]
  simp only [List.length_append, PNP.OracleCircuit.unary_length]

/-! ## Section 8: Single-Valued Nondeterministic Circuits -/

/-- A single-valued nondeterministic circuit: guesses `y ∈ {0,1}^k`, a validity circuit, and a
value circuit, both reading `x ++ y`. -/
structure SVCircuit where
  -- Number of guess bits.
  k : Nat
  -- Validity circuit.
  valid : OCircuit
  -- Value circuit.
  value : OCircuit

/-- `S` computes `f` on `n`-bit inputs relative to `A`: every input has a valid guess, and every
valid guess yields the value `f x`. -/
def SVCircuit.Computes (A : Oracle) (S : SVCircuit) (n : Nat) (f : List Bool → Bool) : Prop :=
  ∀ x : List Bool, x.length = n →
    (∃ y : Fin S.k → Bool, S.valid.eval A (x ++ List.ofFn y) = true) ∧
    ∀ y : Fin S.k → Bool, S.valid.eval A (x ++ List.ofFn y) = true →
      S.value.eval A (x ++ List.ofFn y) = f x

/-- Size of a single-valued circuit. -/
def SVCircuit.size (S : SVCircuit) : Nat := S.valid.size + S.value.size

/-- The verifier `valid ∧ value` of a single-valued circuit, on `n + k` bits. -/
def svVerifier (n : Nat) (S : SVCircuit) : OCircuit :=
  compose (n + S.k) [S.valid, S.value] (andC (n + S.k))

/-- The verifier of a single-valued circuit computes `valid ∧ value`. -/
theorem svVerifier_eval (A : Oracle) (n : Nat) (S : SVCircuit) {x : List Bool} (hx : x.length = n)
    (y : Fin S.k → Bool) :
    (svVerifier n S).eval A (x ++ List.ofFn y) =
      (S.valid.eval A (x ++ List.ofFn y) && S.value.eval A (x ++ List.ofFn y)) := by
  have hl : (x ++ List.ofFn y).length = n + S.k := by simp [hx]
  rw [svVerifier, compose_eval A hl]
  simp only [List.map_cons, List.map_nil]
  exact andC_eval A hl _ _

/-- Size of the verifier of a single-valued circuit. -/
theorem svVerifier_size (n : Nat) (S : SVCircuit) : (svVerifier n S).size = S.size + 3 := by
  rw [svVerifier, compose_size]
  simp [SVCircuit.size, andC, OCircuit.size, OGate.cost]

/-- **Single-valued circuits become one-query `CSAT`-oracle circuits.** If `S` computes `f`
relative to `A`, then a circuit with exactly one `CSAT A` query computes `f`; its size is
`2 (k + 1 + |encCircuit (svVerifier n S)|) + n + 1`. -/
theorem sv_circuit_to_sat_oracle_circuit (A : Oracle) (S : SVCircuit) (n : Nat)
    (f : List Bool → Bool) (hS : S.Computes A n f) :
    ∃ E : OCircuit,
      E.size = 2 * (S.k + 1 + (encCircuit (svVerifier n S)).length) + n + 1 ∧ E.queries = 1 ∧
      ∀ x : List Bool, x.length = n → E.eval (CSAT A) x = f x := by
  refine ⟨existsC n (svVerifier n S) S.k [], ?_, ?_, ?_⟩
  · simpa using (existential_verifier_oracle_circuit_size n (svVerifier n S) S.k []).1
  · exact (existential_verifier_oracle_circuit_size n (svVerifier n S) S.k []).2
  · intro x hx
    obtain ⟨hex, hval⟩ := hS x hx
    have h := existential_verifier_is_sat_oracle_circuit A (svVerifier n S) S.k [] x
    rw [hx] at h
    rw [h]
    simp only [List.nil_append, svVerifier_eval A n S hx, Bool.and_eq_true]
    cases hf : f x
    · simp only [decide_eq_false_iff_not, not_exists, not_and]
      intro y hv hv'
      rw [hval y hv, hf] at hv'
      exact Bool.false_ne_true hv'
    · simp only [decide_eq_true_eq]
      obtain ⟨y, hy⟩ := hex
      exact ⟨y, hy, by rw [hval y hy, hf]⟩

/-- `N` is a nondeterministic circuit for the predicate `p` on `n`-bit inputs with `k` guess bits:
`p x` holds iff some guess `y` makes `N (x ++ y)` true. -/
def NCircuitFor (A : Oracle) (N : OCircuit) (n k : Nat) (p : List Bool → Prop) : Prop :=
  ∀ x : List Bool, x.length = n → (p x ↔ ∃ y : Fin k → Bool, N.eval A (x ++ List.ofFn y) = true)

/-- Run `N` on the first `w` bits of a longer input. -/
def prefixC (w : Nat) (N : OCircuit) : OCircuit :=
  substC (w + 1) (List.ofFn (fun j : Fin w => inC j.val)) N

/-- `prefixC w N` on `z ++ [b]` with `|z| = w` computes `N z`. -/
theorem prefixC_eval (A : Oracle) {w : Nat} (N : OCircuit) {z : List Bool} (hz : z.length = w)
    (b : Bool) : (prefixC w N).eval A (z ++ [b]) = N.eval A z := by
  have hl : (z ++ [b]).length = w + 1 := by simp [hz]
  rw [prefixC, substC_eval A hl, List.map_ofFn]
  congr 1
  apply List.ext_getElem (by simp [hz])
  intro i h₁ h₂
  simp only [List.getElem_ofFn, Function.comp_apply, inC_eval]
  rw [rd_append_of_lt _ (by omega)]
  simp [rd, List.getElem?_eq_getElem h₂]

/-- Size of `prefixC`. -/
theorem prefixC_size (w : Nat) (N : OCircuit) : (prefixC w N).size = w + N.size := by
  rw [prefixC, substC_size]
  have : (OCircuit.size ∘ fun j : Fin w => inC j.val) = fun _ => 0 := rfl
  simp [List.map_ofFn, this]

/-- Validity circuit of `svOfPair`: on `x ++ y ++ [b]`, run `N₁ (x ++ y)` if `b`, else `N₀ (x ++ y)`. -/
def svPairValid (n k : Nat) (N₁ N₀ : OCircuit) : OCircuit :=
  compose (n + k + 1) [prefixC (n + k) N₁, prefixC (n + k) N₀] (muxC (n + k + 1) (n + k))

/-- The single-valued circuit built from nondeterministic circuits `N₁` for `f` and `N₀` for `¬ f`:
guess `y` and a bit `b`; valid iff `N_b (x ++ y)`; value `b`. -/
def svOfPair (n k : Nat) (N₁ N₀ : OCircuit) : SVCircuit :=
  ⟨k + 1, svPairValid n k N₁ N₀, inC (n + k)⟩

/-- Splitting a `(k + 1)`-bit guess into its first `k` bits and its last bit. -/
theorem ofFn_succ_split {k : Nat} (y : Fin (k + 1) → Bool) :
    List.ofFn y = List.ofFn (fun i : Fin k => y i.castSucc) ++ [y (Fin.last k)] := by
  rw [List.ofFn_succ']; simp

/-- The validity circuit of `svOfPair` selects `N₁` or `N₀` by the last guess bit. -/
theorem svPairValid_eval (A : Oracle) {n k : Nat} (N₁ N₀ : OCircuit) {x : List Bool}
    (hx : x.length = n) (y : Fin (k + 1) → Bool) :
    (svPairValid n k N₁ N₀).eval A (x ++ List.ofFn y) =
      if y (Fin.last k) then N₁.eval A (x ++ List.ofFn (fun i : Fin k => y i.castSucc))
      else N₀.eval A (x ++ List.ofFn (fun i : Fin k => y i.castSucc)) := by
  have hz : (x ++ List.ofFn (fun i : Fin k => y i.castSucc)).length = n + k := by simp [hx]
  have hl : (x ++ List.ofFn y).length = n + k + 1 := by simp [hx, Nat.add_assoc]
  rw [svPairValid, compose_eval A hl]
  simp only [List.map_cons, List.map_nil]
  rw [muxC_eval A hl (by omega)]
  rw [ofFn_succ_split y, ← List.append_assoc, prefixC_eval A N₁ hz, prefixC_eval A N₀ hz]
  have : rd (x ++ List.ofFn (fun i : Fin k => y i.castSucc) ++ [y (Fin.last k)]) (n + k) =
      y (Fin.last k) := by
    rw [← hz]; exact rd_append_cons _ [] _
  rw [this]

/-- The value circuit of `svOfPair` returns the last guess bit. -/
theorem svPairValue_eval (A : Oracle) {n k : Nat} {x : List Bool} (hx : x.length = n)
    (y : Fin (k + 1) → Bool) : (inC (n + k)).eval A (x ++ List.ofFn y) = y (Fin.last k) := by
  have hz : (x ++ List.ofFn (fun i : Fin k => y i.castSucc)).length = n + k := by simp [hx]
  rw [inC_eval, ofFn_succ_split y, ← List.append_assoc, ← hz]
  exact rd_append_cons _ [] _

/-- **Nondeterministic plus co-nondeterministic circuits give a single-valued circuit.** If `N₁` is
a nondeterministic circuit for `f x = true` and `N₀` one for `f x = false` (same guess length
`k`), then `svOfPair n k N₁ N₀` computes `f`, with size `size N₁ + size N₀ + 2(n + k) + 6`. -/
theorem ncircuit_pair_to_sv (A : Oracle) {n k : Nat} {N₁ N₀ : OCircuit} {f : List Bool → Bool}
    (h₁ : NCircuitFor A N₁ n k (fun x => f x = true))
    (h₀ : NCircuitFor A N₀ n k (fun x => f x = false)) :
    (svOfPair n k N₁ N₀).Computes A n f ∧
      (svOfPair n k N₁ N₀).size = N₁.size + N₀.size + 2 * (n + k) + 6 := by
  refine ⟨fun x hx => ?_, ?_⟩
  · show (∃ y : Fin (k + 1) → Bool, (svPairValid n k N₁ N₀).eval A (x ++ List.ofFn y) = true) ∧
      ∀ y : Fin (k + 1) → Bool, (svPairValid n k N₁ N₀).eval A (x ++ List.ofFn y) = true →
        (inC (n + k)).eval A (x ++ List.ofFn y) = f x
    refine ⟨?_, ?_⟩
    · cases hf : f x
      · obtain ⟨y, hy⟩ := (h₀ x hx).mp hf
        refine ⟨Fin.snoc y false, ?_⟩
        rw [svPairValid_eval A N₁ N₀ hx]
        simpa [Fin.snoc_castSucc, Fin.snoc_last] using hy
      · obtain ⟨y, hy⟩ := (h₁ x hx).mp hf
        refine ⟨Fin.snoc y true, ?_⟩
        rw [svPairValid_eval A N₁ N₀ hx]
        simpa [Fin.snoc_castSucc, Fin.snoc_last] using hy
    · intro y hy
      rw [svPairValue_eval A hx]
      rw [svPairValid_eval A N₁ N₀ hx] at hy
      cases hb : y (Fin.last k)
      · rw [hb] at hy
        simp only [Bool.false_eq_true, ↓reduceIte] at hy
        exact ((h₀ x hx).mpr ⟨_, hy⟩).symm
      · rw [hb] at hy
        simp only [↓reduceIte] at hy
        exact ((h₁ x hx).mpr ⟨_, hy⟩).symm
  · simp only [svOfPair, svPairValid, SVCircuit.size, compose_size, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, prefixC_size, muxC_size, inC_size, List.length_cons,
      List.length_nil]
    omega

end PNP.KvMOracleCircuitHardnessCore
