/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import PNP.Valiant76BenesSwitchNetworkCore
import PNP.Valiant76EdgeUniversalGraphCore
import PNP.Valiant76UniversalCircuitTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Universal Boolean Circuits Atlas (Valiant 1976)

This atlas integrates Leslie G. Valiant's STOC 1976 universal circuit construction
(*"Universal circuits (Preliminary Report)"*, STOC '76, pp. 196-203,
`doi:10.1145/800113.803649`; with Beneš 1964 permutation networks and Wegener 1987, Ch. 6)
with five core modules of the repository:

1. **Finite-State Acceptance (`PNP.FiniteAutomata`):** Any programmed instance of
   `universalCircuit n k` compiles into a finite-word DFA (`PNP.FiniteAutomata.compile`)
   deciding its exact Boolean truth table, paired with `list_language_regular` and
   `diagonal_language_regular`.
2. **Primitive-Recursive Proof Predicates (`PNP.ComputablePeanoProof`):** Unites Valiant's
   finite Boolean universal simulation and matching `Ω(s log s)` lower bound with
   `primrecRel_proof_peano` and `primrecPred_badCode`.
3. **Alternating Circuit-Value Evaluation (`PNP.CKSAPTimeEqPSPACETheorem`):** Directly compiles
   every `{const, id, NOT, AND, OR}` `BoolCircuit` (in particular every programmed
   `universalCircuit n k`) into `List PNP.CKSAPTimeEqPSPACETheorem.Gate`, proving
   `WellFormed`, exact semantic equivalence `cval = evalWire`, alternating Turing machine
   evaluation via `cvpATM_eval`, and logarithmic alternating space `cvp_space_bound`, paired
   with `aptime_pspace_simulations`.
4. **Recursive Decomposition & Self-Reducible QBF (`PNP.SelfReduciblePSPACE`):** Pairs Beneš
   rearrangeability, Valiant's 2-way EUG recursion, and universal circuit simulation with
   `passesQBFLocalTests_iff_correct` and `qbfWord_primrec`.
5. **Grand Barrier Synthesis (`PNP.GrandBarrierSynthesis`):** Unconditional atlas joining all
   three Valiant 1976 flagship theorems with the choice-free active-variable SAT equivalence
   and non-uniform `P/poly` lower bound, plus a consistency-conditional bridge under
   `[Entailment.Consistent Peano]` with `four_barrier_and_escape_route_synthesis`.

## Prior Art & Scope Notes

- **Prior literature and related formalizations:** Universal Boolean circuits of size
  `O(s log s)` originate in Valiant (STOC 1976), building on Beneš (1964) / Waksman (1968)
  rearrangeable permutation networks and König's bipartite edge-coloring theorem. Subsequent
  work sharpened the leading constant from Valiant's 2-way and 4-way EUGs (`~19 s log s`) to
  asymptotically optimal constants `~4.5 s log s` (Liu-Cao-Xiong-Yang-Yu, EUROCRYPT 2021)
  and practical MPC/garbled-circuit universal circuit compilers (Kiss-Schneider 2016;
  Günther-Kiss-Schneider 2017; Alhassan et al. 2020). Formal verifications of Beneš networks
  and switching circuits also exist across proof assistants (e.g., ACL2 / Coq / HOL hardware
  verification literature).
- **Exact scope of this formalization:**
  - *Beneš network & König's `Δ = 2` theorem (`Valiant76BenesSwitchNetworkCore`):* Proved for
    all `k : Nat` (`N = 2 ^ k`), with 100% computable `konigColor2` and `benesRoute`, exact
    stage count `2 * k - 1` and switch count `(2 * k - 1) * 2 ^ (k - 1)`, plus explicit
    `4`-gate `B₂` (`{XOR, AND}`) and `7`-gate `{NOT, AND, OR}` switch gadgets.
  - *2-way Edge-Universal Graph (`Valiant76EdgeUniversalGraphCore`):* Proves linear-overhead
    fan-out reduction (`≤ 3 * C.size`), `DAG22` splitting into two `DAG11`s, exact vertex
    count `(10 * k - 9) * 2 ^ k ≤ 10 * k * 2 ^ k` for `valiantEUG k`, and internal-vertex-
    disjoint + wire-disjoint (and simple-edge-disjoint for `2 ≤ k` or simple graphs)
    embeddings of every `DAG22 (2 ^ k)`.
  - *Universal Circuit & Lower Bound (`Valiant76UniversalCircuitTheorem`):* Constructs a single
    fixed `{const, id, NOT, AND, OR}` circuit `universalCircuit n k` of size `≤ 120 * k * 2 ^ k`
    (packaged as `universalCircuitFor n s` with explicit constant
    `≤ 3840 * (s + n) * Nat.log2 (s + n + 2) + 240`; note that Valiant's 4-way EUG optimization
    and constant-factor sharpening down to `~4.5 s log s` are not mechanized here). Proves
    the matching information-theoretic `Ω(s log s)` program-length and gate-count lower bound
    (`universal_circuit_size_lower_bound`) via elementary factorial counting without Stirling
    approximations.
  - *What is not claimed:* This module formalizes Valiant's 1976 universal circuit theorem and
    structural bridges; it does not claim improved constant factors over Valiant (1976) or
    Liu et al. (2021), nor any separation of `P` from `NP`.
-/

namespace PNP.UniversalCircuitsValiant76Atlas

open PNP.Valiant76BenesSwitchNetworkCore
open PNP.Valiant76EdgeUniversalGraphCore
open PNP.Valiant76UniversalCircuitTheorem

/-! ## Bridge 1: `PNP.FiniteAutomata` — Regular Acceptance of Programmed Universal Circuits -/

/-- Encodes an `n`-bit input function `x : Fin n → Bool` as its length-`n` Boolean word. -/
def wordOfFun (n : Nat) (x : Fin n → Bool) : List Bool :=
  (List.finRange n).map x

private theorem wordOfFun_injective (n : Nat) : Function.Injective (wordOfFun n) := by
  intro x y h
  funext i
  have hget := congrArg (fun l : List Bool => l[i.val]?) h
  simp [wordOfFun, i.isLt] at hget
  exact hget

/-- Finite list of all length-`n` Boolean words accepted by `universalCircuit n k` under program
`prog`. -/
def ucAcceptedWords (n k : Nat) (prog : Fin (ucProgBits k) → Bool) : List (List Bool) :=
  ((List.finRange (2 ^ n)).filter fun p =>
      (universalCircuit n k).evalFast (combineInputs (finToBits n p) prog)).map
    (fun p => wordOfFun n (finToBits n p))

/-- Membership in `ucAcceptedWords n k prog` is equivalent to acceptance by `universalCircuit n k`. -/
theorem uc_eval_iff_mem_acceptedWords (n k : Nat) (prog : Fin (ucProgBits k) → Bool)
    (x : Fin n → Bool) :
    (universalCircuit n k).eval (combineInputs x prog) = true ↔
      wordOfFun n x ∈ ucAcceptedWords n k prog := by
  simp only [ucAcceptedWords, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
  constructor
  · intro hev
    refine ⟨bitsToFin n x, ?_, ?_⟩
    · rw [finToBits_bitsToFin, BoolCircuit.evalFast_eq_eval]
      exact hev
    · rw [finToBits_bitsToFin]
  · rintro ⟨p, hp, hword⟩
    have hx : finToBits n p = x := wordOfFun_injective n hword
    rw [← hx, ← BoolCircuit.evalFast_eq_eval]
    exact hp

/-- **Bridge 1 (`PNP.FiniteAutomata`):** Every programmed Valiant universal circuit compiles into
a finite-state automaton via `PNP.FiniteAutomata.compile` whose acceptance predicate and
`decideWord` evaluator match `universalCircuit.eval` exactly, yielding regularity of the
fixed-width universal circuit language alongside `diagonal_language_regular`. -/
theorem valiant76_finite_automata_bridge (n k : Nat) (prog : Fin (ucProgBits k) → Bool) :
    (∀ x : Fin n → Bool,
      wordOfFun n x ∈ (PNP.FiniteAutomata.compile (ucAcceptedWords n k prog)).accepts ↔
        (universalCircuit n k).eval (combineInputs x prog) = true) ∧
    (∀ x : Fin n → Bool,
      PNP.FiniteAutomata.decideWord (ucAcceptedWords n k prog) (wordOfFun n x) =
        (universalCircuit n k).eval (combineInputs x prog)) ∧
    Language.IsRegular ({w | w ∈ ucAcceptedWords n k prog} : Language Bool) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      Language.IsRegular ({w | PNP.FiniteDiagonal.language run p w = true} : Language Bool)) := by
  refine ⟨fun x => ?_, fun x => ?_, PNP.FiniteAutomata.list_language_regular _,
    PNP.FiniteAutomata.diagonal_language_regular⟩
  · rw [PNP.FiniteAutomata.compile_accepts, ← uc_eval_iff_mem_acceptedWords]
  · apply Bool.eq_iff_iff.2
    rw [PNP.FiniteAutomata.decideWord_iff, ← uc_eval_iff_mem_acceptedWords]

/-! ## Bridge 2: `PNP.ComputablePeanoProof` — Universal Simulation and Primitive-Recursive Proof Checking -/

/-- **Bridge 2 (`PNP.ComputablePeanoProof`):** Pairs Valiant's finite Boolean universal circuit
simulation (`O((s + n) log(s + n))` upper bound and matching `Ω(s log s)` lower bound) with the
primitive-recursive Peano proof relation `primrecRel_proof_peano` and obstruction predicate
`primrecPred_badCode`. -/
theorem valiant76_peano_proof_bridge :
    (∀ n s : Nat,
      (universalCircuitFor n s).size ≤ 3840 * (s + n) * Nat.log2 (s + n + 2) + 240 ∧
      ∀ C : BoolCircuit n, C.size ≤ s →
        ∃ prog : Fin (ucProgBits (Nat.log2 (n + 3 * s) + 1)) → Bool,
          ∀ x : Fin n → Bool,
            (universalCircuitFor n s).eval (combineInputs x prog) = C.eval x) ∧
    (∀ {k P : Nat}, 1 ≤ k → ∀ U : BoolCircuit (2 * k + P),
      (∀ C : BoolCircuit (2 * k), C.size ≤ 8 * 2 ^ k →
        ∃ p : Fin P → Bool, ∀ x : Fin (2 * k) → Bool,
          U.eval (combineInputs x p) = C.eval x) →
      (k - 1) * 2 ^ (k - 1) ≤ P ∧ (k - 1) * 2 ^ (k - 1) ≤ 2 * U.size + 1) ∧
    PrimrecRel (FFL.FirstOrder.Arithmetic.Bootstrapping.Proof
      (V := Nat) FFL.FirstOrder.Arithmetic.Peano) ∧
    PrimrecPred PNP.FiniteObstruction.badCode :=
  ⟨fun n s => ⟨valiant76_universal_circuit_size_bound n s,
      valiant76_universal_circuit_for_simulates n s⟩,
    fun hk U huniv => universal_circuit_size_lower_bound hk U huniv,
    PNP.ComputablePeanoProof.primrecRel_proof_peano,
    PNP.ComputablePeanoProof.primrecPred_badCode⟩

/-! ## Bridge 3: `PNP.CKSAPTimeEqPSPACETheorem` — Direct Compiler to `CKS.Gate` and `cvpATM` Evaluation -/

/-- Translates a single `{const, id, NOT, AND, OR}` `GateSpec` into `PNP.CKSAPTimeEqPSPACETheorem.Gate`
(implementing `.id a` as `.or a a`). -/
def gateSpecToCKS : GateSpec → PNP.CKSAPTimeEqPSPACETheorem.Gate
  | .const b => .input b
  | .id a => .or a a
  | .not a => .not a
  | .bin op l r => if op == BinOp.and then .and l r else .or l r

/-- Compiles any `BoolCircuit m` instantiated at input vector `inp : Fin m → Bool` into a
`List PNP.CKSAPTimeEqPSPACETheorem.Gate` of length `m + C.gates.length`. -/
def boolCircuitToCKS {m : Nat} (C : BoolCircuit m) (inp : Fin m → Bool) :
    List PNP.CKSAPTimeEqPSPACETheorem.Gate :=
  (List.finRange m).map (fun i => .input (inp i)) ++ C.gates.map gateSpecToCKS

/-- Length of `boolCircuitToCKS C inp` is exactly `m + C.gates.length`. -/
theorem boolCircuitToCKS_length {m : Nat} (C : BoolCircuit m) (inp : Fin m → Bool) :
    (boolCircuitToCKS C inp).length = m + C.gates.length := by
  simp [boolCircuitToCKS]

/-- Compilation preserves `CKS.WellFormed` for every `BoolCircuit m`. -/
theorem boolCircuitToCKS_wf {m : Nat} (C : BoolCircuit m) (inp : Fin m → Bool) :
    PNP.CKSAPTimeEqPSPACETheorem.WellFormed (boolCircuitToCKS C inp) := by
  set gs := boolCircuitToCKS C inp
  intro g hg
  have hlen : gs.length = m + C.gates.length := boolCircuitToCKS_length C inp
  by_cases hlt : g < m
  · have hget : gs[g]'hg = .input (inp ⟨g, hlt⟩) := by
      simp only [gs, boolCircuitToCKS]
      rw [List.getElem_append_left (by simp [hlt])]
      simp
    rw [hget]
    trivial
  · have hj : g - m < C.gates.length := by omega
    have hget : gs[g]'hg = gateSpecToCKS (C.gates[g - m]'hj) := by
      simp only [gs, boolCircuitToCKS]
      rw [List.getElem_append_right (by simp; omega)]
      simp
    rw [hget]
    have hwf := C.wf (g - m) hj
    have hgm : m + (g - m) = g := by omega
    rw [hgm] at hwf
    cases hspec : C.gates[g - m]'hj with
    | const b => simp [gateSpecToCKS]
    | id a =>
      rw [hspec] at hwf
      dsimp [GateWF] at hwf
      simp [gateSpecToCKS, hwf]
    | not a =>
      rw [hspec] at hwf
      dsimp [GateWF] at hwf
      simp [gateSpecToCKS, hwf]
    | bin op l r =>
      rw [hspec] at hwf
      dsimp [GateWF] at hwf
      by_cases hop : (op == BinOp.and) = true <;> simp [gateSpecToCKS, hop, hwf]

/-- Exact semantic equivalence between `PNP.CKSAPTimeEqPSPACETheorem.cval` on `boolCircuitToCKS C inp`
and `evalWire` for every `{const, id, NOT, AND, OR}` circuit `C` (`AllAON C.gates`). -/
theorem cval_boolCircuitToCKS {m : Nat} (C : BoolCircuit m) (haon : AllAON C.gates)
    (inp : Fin m → Bool) :
    ∀ w < m + C.gates.length,
      PNP.CKSAPTimeEqPSPACETheorem.cval (boolCircuitToCKS C inp) w =
        evalWire m C.gates inp w := by
  set gs := boolCircuitToCKS C inp
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro hw
    by_cases hlt : w < m
    · rw [evalWire_input m C.gates inp w hlt]
      have hget : gs[w]? = some (.input (inp ⟨w, hlt⟩)) := by
        simp only [gs, boolCircuitToCKS]
        rw [List.getElem?_append_left (by simp [hlt])]
        simp [hlt]
      rw [PNP.CKSAPTimeEqPSPACETheorem.cval, hget]
    · have hj : w - m < C.gates.length := by omega
      have hwm : w = m + (w - m) := by omega
      have hget : gs[w]? = some (gateSpecToCKS (C.gates[w - m]'hj)) := by
        simp only [gs, boolCircuitToCKS]
        rw [List.getElem?_append_right (by simp; omega)]
        simp [hj]
      have hwf := C.wf (w - m) hj
      rw [← hwm] at hwf
      have hspec_aon : (C.gates[w - m]'hj).IsAON := haon _ (List.getElem_mem hj)
      cases hg : C.gates[w - m]'hj with
      | const b =>
        have hq : C.gates[w - m]? = some (.const b) := by rw [List.getElem?_eq_getElem hj, hg]
        rw [hwm, evalWire_const hq, ← hwm]
        rw [PNP.CKSAPTimeEqPSPACETheorem.cval, hget, hg]
        rfl
      | id a =>
        rw [hg] at hwf
        dsimp [GateWF] at hwf
        have hq : C.gates[w - m]? = some (.id a) := by rw [List.getElem?_eq_getElem hj, hg]
        rw [hwm, evalWire_id hq (by omega), ← hwm]
        rw [PNP.CKSAPTimeEqPSPACETheorem.cval, hget, hg]
        simp only [gateSpecToCKS, hwf, ↓reduceDIte]
        rw [ih a hwf (by omega)]
        cases evalWire m C.gates inp a <;> rfl
      | not a =>
        rw [hg] at hwf
        dsimp [GateWF] at hwf
        have hq : C.gates[w - m]? = some (.not a) := by rw [List.getElem?_eq_getElem hj, hg]
        rw [hwm, evalWire_not hq (by omega), ← hwm]
        rw [PNP.CKSAPTimeEqPSPACETheorem.cval, hget, hg]
        simp only [gateSpecToCKS, hwf, ↓reduceDIte]
        rw [ih a hwf (by omega)]
      | bin op l r =>
        rw [hg] at hwf hspec_aon
        dsimp [GateWF] at hwf
        dsimp [GateSpec.IsAON] at hspec_aon
        have hq : C.gates[w - m]? = some (.bin op l r) := by rw [List.getElem?_eq_getElem hj, hg]
        rw [hwm, evalWire_bin hq (by omega) (by omega), ← hwm]
        rw [PNP.CKSAPTimeEqPSPACETheorem.cval, hget, hg]
        rcases hspec_aon with rfl | rfl
        · simp only [gateSpecToCKS, beq_self_eq_true, ↓reduceIte, hwf.1, hwf.2, ↓reduceDIte]
          rw [ih l hwf.1 (by omega), ih r hwf.2 (by omega)]
          cases evalWire m C.gates inp l <;> cases evalWire m C.gates inp r <;> rfl
        · have hne : (BinOp.or == BinOp.and) = false := by decide
          simp only [gateSpecToCKS, hne, Bool.false_eq_true, ↓reduceIte, hwf.1, hwf.2, ↓reduceDIte]
          rw [ih l hwf.1 (by omega), ih r hwf.2 (by omega)]
          cases evalWire m C.gates inp l <;> cases evalWire m C.gates inp r <;> rfl

/-- **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):** Every arbitrary `BoolCircuit n` with
`n + 3 * C.size ≤ 2 ^ k` compiles via `universalCircuit n k` and `boolCircuitToCKS` into a
well-formed `CKS.Gate` circuit whose Chandra-Kozen-Stockmeyer alternating machine `cvpATM`
computes `C.eval x` exactly in logarithmic alternating space `Nat.size (universalCircuit n k).out + 1`,
paired with `aptime_pspace_simulations`. -/
theorem valiant76_cks_cvp_bridge {n k : Nat} (C : BoolCircuit n)
    (hcap : n + 3 * C.size ≤ 2 ^ k) (x : Fin n → Bool) :
    let U := universalCircuit n k
    let gs := boolCircuitToCKS U (combineInputs x (compileProgram k C hcap))
    PNP.CKSAPTimeEqPSPACETheorem.WellFormed gs ∧
    (∀ t, U.out + 1 ≤ t → ∀ b : Bool,
      (PNP.CKSAPTimeEqPSPACETheorem.cvpATM gs).eval t (U.out, b) = (C.eval x == b)) ∧
    (PNP.CKSAPTimeEqPSPACETheorem.cvpATM gs).SpaceBound
      (fun c => Nat.size c.1 + 1) (Nat.size U.out + 1) (U.out, C.eval x) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L →
      PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
      PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun w => !L w)) := by
  dsimp only
  set U := universalCircuit n k
  set inp := combineInputs x (compileProgram k C hcap)
  set gs := boolCircuitToCKS U inp
  have hwf : PNP.CKSAPTimeEqPSPACETheorem.WellFormed gs := boolCircuitToCKS_wf U inp
  have hout_lt : U.out < gs.length := by
    rw [boolCircuitToCKS_length]
    exact U.out_lt
  have hcval : PNP.CKSAPTimeEqPSPACETheorem.cval gs U.out = C.eval x := by
    rw [cval_boolCircuitToCKS U (universalCircuit_allAON n k) inp U.out U.out_lt]
    exact eval_universalCircuit_compileProgram C hcap x
  refine ⟨hwf, fun t ht b => ?_, PNP.CKSAPTimeEqPSPACETheorem.cvp_space_bound gs hwf U.out (C.eval x),
    PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.1,
    PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.2⟩
  rw [PNP.CKSAPTimeEqPSPACETheorem.cvpATM_eval gs hwf U.out hout_lt t ht b, hcval]

/-! ## Bridge 4: `PNP.SelfReduciblePSPACE` — Recursive Decomposition & Local QBF Self-Reduction -/

/-- **Bridge 4 (`PNP.SelfReduciblePSPACE`):** Pairs Valiant's recursive divide-and-conquer
structures (Beneš rearrangeable switching networks, 2-way edge-universal graphs, and `O(s log s)`
universal circuits) with the downward self-reducible QBF local-test characterization
`passesQBFLocalTests_iff_correct` and primitive-recursive encoding `qbfWord_primrec`. -/
theorem valiant76_self_reducible_qbf_bridge :
    (∀ (k : Nat) (π : Equiv.Perm (Fin (2 ^ k))),
      ∃ cfg : BenesCfg k, ∀ v i, evalBenes k cfg v i = v (π⁻¹ i)) ∧
    (∀ (k : Nat), 1 ≤ k →
      Fintype.card (U2Vert k) ≤ 10 * k * 2 ^ k ∧
      ∀ G : DAG22 (2 ^ k), Nonempty (EmbedsDAG22 k G)) ∧
    (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
      (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
        (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
    Primrec PNP.SelfReduciblePSPACE.qbfWord :=
  ⟨fun k π => ⟨benesRoute k π, fun v i => congrFun ((benes_rearrangeable k π).1 v) i⟩,
   fun k hk => ⟨valiantEUG_size_le k hk, fun G => ⟨valiantEUG_embeds_every_dag22 k G⟩⟩,
   PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
   PNP.SelfReduciblePSPACE.qbfWord_primrec⟩

/-! ## Bridge 5: `PNP.GrandBarrierSynthesis` — Unconditional & Consistency-Conditional Grand Atlas -/

/-- **Bridge 5a (`PNP.GrandBarrierSynthesis` — Unconditional Grand Atlas):**
Unites all three Valiant (1976) flagship theorems (Beneš rearrangeability, `O(s log s)`
universal circuits in `{const, id, NOT, AND, OR}` via 2-way EUGs, and the matching `Ω(s log s)`
lower bound) with the choice-free unconditional active-variable SAT equivalence and non-uniform
`¬InPPoly diagonalHardLang` separation from `GrandBarrierSynthesis`. -/
theorem valiant76_grand_barrier_atlas :
    -- (1) Flagship Theorem 1: Beneš rearrangeability & exact switch count
    ((∀ (k : Nat), 1 ≤ k → benesStageCount k = 2 * k - 1 ∧
        benesSwitchCount k = (2 * k - 1) * 2 ^ (k - 1)) ∧
      ∀ (k : Nat) (π : Equiv.Perm (Fin (2 ^ k))),
        ∃ cfg : BenesCfg k, ∀ v i, evalBenes k cfg v i = v (π⁻¹ i)) ∧
    -- (2) Valiant 2-way EUG: size bound & universal embedding of every `DAG22 (2^k)`
    (∀ (k : Nat), 1 ≤ k →
      Fintype.card (U2Vert k) = (10 * k - 9) * 2 ^ k ∧
      Fintype.card (U2Vert k) ≤ 10 * k * 2 ^ k ∧
      ∀ G : DAG22 (2 ^ k), Nonempty (EmbedsDAG22 k G)) ∧
    -- (3) Flagship Theorem 2: `O((s + n) log(s + n))` `{const, id, NOT, AND, OR}` universal circuits
    (∀ n s : Nat,
      AllAON (universalCircuitFor n s).gates ∧
      (universalCircuitFor n s).size ≤ 3840 * (s + n) * Nat.log2 (s + n + 2) + 240 ∧
      ∀ C : BoolCircuit n, C.size ≤ s →
        ∃ prog : Fin (ucProgBits (Nat.log2 (n + 3 * s) + 1)) → Bool,
          ∀ x : Fin n → Bool,
            (universalCircuitFor n s).eval (combineInputs x prog) = C.eval x) ∧
    -- (4) Flagship Theorem 3: matching `Ω(s log s)` program-length & gate-count lower bound
    (∀ {k P : Nat}, 1 ≤ k → ∀ U : BoolCircuit (2 * k + P),
      (∀ C : BoolCircuit (2 * k), C.size ≤ 8 * 2 ^ k →
        ∃ p : Fin P → Bool, ∀ x : Fin (2 * k) → Bool,
          U.eval (combineInputs x p) = C.eval x) →
      (k - 1) * 2 ^ (k - 1) ≤ P ∧ (k - 1) * 2 ^ (k - 1) ≤ 2 * U.size + 1) ∧
    -- (5) Unconditional choice-free SAT equivalence & constructive non-uniform `¬InPPoly` lower bound
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) := by
  have hunc := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  refine ⟨⟨fun k hk => ⟨benesStageCount_eq k hk, benesSwitchCount_eq k hk⟩,
      fun k π => ⟨benesRoute k π, fun v i => congrFun ((benes_rearrangeable k π).1 v) i⟩⟩,
    fun k hk => ⟨card_u2Vert k hk, valiantEUG_size_le k hk,
      fun G => ⟨valiantEUG_embeds_every_dag22 k G⟩⟩,
    fun n s => ⟨universalCircuit_allAON n _, valiant76_universal_circuit_size_bound n s,
      valiant76_universal_circuit_for_simulates n s⟩,
    fun hk U huniv => universal_circuit_size_lower_bound hk U huniv,
    ⟨hunc.1, hunc.2.1⟩⟩

/-- **Bridge 5b (`PNP.GrandBarrierSynthesis` — Consistency-Conditional Four-Barrier Bridge):**
Under `[Entailment.Consistent Peano]`, pairs Valiant's universal circuit upper/lower bounds
with the relativization / white-box non-extensionality synthesis from
`four_barrier_and_escape_route_synthesis`. -/
theorem valiant76_grand_barrier_consistency_bridge
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ n s : Nat,
      (universalCircuitFor n s).size ≤ 3840 * (s + n) * Nat.log2 (s + n + 2) + 240 ∧
      ∀ C : BoolCircuit n, C.size ≤ s →
        ∃ prog : Fin (ucProgBits (Nat.log2 (n + 3 * s) + 1)) → Bool,
          ∀ x : Fin n → Bool,
            (universalCircuitFor n s).eval (combineInputs x prog) = C.eval x) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬PNP.OracleCounterexample.RelativizedQ1 ∧
      ¬PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬PNP.OracleCounterexample.RelativizedQ3 ∧
      ¬PNP.OracleCounterexample.RelativizedQ4) := by
  have hsyn := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨fun n s => ⟨valiant76_universal_circuit_size_bound n s,
      valiant76_universal_circuit_for_simulates n s⟩,
    ⟨hsyn.1.1.1, hsyn.1.1.2.1, hsyn.1.1.2.2.1, hsyn.1.1.2.2.2.1, hsyn.1.1.2.2.2.2.1⟩⟩

end PNP.UniversalCircuitsValiant76Atlas
