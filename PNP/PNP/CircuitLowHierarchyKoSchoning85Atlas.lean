/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KS85CircuitAdviceAndLowHierarchyCore
import PNP.KS85CircuitSizeLownessCore
import PNP.KS85SharpnessAndWitnessTheorem
import PNP.ConstructiveKarpLipton
import PNP.SelfReduciblePSPACE
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

/-!
# Ko–Schöning (1985) Circuit-Size Complexity and the Low Hierarchy in `NP` — Unified Atlas

This atlas module unifies the complete Lean 4 formalization of Ker-I Ko and Uwe Schöning,
*"On Circuit-Size Complexity and the Low Hierarchy in NP"*, *SIAM Journal on Computing*
**14**(1):41–51, 1985 (`doi:10.1137/0214003`), and bridges it to five public modules across the
repository:

1. **Bridge 1 — `PNP.ConstructiveKarpLipton` (`ks85_bridge_constructive_karp_lipton`):**
   - Proves the exact bidirectional circuit-class equivalence
     `KS85.InPPoly L ↔ ConstructiveKarpLipton.InPPoly L` via constructive gate-level translations
     between `KS85.PolyCircuit` and `OracleCircuit.Circuit`, immediately transferring Shannon's
     unconditional circuit lower bound (`¬KS85.InPPoly diagonalHardLang`) and uniting Ko–Schöning's
     self-reducible `NP ∩ P/poly ⊆ L_2` and `SAT ∈ P/poly ⇒ PH = Σ_2^P` with
     `ConstructiveKarpLipton.inPPoly_satWord_imp_pi2_iff_sigma2`.
2. **Bridge 2 — `PNP.SelfReduciblePSPACE` (`ks85_bridge_self_reducible_pspace`):**
   - Connects downward self-reducibility in `L_2` (`ks85_self_reducible_np_ppoly_subset_low2`,
     `ks85_cnfSat_in_ppoly_implies_low2`) with `TQBF` Bellman local self-reducibility
     (`ks85_qbfWord_selfRed_unique`, `passesQBFLocalTests_iff_correct`) and `QBF`-collapsing oracle
     non-uniformity (`bstarQBF_collapsing`, `no_uniform_qbf_collapsing_solver`).
3. **Bridge 3 — `PNP.FiniteAutomata` (`ks85_bridge_finite_automata`):**
   - Compiles arbitrary finite-state DFAs over `Bool` directly into `OracleWordProg.runDFA`, proving
     that EVERY regular binary language (`Language.IsRegular`)—and in particular every compiled
     finite-list language `FiniteAutomata.decideWord words` and every finite diagonal language
     `FiniteDiagonal.language run p`—lies in `P ⊆ L_0 ⊆ L_1 ⊆ L_2 ⊆ L_3` (in fact `∀ k, InLow k`).
4. **Bridge 4 — `PNP.CKSAPTimeEqPSPACETheorem` (`ks85_bridge_cks_aptime_pspace`):**
   - Translates every `KS85.InSigmaP k KS85.emptyOracle` predicate (and hence every language in
     `L_k ⊆ NP ⊆ PH`) directly into Chandra–Kozen–Stockmeyer's quantifier-block alternating machine
     `CKSAPTimeEqPSPACETheorem.sigmaATM` via `dfsEval` with polynomial stack depth, uniting
     `L_k ⊆ NP ⊆ PH ⊆ DSPACE(poly)` with `sigma_in_dspace`, `sigmaATM_levels`, and
     `aptime_pspace_simulations` (`APTIME = PSPACE`).
5. **Bridge 5 — `PNP.GrandBarrierSynthesis` (`ks85_bridge_grand_barrier_synthesis`):**
   - Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to this bridge
     and the unified atlas, uniting Ko–Schöning's four flagship lowness inclusions
     (`NP ∩ P/poly ⊆ L_3`, self-reducible `NP ∩ P/poly ⊆ L_2`, `NP ∩ SPARSE ⊆ L_2`,
     `NP ∩ APT ⊆ L_2`, and `NP ∩ P/log ⊆ L_2`) with the choice-free constructive separations
     (active-variable SAT equivalence and Shannon `diagonalHardLang ∉ P/poly`) and
     `four_barrier_and_escape_route_synthesis`.
6. **Unified Atlas (`circuit_low_hierarchy_ko_schoning_85_atlas`):**
   - Master capstone uniting Ko–Schöning's foundational monotonicity and low–high collapse engine,
     all flagship lowness theorems, all three sharpness contrasts, all four executable `decide`
     witnesses, and all five public repository bridges.
-/

set_option autoImplicit false

namespace PNP.CircuitLowHierarchyKoSchoning85Atlas

open PNP.KS85
open PNP.FiniteSearch (Formula)

/-! ## Bridge 1: `PNP.ConstructiveKarpLipton` (Exact `P/poly` Equivalence & Karp–Lipton Collapse) -/

/-- Translates a pure `OracleCircuit.Gate` (evaluated under `emptyOracle`) into a `KS85.CircuitGate`,
mapping `oracle` gates to constant `false`. -/
def oracleGateToKS85 : PNP.OracleCircuit.Gate → CircuitGate
  | .falsum => .const false
  | .verum => .const true
  | .input i => .input i
  | .neg s => .neg s
  | .conj l r => .conj l r
  | .oracle _ => .const false

/-- Translates a pure `OracleCircuit.Circuit` into a `KS85.PolyCircuit` preserving input width,
gate count, and output wire index. -/
def oracleCircuitToKS85 (C : PNP.OracleCircuit.Circuit) : PolyCircuit :=
  ⟨C.varCount, C.gates.map oracleGateToKS85, C.output⟩

private theorem lookup_eq_getD (xs : KS85.Word) (i : Nat) :
    PNP.OracleCircuit.lookup xs i = xs.getD i false := by
  simp [PNP.OracleCircuit.lookup, List.getD_eq_getElem?_getD]

private theorem evalCircuitGates_oracleGateToKS85 (z : KS85.Word) :
    ∀ (gs : List PNP.OracleCircuit.Gate) (vals : KS85.Word),
      evalCircuitGates z (gs.map oracleGateToKS85) vals =
        PNP.OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle z gs vals
  | [], _ => rfl
  | g :: gs, vals => by
    have hgate : (oracleGateToKS85 g).eval z vals =
        g.eval PNP.ConstructiveKarpLipton.emptyOracle z vals := by
      cases g <;>
        simp [oracleGateToKS85, CircuitGate.eval, PNP.OracleCircuit.Gate.eval,
          PNP.ConstructiveKarpLipton.emptyOracle, lookup_eq_getD]
    simp only [List.map_cons, evalCircuitGates, PNP.OracleCircuit.evalGates, hgate]
    exact evalCircuitGates_oracleGateToKS85 z gs _

/-- Pure evaluation of `oracleCircuitToKS85 C` agrees pointwise with `ConstructiveKarpLipton.evalPure C`. -/
theorem evalCircuit_oracleCircuitToKS85 (C : PNP.OracleCircuit.Circuit) (z : KS85.Word) :
    evalCircuit (oracleCircuitToKS85 C) z = PNP.ConstructiveKarpLipton.evalPure C z := by
  unfold evalCircuit oracleCircuitToKS85 PNP.ConstructiveKarpLipton.evalPure PNP.OracleCircuit.evaluate
  rw [evalCircuitGates_oracleGateToKS85, lookup_eq_getD]

private theorem validCircuitGates_oracleGateToKS85 (vc : Nat) :
    ∀ (pos : Nat) (gs : List PNP.OracleCircuit.Gate),
      (∀ i : Fin gs.length, gs[i.val].valid vc (pos + i.val) = true) →
      validCircuitGates vc pos (gs.map oracleGateToKS85) = true
  | _, [], _ => rfl
  | pos, g :: gs, h => by
    simp only [List.map_cons, validCircuitGates, Bool.and_eq_true]
    constructor
    · have h0 := h ⟨0, Nat.zero_lt_succ _⟩
      simp only [Nat.add_zero, List.getElem_cons_zero] at h0
      cases g with
      | falsum | verum | oracle _ => rfl
      | input i => simpa [oracleGateToKS85, CircuitGate.valid, PNP.OracleCircuit.Gate.valid] using h0
      | neg s => simpa [oracleGateToKS85, CircuitGate.valid, PNP.OracleCircuit.Gate.valid] using h0
      | conj l r =>
        simp only [PNP.OracleCircuit.Gate.valid, decide_eq_true_eq] at h0
        simp [oracleGateToKS85, CircuitGate.valid, h0.1, h0.2]
    · refine validCircuitGates_oracleGateToKS85 vc (pos + 1) gs (fun i => ?_)
      have hi := h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
      simpa [Nat.add_assoc, Nat.add_comm 1 i.val] using hi

/-- `oracleCircuitToKS85` preserves circuit well-formedness. -/
theorem oracleCircuitToKS85_wellFormed {C : PNP.OracleCircuit.Circuit} (hWF : C.WellFormed) :
    (oracleCircuitToKS85 C).WellFormed := by
  refine ⟨validCircuitGates_oracleGateToKS85 C.varCount 0 C.gates (fun i => ?_), ?_⟩
  · simpa using hWF.2 i
  · simpa [oracleCircuitToKS85] using hWF.1

private theorem encodeCircuitGate_oracleGateToKS85_le (g : PNP.OracleCircuit.Gate) :
    (encodeCircuitGate (oracleGateToKS85 g)).length ≤ (PNP.OracleCircuit.encodeGate g).length := by
  cases g with
  | falsum | verum => simp [oracleGateToKS85, encodeCircuitGate, PNP.OracleCircuit.encodeGate]
  | input i => simp [oracleGateToKS85, encodeCircuitGate, PNP.OracleCircuit.encodeGate, KS85.unary]
  | neg s => simp [oracleGateToKS85, encodeCircuitGate, PNP.OracleCircuit.encodeGate, KS85.unary]
  | conj l r =>
    simp [oracleGateToKS85, encodeCircuitGate, PNP.OracleCircuit.encodeGate, KS85.unary]; omega
  | oracle is =>
    simp [oracleGateToKS85, encodeCircuitGate, PNP.OracleCircuit.encodeGate]

private theorem flatMap_encodeCircuitGate_oracle_le (gs : List PNP.OracleCircuit.Gate) :
    ((gs.map oracleGateToKS85).flatMap encodeCircuitGate).length ≤
      (PNP.OracleCircuit.encodeGates gs).length := by
  induction gs with
  | nil => rfl
  | cons g tl ih =>
    simp only [List.map_cons, List.flatMap_cons, PNP.OracleCircuit.encodeGates, List.length_append]
    exact Nat.add_le_add (encodeCircuitGate_oracleGateToKS85_le g) ih

/-- Encoding `oracleCircuitToKS85 C` never exceeds the bit-length of `OracleCircuit.encode C`. -/
theorem encodeCircuit_oracleCircuitToKS85_le (C : PNP.OracleCircuit.Circuit) :
    (encodeCircuit (oracleCircuitToKS85 C)).length ≤ (PNP.OracleCircuit.encode C).length := by
  unfold encodeCircuit encodeCircuitGates oracleCircuitToKS85 PNP.OracleCircuit.encode
  have hfm := flatMap_encodeCircuitGate_oracle_le C.gates
  simp only [List.length_append, List.length_map, KS85.unary, PNP.OracleCircuit.unary,
    List.length_replicate, List.length_singleton]
  omega

/-- Every language in `ConstructiveKarpLipton.InPPoly` lies in `KS85.InPPoly`. -/
theorem constructive_inPPoly_implies_ks85_inPPoly {L : KS85.Lang}
    (h : PNP.ConstructiveKarpLipton.InPPoly L) : KS85.InPPoly L := by
  obtain ⟨c, k, hC⟩ := h
  refine ⟨⟨c, k⟩, fun n => ?_⟩
  obtain ⟨C, hlen, hWF, hvc, heval⟩ := hC n
  refine ⟨oracleCircuitToKS85 C, oracleCircuitToKS85_wellFormed hWF, hvc, ?_, fun z hz => ?_⟩
  · exact Nat.le_trans (encodeCircuit_oracleCircuitToKS85_le C) hlen
  · rw [evalCircuit_oracleCircuitToKS85, heval z hz]

/-- Simulates a single `KS85.CircuitGate` at topological index `k` as a 4-gate `OracleCircuit`
block whose final wire `4 * k + 3` carries the exact gate value (encoding `disj` via De Morgan). -/
def ks85GateBlock (k : Nat) : CircuitGate → List PNP.OracleCircuit.Gate
  | .input i => [.falsum, .falsum, .falsum, .input i]
  | .const false => [.falsum, .falsum, .falsum, .falsum]
  | .const true => [.falsum, .falsum, .falsum, .verum]
  | .neg s => [.falsum, .falsum, .falsum, .neg (4 * s + 3)]
  | .conj l r => [.falsum, .falsum, .falsum, .conj (4 * l + 3) (4 * r + 3)]
  | .disj l r =>
      [.neg (4 * l + 3), .neg (4 * r + 3), .conj (4 * k) (4 * k + 1), .neg (4 * k + 2)]

/-- Translates a list of `KS85.CircuitGate`s starting at topological index `k` into `OracleCircuit`
gates (4 gates per source gate). -/
def ks85GatesToOracle : Nat → List CircuitGate → List PNP.OracleCircuit.Gate
  | _, [] => []
  | k, g :: gs => ks85GateBlock k g ++ ks85GatesToOracle (k + 1) gs

/-- Translates a `KS85.PolyCircuit` into an `OracleCircuit.Circuit` with output wire `4 * C.out + 3`. -/
def ks85CircuitToOracle (C : PolyCircuit) : PNP.OracleCircuit.Circuit :=
  ⟨C.varCount, ks85GatesToOracle 0 C.gates, 4 * C.out + 3⟩

private theorem ks85GateBlock_length (k : Nat) (g : CircuitGate) :
    (ks85GateBlock k g).length = 4 := by
  cases g with
  | const b => cases b <;> rfl
  | input _ | neg _ | conj _ _ | disj _ _ => rfl

private theorem ks85GatesToOracle_length :
    ∀ (k : Nat) (gs : List CircuitGate), (ks85GatesToOracle k gs).length = 4 * gs.length
  | _, [] => rfl
  | k, g :: gs => by
    simp only [ks85GatesToOracle, List.length_append, ks85GateBlock_length,
      ks85GatesToOracle_length (k + 1) gs, List.length_cons]
    omega

private theorem oracleEvalGates_append (A : KS85.Oracle) (z : KS85.Word) :
    ∀ (gs₁ gs₂ : List PNP.OracleCircuit.Gate) (vals : KS85.Word),
      PNP.OracleCircuit.evalGates A z (gs₁ ++ gs₂) vals =
        PNP.OracleCircuit.evalGates A z gs₂ (PNP.OracleCircuit.evalGates A z gs₁ vals)
  | [], _, _ => rfl
  | g :: gs₁, gs₂, vals => by
    simp only [List.cons_append, PNP.OracleCircuit.evalGates]
    exact oracleEvalGates_append A z gs₁ gs₂ _

private theorem lookup_append_left (xs ys : KS85.Word) {i : Nat} (hi : i < xs.length) :
    PNP.OracleCircuit.lookup (xs ++ ys) i = PNP.OracleCircuit.lookup xs i := by
  rw [lookup_eq_getD, lookup_eq_getD, list_getD_lt _ _ _ (by simp; omega),
    list_getD_lt _ _ _ hi, List.getElem_append_left hi]

private theorem lookup_append_right_eq (xs ys : KS85.Word) (j : Nat) :
    PNP.OracleCircuit.lookup (xs ++ ys) (xs.length + j) = PNP.OracleCircuit.lookup ys j := by
  simp only [PNP.OracleCircuit.lookup, List.getElem?_append_right (Nat.le_add_right xs.length j),
    Nat.add_sub_cancel_left]

private theorem evalGates_ks85GateBlock (z valsO valsK : KS85.Word) (g : CircuitGate)
    (hlen : valsO.length = 4 * valsK.length)
    (hvalid : g.valid z.length valsK.length = true)
    (hinv : ∀ j : Nat, j < valsK.length →
      PNP.OracleCircuit.lookup valsO (4 * j + 3) = valsK.getD j false) :
    let valsO' := PNP.OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle z
      (ks85GateBlock valsK.length g) valsO
    valsO'.length = 4 * (valsK.length + 1) ∧
    ∀ j : Nat, j < valsK.length + 1 →
      PNP.OracleCircuit.lookup valsO' (4 * j + 3) = (valsK ++ [g.eval z valsK]).getD j false := by
  have hstep : ∀ (b₀ b₁ b₂ b₃ : Bool),
      b₃ = g.eval z valsK →
      (valsO ++ [b₀, b₁, b₂, b₃]).length = 4 * (valsK.length + 1) ∧
      ∀ j : Nat, j < valsK.length + 1 →
        PNP.OracleCircuit.lookup (valsO ++ [b₀, b₁, b₂, b₃]) (4 * j + 3) =
          (valsK ++ [g.eval z valsK]).getD j false := by
    intro b₀ b₁ b₂ b₃ hb₃
    refine ⟨by simp [hlen]; omega, fun j hj => ?_⟩
    by_cases hlt : j < valsK.length
    · have h4 : 4 * j + 3 < valsO.length := by omega
      rw [lookup_append_left _ _ h4, hinv j hlt]
      rw [list_getD_lt valsK j false hlt, list_getD_lt (valsK ++ _) j false (by simp; omega),
        List.getElem_append_left hlt]
    · have hjeq : j = valsK.length := by omega
      subst hjeq
      have hidx : 4 * valsK.length + 3 = valsO.length + 3 := by omega
      rw [hidx, lookup_append_right_eq]
      simp only [PNP.OracleCircuit.lookup, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.getD_some, hb₃]
      rw [list_getD_lt _ _ _ (by simp)]
      simp
  cases g with
  | input i =>
    simpa [ks85GateBlock, PNP.OracleCircuit.evalGates, PNP.OracleCircuit.Gate.eval,
      List.append_assoc, CircuitGate.eval, lookup_eq_getD] using
      hstep false false false (z.getD i false) rfl
  | const b =>
    cases b <;>
      simpa [ks85GateBlock, PNP.OracleCircuit.evalGates, PNP.OracleCircuit.Gate.eval,
        List.append_assoc, CircuitGate.eval] using hstep false false false _ rfl
  | neg s =>
    simp only [CircuitGate.valid, decide_eq_true_eq] at hvalid
    have hs : 4 * s + 3 < valsO.length := by omega
    have hlook : PNP.OracleCircuit.lookup (valsO ++ [false, false, false]) (4 * s + 3) =
        valsK.getD s false := by
      rw [lookup_append_left _ _ hs, hinv s hvalid]
    simpa [ks85GateBlock, PNP.OracleCircuit.evalGates, PNP.OracleCircuit.Gate.eval,
      List.append_assoc, CircuitGate.eval, hlook] using
      hstep false false false (!(valsK.getD s false)) rfl
  | conj l r =>
    simp only [CircuitGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hvalid
    have hl : 4 * l + 3 < valsO.length := by omega
    have hr : 4 * r + 3 < valsO.length := by omega
    have hll : PNP.OracleCircuit.lookup (valsO ++ [false, false, false]) (4 * l + 3) =
        valsK.getD l false := by rw [lookup_append_left _ _ hl, hinv l hvalid.1]
    have hlr : PNP.OracleCircuit.lookup (valsO ++ [false, false, false]) (4 * r + 3) =
        valsK.getD r false := by rw [lookup_append_left _ _ hr, hinv r hvalid.2]
    simpa [ks85GateBlock, PNP.OracleCircuit.evalGates, PNP.OracleCircuit.Gate.eval,
      List.append_assoc, CircuitGate.eval, hll, hlr] using
      hstep false false false (valsK.getD l false && valsK.getD r false) rfl
  | disj l r =>
    simp only [CircuitGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hvalid
    have hl : 4 * l + 3 < valsO.length := by omega
    have hr : 4 * r + 3 < valsO.length := by omega
    set al := valsK.getD l false
    set ar := valsK.getD r false
    have h1 : PNP.OracleCircuit.lookup valsO (4 * l + 3) = al := hinv l hvalid.1
    have h2 : PNP.OracleCircuit.lookup (valsO ++ [!al]) (4 * r + 3) = ar := by
      rw [lookup_append_left _ _ hr, hinv r hvalid.2]
    have h3a : PNP.OracleCircuit.lookup (valsO ++ [!al, !ar]) (4 * valsK.length) = !al := by
      rw [show 4 * valsK.length = valsO.length + 0 by omega, lookup_append_right_eq]; rfl
    have h3b : PNP.OracleCircuit.lookup (valsO ++ [!al, !ar]) (4 * valsK.length + 1) = !ar := by
      rw [show 4 * valsK.length + 1 = valsO.length + 1 by omega, lookup_append_right_eq]; rfl
    have h4 : PNP.OracleCircuit.lookup (valsO ++ [!al, !ar, !al && !ar]) (4 * valsK.length + 2) =
        (!al && !ar) := by
      rw [show 4 * valsK.length + 2 = valsO.length + 2 by omega, lookup_append_right_eq]; rfl
    have hdm : !(!al && !ar) = (al || ar) := by cases al <;> cases ar <;> rfl
    simpa [ks85GateBlock, PNP.OracleCircuit.evalGates, PNP.OracleCircuit.Gate.eval,
      List.append_assoc, CircuitGate.eval, h1, h2, h3a, h3b, h4, hdm] using
      hstep (!al) (!ar) (!al && !ar) (al || ar) rfl

private theorem evalGates_ks85GatesToOracle (z : KS85.Word) :
    ∀ (gs : List CircuitGate) (valsO valsK : KS85.Word),
      valsO.length = 4 * valsK.length →
      validCircuitGates z.length valsK.length gs = true →
      (∀ j : Nat, j < valsK.length →
        PNP.OracleCircuit.lookup valsO (4 * j + 3) = valsK.getD j false) →
      let outO := PNP.OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle z
        (ks85GatesToOracle valsK.length gs) valsO
      let outK := evalCircuitGates z gs valsK
      outO.length = 4 * outK.length ∧
      ∀ j : Nat, j < outK.length →
        PNP.OracleCircuit.lookup outO (4 * j + 3) = outK.getD j false
  | [], _, _, hlen, _, hinv => ⟨hlen, hinv⟩
  | g :: gs, valsO, valsK, hlen, hval, hinv => by
    simp only [validCircuitGates, Bool.and_eq_true] at hval
    simp only [ks85GatesToOracle, oracleEvalGates_append, evalCircuitGates]
    have hblk := evalGates_ks85GateBlock z valsO valsK g hlen hval.1 hinv
    have hlen' : (valsK ++ [g.eval z valsK]).length = valsK.length + 1 := by simp
    have hrec := evalGates_ks85GatesToOracle z gs
      (PNP.OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle z
        (ks85GateBlock valsK.length g) valsO)
      (valsK ++ [g.eval z valsK])
      (by rw [hlen']; exact hblk.1)
      (by rw [hlen']; exact hval.2)
      (by intro j hj; rw [hlen'] at hj; exact hblk.2 j hj)
    simpa [hlen'] using hrec

/-- Pure evaluation of `ks85CircuitToOracle C` agrees with `evalCircuit C` on every well-formed
input of length `C.varCount`. -/
theorem evalPure_ks85CircuitToOracle {C : PolyCircuit} (hWF : C.WellFormed)
    {z : KS85.Word} (hz : z.length = C.varCount) :
    PNP.ConstructiveKarpLipton.evalPure (ks85CircuitToOracle C) z = evalCircuit C z := by
  unfold PNP.ConstructiveKarpLipton.evalPure PNP.OracleCircuit.evaluate ks85CircuitToOracle evalCircuit
  have hrec := evalGates_ks85GatesToOracle z C.gates [] [] rfl (by simpa [hz] using hWF.1)
    (fun j hj => by simp at hj)
  have hout : C.out < (evalCircuitGates z C.gates []).length := by
    rw [evalCircuitGates_length]; simpa using hWF.2
  exact hrec.2 C.out hout

private theorem ks85GateBlock_valid (vc k : Nat) (g : CircuitGate)
    (hvalid : g.valid vc k = true) :
    ∀ idx : Fin 4,
      (GetElem.getElem (ks85GateBlock k g) idx.val (by rw [ks85GateBlock_length]; exact idx.isLt)).valid
        vc (4 * k + idx.val) = true := by
  intro ⟨idx, hidx⟩
  cases g with
  | input i =>
    simp only [CircuitGate.valid, decide_eq_true_eq] at hvalid
    match idx with
    | 0 | 1 | 2 => rfl
    | 3 => simp [ks85GateBlock, PNP.OracleCircuit.Gate.valid, hvalid]
  | const b =>
    cases b <;> match idx with | 0 | 1 | 2 | 3 => rfl
  | neg s =>
    simp only [CircuitGate.valid, decide_eq_true_eq] at hvalid
    match idx with
    | 0 | 1 | 2 => rfl
    | 3 => simp [ks85GateBlock, PNP.OracleCircuit.Gate.valid]; omega
  | conj l r =>
    simp only [CircuitGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hvalid
    match idx with
    | 0 | 1 | 2 => rfl
    | 3 => simp [ks85GateBlock, PNP.OracleCircuit.Gate.valid]; omega
  | disj l r =>
    simp only [CircuitGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hvalid
    match idx with
    | 0 => simp [ks85GateBlock, PNP.OracleCircuit.Gate.valid]; omega
    | 1 => simp [ks85GateBlock, PNP.OracleCircuit.Gate.valid]; omega
    | 2 => simp [ks85GateBlock, PNP.OracleCircuit.Gate.valid]
    | 3 => simp [ks85GateBlock, PNP.OracleCircuit.Gate.valid]

private theorem ks85GatesToOracle_valid (vc : Nat) :
    ∀ (k : Nat) (gs : List CircuitGate),
      validCircuitGates vc k gs = true →
      ∀ i : Fin (ks85GatesToOracle k gs).length,
        (GetElem.getElem (ks85GatesToOracle k gs) i.val i.isLt).valid vc (4 * k + i.val) = true
  | _, [], _, i => by cases i.isLt
  | k, g :: gs, hval, ⟨i, hi⟩ => by
    simp only [validCircuitGates, Bool.and_eq_true] at hval
    simp only [ks85GatesToOracle] at hi ⊢
    by_cases h4 : i < 4
    · have h4' : i < (ks85GateBlock k g).length := by rw [ks85GateBlock_length]; exact h4
      rw [List.getElem_append_left h4']
      exact ks85GateBlock_valid vc k g hval.1 ⟨i, h4⟩
    · have hge : (ks85GateBlock k g).length ≤ i := by rw [ks85GateBlock_length]; omega
      rw [List.getElem_append_right hge]
      have hlen : (ks85GateBlock k g).length = 4 := ks85GateBlock_length k g
      have hsub : i - (ks85GateBlock k g).length < (ks85GatesToOracle (k + 1) gs).length := by
        rw [List.length_append] at hi; omega
      have hrec := ks85GatesToOracle_valid vc (k + 1) gs hval.2
        ⟨i - (ks85GateBlock k g).length, hsub⟩
      have hpos : 4 * (k + 1) + (i - (ks85GateBlock k g).length) = 4 * k + i := by omega
      simpa [hpos] using hrec

/-- `ks85CircuitToOracle` preserves circuit well-formedness. -/
theorem ks85CircuitToOracle_wellFormed {C : PolyCircuit} (hWF : C.WellFormed) :
    (ks85CircuitToOracle C).WellFormed := by
  refine ⟨?_, fun i => ?_⟩
  · simp only [ks85CircuitToOracle, ks85GatesToOracle_length]
    have := hWF.2; omega
  · simpa [ks85CircuitToOracle] using ks85GatesToOracle_valid C.varCount 0 C.gates hWF.1 i

private theorem encodeGates_ks85GateBlock_le (k : Nat) (g : CircuitGate) :
    (PNP.OracleCircuit.encodeGates (ks85GateBlock k g)).length ≤
      4 * (encodeCircuitGate g).length + 12 * k + 26 := by
  cases g with
  | input i =>
    simp [ks85GateBlock, PNP.OracleCircuit.encodeGates, PNP.OracleCircuit.encodeGate,
      encodeCircuitGate, KS85.unary, PNP.OracleCircuit.unary]; omega
  | const b =>
    cases b <;>
      simp [ks85GateBlock, PNP.OracleCircuit.encodeGates, PNP.OracleCircuit.encodeGate,
        encodeCircuitGate]
  | neg s =>
    simp [ks85GateBlock, PNP.OracleCircuit.encodeGates, PNP.OracleCircuit.encodeGate,
      encodeCircuitGate, KS85.unary, PNP.OracleCircuit.unary]; omega
  | conj l r =>
    simp [ks85GateBlock, PNP.OracleCircuit.encodeGates, PNP.OracleCircuit.encodeGate,
      encodeCircuitGate, KS85.unary, PNP.OracleCircuit.unary]; omega
  | disj l r =>
    simp [ks85GateBlock, PNP.OracleCircuit.encodeGates, PNP.OracleCircuit.encodeGate,
      encodeCircuitGate, KS85.unary, PNP.OracleCircuit.unary]; omega

private theorem encodeGates_ks85GatesToOracle_le :
    ∀ (k : Nat) (gs : List CircuitGate),
      (PNP.OracleCircuit.encodeGates (ks85GatesToOracle k gs)).length ≤
        4 * (gs.flatMap encodeCircuitGate).length + 12 * (k + gs.length) * gs.length +
          26 * gs.length
  | _, [] => by simp [ks85GatesToOracle, PNP.OracleCircuit.encodeGates]
  | k, g :: gs => by
    simp only [ks85GatesToOracle, PNP.OracleCircuit.encodeGates, List.flatMap_append,
      List.length_append, List.flatMap_cons, List.length_cons]
    have hblk := encodeGates_ks85GateBlock_le k g
    have hrec := encodeGates_ks85GatesToOracle_le (k + 1) gs
    simp only [PNP.OracleCircuit.encodeGates] at hblk hrec
    have hquad : 12 * k + 12 * (k + 1 + gs.length) * gs.length ≤
        12 * (k + (gs.length + 1)) * (gs.length + 1) := by nlinarith
    omega

/-- Quadratic bit-length upper bound on `OracleCircuit.encode (ks85CircuitToOracle C)` in terms of
`(encodeCircuit C).length`. -/
theorem encode_ks85CircuitToOracle_le (C : PolyCircuit) :
    (PNP.OracleCircuit.encode (ks85CircuitToOracle C)).length ≤
      56 * ((encodeCircuit C).length + 1) ^ 2 := by
  set L := (encodeCircuit C).length
  have hL : L = (C.varCount + 1) + (C.out + 1) + (C.gates.length + 1) +
      (C.gates.flatMap encodeCircuitGate).length := by
    simp only [L, encodeCircuit, encodeCircuitGates, KS85.unary, List.length_append,
      List.length_replicate, List.length_singleton]
    omega
  have hvc : C.varCount ≤ L := by omega
  have hout : C.out ≤ L := by omega
  have hglen : C.gates.length ≤ L := by omega
  have hfm : (C.gates.flatMap encodeCircuitGate).length ≤ L := by omega
  have heg := encodeGates_ks85GatesToOracle_le 0 C.gates
  simp only [Nat.zero_add] at heg
  have hquad : C.gates.length * C.gates.length ≤ L * L := Nat.mul_le_mul hglen hglen
  unfold PNP.OracleCircuit.encode ks85CircuitToOracle
  simp only [List.length_append, PNP.OracleCircuit.unary, List.length_replicate,
    List.length_singleton, ks85GatesToOracle_length]
  nlinarith

/-- Every language in `KS85.InPPoly` lies in `ConstructiveKarpLipton.InPPoly`. -/
theorem ks85_inPPoly_implies_constructive_inPPoly {L : KS85.Lang} (h : KS85.InPPoly L) :
    PNP.ConstructiveKarpLipton.InPPoly L := by
  obtain ⟨p, hC⟩ := h
  refine ⟨56 * (p.coeff + 1) ^ 2, 2 * p.deg, fun n => ?_⟩
  obtain ⟨C, hWF, hvc, hlen, heval⟩ := hC n
  refine ⟨ks85CircuitToOracle C, ?_, ks85CircuitToOracle_wellFormed hWF, hvc, fun z hz => ?_⟩
  · have hpos : 1 ≤ (n + 1) ^ p.deg := Nat.one_le_pow _ _ (by omega)
    have hL1 : (encodeCircuit C).length + 1 ≤ (p.coeff + 1) * (n + 1) ^ p.deg := by
      have : (encodeCircuit C).length ≤ p.coeff * (n + 1) ^ p.deg := hlen
      rw [Nat.add_mul, Nat.one_mul]; omega
    calc (PNP.OracleCircuit.encode (ks85CircuitToOracle C)).length
        ≤ 56 * ((encodeCircuit C).length + 1) ^ 2 := encode_ks85CircuitToOracle_le C
      _ ≤ 56 * ((p.coeff + 1) * (n + 1) ^ p.deg) ^ 2 :=
          Nat.mul_le_mul_left 56 (Nat.pow_le_pow_left hL1 2)
      _ = 56 * (p.coeff + 1) ^ 2 * (n + 1) ^ (2 * p.deg) := by
          rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm p.deg 2, Nat.mul_assoc]
  · rw [evalPure_ks85CircuitToOracle hWF (by rw [hz, hvc]), heval z hz]

/-- **Exact Circuit-Class Equivalence (`ks85_inPPoly_iff_constructive_inPPoly`):**
`KS85.InPPoly L` and `ConstructiveKarpLipton.InPPoly L` coincide on every binary language `L`. -/
theorem ks85_inPPoly_iff_constructive_inPPoly (L : KS85.Lang) :
    KS85.InPPoly L ↔ PNP.ConstructiveKarpLipton.InPPoly L :=
  ⟨ks85_inPPoly_implies_constructive_inPPoly, constructive_inPPoly_implies_ks85_inPPoly⟩

/-- Unconditional Shannon lower bound transferred directly into `KS85.InPPoly`:
`ConstructiveKarpLipton.diagonalHardLang ∉ KS85.InPPoly`. -/
theorem ks85_diagonalHardLang_not_inPPoly :
    ¬KS85.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang :=
  fun h => PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly
    (ks85_inPPoly_implies_constructive_inPPoly h)

/-- **Bridge 1 (`ConstructiveKarpLipton`):**
Establishes the exact bidirectional equivalence `KS85.InPPoly L ↔ ConstructiveKarpLipton.InPPoly L`,
transfers Shannon's unconditional lower bound (`diagonalHardLang ∉ P/poly`) into `KS85.InPPoly`,
and unites Ko–Schöning's self-reducible `NP ∩ P/poly ⊆ L_2` and `SAT ∈ P/poly ⇒ PH = Σ_2^P` with
`ConstructiveKarpLipton.inPPoly_satWord_imp_pi2_iff_sigma2`. -/
theorem ks85_bridge_constructive_karp_lipton :
    (∀ L : KS85.Lang, KS85.InPPoly L ↔ PNP.ConstructiveKarpLipton.InPPoly L) ∧
    ¬KS85.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
    ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
    (∀ A : KS85.Lang, InNP A → IsDownwardSelfReducible A → KS85.InPPoly A → InLow 2 A) ∧
    (∀ S : KS85.Lang, IsNPComplete S → IsDownwardSelfReducible S → KS85.InPPoly S →
      InLow 2 S ∧
      (∀ L : KS85.Lang, InSigmaP 3 KS85.emptyOracle L → InSigmaP 2 KS85.emptyOracle L) ∧
      (∀ L : KS85.Lang, InPiP 2 KS85.emptyOracle L → InSigmaP 2 KS85.emptyOracle L) ∧
      (∀ L : KS85.Lang, InPH KS85.emptyOracle L → InSigmaP 2 KS85.emptyOracle L)) ∧
    (KS85.InPPoly PNP.SATCertificate.satWord →
      ∃ c k : Nat, ∀ (n₁ n₂ : Nat) (φ : Formula (n₁ + n₂)),
        PNP.ConstructiveKarpLipton.evalPi2 n₁ n₂ φ = true ↔
          ∃ Cs : List PNP.OracleCircuit.Circuit,
            Cs.length = (PNP.SATCertificate.encodeFormula φ).length + 1 ∧
            (∀ (m : Nat) (hm : m < Cs.length),
              (PNP.OracleCircuit.encode Cs[m]).length ≤ c * (m + 1) ^ k) ∧
            ∀ (u : KS85.Word) (hu : u.length = n₁),
              (PNP.ConstructiveKarpLipton.restrictMany φ u hu).eval
                (fun i => PNP.OracleCircuit.lookup
                  (PNP.ConstructiveKarpLipton.circuitSelfReduce Cs
                    (PNP.ConstructiveKarpLipton.restrictMany φ u hu)) i) = true) :=
  ⟨ks85_inPPoly_iff_constructive_inPPoly,
   ks85_diagonalHardLang_not_inPPoly,
   PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly,
   fun _ hNP hDSR hPP => ks85_self_reducible_np_ppoly_subset_low2 hNP hDSR hPP,
   fun _ hComp hDSR hPP => ks85_sat_in_ppoly_implies_ph_sigma2 hComp hDSR hPP,
   fun hPP => PNP.ConstructiveKarpLipton.inPPoly_satWord_imp_pi2_iff_sigma2
     (ks85_inPPoly_implies_constructive_inPPoly hPP)⟩

/-! ## Bridge 2: `PNP.SelfReduciblePSPACE` (Downward Self-Reducibility in `L_2` vs. `TQBF`) -/

/-- One-step downward self-reduction operator for encoded prenex `QBF` words `SelfReduciblePSPACE.qbfWord`,
using strictly shorter recursive queries via `encodeQBF_restrict_length_lt`. -/
def qbfWordLocalStep (O : KS85.Oracle) (z : KS85.Word) : Bool :=
  match PNP.SelfReduciblePSPACE.decodeQBF z with
  | none => false
  | some ⟨[], f⟩ => f.eval Fin.elim0
  | some ⟨true :: qs, f⟩ =>
      O (PNP.SelfReduciblePSPACE.encodeQBF qs (f.restrict false)) ||
      O (PNP.SelfReduciblePSPACE.encodeQBF qs (f.restrict true))
  | some ⟨false :: qs, f⟩ =>
      O (PNP.SelfReduciblePSPACE.encodeQBF qs (f.restrict false)) &&
      O (PNP.SelfReduciblePSPACE.encodeQBF qs (f.restrict true))

/-- **Downward Self-Reduction Uniqueness for `TQBF` (`ks85_qbfWord_selfRed_unique`):**
Direct `PSPACE` analogue of `KS85.downwardSelfRed_consistent_eq`: any oracle `O` satisfying local
Bellman self-reduction consistency `O z = qbfWordLocalStep O z` for all words of length `≤ m`
agrees identically with `SelfReduciblePSPACE.qbfWord` on every word of length `≤ m`. -/
theorem ks85_qbfWord_selfRed_unique (O : KS85.Oracle) (m : Nat)
    (hcons : ∀ z : KS85.Word, z.length ≤ m → O z = qbfWordLocalStep O z) :
    ∀ z : KS85.Word, z.length ≤ m → O z = PNP.SelfReduciblePSPACE.qbfWord z := by
  have hstrong : ∀ k : Nat, ∀ z : KS85.Word, z.length = k → z.length ≤ m →
      O z = PNP.SelfReduciblePSPACE.qbfWord z := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro z hzk hzm
      rw [hcons z hzm]
      unfold qbfWordLocalStep PNP.SelfReduciblePSPACE.qbfWord
      cases hd : PNP.SelfReduciblePSPACE.decodeQBF z with
      | none => rfl
      | some p =>
        rcases p with ⟨qs, f⟩
        have hzeq : z = PNP.SelfReduciblePSPACE.encodeQBF qs f :=
          PNP.SelfReduciblePSPACE.decodeQBF_sound hd
        cases qs with
        | nil => rfl
        | cons q qs' =>
          have hlt0 : (PNP.SelfReduciblePSPACE.encodeQBF qs' (f.restrict false)).length < k := by
            rw [← hzk, hzeq]
            exact PNP.SelfReduciblePSPACE.encodeQBF_restrict_length_lt q qs' f false
          have hlt1 : (PNP.SelfReduciblePSPACE.encodeQBF qs' (f.restrict true)).length < k := by
            rw [← hzk, hzeq]
            exact PNP.SelfReduciblePSPACE.encodeQBF_restrict_length_lt q qs' f true
          have ih0 := ih _ hlt0 _ rfl (by omega)
          have ih1 := ih _ hlt1 _ rfl (by omega)
          simp only [PNP.SelfReduciblePSPACE.qbfWord, PNP.SelfReduciblePSPACE.decodeQBF_encodeQBF] at ih0 ih1
          cases q <;> simp [PNP.SelfReduciblePSPACE.evalQBF, ih0, ih1]
  exact fun z hz => hstrong z.length z rfl hz

/-- **Bridge 2 (`SelfReduciblePSPACE`):**
Unites Ko–Schöning's `L_2` downward self-reducibility engine (`ks85_self_reducible_np_ppoly_subset_low2`,
`ks85_cnfSat_in_ppoly_implies_low2`) with `TQBF`'s local self-reduction uniqueness
(`ks85_qbfWord_selfRed_unique`, `passesQBFLocalTests_iff_correct`) and `QBF`-collapsing oracle
non-uniformity (`bstarQBF_collapsing`, `no_uniform_qbf_collapsing_solver`). -/
theorem ks85_bridge_self_reducible_pspace :
    (∀ A : KS85.Lang, InNP A → IsDownwardSelfReducible A → KS85.InPPoly A → InLow 2 A) ∧
    (KS85.InPPoly cnfSat → InLow 2 cnfSat) ∧
    (∀ (O : KS85.Oracle) (m : Nat),
      (∀ z : KS85.Word, z.length ≤ m → O z = qbfWordLocalStep O z) →
      ∀ z : KS85.Word, z.length ≤ m → O z = PNP.SelfReduciblePSPACE.qbfWord z) ∧
    (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
      (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
        (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
    PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
    (¬∃ e : Nat, ∀ A : KS85.Word → Bool,
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : KS85.Word, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) :=
  ⟨fun _ hNP hDSR hPP => ks85_self_reducible_np_ppoly_subset_low2 hNP hDSR hPP,
   ks85_cnfSat_in_ppoly_implies_low2,
   ks85_qbfWord_selfRed_unique,
   PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
   PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
   PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩

/-! ## Bridge 3: `PNP.FiniteAutomata` (Regular Languages Inside `P ⊆ L_0 ⊆ L_1 ⊆ L_2 ⊆ L_3`) -/

/-- Every concrete DFA table evaluated by `KS85.evalDFA` lies unconditionally in `KS85.InP`. -/
theorem ks85_evalDFA_inP (start : Nat) (accept : List Bool) (stepF stepT : List Nat) :
    KS85.InP (evalDFA start accept stepF stepT) := by
  refine ⟨.runDFA start accept stepF stepT .input, PolyBound.lin.add (PolyBound.const 1), ?_, ?_⟩
  · intro O' x
    have hadd := PolyBound.le_add PolyBound.lin (PolyBound.const 1) x.length
    simp only [PolyBound.eval_lin, PolyBound.eval_const] at hadd
    simp only [evalProg]
    omega
  · intro x
    simp [evalProg]

/-- **Every Regular Binary Language Lies in `KS85.InP` (`ks85_regular_lang_inP`):**
Compiles any finite-state `DFA Bool σ` (`[Fintype σ]`) via `Fintype.equivFin σ` into concrete
transition tables executed by `OracleWordProg.runDFA`. -/
theorem ks85_regular_lang_inP {L : KS85.Lang}
    (hReg : Language.IsRegular ({x : KS85.Word | L x = true} : Language Bool)) :
    KS85.InP L := by
  classical
  obtain ⟨σ, hfin, M, hM⟩ := hReg
  let _ : Fintype σ := hfin
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let start : Nat := (e M.start).val
  let accept : List Bool :=
    (List.finRange (Fintype.card σ)).map (fun i => decide (e.symm i ∈ M.accept))
  let stepF : List Nat :=
    (List.finRange (Fintype.card σ)).map (fun i => (e (M.step (e.symm i) false)).val)
  let stepT : List Nat :=
    (List.finRange (Fintype.card σ)).map (fun i => (e (M.step (e.symm i) true)).val)
  have hstepF : ∀ s : σ, stepF.getD (e s).val (e s).val = (e (M.step s false)).val := by
    intro s
    have hlt : (e s).val < stepF.length := by simp [stepF]
    rw [list_getD_lt _ _ _ hlt]
    simp [stepF]
  have hstepT : ∀ s : σ, stepT.getD (e s).val (e s).val = (e (M.step s true)).val := by
    intro s
    have hlt : (e s).val < stepT.length := by simp [stepT]
    rw [list_getD_lt _ _ _ hlt]
    simp [stepT]
  have hrun : ∀ (x : KS85.Word) (s : σ),
      runDFASteps stepF stepT (e s).val x = (e (M.evalFrom s x)).val := by
    intro x
    induction x with
    | nil => intro s; rfl
    | cons b bs ih =>
      intro s
      cases b
      · simp only [runDFASteps, hstepF s, DFA.evalFrom_cons]
        exact ih (M.step s false)
      · simp only [runDFASteps, hstepT s, DFA.evalFrom_cons]
        exact ih (M.step s true)
  have heq : evalDFA start accept stepF stepT = L := by
    funext x
    apply Bool.eq_iff_iff.mpr
    unfold evalDFA
    have hfinal := hrun x M.start
    have hlt : (e (M.evalFrom M.start x)).val < accept.length := by simp [accept]
    rw [hfinal, list_getD_lt _ _ _ hlt]
    simp only [accept, List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta,
      Equiv.symm_apply_apply, decide_eq_true_eq]
    have hxmem : M.evalFrom M.start x ∈ M.accept ↔ L x = true := by
      have h1 : x ∈ M.accepts ↔ x ∈ ({w : KS85.Word | L w = true} : Language Bool) :=
        iff_of_eq (congrArg (fun S : Language Bool => x ∈ S) hM)
      exact h1
    exact hxmem
  rw [← heq]
  exact ks85_evalDFA_inP start accept stepF stepT

/-- Every regular binary language lies at EVERY level of Schöning's Low Hierarchy (`P ⊆ L_0 ⊆ L_k`). -/
theorem ks85_regular_lang_inLow_all {L : KS85.Lang}
    (hReg : Language.IsRegular ({x : KS85.Word | L x = true} : Language Bool)) :
    KS85.InP L ∧ ∀ k : Nat, InLow k L := by
  have hP := ks85_regular_lang_inP hReg
  have hL0 := inP_subset_inLow_zero hP
  exact ⟨hP, fun k => inLow_mono_le (Nat.zero_le k) hL0⟩

/-- Every compiled finite-list regular language `FiniteAutomata.decideWord words` sits inside
`P ⊆ L_0 ⊆ L_2 ⊆ L_3` (and every `L_k`). -/
theorem ks85_finiteAutomata_decideWord_low_chain (words : List KS85.Word) :
    KS85.InP (PNP.FiniteAutomata.decideWord words) ∧
    InLow 0 (PNP.FiniteAutomata.decideWord words) ∧
    InLow 2 (PNP.FiniteAutomata.decideWord words) ∧
    InLow 3 (PNP.FiniteAutomata.decideWord words) := by
  have hReg : Language.IsRegular
      ({x : KS85.Word | PNP.FiniteAutomata.decideWord words x = true} : Language Bool) := by
    have hset : ({x : KS85.Word | PNP.FiniteAutomata.decideWord words x = true} : Language Bool) =
        {x : KS85.Word | x ∈ words} := by
      ext x; exact PNP.FiniteAutomata.decideWord_iff words x
    rw [hset]
    exact PNP.FiniteAutomata.list_language_regular words
  have ⟨hP, hAll⟩ := ks85_regular_lang_inLow_all hReg
  exact ⟨hP, hAll 0, hAll 2, hAll 3⟩

/-- Every finite diagonal language `FiniteDiagonal.language run p` (proved regular in
`PNP.FiniteAutomata.diagonal_language_regular`) sits inside `P ⊆ L_0 ⊆ L_2 ⊆ L_3`. -/
theorem ks85_finiteDiagonal_low_chain (run : PNP.FiniteDiagonal.Runs) (p : Nat) :
    KS85.InP (PNP.FiniteDiagonal.language run p) ∧
    InLow 0 (PNP.FiniteDiagonal.language run p) ∧
    InLow 2 (PNP.FiniteDiagonal.language run p) ∧
    InLow 3 (PNP.FiniteDiagonal.language run p) := by
  have ⟨hP, hAll⟩ := ks85_regular_lang_inLow_all
    (PNP.FiniteAutomata.diagonal_language_regular run p)
  exact ⟨hP, hAll 0, hAll 2, hAll 3⟩

/-- **Bridge 3 (`FiniteAutomata`):**
Places ALL regular binary languages—and explicitly both `FiniteAutomata.decideWord words` and
`FiniteDiagonal.language run p`—inside `P ⊆ L_0 ⊆ L_2 ⊆ L_3` (in fact `∀ k, L_k`), alongside
`list_language_regular` and `diagonal_language_regular`. -/
theorem ks85_bridge_finite_automata :
    (∀ L : KS85.Lang, Language.IsRegular ({x : KS85.Word | L x = true} : Language Bool) →
      KS85.InP L ∧ InLow 0 L ∧ InLow 2 L ∧ InLow 3 L ∧ ∀ k : Nat, InLow k L) ∧
    (∀ words : List KS85.Word,
      KS85.InP (PNP.FiniteAutomata.decideWord words) ∧
      InLow 0 (PNP.FiniteAutomata.decideWord words) ∧
      InLow 2 (PNP.FiniteAutomata.decideWord words) ∧
      InLow 3 (PNP.FiniteAutomata.decideWord words)) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      KS85.InP (PNP.FiniteDiagonal.language run p) ∧
      InLow 0 (PNP.FiniteDiagonal.language run p) ∧
      InLow 2 (PNP.FiniteDiagonal.language run p) ∧
      InLow 3 (PNP.FiniteDiagonal.language run p)) ∧
    (∀ words : List KS85.Word,
      Language.IsRegular ({input | input ∈ words} : Language Bool)) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      Language.IsRegular ({input | PNP.FiniteDiagonal.language run p input = true} : Language Bool)) :=
  ⟨fun _ hReg => let ⟨hP, hAll⟩ := ks85_regular_lang_inLow_all hReg;
      ⟨hP, hAll 0, hAll 2, hAll 3, hAll⟩,
   ks85_finiteAutomata_decideWord_low_chain,
   ks85_finiteDiagonal_low_chain,
   fun words => PNP.FiniteAutomata.list_language_regular words,
   PNP.FiniteAutomata.diagonal_language_regular⟩

/-! ## Bridge 4: `PNP.CKSAPTimeEqPSPACETheorem` (`L_k ⊆ NP ⊆ PH ⊆ PSPACE = APTIME`) -/

/-- Every language in Schöning's `k`-th low level `L_k` belongs to `NP = Σ_1^P ⊆ PH`. -/
theorem ks85_inLow_subset_inPH {k : Nat} {A : KS85.Lang} (hLow : InLow k A) :
    InNP A ∧ InSigmaP 1 KS85.emptyOracle A ∧ InPH KS85.emptyOracle A := by
  have hSig1 : InSigmaP 1 KS85.emptyOracle A := (inSigmaP_one_iff_inNP A).mpr hLow.1
  exact ⟨hLow.1, hSig1, ⟨1, hSig1⟩⟩

/-- Pads a word `y` of length `≤ m` to exact length `m + 1` with leading `false` bits and a `true`
sentinel. -/
def padToFixedLen (m : Nat) (y : KS85.Word) : KS85.Word :=
  List.replicate (m - y.length) false ++ true :: y

/-- Strips leading `false` padding and the sentinel `true` bit (returning `[]` on all-`false`). -/
def unpadFixedLen : KS85.Word → KS85.Word
  | [] => []
  | false :: rest => unpadFixedLen rest
  | true :: rest => rest

private theorem padToFixedLen_length {m : Nat} {y : KS85.Word} (hy : y.length ≤ m) :
    (padToFixedLen m y).length = m + 1 := by
  simp [padToFixedLen]; omega

private theorem unpadFixedLen_padToFixedLen (m : Nat) (y : KS85.Word) :
    unpadFixedLen (padToFixedLen m y) = y := by
  unfold padToFixedLen
  generalize m - y.length = r
  induction r with
  | zero => rfl
  | succ r ih => simpa [List.replicate_succ, unpadFixedLen] using ih

private theorem qpred_not (m : Nat) (V : List KS85.Word → Bool) :
    ∀ (k : Nat) (ex : Bool) (ys : List KS85.Word),
      (¬PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex ys) ↔
        PNP.CKSAPTimeEqPSPACETheorem.QPred m (fun zs => !V zs) k (!ex) ys
  | 0, _, ys => by
    simp [PNP.CKSAPTimeEqPSPACETheorem.QPred]
  | k + 1, true, ys => by
    simp only [PNP.CKSAPTimeEqPSPACETheorem.QPred, Bool.not_true, not_exists, not_and]
    exact forall_congr' fun y => imp_congr_right fun _ => qpred_not m V k false (ys ++ [y])
  | k + 1, false, ys => by
    simp only [PNP.CKSAPTimeEqPSPACETheorem.QPred, Bool.not_false, not_forall, exists_prop]
    exact exists_congr fun y => and_congr_right fun _ => qpred_not m V k true (ys ++ [y])

private theorem qpred_cons (m : Nat) (V : List KS85.Word → Bool) (a : KS85.Word) :
    ∀ (k : Nat) (ex : Bool) (ys : List KS85.Word),
      PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex (a :: ys) ↔
        PNP.CKSAPTimeEqPSPACETheorem.QPred m (fun zs => V (a :: zs)) k ex ys
  | 0, _, _ => Iff.rfl
  | k + 1, true, ys => by
    simp only [PNP.CKSAPTimeEqPSPACETheorem.QPred, List.cons_append]
    exact exists_congr fun y => and_congr_right fun _ => qpred_cons m V a k false (ys ++ [y])
  | k + 1, false, ys => by
    simp only [PNP.CKSAPTimeEqPSPACETheorem.QPred, List.cons_append]
    exact forall_congr' fun y => imp_congr_right fun _ => qpred_cons m V a k true (ys ++ [y])

/-- Every language in `KS85.InSigmaP k KS85.emptyOracle` compiles directly into a `k`-block
Chandra–Kozen–Stockmeyer quantifier predicate `CKSAPTimeEqPSPACETheorem.QPred` over uniform
polynomial-length witness blocks. -/
theorem ks85_inSigmaP_to_cks_qpred :
    ∀ (k : Nat) {L : KS85.Lang}, InSigmaP k KS85.emptyOracle L →
      ∃ (p : PolyBound) (V : KS85.Word → List KS85.Word → Bool),
        ∀ (x : KS85.Word) (m : Nat), p.eval x.length ≤ m →
          (PNP.CKSAPTimeEqPSPACETheorem.QPred (m + 1) (V x) k true [] ↔ L x = true)
  | 0, L, _ =>
    ⟨PolyBound.const 0, fun x _ => L x, fun _ _ _ => Iff.rfl⟩
  | k + 1, L, ⟨p₁, R, hR, hLeq⟩ => by
    obtain ⟨p₂, V₂, hV₂⟩ := ks85_inSigmaP_to_cks_qpred k hR
    let pairBd : PolyBound :=
      (((PolyBound.const 2).mul PolyBound.lin).add (PolyBound.const 2)).add p₁
    let p : PolyBound := p₁.add (p₂.comp pairBd)
    let V : KS85.Word → List KS85.Word → Bool := fun x zs =>
      match zs with
      | [] => false
      | u :: rest => !V₂ (pairWord x ((unpadFixedLen u).take (p₁.eval x.length))) rest
    refine ⟨p, V, fun x m hm => ?_⟩
    have hp₁ : p₁.eval x.length ≤ m :=
      Nat.le_trans (PolyBound.left_le_add p₁ (p₂.comp pairBd) x.length) hm
    have hp₂comp : (p₂.comp pairBd).eval x.length ≤ m :=
      Nat.le_trans (PolyBound.right_le_add p₁ (p₂.comp pairBd) x.length) hm
    have hpairLe : ∀ y : KS85.Word, y.length ≤ p₁.eval x.length →
        (pairWord x y).length ≤ pairBd.eval x.length := by
      intro y hy
      have h1 : 2 * x.length + 2 ≤
          (((PolyBound.const 2).mul PolyBound.lin).add (PolyBound.const 2)).eval x.length := by
        have hmul : ((PolyBound.const 2).mul PolyBound.lin).eval x.length = 2 * (x.length + 1) := by
          rw [← PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_lin]
        have hadd := PolyBound.le_add ((PolyBound.const 2).mul PolyBound.lin) (PolyBound.const 2)
          x.length
        rw [hmul, PolyBound.eval_const] at hadd; omega
      have h2 := PolyBound.le_add (((PolyBound.const 2).mul PolyBound.lin).add (PolyBound.const 2))
        p₁ x.length
      simp only [pairWord_length, pairBd]; omega
    have hinner : ∀ y : KS85.Word, y.length ≤ p₁.eval x.length →
        (PNP.CKSAPTimeEqPSPACETheorem.QPred (m + 1) (fun rest => !V₂ (pairWord x y) rest) k false [] ↔
          R (pairWord x y) = true) := by
      intro y hy
      have hmp2 : p₂.eval (pairWord x y).length ≤ m :=
        Nat.le_trans (p₂.mono (hpairLe y hy)) (Nat.le_trans (p₂.le_comp pairBd x.length) hp₂comp)
      have hneg := (qpred_not (m + 1) (V₂ (pairWord x y)) k true []).symm
      rw [Bool.not_true] at hneg
      rw [hneg, hV₂ (pairWord x y) m hmp2]
      simp [compLang]
    rw [hLeq x]
    simp only [PNP.CKSAPTimeEqPSPACETheorem.QPred, List.nil_append]
    constructor
    · rintro ⟨u, _, hu⟩
      rw [qpred_cons] at hu
      set y := (unpadFixedLen u).take (p₁.eval x.length)
      have hy : y.length ≤ p₁.eval x.length := List.length_take_le _ _
      exact ⟨y, hy, (hinner y hy).mp hu⟩
    · rintro ⟨y, hy, hRy⟩
      refine ⟨padToFixedLen m y, padToFixedLen_length (Nat.le_trans hy hp₁), ?_⟩
      rw [qpred_cons]
      have hdec : (unpadFixedLen (padToFixedLen m y)).take (p₁.eval x.length) = y := by
        rw [unpadFixedLen_padToFixedLen, List.take_of_length_le hy]
      simpa [V, hdec] using (hinner y hy).mpr hRy

/-- **Explicit `PH ⊆ DSPACE(poly)` Simulation via `sigmaATM` (`ks85_inPH_in_cks_dspace`):**
Every language in `KS85.InPH KS85.emptyOracle` (and hence every language in `L_k ⊆ NP ⊆ PH`) is
decided by Chandra–Kozen–Stockmeyer's alternating machine `sigmaATM` via `dfsEval` with polynomial
DFS stack depth `≤ k * (p.eval x.length + 2)`. -/
theorem ks85_inPH_in_cks_dspace {L : KS85.Lang} (hPH : InPH KS85.emptyOracle L) :
    ∃ (k : Nat) (p : PolyBound) (V : KS85.Word → List KS85.Word → Bool),
      ∀ x : KS85.Word,
        let b := p.eval x.length + 1
        (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
            (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM b (V x))
            ⟨k, true, [], []⟩ (k * (b + 1)) [] = true ↔ L x = true) ∧
        ∀ t' q,
          PNP.CKSAlternatingTimeVsSpaceCore.Calls
            (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM b (V x))
            ⟨k, true, [], []⟩ (k * (b + 1)) [] t' q →
          q.length ≤ k * (b + 1) ∧ ∀ i ∈ q, i < 2 := by
  obtain ⟨k, hSk⟩ := hPH
  obtain ⟨p, V, hQ⟩ := ks85_inSigmaP_to_cks_qpred k hSk
  refine ⟨k, p, V, fun x => ?_⟩
  have hds := PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace (p.eval x.length + 1) (V x) k true
  exact ⟨hds.1.trans (hQ x (p.eval x.length) (Nat.le_refl _)), hds.2⟩

/-- **Bridge 4 (`CKSAPTimeEqPSPACETheorem`):**
Unites the inclusion chain `L_k ⊆ NP ⊆ PH ⊆ DSPACE(poly)` via `sigmaATM`/`dfsEval` with
Chandra–Kozen–Stockmeyer's alternation-level bound (`sigmaATM_levels`), bounded-alternation space
simulation (`sigma_in_dspace`), and two-way `APTIME = PSPACE` theorem (`aptime_pspace_simulations`). -/
theorem ks85_bridge_cks_aptime_pspace :
    (∀ (k : Nat) (A : KS85.Lang), InLow k A →
      InNP A ∧ InSigmaP 1 KS85.emptyOracle A ∧ InPH KS85.emptyOracle A) ∧
    (∀ L : KS85.Lang, InPH KS85.emptyOracle L →
      ∃ (k : Nat) (p : PolyBound) (V : KS85.Word → List KS85.Word → Bool),
        ∀ x : KS85.Word,
          let b := p.eval x.length + 1
          (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
              (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM b (V x))
              ⟨k, true, [], []⟩ (k * (b + 1)) [] = true ↔ L x = true) ∧
          ∀ t' q,
            PNP.CKSAlternatingTimeVsSpaceCore.Calls
              (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM b (V x))
              ⟨k, true, [], []⟩ (k * (b + 1)) [] t' q →
            q.length ≤ k * (b + 1) ∧ ∀ i ∈ q, i < 2) ∧
    (∀ (m : ℕ) (V : List (List Bool) → Bool) (K : ℕ) (ex₀ : Bool) (ys₀ : List (List Bool))
        {n : ℕ} {c : PNP.CKSAPTimeEqPSPACETheorem.QCfg},
      (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V).Reach n ⟨K, ex₀, ys₀, []⟩ c →
      PNP.CKSAPTimeEqPSPACETheorem.SigmaInv K ex₀ c ∧
        (((PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V).mode c).IsActive →
          K - c.k < K ∧
            (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V).mode c =
              (if c.ex then .exist else .univ))) ∧
    ((∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        ∃ (Q Γ : Type) (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (k b : ℕ),
          ∀ x : List Bool,
            PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (M.toATM x) M.init (x.length ^ k + k) [] =
              L x ∧
            ∀ t' q,
              PNP.CKSAlternatingTimeVsSpaceCore.Calls (M.toATM x) M.init (x.length ^ k + k) [] t' q →
              q.length ≤ x.length ^ k + k ∧ (∀ i ∈ q, i < b) ∧
                ∃ d, PNP.CKSAlternatingTimeVsSpaceCore.follow (M.toATM x) M.init q = some d ∧
                  d.size ≤ x.length ^ k + k + 1) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x))) :=
  ⟨fun _ _ h => ks85_inLow_subset_inPH h,
   fun _ h => ks85_inPH_in_cks_dspace h,
   fun m V K ex₀ ys₀ {_} {_} h => PNP.CKSAPTimeEqPSPACETheorem.sigmaATM_levels m V K ex₀ ys₀ h,
   PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations⟩

/-! ## Bridge 5: `PNP.GrandBarrierSynthesis` (Isolated `[Entailment.Consistent Peano]`) -/

/-- **Bridge 5 (`GrandBarrierSynthesis`):**
Unites Ko–Schöning's (1985) four flagship lowness inclusions (`NP ∩ P/poly ⊆ L_3`, self-reducible
`NP ∩ P/poly ⊆ L_2`, `NP ∩ SPARSE ⊆ L_2`, `NP ∩ APT ⊆ L_2`, and `NP ∩ P/log ⊆ L_2`) with the
choice-free constructive separations (active-variable SAT equivalence and Shannon's unconditional
`diagonalHardLang ∉ P/poly`) and `four_barrier_and_escape_route_synthesis`.
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` is isolated strictly to this bridge
and the unified atlas below. -/
theorem ks85_bridge_grand_barrier_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- Ko–Schöning (1985) flagship lowness inclusions:
    ((∀ A : KS85.Lang, InNP A → KS85.InPPoly A → InLow 3 A) ∧
     (∀ A : KS85.Lang, InNP A → IsDownwardSelfReducible A → KS85.InPPoly A → InLow 2 A) ∧
     (∀ S : KS85.Lang, InNP S → IsSparse S → InLow 2 S) ∧
     (∀ A : KS85.Lang, InNP A → IsAPT A → InLow 2 A) ∧
     (∀ A : KS85.Lang, InNP A → InPLog A → InLow 2 A)) ∧
    -- Constructive choice-free separations (active-variable SAT & Shannon lower bound):
    ((∀ {n : Nat} (f : Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
     ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    -- Four-barrier and escape-route synthesis:
    (((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
          (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
        ¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ2 ∧
        ¬PNP.OracleCounterexample.RelativizedQ3 ∧ ¬PNP.OracleCounterexample.RelativizedQ4 ∧
        (∀ q : KS85.Word,
          PNP.OracleCounterexample.counterexampleOracle q = PNP.CircuitClosureOracle.bstar q) ∧
        (FFL.FirstOrder.Arithmetic.Peano ⊬
          PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
       (∃ p₁ p₂ : PNP.BinaryMachine.Program,
         (∀ (x : KS85.Word) (m T : Nat) (w : KS85.Word), w.length = m →
           PNP.BinaryMachine.evaluate p₁ (x ++ w) T = PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
         (∀ (x : KS85.Word) (m T : Nat),
           PNP.SATCertificate.compileTableauWord p₁ x m T ≠
             PNP.SATCertificate.compileTableauWord p₂ x m T))) ∧
      ((∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
          PNP.NaturalProofsBarrier.PRFSecure F invDenom →
          ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
            ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
              PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
              PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
        (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize
            (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
          (∀ n : Nat, S n + 1 ≤ 2 ^ n →
            PNP.NaturalProofsBarrier.uniformHits
              (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1))) ∧
      ((∀ (p : PNP.BinaryMachine.Program) (x : KS85.Word) (m T : Nat),
          20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
            (PNP.SATCertificate.compileTableauFormula p x m T)).card ∧
          200 * T ^ 4 ≤ (PNP.SATCertificate.compileTableauWord p x m T).length) ∧
        (∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
          ¬(D ^ 2 * c * (c + ε) < 2) ∧ ¬(D ^ 3 * c ^ 2 * (c + ε) < 2)) ∧
        PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0) ∧
      ((∀ {B S D_bound T_fast : Nat → Nat},
          PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
            False) ∧
        (∀ {M : Nat} (f : Formula M) (n : Nat),
          PNP.WhiteBoxTableauDiagonal.evalOverVarsCount
            (PNP.WhiteBoxTableauDiagonal.activeVarsList f) < 2 ^ n ↔
            (PNP.WhiteBoxTableauDiagonal.usedVars f).card < n) ∧
        (∀ n S : Nat, S + 1 ≤ 2 ^ n →
          PNP.WindowCollapseAndMetaComplexity.TimeBoundedIncompressible S n
            (PNP.ConstructiveKarpLipton.firstHardTable n S)) ∧
        (PNP.SATCertificate.InNP (fun x => !PNP.SATCertificate.satWord x) ↔
          PNP.CoNPQuestionsAndKPT.coSatExists.Evalb (M := Nat) ![]))) := by
  have hcf := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  exact ⟨⟨fun _ hNP hPP => ks85_np_inter_ppoly_subset_low3 hNP hPP,
      fun _ hNP hDSR hPP => ks85_self_reducible_np_ppoly_subset_low2 hNP hDSR hPP,
      fun _ hNP hSp => ks85_sparse_np_subset_low2 hNP hSp,
      fun _ hNP hAPT => ks85_apt_np_subset_low2 hNP hAPT,
      fun _ hNP hPLog => ks85_plog_np_subset_low2 hNP hPLog⟩,
    ⟨hcf.1, hcf.2.1⟩,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

/-! ## Unified Ko–Schöning (1985) Circuit-Size Complexity & Low Hierarchy Atlas -/

/-- **Unified Ko–Schöning (1985) Atlas (`circuit_low_hierarchy_ko_schoning_85_atlas`):**
Master capstone combining:
1. Foundational Low Hierarchy monotonicity & collapse (`inLow_mono`, `inP_subset_inLow_zero`,
   `inNP_inter_coNP_subset_inLow_one`, `np_complete_inLow_implies_ph_collapse`);
2. Flagship Theorem 1 (`NP ∩ P/poly ⊆ L_3` — `ks85_np_inter_ppoly_subset_low3`);
3. Flagship Theorem 2 (self-reducible `NP ∩ P/poly ⊆ L_2` and Karp–Lipton corollary
   `SAT ∈ P/poly ⇒ PH = Σ_2^P` — `ks85_self_reducible_np_ppoly_subset_low2`,
   `ks85_sat_in_ppoly_implies_ph_sigma2`);
4. Flagship Theorem 3 (`NP ∩ SPARSE ⊆ L_2`, `NP ∩ TALLY ⊆ L_2`, `NP ∩ APT ⊆ L_2`,
   `NP ∩ P/log ⊆ L_2`, and `SAT ∈ P/log ⇒ P = NP`);
5. All three sharpness contrasts (`ks85_non_np_tally_escapes_all_low_levels`,
   `ks85_circuit_check_quantifier_gap`, `ks85_low2_high0_collapses_ph` /
   `ks85_low3_high0_collapses_ph`) and all four kernel-checked `decide` witnesses;
6. All five live public repository bridges (`ConstructiveKarpLipton`, `SelfReduciblePSPACE`,
   `FiniteAutomata`, `CKSAPTimeEqPSPACETheorem`, and `GrandBarrierSynthesis`). -/
theorem circuit_low_hierarchy_ko_schoning_85_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Foundational Low Hierarchy structure (`L_k ⊆ L_{k+1}`, `P ⊆ L_0`, `NP ∩ co-NP ⊆ L_1`,
    --     and `NP`-complete lowness collapse):
    ((∀ (k : Nat) (A : KS85.Lang), InLow k A → InLow (k + 1) A) ∧
     (∀ A : KS85.Lang, KS85.InP A → InLow 0 A) ∧
     (∀ A : KS85.Lang, InNP A → InCoNP A → InLow 1 A) ∧
     (∀ (k : Nat) (S : KS85.Lang), IsNPComplete S → InLow k S →
       (∀ L : KS85.Lang, InSigmaP (k + 1) KS85.emptyOracle L → InSigmaP k KS85.emptyOracle L) ∧
       (∀ L : KS85.Lang, InPiP k KS85.emptyOracle L → InSigmaP k KS85.emptyOracle L) ∧
       (∀ L : KS85.Lang, InPH KS85.emptyOracle L → InSigmaP k KS85.emptyOracle L))) ∧
    -- (2) Flagship Theorem 1 (`NP ∩ P/poly ⊆ L_3`):
    (∀ A : KS85.Lang, InNP A → KS85.InPPoly A → InLow 3 A) ∧
    -- (3) Flagship Theorem 2 (self-reducible `NP ∩ P/poly ⊆ L_2` & Karp–Lipton corollary):
    ((∀ A : KS85.Lang, InNP A → IsDownwardSelfReducible A → KS85.InPPoly A → InLow 2 A) ∧
     (∀ S : KS85.Lang, IsNPComplete S → IsDownwardSelfReducible S → KS85.InPPoly S →
       InLow 2 S ∧
       (∀ L : KS85.Lang, InSigmaP 3 KS85.emptyOracle L → InSigmaP 2 KS85.emptyOracle L) ∧
       (∀ L : KS85.Lang, InPiP 2 KS85.emptyOracle L → InSigmaP 2 KS85.emptyOracle L) ∧
       (∀ L : KS85.Lang, InPH KS85.emptyOracle L → InSigmaP 2 KS85.emptyOracle L))) ∧
    -- (4) Flagship Theorem 3 (`NP ∩ SPARSE ⊆ L_2`, `NP ∩ TALLY ⊆ L_2`, `NP ∩ APT ⊆ L_2`,
    --     `NP ∩ P/log ⊆ L_2`, and `SAT ∈ P/log ⇒ P = NP`):
    ((∀ S : KS85.Lang, InNP S → IsSparse S → InLow 2 S) ∧
     (∀ T : KS85.Lang, InNP T → IsTally T → InLow 2 T) ∧
     (∀ A : KS85.Lang, InNP A → IsAPT A → InLow 2 A) ∧
     (∀ A : KS85.Lang, InNP A → InPLog A → InLow 2 A) ∧
     (IsNPComplete cnfSat → InPLogPrefix cnfSat → ∀ L : KS85.Lang, InNP L → KS85.InP L)) ∧
    -- (5) Sharpness contrasts & executable `decide` witnesses:
    ((IsTally tallyDiag ∧ IsSparse tallyDiag ∧ KS85.InPPoly tallyDiag ∧
        ¬InPH KS85.emptyOracle tallyDiag ∧
        (∀ k : Nat, InSigmaP k tallyDiag tallyDiag) ∧
        (∀ k : Nat, ¬InSigmaP k KS85.emptyOracle tallyDiag) ∧
        (∀ k : Nat, ¬(∀ L : KS85.Lang,
          InSigmaP k tallyDiag L → InSigmaP k KS85.emptyOracle L)) ∧
        (∀ k : Nat, ¬InLow k tallyDiag)) ∧
      ((∀ A : KS85.Lang, InLow 2 A → InHigh 0 A →
          (∀ L, InSigmaP 3 KS85.emptyOracle L → InSigmaP 2 KS85.emptyOracle L) ∧
          (∀ L, InPiP 2 KS85.emptyOracle L → InSigmaP 2 KS85.emptyOracle L) ∧
          (∀ L, InPH KS85.emptyOracle L → InSigmaP 2 KS85.emptyOracle L)) ∧
       (∀ A : KS85.Lang, InLow 3 A → InHigh 0 A →
          (∀ L, InSigmaP 4 KS85.emptyOracle L → InSigmaP 3 KS85.emptyOracle L) ∧
          (∀ L, InPiP 3 KS85.emptyOracle L → InSigmaP 3 KS85.emptyOracle L) ∧
          (∀ L, InPH KS85.emptyOracle L → InSigmaP 3 KS85.emptyOracle L))) ∧
      (finSigma3CircCheck (allTrueCircuit 3) = true ∧
        finSigma3CircCheck fpCircuit3 = false ∧
        finSigma3CircCheck fnCircuit3 = false) ∧
      (finSparseCheck exactSparseList = true ∧
        finSparseCheck incompleteSparseList = false ∧
        finSparseCheck forgedSparseList = false) ∧
      (finCnfSelfRedConsistent cnfSat = true ∧
        finCnfSelfRedConsistent corruptedCnfOracle = false) ∧
      (finAPTCheck exactAPTExcList = true ∧
        finAPTCheck [] = false ∧
        finAPTCheck forgedAPTExcList = false) ∧
      ((allWordsOfLen 3).all (fun z =>
          (allWordsOfLen 1).all (fun w =>
            (!decide (evalCircuit fpCircuit3 z = false)) || decide (finNPVer z w = false))) =
          true ∧
        (finNPLang [false, false, false] = false ∧
          evalCircuit fpCircuit3 [false, false, false] = true))) ∧
    -- (6) Five live public repository bridges:
    ((∀ L : KS85.Lang, KS85.InPPoly L ↔ PNP.ConstructiveKarpLipton.InPPoly L) ∧
     ¬KS85.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    ((∀ (O : KS85.Oracle) (m : Nat),
        (∀ z : KS85.Word, z.length ≤ m → O z = qbfWordLocalStep O z) →
        ∀ z : KS85.Word, z.length ≤ m → O z = PNP.SelfReduciblePSPACE.qbfWord z) ∧
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF) ∧
    (∀ L : KS85.Lang, Language.IsRegular ({x : KS85.Word | L x = true} : Language Bool) →
      KS85.InP L ∧ InLow 0 L ∧ InLow 2 L ∧ InLow 3 L ∧ ∀ k : Nat, InLow k L) ∧
    (∀ L : KS85.Lang, InPH KS85.emptyOracle L →
      ∃ (k : Nat) (p : PolyBound) (V : KS85.Word → List KS85.Word → Bool),
        ∀ x : KS85.Word,
          let b := p.eval x.length + 1
          (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
              (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM b (V x))
              ⟨k, true, [], []⟩ (k * (b + 1)) [] = true ↔ L x = true) ∧
          ∀ t' q,
            PNP.CKSAlternatingTimeVsSpaceCore.Calls
              (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM b (V x))
              ⟨k, true, [], []⟩ (k * (b + 1)) [] t' q →
            q.length ≤ k * (b + 1) ∧ ∀ i ∈ q, i < 2) ∧
    ((∀ {n : Nat} (f : Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) :=
  ⟨⟨fun _ _ h => inLow_mono h,
    fun _ h => inP_subset_inLow_zero h,
    fun _ hNP hCoNP => inNP_inter_coNP_subset_inLow_one hNP hCoNP,
    fun _ _ hComp hLow => np_complete_inLow_implies_ph_collapse hComp hLow⟩,
   fun _ hNP hPP => ks85_np_inter_ppoly_subset_low3 hNP hPP,
   ⟨fun _ hNP hDSR hPP => ks85_self_reducible_np_ppoly_subset_low2 hNP hDSR hPP,
    fun _ hComp hDSR hPP => ks85_sat_in_ppoly_implies_ph_sigma2 hComp hDSR hPP⟩,
   ⟨fun _ hNP hSp => ks85_sparse_np_subset_low2 hNP hSp,
    fun _ hNP hT => ks85_tally_np_subset_low2 hNP hT,
    fun _ hNP hAPT => ks85_apt_np_subset_low2 hNP hAPT,
    fun _ hNP hPLog => ks85_plog_np_subset_low2 hNP hPLog,
    fun hComp hPLog => ks85_sat_in_plog_implies_p_eq_np hComp hPLog⟩,
   ⟨ks85_sharpness_and_witnesses_bundle.1,
    ks85_sharpness_and_witnesses_bundle.2.1,
    ks85_sharpness_and_witnesses_bundle.2.2.1,
    ks85_sharpness_and_witnesses_bundle.2.2.2.1,
    ks85_sharpness_and_witnesses_bundle.2.2.2.2.1,
    ks85_sharpness_and_witnesses_bundle.2.2.2.2.2,
    ⟨ks85_circuit_check_quantifier_gap.2.1, ks85_circuit_check_quantifier_gap.2.2.2⟩⟩,
   ⟨ks85_bridge_constructive_karp_lipton.1, ks85_bridge_constructive_karp_lipton.2.1⟩,
   ⟨ks85_bridge_self_reducible_pspace.2.2.1, ks85_bridge_self_reducible_pspace.2.2.2.2.1⟩,
   ks85_bridge_finite_automata.1,
   ks85_bridge_cks_aptime_pspace.2.1,
   ⟨ks85_bridge_grand_barrier_synthesis.2.1.1,
    ks85_bridge_grand_barrier_synthesis.2.1.2,
    ks85_bridge_grand_barrier_synthesis.2.2.1.1.2.2.2.2.2.2⟩⟩

end PNP.CircuitLowHierarchyKoSchoning85Atlas
