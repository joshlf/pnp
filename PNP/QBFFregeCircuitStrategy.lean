/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.QBFFregeAC0Compile

/-!
# Pure Boolean Circuit `∀`-Strategy Extraction for `EF + ∀-red` & Tseitin Substituted CNFs

Building on `PNP.QBFFregeStrategyCore`, `PNP.QBFFregeParitySeparation`, and
`PNP.QBFFregeAC0Compile`, this module formalizes oracle-free Boolean DAG circuit strategies
(`CircuitUnivStrategy Φ`), establishes **Theorem 1 (Part 2)** of Beyersdorff–Bonacina–Chew–Janjic
(*ITCS 2016* / *JACM 2019*, `ECCC TR16-005` & `TR16-048`), and builds the Tseitin-substituted
propositional formula interface used by `PNP.QBFFregeGenuineTransfer`, with `100%` computable
constructions:

1. **Pure Boolean Circuit Strategies (`CircuitUnivStrategy Φ`):**
   - Formalizes oracle-free (`IsPureCircuit`) topologically ordered DAG Boolean circuits
     (`OracleCircuit.Circuit`) computing causal universal winning strategies (`CircuitUnivStrategy`)
     with syntactic quantifier-level causality (`gateDepLevels`, `univWire_dep`) and unconditional
     oracle independence (`evalGates_oracle_indep`).

2. **Theorem 1 (Part 2) — General Circuit `∀`-Strategy Extraction for `EF + ∀-red` & `Frege + ∀-red`:**
   - `qEF_extracts_circuit_strategy` & `qFrege_extracts_circuit_strategy`: compiles any `QEFProof Φ`
     (resp. `QFregeProof Φ`) into an explicit winning `CircuitUnivStrategy Φ` of linear circuit size
     `S.size ≤ Φ.qprefix.length + 10 * π.proofSize + 2` (evaluating each extension definition and
     each `∀-red` step at most once via level-ordered DAG compilation and priority-MUX gates).
   - `qef_lower_bound_of_strategy_circuit_lower_bound`: any QBF family whose winning universal
     strategies require pure Boolean circuits of size `> B` forces `QEFProof` size `> (B - |Φ| - 2) / 10`.

3. **Tseitin-Substituted Propositional Hypotheses (`strategySubstHyps Φ S`):**
   - `tseitinGateDefs`, `pefExtValid_tseitinGateDefs`, `pefExtEval_tseitinGateDefs`,
     `extDepLevel_tseitinGateDefs`, `univVarsRev`, `strategyEqHyps`, `strategySubstHyps`, and
     `strategySubstHyps_unsat_iff_winning`: exact semantic equivalence between propositional
     unsatisfiability of `strategySubstHyps Φ S` and `S.Winning`.

## Related Mechanizations

Complements `cslib-frontier` (`Logics/Propositional/QBF/{Arithmetization,Assignment,Blocks}.lean`,
`Computability/Complexity/Classes/Space/TQBF/*`, covering QBF syntax and `IP = PSPACE` for `TQBF`)
and Axel Bergström & Tjark Weber's Isabelle AFP entry `QBF_Solver_Verification` (March 2024,
covering verified QBF solvers and QDIMACS parsing), with zero prior formalization in any proof
assistant of `C-Frege + ∀-red` strategy extraction, genuine `AC⁰`/`TC⁰` QBF Frege separations, or
the BBCJ `EF + ∀-red` transfer dichotomy.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.QBFFregeCircuitStrategy

open PNP.OracleCircuit
open PNP.ConstructiveKarpLipton
open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word Clause CNF
open PNP.DAGResolutionWidthSize
open PNP.AC0ParityLowerBound hiding Word Literal Term DNF Clause CNF
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.BussFregePHP
open PNP.QBFProofComplexityCore
open PNP.QBFStrategyLowerBounds
open PNP.TC0Frege
open PNP.ExtendedAndSubstitutionFrege
open PNP.QBFFregeStrategyCore
open PNP.QBFFregeParitySeparation
open PNP.QBFFregeAC0Compile

/-! ## Section 1: Pure Boolean Circuits & `CircuitUnivStrategy Φ` -/

/-- Canonical constant-false oracle used when evaluating oracle-free (`IsPureCircuit`) circuits. -/
def emptyOracle : OracleCircuit.Word → Bool := fun _ => false

/-- Check whether an `OracleCircuit.Gate` is a pure Boolean gate (contains no `.oracle` query). -/
def isPureGate : OracleCircuit.Gate → Bool
  | .oracle _ => false
  | _ => true

/-- An `OracleCircuit.Circuit` is a pure Boolean circuit iff it is well-formed and oracle-free. -/
def IsPureCircuit (c : OracleCircuit.Circuit) : Prop :=
  c.WellFormed ∧ c.gates.all isPureGate = true

/-- Convert a total Boolean assignment `e : QAssign` into a length-`vc` `OracleCircuit.Word`. -/
def assignToWord (vc : Nat) (e : QAssign) : OracleCircuit.Word :=
  (List.range vc).map e

/-- Length of `assignToWord vc e` equals `vc`. -/
@[simp] theorem assignToWord_length (vc : Nat) (e : QAssign) :
    (assignToWord vc e).length = vc := by
  simp only [assignToWord, List.length_map, List.length_range]

/-- Wire lookup into `assignToWord vc e` returns `e i` for every `i < vc`. -/
theorem lookup_assignToWord {vc i : Nat} (e : QAssign) (hi : i < vc) :
    OracleCircuit.lookup (assignToWord vc e) i = e i := by
  dsimp only [OracleCircuit.lookup, assignToWord]
  have hlt : i < ((List.range vc).map e).length := by
    rw [List.length_map, List.length_range]; exact hi
  rw [List.getElem?_eq_getElem hlt, List.getElem_map, List.getElem_range, Option.getD_some]

/-- Length of `evalGates A x gs acc` equals `acc.length + gs.length`. -/
theorem evalGates_length (A : OracleCircuit.Word → Bool) (x : OracleCircuit.Word)
    (gs : List OracleCircuit.Gate) (acc : List Bool) :
    (OracleCircuit.evalGates A x gs acc).length = acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp only [OracleCircuit.evalGates, List.length_nil, Nat.add_zero]
  | cons g gs ih =>
      simp only [OracleCircuit.evalGates, ih, List.length_append, List.length_cons, List.length_nil]
      omega

/-- Append law for `OracleCircuit.evalGates`. -/
theorem evalGates_append (A : OracleCircuit.Word → Bool) (x : OracleCircuit.Word)
    (gs₁ gs₂ : List OracleCircuit.Gate) (acc : List Bool) :
    OracleCircuit.evalGates A x (gs₁ ++ gs₂) acc =
      OracleCircuit.evalGates A x gs₂ (OracleCircuit.evalGates A x gs₁ acc) := by
  induction gs₁ generalizing acc with
  | nil => rfl
  | cons g gs ih => simp only [List.cons_append, OracleCircuit.evalGates, ih]

/-- Evaluating additional gates preserves all earlier wire values in `acc`. -/
theorem evalGates_lookup_prefix (A : OracleCircuit.Word → Bool) (x : OracleCircuit.Word)
    (gs : List OracleCircuit.Gate) (acc : List Bool) {i : Nat} (hi : i < acc.length) :
    OracleCircuit.lookup (OracleCircuit.evalGates A x gs acc) i = OracleCircuit.lookup acc i := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
      dsimp only [OracleCircuit.evalGates]
      rw [ih (acc ++ [g.eval A x acc]) (by rw [List.length_append, List.length_singleton]; omega)]
      dsimp only [OracleCircuit.lookup]
      rw [List.getElem?_append_left hi]

/-- The final wire of `gs ++ [g]` evaluates to `g.eval A x (evalGates A x gs [])`. -/
theorem evalGates_snoc_last (A : OracleCircuit.Word → Bool) (x : OracleCircuit.Word)
    (gs : List OracleCircuit.Gate) (g : OracleCircuit.Gate) :
    OracleCircuit.lookup (OracleCircuit.evalGates A x (gs ++ [g]) []) gs.length =
      g.eval A x (OracleCircuit.evalGates A x gs []) := by
  rw [evalGates_append]
  dsimp only [OracleCircuit.evalGates, OracleCircuit.lookup]
  have hlen : (OracleCircuit.evalGates A x gs []).length = gs.length := by
    rw [evalGates_length, List.length_nil, Nat.zero_add]
  rw [← hlen, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some]

/-- Oracle independence: pure gate lists evaluate identically relative to any two oracles `A₁, A₂`. -/
theorem evalGates_oracle_indep (A₁ A₂ : OracleCircuit.Word → Bool) (x : OracleCircuit.Word)
    (gs : List OracleCircuit.Gate) (acc : List Bool) (hpure : gs.all isPureGate = true) :
    OracleCircuit.evalGates A₁ x gs acc = OracleCircuit.evalGates A₂ x gs acc := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hpure
      have hge : g.eval A₁ x acc = g.eval A₂ x acc := by
        cases g with
        | falsum | verum | input _ | neg _ | conj _ _ => rfl
        | oracle _ => cases hpure.1
      simp only [OracleCircuit.evalGates, hge]
      exact ih (acc ++ [g.eval A₂ x acc]) hpure.2

/-- Local syntactic quantifier-dependency level assigned to a single pure gate given earlier wire
dependency levels `acc`. -/
def gateDepLevelOf (Φ : PCNF) (acc : List Nat) : OracleCircuit.Gate → Nat
  | .falsum | .verum | .oracle _ => 0
  | .input i => levelOf Φ.qprefix i + 1
  | .neg i => acc.getD i 0
  | .conj i j => max (acc.getD i 0) (acc.getD j 0)

/-- Sequentially compute the syntactic quantifier-dependency level table for a gate list `gs`. -/
def gateDepLevelsAux (Φ : PCNF) : List OracleCircuit.Gate → List Nat → List Nat
  | [], acc => acc
  | g :: gs, acc => gateDepLevelsAux Φ gs (acc ++ [gateDepLevelOf Φ acc g])

/-- Syntactic quantifier-dependency level (`1`-indexed for input variables, `0` for constants) of
every wire in `gs` relative to `Φ.qprefix`. -/
def gateDepLevels (Φ : PCNF) (gs : List OracleCircuit.Gate) : List Nat :=
  gateDepLevelsAux Φ gs []

private theorem gateDepLevelsAux_length (Φ : PCNF) (gs : List OracleCircuit.Gate) (acc : List Nat) :
    (gateDepLevelsAux Φ gs acc).length = acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp only [gateDepLevelsAux, List.length_nil, Nat.add_zero]
  | cons g gs ih =>
      simp only [gateDepLevelsAux, ih, List.length_append, List.length_cons, List.length_nil]
      omega

/-- Length of `gateDepLevels Φ gs` equals `gs.length`. -/
theorem gateDepLevels_length (Φ : PCNF) (gs : List OracleCircuit.Gate) :
    (gateDepLevels Φ gs).length = gs.length := by
  simpa only [gateDepLevels, List.length_nil, Nat.zero_add] using gateDepLevelsAux_length Φ gs []

private theorem gateDepLevelsAux_append (Φ : PCNF) (gs₁ gs₂ : List OracleCircuit.Gate)
    (acc : List Nat) :
    gateDepLevelsAux Φ (gs₁ ++ gs₂) acc =
      gateDepLevelsAux Φ gs₂ (gateDepLevelsAux Φ gs₁ acc) := by
  induction gs₁ generalizing acc with
  | nil => rfl
  | cons g gs ih => simp only [List.cons_append, gateDepLevelsAux, ih]

private theorem gateDepLevelsAux_getD_prefix (Φ : PCNF) (gs : List OracleCircuit.Gate)
    (acc : List Nat) {i : Nat} (hi : i < acc.length) :
    (gateDepLevelsAux Φ gs acc).getD i 0 = acc.getD i 0 := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
      dsimp only [gateDepLevelsAux]
      rw [ih (acc ++ [gateDepLevelOf Φ acc g])
        (by rw [List.length_append, List.length_singleton]; omega)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- Appending gates preserves all earlier wire dependency levels in `gateDepLevels`. -/
theorem gateDepLevels_getD_append_left (Φ : PCNF) (gs₁ gs₂ : List OracleCircuit.Gate) {i : Nat}
    (hi : i < gs₁.length) :
    (gateDepLevels Φ (gs₁ ++ gs₂)).getD i 0 = (gateDepLevels Φ gs₁).getD i 0 := by
  dsimp only [gateDepLevels]
  rw [gateDepLevelsAux_append]
  exact gateDepLevelsAux_getD_prefix Φ gs₂ (gateDepLevelsAux Φ gs₁ [])
    (by rw [gateDepLevelsAux_length, List.length_nil, Nat.zero_add]; exact hi)

/-- Dependency level of the final wire in `gs ++ [g]`. -/
theorem gateDepLevels_snoc_last (Φ : PCNF) (gs : List OracleCircuit.Gate) (g : OracleCircuit.Gate) :
    (gateDepLevels Φ (gs ++ [g])).getD gs.length 0 = gateDepLevelOf Φ (gateDepLevels Φ gs) g := by
  dsimp only [gateDepLevels]
  rw [gateDepLevelsAux_append]
  dsimp only [gateDepLevelsAux]
  have hlen : (gateDepLevelsAux Φ gs []).length = gs.length := by
    rw [gateDepLevelsAux_length, List.length_nil, Nat.zero_add]
  rw [List.getD_eq_getElem?_getD, ← hlen, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

private theorem evalGates_getElem_eq (A : OracleCircuit.Word → Bool) (x : OracleCircuit.Word)
    (gs : List OracleCircuit.Gate) (i : Nat) (hi : i < gs.length) :
    OracleCircuit.lookup (OracleCircuit.evalGates A x gs []) i =
      (gs[i]'hi).eval A x (OracleCircuit.evalGates A x (gs.take i) []) := by
  have hsp : gs = gs.take i ++ [gs[i]'hi] ++ gs.drop (i + 1) := by
    rw [List.append_assoc, List.singleton_append, List.getElem_cons_drop, List.take_append_drop]
  have hlen : (gs.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
  conv_lhs => rw [hsp]
  rw [evalGates_append]
  rw [evalGates_lookup_prefix A x (gs.drop (i + 1)) _
    (by rw [evalGates_length, List.length_nil, Nat.zero_add, List.length_append,
          List.length_singleton, hlen]; omega)]
  simpa only [hlen] using evalGates_snoc_last A x (gs.take i) (gs[i]'hi)

private theorem gateDepLevels_getElem_eq (Φ : PCNF) (gs : List OracleCircuit.Gate)
    (i : Nat) (hi : i < gs.length) :
    (gateDepLevels Φ gs).getD i 0 =
      gateDepLevelOf Φ (gateDepLevels Φ (gs.take i)) (gs[i]'hi) := by
  have hsp : gs = gs.take i ++ [gs[i]'hi] ++ gs.drop (i + 1) := by
    rw [List.append_assoc, List.singleton_append, List.getElem_cons_drop, List.take_append_drop]
  have hlen : (gs.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
  conv_lhs => rw [hsp]
  rw [gateDepLevels_getD_append_left Φ (gs.take i ++ [gs[i]'hi]) (gs.drop (i + 1))
    (by rw [List.length_append, List.length_singleton, hlen]; omega)]
  simpa only [hlen] using gateDepLevels_snoc_last Φ (gs.take i) (gs[i]'hi)

private theorem evalGates_congr_depLevel (Φ : PCNF) (vc : Nat) (gs : List OracleCircuit.Gate)
    (hval : ∀ i : Fin gs.length, (gs[i.val]).valid vc i.val = true)
    (hpure : gs.all isPureGate = true)
    (hnonu : ∀ i : Fin gs.length, ∀ k : Nat, gs[i.val] = .input k →
      quantOf Φ.qprefix k ≠ some .univ)
    (k : Nat) {e₁ e₂ : QAssign}
    (he : ∀ x : Nat, quantOf Φ.qprefix x = some .exist → levelOf Φ.qprefix x < k → e₁ x = e₂ x)
    (hk_le : k ≤ Φ.qprefix.length) :
    ∀ i : Nat, i < gs.length → (gateDepLevels Φ gs).getD i 0 ≤ k →
      OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (assignToWord vc e₁) gs []) i =
        OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (assignToWord vc e₂) gs []) i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
      intro hi hdep
      rw [evalGates_getElem_eq emptyOracle _ gs i hi, evalGates_getElem_eq emptyOracle _ gs i hi]
      rw [gateDepLevels_getElem_eq Φ gs i hi] at hdep
      have hvi := hval ⟨i, hi⟩
      have hpi : isPureGate (gs[i]'hi) = true := List.all_eq_true.mp hpure _ (List.getElem_mem hi)
      have hpre_eq : ∀ j : Nat, j < i →
          (gateDepLevels Φ (gs.take i)).getD j 0 = (gateDepLevels Φ gs).getD j 0 := by
        intro j hj
        have hsp : gs = gs.take i ++ gs.drop i := (List.take_append_drop i gs).symm
        have hlt : j < (gs.take i).length := by rw [List.length_take_of_le (Nat.le_of_lt hi)]; exact hj
        conv_rhs => rw [hsp]
        exact (gateDepLevels_getD_append_left Φ (gs.take i) (gs.drop i) hlt).symm
      have hev_pre : ∀ (e : QAssign) (j : Nat), j < i →
          OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (assignToWord vc e) (gs.take i) []) j =
            OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (assignToWord vc e) gs []) j := by
        intro e j hj
        have hsp : gs = gs.take i ++ gs.drop i := (List.take_append_drop i gs).symm
        have hlt : j < (OracleCircuit.evalGates emptyOracle (assignToWord vc e) (gs.take i) []).length := by
          rw [evalGates_length, List.length_nil, Nat.zero_add, List.length_take_of_le (Nat.le_of_lt hi)]
          exact hj
        conv_rhs => rw [hsp]
        rw [evalGates_append]
        exact (evalGates_lookup_prefix emptyOracle _ (gs.drop i) _ hlt).symm
      cases hg : gs[i]'hi with
      | falsum => rfl
      | verum => rfl
      | input x =>
          rw [hg] at hvi hdep
          have hx_lt : x < vc := of_decide_eq_true hvi
          dsimp only [gateDepLevelOf] at hdep
          have hx_lev : levelOf Φ.qprefix x < k := by omega
          have hx_in : x ∈ prefixVars Φ.qprefix :=
            levelOf_lt_length_iff_mem_vars.mp (Nat.lt_of_lt_of_le hx_lev hk_le)
          have hqx : quantOf Φ.qprefix x = some .exist := by
            rcases hq : quantOf Φ.qprefix x with _ | q
            · exact False.elim ((quantOf_eq_none_iff_not_mem.mp hq) hx_in)
            · cases q with
              | exist => rfl
              | univ => exact False.elim (hnonu ⟨i, hi⟩ x hg hq)
          dsimp only [OracleCircuit.Gate.eval]
          rw [lookup_assignToWord e₁ hx_lt, lookup_assignToWord e₂ hx_lt]
          exact he x hqx hx_lev
      | neg s =>
          rw [hg] at hvi hdep
          have hs_lt : s < i := of_decide_eq_true hvi
          dsimp only [gateDepLevelOf] at hdep
          rw [hpre_eq s hs_lt] at hdep
          dsimp only [OracleCircuit.Gate.eval]
          rw [hev_pre e₁ s hs_lt, hev_pre e₂ s hs_lt, ih s hs_lt (Nat.lt_trans hs_lt hi) hdep]
      | conj s₁ s₂ =>
          rw [hg] at hvi hdep
          obtain ⟨hs₁, hs₂⟩ := of_decide_eq_true hvi
          dsimp only [gateDepLevelOf] at hdep
          rw [Nat.max_le, hpre_eq s₁ hs₁, hpre_eq s₂ hs₂] at hdep
          dsimp only [OracleCircuit.Gate.eval]
          rw [hev_pre e₁ s₁ hs₁, hev_pre e₂ s₁ hs₁, hev_pre e₁ s₂ hs₂, hev_pre e₂ s₂ hs₂,
            ih s₁ hs₁ (Nat.lt_trans hs₁ hi) hdep.1, ih s₂ hs₂ (Nat.lt_trans hs₂ hi) hdep.2]
      | oracle _ => rw [hg] at hpi; cases hpi

/-- **Pure Boolean Circuit Universal Strategy (`CircuitUnivStrategy Φ`):**
A shared topologically ordered, oracle-free Boolean DAG circuit computing a causal universal
strategy for every universal variable `u` of `Φ` from strictly outer existential inputs. -/
structure CircuitUnivStrategy (Φ : PCNF) where
  varCount : Nat
  varCount_ge : pcnfVarBound Φ ≤ varCount
  gates : List OracleCircuit.Gate
  gates_valid : ∀ i : Fin gates.length, (gates[i.val]).valid varCount i.val = true
  gates_pure : gates.all isPureGate = true
  inputs_non_univ : ∀ i : Fin gates.length, ∀ k : Nat, gates[i.val] = .input k →
    quantOf Φ.qprefix k ≠ some .univ
  univWire : Nat → Nat
  univWire_lt : ∀ u : Nat, quantOf Φ.qprefix u = some .univ → univWire u < gates.length
  univWire_dep : ∀ u : Nat, quantOf Φ.qprefix u = some .univ →
    (gateDepLevels Φ gates).getD (univWire u) 0 ≤ levelOf Φ.qprefix u

/-- Total gate count of a `CircuitUnivStrategy Φ`. -/
def CircuitUnivStrategy.size {Φ : PCNF} (S : CircuitUnivStrategy Φ) : Nat :=
  S.gates.length

/-- Single-output `OracleCircuit.Circuit` computing universal variable `u`'s response wire. -/
def CircuitUnivStrategy.toCircuit {Φ : PCNF} (S : CircuitUnivStrategy Φ) (u : Nat) :
    OracleCircuit.Circuit :=
  ⟨S.varCount, S.gates, S.univWire u⟩

/-- Every universal variable's extracted circuit `S.toCircuit u` is a valid pure Boolean circuit. -/
theorem CircuitUnivStrategy.toCircuit_isPure {Φ : PCNF} (S : CircuitUnivStrategy Φ) {u : Nat}
    (hu : quantOf Φ.qprefix u = some .univ) :
    IsPureCircuit (S.toCircuit u) :=
  ⟨⟨S.univWire_lt u hu, S.gates_valid⟩, S.gates_pure⟩

/-- Semantic `UnivStrategy Φ` induced by evaluating `S` on existential assignments. -/
def CircuitUnivStrategy.toUnivStrategy {Φ : PCNF} (S : CircuitUnivStrategy Φ) : UnivStrategy Φ where
  resp u e :=
    if quantOf Φ.qprefix u == some .univ then
      OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (assignToWord S.varCount e) S.gates [])
        (S.univWire u)
    else false
  respects_prefix u hu e₁ e₂ hag := by
    simp only [hu, beq_self_eq_true, ↓reduceIte]
    have hulev : levelOf Φ.qprefix u ≤ Φ.qprefix.length :=
      Nat.le_of_lt (levelOf_lt_length_iff_mem_vars.mpr (mem_vars_of_quantOf_eq_some hu))
    exact evalGates_congr_depLevel Φ S.varCount S.gates S.gates_valid S.gates_pure
      S.inputs_non_univ (levelOf Φ.qprefix u) hag hulev (S.univWire u) (S.univWire_lt u hu)
      (S.univWire_dep u hu)

/-- Predicate asserting that `S.toUnivStrategy` is a winning countermodel strategy for `Φ`. -/
def CircuitUnivStrategy.Winning {Φ : PCNF} (S : CircuitUnivStrategy Φ) : Prop :=
  S.toUnivStrategy.falsifies

/-- For every universal variable `u` and oracle `A`, evaluating `S.toCircuit u` under `A` agrees
identically with `S.toUnivStrategy.resp u`. -/
theorem CircuitUnivStrategy.eval_toCircuit_eq {Φ : PCNF} (S : CircuitUnivStrategy Φ)
    (A : OracleCircuit.Word → Bool) {u : Nat} (hu : quantOf Φ.qprefix u = some .univ)
    (e : QAssign) :
    OracleCircuit.evaluate A (S.toCircuit u) (assignToWord S.varCount e) =
      S.toUnivStrategy.resp u e := by
  dsimp only [OracleCircuit.evaluate, CircuitUnivStrategy.toCircuit,
    CircuitUnivStrategy.toUnivStrategy]
  simp only [hu, beq_self_eq_true, ↓reduceIte]
  rw [evalGates_oracle_indep A emptyOracle (assignToWord S.varCount e) S.gates [] S.gates_pure]

/-! ## Section 2: Theorem 1 (Part 2) — General Circuit `∀`-Strategy Extraction for `EF + ∀-red` -/

/-- Structural invariant for an incrementally constructed pure Boolean DAG over `Φ`. -/
private def PureDAGOK (Φ : PCNF) (gs : List OracleCircuit.Gate) : Prop :=
  (∀ i : Fin gs.length, (gs[i.val]).valid (pcnfVarBound Φ) i.val = true) ∧
  gs.all isPureGate = true ∧
  (∀ i : Fin gs.length, ∀ k : Nat, gs[i.val] = .input k → quantOf Φ.qprefix k ≠ some .univ)

private theorem pureDAGOK_snoc {Φ : PCNF} {gs : List OracleCircuit.Gate} {g : OracleCircuit.Gate}
    (hok : PureDAGOK Φ gs)
    (hg_val : g.valid (pcnfVarBound Φ) gs.length = true)
    (hg_pure : isPureGate g = true)
    (hg_nonu : ∀ k : Nat, g = .input k → quantOf Φ.qprefix k ≠ some .univ) :
    PureDAGOK Φ (gs ++ [g]) := by
  obtain ⟨hv, hp, hnu⟩ := hok
  refine ⟨fun ⟨i, hi⟩ => ?_, ?_, fun ⟨i, hi⟩ k hk => ?_⟩
  · rw [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
    · rw [List.getElem_append_left hlt]; exact hv ⟨i, hlt⟩
    · simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
      exact hg_val
  · simp only [List.all_append, hp, List.all_cons, hg_pure, List.all_nil, Bool.and_self]
  · rw [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
    · rw [List.getElem_append_left hlt] at hk; exact hnu ⟨i, hlt⟩ k hk
    · simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero] at hk
      exact hg_nonu k hk

private theorem pureDAGOK_init (Φ : PCNF) :
    PureDAGOK Φ [.falsum, .verum] := by
  refine ⟨fun ⟨i, hi⟩ => ?_, rfl, fun ⟨i, hi⟩ k hk => ?_⟩
  · rcases i with _ | _ | i
    · rfl
    · rfl
    · simp at hi
  · rcases i with _ | _ | i
    · cases hk
    · cases hk
    · simp at hi

/-- Compile a `PForm` into pure Boolean gates (reusing wire `0` for `⊥` and `wireOf v` for `.var v`,
encoding `α → β` as `¬(α ∧ ¬β)` in 3 gates). -/
def compilePFormPure (wireOf : Nat → Nat) :
    PForm → List OracleCircuit.Gate → List OracleCircuit.Gate × Nat
  | .bot, gs => (gs, 0)
  | .var v, gs => (gs, wireOf v)
  | .imp α β, gs =>
      let (gs₁, wα) := compilePFormPure wireOf α gs
      let (gs₂, wβ) := compilePFormPure wireOf β gs₁
      let nβ := gs₂.length
      let c := nβ + 1
      let out := nβ + 2
      (gs₂ ++ [.neg wβ, .conj wα nβ, .neg c], out)

private theorem compilePFormPure_spec {Φ : PCNF} (wireOf : Nat → Nat) (k : Nat) (e : QAssign)
    (ρ : Nat → Bool) :
    ∀ (φ : PForm) (gs : List OracleCircuit.Gate),
      PureDAGOK Φ gs →
      2 ≤ gs.length →
      OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gs []) 0 = false →
      (gateDepLevels Φ gs).getD 0 0 = 0 →
      (∀ v : Nat, φ.occursIn v = true →
        wireOf v < gs.length ∧
        (gateDepLevels Φ gs).getD (wireOf v) 0 ≤ k ∧
        OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gs [])
          (wireOf v) = ρ v) →
      let r := compilePFormPure wireOf φ gs
      ∃ ext : List OracleCircuit.Gate,
        r.1 = gs ++ ext ∧
        ext.length ≤ 3 * φ.formSize ∧
        PureDAGOK Φ r.1 ∧
        r.2 < r.1.length ∧
        (gateDepLevels Φ r.1).getD r.2 0 ≤ k ∧
        OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) r.1 []) r.2 =
          φ.eval ρ
  | .bot, gs, hok, hlen2, hw0, hd0, _ =>
      ⟨[], (List.append_nil gs).symm, by simp [PForm.formSize], hok,
        by dsimp only [compilePFormPure]; omega,
        by dsimp only [compilePFormPure]; rw [hd0]; exact Nat.zero_le k, hw0⟩
  | .var v, gs, hok, _, _, _, hvars => by
      obtain ⟨hlt, hdep, hev⟩ := hvars v (decide_eq_true rfl)
      exact ⟨[], (List.append_nil gs).symm, by simp [PForm.formSize], hok, hlt, hdep, hev⟩
  | .imp α β, gs, hok, hlen2, hw0, hd0, hvars => by
      have hα := compilePFormPure_spec wireOf k e ρ α gs hok hlen2 hw0 hd0 fun v hv =>
        hvars v (by simp only [PForm.occursIn, Bool.or_eq_true]; exact Or.inl hv)
      rcases hα with ⟨ext₁, heq₁, hlen₁, hok₁, hwα_lt, hwα_dep, hwα_ev⟩
      set gs₁ := (compilePFormPure wireOf α gs).1
      set wα := (compilePFormPure wireOf α gs).2
      have hpre₁_ev : ∀ i : Nat, i < gs.length →
          OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gs₁ []) i =
            OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gs []) i := by
        intro i hi
        rw [heq₁, evalGates_append]
        exact evalGates_lookup_prefix emptyOracle _ ext₁ _
          (by rw [evalGates_length, List.length_nil, Nat.zero_add]; exact hi)
      have hpre₁_dep : ∀ i : Nat, i < gs.length →
          (gateDepLevels Φ gs₁).getD i 0 = (gateDepLevels Φ gs).getD i 0 := fun i hi => by
        rw [heq₁]; exact gateDepLevels_getD_append_left Φ gs ext₁ hi
      have hlen₁_ge : 2 ≤ gs₁.length := by rw [heq₁, List.length_append]; omega
      have hβ := compilePFormPure_spec wireOf k e ρ β gs₁ hok₁ hlen₁_ge
        (by rw [hpre₁_ev 0 (by omega)]; exact hw0)
        (by rw [hpre₁_dep 0 (by omega)]; exact hd0)
        fun v hv => by
          obtain ⟨hlt, hdep, hev⟩ := hvars v (by simp only [PForm.occursIn, Bool.or_eq_true]; exact Or.inr hv)
          exact ⟨by rw [heq₁, List.length_append]; omega,
            by rw [hpre₁_dep (wireOf v) hlt]; exact hdep,
            by rw [hpre₁_ev (wireOf v) hlt]; exact hev⟩
      rcases hβ with ⟨ext₂, heq₂, hlen₂, hok₂, hwβ_lt, hwβ_dep, hwβ_ev⟩
      set gs₂ := (compilePFormPure wireOf β gs₁).1
      set wβ := (compilePFormPure wireOf β gs₁).2
      have hwα_lt₂ : wα < gs₂.length := by rw [heq₂, List.length_append]; omega
      have hwα_dep₂ : (gateDepLevels Φ gs₂).getD wα 0 ≤ k := by
        rw [heq₂, gateDepLevels_getD_append_left Φ gs₁ ext₂ hwα_lt]; exact hwα_dep
      have hwα_ev₂ : OracleCircuit.lookup
          (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gs₂ []) wα = α.eval ρ := by
        rw [heq₂, evalGates_append, evalGates_lookup_prefix emptyOracle _ ext₂ _
          (by rw [evalGates_length, List.length_nil, Nat.zero_add]; exact hwα_lt)]
        exact hwα_ev
      let nβ := gs₂.length
      let g₁ : OracleCircuit.Gate := .neg wβ
      let g₂ : OracleCircuit.Gate := .conj wα nβ
      let g₃ : OracleCircuit.Gate := .neg (nβ + 1)
      let gsA := gs₂ ++ [g₁]
      let gsB := gsA ++ [g₂]
      let gsC := gsB ++ [g₃]
      have hokA : PureDAGOK Φ gsA :=
        pureDAGOK_snoc hok₂ (decide_eq_true hwβ_lt) rfl (fun _ h => by dsimp only [g₁] at h; cases h)
      have hokB : PureDAGOK Φ gsB := pureDAGOK_snoc hokA
        (by dsimp only [gsA, g₂, OracleCircuit.Gate.valid]; rw [List.length_append, List.length_singleton]
            exact decide_eq_true ⟨by omega, by omega⟩) rfl (fun _ h => by dsimp only [g₂] at h; cases h)
      have hokC : PureDAGOK Φ gsC := pureDAGOK_snoc hokB
        (by dsimp only [gsB, gsA, g₃, OracleCircuit.Gate.valid]
            simp only [List.length_append, List.length_singleton]
            exact decide_eq_true (by omega)) rfl (fun _ h => by dsimp only [g₃] at h; cases h)
      have hgsC_eq : gs₂ ++ [g₁, g₂, g₃] = gsC := by simp only [gsC, gsB, gsA, List.append_assoc]; rfl
      have hdepA : (gateDepLevels Φ gsA).getD nβ 0 ≤ k := by
        dsimp only [gsA, nβ]; rw [gateDepLevels_snoc_last]; exact hwβ_dep
      have hdepB : (gateDepLevels Φ gsB).getD (nβ + 1) 0 ≤ k := by
        have hlenA : gsA.length = nβ + 1 := by simp only [gsA, nβ, List.length_append, List.length_singleton]
        dsimp only [gsB]; rw [← hlenA, gateDepLevels_snoc_last]
        dsimp only [g₂, gateDepLevelOf]
        rw [Nat.max_le]
        exact ⟨by rw [gateDepLevels_getD_append_left Φ gs₂ [g₁] hwα_lt₂]; exact hwα_dep₂, hdepA⟩
      have hdepC : (gateDepLevels Φ gsC).getD (nβ + 2) 0 ≤ k := by
        have hlenB : gsB.length = nβ + 2 := by
          simp only [gsB, gsA, nβ, List.length_append, List.length_singleton]
        dsimp only [gsC]; rw [← hlenB, gateDepLevels_snoc_last]; exact hdepB
      have hevA : OracleCircuit.lookup
          (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gsA []) nβ = !β.eval ρ := by
        dsimp only [gsA, nβ]; rw [evalGates_snoc_last]; dsimp only [g₁, OracleCircuit.Gate.eval]; rw [hwβ_ev]
      have hevB : OracleCircuit.lookup
          (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gsB []) (nβ + 1) =
          (α.eval ρ && !β.eval ρ) := by
        have hlenA : gsA.length = nβ + 1 := by simp only [gsA, nβ, List.length_append, List.length_singleton]
        dsimp only [gsB]; rw [← hlenA, evalGates_snoc_last]
        dsimp only [g₂, OracleCircuit.Gate.eval]
        have hwα_A : OracleCircuit.lookup
            (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gsA []) wα = α.eval ρ := by
          dsimp only [gsA]; rw [evalGates_append, evalGates_lookup_prefix emptyOracle _ [g₁] _
            (by rw [evalGates_length, List.length_nil, Nat.zero_add]; exact hwα_lt₂)]
          exact hwα_ev₂
        rw [hwα_A, hevA]
      have hevC : OracleCircuit.lookup
          (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gsC []) (nβ + 2) =
          (α.imp β).eval ρ := by
        have hlenB : gsB.length = nβ + 2 := by
          simp only [gsB, gsA, nβ, List.length_append, List.length_singleton]
        dsimp only [gsC]; rw [← hlenB, evalGates_snoc_last]
        dsimp only [g₃, OracleCircuit.Gate.eval]
        rw [hevB]; simp only [PForm.eval]
        cases α.eval ρ <;> cases β.eval ρ <;> rfl
      refine ⟨ext₁ ++ ext₂ ++ [g₁, g₂, g₃], ?_, ?_, ?_, ?_, ?_, ?_⟩
      · change gs₂ ++ [g₁, g₂, g₃] = gs ++ (ext₁ ++ ext₂ ++ [g₁, g₂, g₃])
        rw [heq₂, heq₁]; simp only [List.append_assoc]
      · simp only [List.length_append, List.length_cons, List.length_nil, PForm.formSize]; omega
      · change PureDAGOK Φ (gs₂ ++ [g₁, g₂, g₃]); rwa [hgsC_eq]
      · change nβ + 2 < (gs₂ ++ [g₁, g₂, g₃]).length
        simp only [nβ, List.length_append, List.length_cons, List.length_nil]; omega
      · change (gateDepLevels Φ (gs₂ ++ [g₁, g₂, g₃])).getD (nβ + 2) 0 ≤ k; rwa [hgsC_eq]
      · change OracleCircuit.lookup
            (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) (gs₂ ++ [g₁, g₂, g₃]) [])
            (nβ + 2) = (α.imp β).eval ρ
        rwa [hgsC_eq]

/-- Compile all extension definitions `defs[j]` whose transitive quantifier dependency level
`extDepLevel Φ base defs (base + j)` equals `k`, in ascending index order `j = off, off+1, ...`. -/
def compileExtsAtLevel (Φ : PCNF) (base : Nat) (allDefs : List PForm) (k : Nat) :
    Nat → List PForm → (Nat → Nat) → List OracleCircuit.Gate → List OracleCircuit.Gate × (Nat → Nat)
  | _, [], wireOf, gs => (gs, wireOf)
  | j, D :: rest, wireOf, gs =>
      if extDepLevel Φ base allDefs (base + j) == k then
        let (gs', w) := compilePFormPure wireOf D gs
        let wireOf' : Nat → Nat := fun v => if v = base + j then w else wireOf v
        compileExtsAtLevel Φ base allDefs k (j + 1) rest wireOf' gs'
      else
        compileExtsAtLevel Φ base allDefs k (j + 1) rest wireOf gs

/-- Sum of `3 * D.formSize` over extension definitions in `ds` (starting at index `j`) whose
dependency level equals `k`. -/
def extLevelGateBudget (Φ : PCNF) (base : Nat) (allDefs : List PForm) (k : Nat) :
    Nat → List PForm → Nat
  | _, [] => 0
  | j, D :: rest =>
      (if extDepLevel Φ base allDefs (base + j) == k then 3 * D.formSize else 0) +
        extLevelGateBudget Φ base allDefs k (j + 1) rest

/-- Compile the priority-MUX chain scanning `steps` for the first falsified `∀-red` step on
universal variable `u`, returning `(gs', aliveWire', outWire')`. -/
def compileUnivRedMux (u : Nat) (wireOf : Nat → Nat) :
    List QEFStep → Nat → Nat → List OracleCircuit.Gate → List OracleCircuit.Gate × Nat × Nat
  | [], alive, out, gs => (gs, alive, out)
  | .prop _ :: ss, alive, out, gs => compileUnivRedMux u wireOf ss alive out gs
  | .univRed u' b _ concl :: ss, alive, out, gs =>
      if u' == u then
        let (gs₁, wc) := compilePFormPure wireOf concl gs
        let wFal := gs₁.length
        let wFire := wFal + 1
        let wAlive' := wFal + 2
        if b then
          let wNo := wFal + 3
          let wNf := wFal + 4
          let wAnd := wFal + 5
          let wOut' := wFal + 6
          let gs₂ := gs₁ ++
            [.neg wc, .conj alive wFal, .conj alive wc,
             .neg out, .neg wFire, .conj wNo wNf, .neg wAnd]
          compileUnivRedMux u wireOf ss wAlive' wOut' gs₂
        else
          let gs₂ := gs₁ ++ [.neg wc, .conj alive wFal, .conj alive wc]
          compileUnivRedMux u wireOf ss wAlive' out gs₂
      else
        compileUnivRedMux u wireOf ss alive out gs

/-- Gate budget for `compileUnivRedMux u` over `steps`. -/
def univRedMuxBudget (u : Nat) : List QEFStep → Nat
  | [] => 0
  | .prop _ :: ss => univRedMuxBudget u ss
  | .univRed u' _ _ concl :: ss =>
      (if u' == u then 3 * concl.formSize + 7 else 0) + univRedMuxBudget u ss

private theorem compileUnivRedMux_spec {Φ : PCNF} (u : Nat) (wireOf : Nat → Nat) (k : Nat)
    (e : QAssign) (ρ : Nat → Bool) :
    ∀ (steps : List QEFStep) (alive out : Nat) (gs : List OracleCircuit.Gate),
      PureDAGOK Φ gs →
      2 ≤ gs.length →
      OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gs []) 0 = false →
      (gateDepLevels Φ gs).getD 0 0 = 0 →
      alive < gs.length → out < gs.length →
      (gateDepLevels Φ gs).getD alive 0 ≤ k →
      (gateDepLevels Φ gs).getD out 0 ≤ k →
      (∀ s ∈ steps, ∀ b idx concl, s = .univRed u b idx concl →
        ∀ v : Nat, concl.occursIn v = true →
          wireOf v < gs.length ∧
          (gateDepLevels Φ gs).getD (wireOf v) 0 ≤ k ∧
          OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gs [])
            (wireOf v) = ρ v) →
      let r := compileUnivRedMux u wireOf steps alive out gs
      ∃ ext : List OracleCircuit.Gate,
        r.1 = gs ++ ext ∧
        ext.length ≤ univRedMuxBudget u steps ∧
        PureDAGOK Φ r.1 ∧
        r.2.2 < r.1.length ∧
        (gateDepLevels Φ r.1).getD r.2.2 0 ≤ k ∧
        (OracleCircuit.lookup
            (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gs []) alive = true →
         OracleCircuit.lookup
            (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gs []) out = false →
         OracleCircuit.lookup
            (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) r.1 []) r.2.2 =
           (firstFalsifiedQEF u ρ steps).getD false) ∧
        (OracleCircuit.lookup
            (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gs []) alive = false →
         OracleCircuit.lookup
            (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) r.1 []) r.2.2 =
           OracleCircuit.lookup
            (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gs []) out)
  | [], alive, out, gs, hok, _, _, _, _, hout, _, hdout, _ =>
      ⟨[], (List.append_nil gs).symm, Nat.le_refl 0, hok, hout, hdout,
        fun _ ho => ho, fun _ => rfl⟩
  | .prop _ :: ss, alive, out, gs, hok, hlen2, hw0, hd0, hal, hout, hdal, hdout, hvars =>
      compileUnivRedMux_spec u wireOf k e ρ ss alive out gs hok hlen2 hw0 hd0 hal hout hdal hdout
        (fun s hs => hvars s (List.mem_cons_of_mem _ hs))
  | .univRed u' b idx concl :: ss, alive, out, gs, hok, hlen2, hw0, hd0, hal, hout, hdal, hdout, hvars => by
      by_cases hu' : u' = u
      · subst hu'
        have hcp := compilePFormPure_spec wireOf k e ρ concl gs hok hlen2 hw0 hd0
          (hvars _ List.mem_cons_self b idx concl rfl)
        rcases hcp with ⟨ext₁, heq₁, hlen₁, hok₁, hwc_lt, hwc_dep, hwc_ev⟩
        set gs₁ := (compilePFormPure wireOf concl gs).1
        set wc := (compilePFormPure wireOf concl gs).2
        have hpre₁_ev : ∀ i : Nat, i < gs.length →
            OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gs₁ []) i =
              OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gs []) i := by
          intro i hi; rw [heq₁, evalGates_append]
          exact evalGates_lookup_prefix emptyOracle _ ext₁ _
            (by rw [evalGates_length, List.length_nil, Nat.zero_add]; exact hi)
        have hpre₁_dep : ∀ i : Nat, i < gs.length →
            (gateDepLevels Φ gs₁).getD i 0 = (gateDepLevels Φ gs).getD i 0 := fun i hi => by
          rw [heq₁]; exact gateDepLevels_getD_append_left Φ gs ext₁ hi
        let wFal := gs₁.length
        let wFire := wFal + 1
        let wAlive' := wFal + 2
        have hal₁ : alive < gs₁.length := by rw [heq₁, List.length_append]; omega
        have hout₁ : out < gs₁.length := by rw [heq₁, List.length_append]; omega
        have hdal₁ : (gateDepLevels Φ gs₁).getD alive 0 ≤ k := by rw [hpre₁_dep alive hal]; exact hdal
        have hdout₁ : (gateDepLevels Φ gs₁).getD out 0 ≤ k := by rw [hpre₁_dep out hout]; exact hdout
        have heval_al : OracleCircuit.lookup
            (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gs₁ []) alive =
            OracleCircuit.lookup
              (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gs []) alive :=
          hpre₁_ev alive hal
        have heval_out : OracleCircuit.lookup
            (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gs₁ []) out =
            OracleCircuit.lookup
              (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gs []) out :=
          hpre₁_ev out hout
        let gsA := gs₁ ++ [.neg wc]
        let gsB := gsA ++ [.conj alive wFal]
        let gsC := gsB ++ [.conj alive wc]
        have hokA : PureDAGOK Φ gsA :=
          pureDAGOK_snoc hok₁ (decide_eq_true hwc_lt) rfl (fun _ h => by cases h)
        have hokB : PureDAGOK Φ gsB := pureDAGOK_snoc hokA
          (by dsimp only [gsA, OracleCircuit.Gate.valid]; rw [List.length_append, List.length_singleton]
              exact decide_eq_true ⟨by omega, by omega⟩) rfl (fun _ h => by cases h)
        have hokC : PureDAGOK Φ gsC := pureDAGOK_snoc hokB
          (by dsimp only [gsB, gsA, OracleCircuit.Gate.valid]
              simp only [List.length_append, List.length_singleton]
              exact decide_eq_true ⟨by omega, by omega⟩) rfl (fun _ h => by cases h)
        have hgsC_eq : gs₁ ++ [.neg wc, .conj alive wFal, .conj alive wc] = gsC := by
          simp only [gsC, gsB, gsA, List.append_assoc]; rfl
        have hdepA : (gateDepLevels Φ gsA).getD wFal 0 ≤ k := by
          dsimp only [gsA, wFal]; rw [gateDepLevels_snoc_last]; exact hwc_dep
        have hdepB : (gateDepLevels Φ gsB).getD wFire 0 ≤ k := by
          have hlenA : gsA.length = wFire := by
            simp only [gsA, wFire, wFal, List.length_append, List.length_singleton]
          dsimp only [gsB]; rw [← hlenA, gateDepLevels_snoc_last]; dsimp only [gateDepLevelOf]
          rw [Nat.max_le]
          exact ⟨by rw [gateDepLevels_getD_append_left Φ gs₁ [.neg wc] hal₁]; exact hdal₁, hdepA⟩
        have hdepC : (gateDepLevels Φ gsC).getD wAlive' 0 ≤ k := by
          have hlenB : gsB.length = wAlive' := by
            simp only [gsB, gsA, wAlive', wFal, List.length_append, List.length_singleton]
          dsimp only [gsC]; rw [← hlenB, gateDepLevels_snoc_last]; dsimp only [gateDepLevelOf]
          rw [Nat.max_le]
          have hgsB_eq : gsB = gs₁ ++ [.neg wc, .conj alive wFal] := by
            simp only [gsB, gsA, List.append_assoc]; rfl
          exact ⟨by rw [hgsB_eq, gateDepLevels_getD_append_left Φ gs₁ _ hal₁]; exact hdal₁,
            by rw [hgsB_eq, gateDepLevels_getD_append_left Φ gs₁ _ hwc_lt]; exact hwc_dep⟩
        have hevA : OracleCircuit.lookup
            (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gsA []) wFal =
            !concl.eval ρ := by
          dsimp only [gsA, wFal]; rw [evalGates_snoc_last]; dsimp only [OracleCircuit.Gate.eval]
          rw [hwc_ev]
        have hevB : OracleCircuit.lookup
            (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gsB []) wFire =
            (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gs []) alive &&
              !concl.eval ρ) := by
          have hlenA : gsA.length = wFire := by
            simp only [gsA, wFire, wFal, List.length_append, List.length_singleton]
          dsimp only [gsB]; rw [← hlenA, evalGates_snoc_last]; dsimp only [OracleCircuit.Gate.eval]
          have halA : OracleCircuit.lookup
              (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gsA []) alive =
              OracleCircuit.lookup
                (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gs []) alive := by
            dsimp only [gsA]; rw [evalGates_append, evalGates_lookup_prefix emptyOracle _ [.neg wc] _
              (by rw [evalGates_length, List.length_nil, Nat.zero_add]; exact hal₁)]
            exact heval_al
          rw [halA, hevA]
        have hevC : OracleCircuit.lookup
            (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gsC []) wAlive' =
            (OracleCircuit.lookup
                (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gs []) alive &&
              concl.eval ρ) := by
          have hlenB : gsB.length = wAlive' := by
            simp only [gsB, gsA, wAlive', wFal, List.length_append, List.length_singleton]
          have hgsB_eq : gsB = gs₁ ++ [.neg wc, .conj alive wFal] := by
            simp only [gsB, gsA, List.append_assoc]; rfl
          dsimp only [gsC]; rw [← hlenB, evalGates_snoc_last]; dsimp only [OracleCircuit.Gate.eval]
          have halB : OracleCircuit.lookup
              (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gsB []) alive =
              OracleCircuit.lookup
                (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gs []) alive := by
            rw [hgsB_eq, evalGates_append, evalGates_lookup_prefix emptyOracle _ _ _
              (by rw [evalGates_length, List.length_nil, Nat.zero_add]; exact hal₁)]
            exact heval_al
          have hwcB : OracleCircuit.lookup
              (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gsB []) wc =
              concl.eval ρ := by
            rw [hgsB_eq, evalGates_append, evalGates_lookup_prefix emptyOracle _ _ _
              (by rw [evalGates_length, List.length_nil, Nat.zero_add]; exact hwc_lt)]
            exact hwc_ev
          rw [halB, hwcB]
        cases b with
        | false =>
            have hpreC_ev : ∀ i : Nat, i < gs₁.length →
                OracleCircuit.lookup
                    (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gsC []) i =
                  OracleCircuit.lookup
                    (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gs₁ []) i := by
              intro i hi; rw [← hgsC_eq, evalGates_append]
              exact evalGates_lookup_prefix emptyOracle _ _ _
                (by rw [evalGates_length, List.length_nil, Nat.zero_add]; exact hi)
            have hpreC_dep : ∀ i : Nat, i < gs₁.length →
                (gateDepLevels Φ gsC).getD i 0 = (gateDepLevels Φ gs₁).getD i 0 := fun i hi => by
              rw [← hgsC_eq]; exact gateDepLevels_getD_append_left Φ gs₁ _ hi
            have hih := compileUnivRedMux_spec u' wireOf k e ρ ss wAlive' out gsC hokC
              (by rw [← hgsC_eq, List.length_append, heq₁, List.length_append]; omega)
              (by rw [hpreC_ev 0 (by rw [heq₁, List.length_append]; omega), hpre₁_ev 0 (by omega)]; exact hw0)
              (by rw [hpreC_dep 0 (by rw [heq₁, List.length_append]; omega), hpre₁_dep 0 (by omega)]; exact hd0)
              (by rw [← hgsC_eq, List.length_append]
                  simp only [wAlive', wFal, List.length_cons, List.length_nil]; omega)
              (by rw [← hgsC_eq, List.length_append]; omega)
              hdepC (by rw [hpreC_dep out hout₁]; exact hdout₁)
              (fun s hs b' idx' c' hseq v hv => by
                obtain ⟨hlt, hdp, hev⟩ := hvars s (List.mem_cons_of_mem _ hs) b' idx' c' hseq v hv
                have hlt₁ : wireOf v < gs₁.length := by rw [heq₁, List.length_append]; omega
                exact ⟨by rw [← hgsC_eq, List.length_append]; omega,
                  by rw [hpreC_dep _ hlt₁, hpre₁_dep _ hlt]; exact hdp,
                  by rw [hpreC_ev _ hlt₁, hpre₁_ev _ hlt]; exact hev⟩)
            rcases hih with ⟨ext₂, heq₂, hlen₂, hok₂, hout₂, hdout₂, htr₂, hfl₂⟩
            dsimp only [compileUnivRedMux]
            simp only [beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
            refine ⟨ext₁ ++ [.neg wc, .conj alive wFal, .conj alive wc] ++ ext₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hgsC_eq, heq₂, ← hgsC_eq, heq₁]; simp only [List.append_assoc]
            · simp only [univRedMuxBudget, beq_self_eq_true, ↓reduceIte, List.length_append,
                List.length_cons, List.length_nil]
              omega
            · rwa [hgsC_eq]
            · rwa [hgsC_eq]
            · rwa [hgsC_eq]
            · intro halT houtF
              rw [hgsC_eq]
              dsimp only [firstFalsifiedQEF]
              cases hc : concl.eval ρ with
              | false =>
                  simp only [decide_true, Bool.not_false, Bool.and_self, ↓reduceIte, Option.getD_some]
                  have halC : OracleCircuit.lookup
                      (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gsC [])
                        wAlive' = false := by
                    rw [hevC, halT, hc]; rfl
                  rw [hfl₂ halC, hpreC_ev out hout₁, heval_out, houtF]
              | true =>
                  simp only [decide_true, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                  have halC : OracleCircuit.lookup
                      (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gsC [])
                        wAlive' = true := by
                    rw [hevC, halT, hc]; rfl
                  have houtC : OracleCircuit.lookup
                      (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gsC [])
                        out = false := by
                    rw [hpreC_ev out hout₁, heval_out, houtF]
                  exact htr₂ halC houtC
            · intro halF
              rw [hgsC_eq]
              have halC : OracleCircuit.lookup
                  (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gsC [])
                    wAlive' = false := by
                rw [hevC, halF]; rfl
              rw [hfl₂ halC, hpreC_ev out hout₁, heval_out]
        | true =>
            let wNo := wFal + 3
            let wNf := wFal + 4
            let wAnd := wFal + 5
            let wOut' := wFal + 6
            let gsD := gsC ++ [.neg out]
            let gsE := gsD ++ [.neg wFire]
            let gsF := gsE ++ [.conj wNo wNf]
            let gsG := gsF ++ [.neg wAnd]
            have hlenC : gsC.length = wNo := by
              simp only [gsC, gsB, gsA, wNo, wFal, List.length_append, List.length_singleton]
            have hlenD : gsD.length = wNf := by
              simp only [gsD, List.length_append, List.length_singleton, hlenC, wNf, wNo]
            have hlenE : gsE.length = wAnd := by
              simp only [gsE, List.length_append, List.length_singleton, hlenD, wAnd, wNf]
            have hlenF : gsF.length = wOut' := by
              simp only [gsF, List.length_append, List.length_singleton, hlenE, wOut', wAnd]
            have hokD : PureDAGOK Φ gsD := pureDAGOK_snoc hokC
              (by dsimp only [OracleCircuit.Gate.valid]; rw [hlenC]; exact decide_eq_true (by omega))
              rfl (fun _ h => by cases h)
            have hokE : PureDAGOK Φ gsE := pureDAGOK_snoc hokD
              (by dsimp only [OracleCircuit.Gate.valid]; rw [hlenD]; exact decide_eq_true (by omega))
              rfl (fun _ h => by cases h)
            have hokF : PureDAGOK Φ gsF := pureDAGOK_snoc hokE
              (by dsimp only [OracleCircuit.Gate.valid]; rw [hlenE]; exact decide_eq_true ⟨by omega, by omega⟩)
              rfl (fun _ h => by cases h)
            have hokG : PureDAGOK Φ gsG := pureDAGOK_snoc hokF
              (by dsimp only [OracleCircuit.Gate.valid]; rw [hlenF]; exact decide_eq_true (by omega))
              rfl (fun _ h => by cases h)
            have hgsG_eq : gs₁ ++ [.neg wc, .conj alive wFal, .conj alive wc,
                .neg out, .neg wFire, .conj wNo wNf, .neg wAnd] = gsG := by
              simp only [gsG, gsF, gsE, gsD, gsC, gsB, gsA, List.append_assoc]; rfl
            have hdepD : (gateDepLevels Φ gsD).getD wNo 0 ≤ k := by
              dsimp only [gsD]; rw [← hlenC, gateDepLevels_snoc_last]; dsimp only [gateDepLevelOf]
              rw [← hgsC_eq, gateDepLevels_getD_append_left Φ gs₁ _ hout₁]; exact hdout₁
            have hdepE : (gateDepLevels Φ gsE).getD wNf 0 ≤ k := by
              dsimp only [gsE]; rw [← hlenD, gateDepLevels_snoc_last]; dsimp only [gateDepLevelOf]
              have hltB : wFire < gsB.length := by
                simp only [gsB, gsA, wFire, wFal, List.length_append, List.length_singleton]; omega
              have hgsD_B : gsD = gsB ++ [.conj alive wc, .neg out] := by
                simp only [gsD, gsC, List.append_assoc]; rfl
              rw [hgsD_B, gateDepLevels_getD_append_left Φ gsB _ hltB]; exact hdepB
            have hdepF : (gateDepLevels Φ gsF).getD wAnd 0 ≤ k := by
              dsimp only [gsF]; rw [← hlenE, gateDepLevels_snoc_last]; dsimp only [gateDepLevelOf]
              rw [Nat.max_le]
              exact ⟨by rw [gateDepLevels_getD_append_left Φ gsD _ (by omega)]; exact hdepD, hdepE⟩
            have hdepG_out : (gateDepLevels Φ gsG).getD wOut' 0 ≤ k := by
              dsimp only [gsG]; rw [← hlenF, gateDepLevels_snoc_last]; exact hdepF
            have hdepG_al : (gateDepLevels Φ gsG).getD wAlive' 0 ≤ k := by
              have hgsG_C : gsG = gsC ++ [.neg out, .neg wFire, .conj wNo wNf, .neg wAnd] := by
                simp only [gsG, gsF, gsE, gsD, List.append_assoc]; rfl
              rw [hgsG_C, gateDepLevels_getD_append_left Φ gsC _ (by omega)]; exact hdepC
            have hevD : OracleCircuit.lookup
                (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gsD []) wNo =
                !(OracleCircuit.lookup
                    (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gs []) out) := by
              dsimp only [gsD]; rw [← hlenC, evalGates_snoc_last]; dsimp only [OracleCircuit.Gate.eval]
              rw [← hgsC_eq, evalGates_append, evalGates_lookup_prefix emptyOracle _ _ _
                (by rw [evalGates_length, List.length_nil, Nat.zero_add]; exact hout₁), heval_out]
            have hevE : OracleCircuit.lookup
                (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gsE []) wNf =
                !(OracleCircuit.lookup
                    (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gs []) alive &&
                  !concl.eval ρ) := by
              dsimp only [gsE]; rw [← hlenD, evalGates_snoc_last]; dsimp only [OracleCircuit.Gate.eval]
              have hgsD_B : gsD = gsB ++ [.conj alive wc, .neg out] := by
                simp only [gsD, gsC, List.append_assoc]; rfl
              have hltB : wFire < gsB.length := by
                simp only [gsB, gsA, wFire, wFal, List.length_append, List.length_singleton]; omega
              rw [hgsD_B, evalGates_append, evalGates_lookup_prefix emptyOracle _ _ _
                (by rw [evalGates_length, List.length_nil, Nat.zero_add]; exact hltB), hevB]
            have hevF : OracleCircuit.lookup
                (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gsF []) wAnd =
                (!(OracleCircuit.lookup
                    (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gs []) out) &&
                 !(OracleCircuit.lookup
                    (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gs []) alive &&
                   !concl.eval ρ)) := by
              dsimp only [gsF]; rw [← hlenE, evalGates_snoc_last]; dsimp only [OracleCircuit.Gate.eval]
              have hnoE : OracleCircuit.lookup
                  (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gsE []) wNo =
                  !(OracleCircuit.lookup
                    (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gs []) out) := by
                dsimp only [gsE]; rw [evalGates_append, evalGates_lookup_prefix emptyOracle _ _ _
                  (by rw [evalGates_length, List.length_nil, Nat.zero_add]; omega), hevD]
              rw [hnoE, hevE]
            have hevG_out : OracleCircuit.lookup
                (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gsG []) wOut' =
                (OracleCircuit.lookup
                    (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gs []) out ||
                 (OracleCircuit.lookup
                    (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gs []) alive &&
                   !concl.eval ρ)) := by
              dsimp only [gsG]; rw [← hlenF, evalGates_snoc_last]; dsimp only [OracleCircuit.Gate.eval]
              rw [hevF]
              cases OracleCircuit.lookup
                  (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gs []) out <;>
                cases OracleCircuit.lookup
                  (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gs []) alive <;>
                cases concl.eval ρ <;> rfl
            have hevG_al : OracleCircuit.lookup
                (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gsG []) wAlive' =
                (OracleCircuit.lookup
                    (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gs []) alive &&
                  concl.eval ρ) := by
              have hgsG_C : gsG = gsC ++ [.neg out, .neg wFire, .conj wNo wNf, .neg wAnd] := by
                simp only [gsG, gsF, gsE, gsD, List.append_assoc]; rfl
              rw [hgsG_C, evalGates_append, evalGates_lookup_prefix emptyOracle _ _ _
                (by rw [evalGates_length, List.length_nil, Nat.zero_add]; omega), hevC]
            have hpreG_ev : ∀ i : Nat, i < gs₁.length →
                OracleCircuit.lookup
                    (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gsG []) i =
                  OracleCircuit.lookup
                    (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gs₁ []) i := by
              intro i hi; rw [← hgsG_eq, evalGates_append]
              exact evalGates_lookup_prefix emptyOracle _ _ _
                (by rw [evalGates_length, List.length_nil, Nat.zero_add]; exact hi)
            have hpreG_dep : ∀ i : Nat, i < gs₁.length →
                (gateDepLevels Φ gsG).getD i 0 = (gateDepLevels Φ gs₁).getD i 0 := fun i hi => by
              rw [← hgsG_eq]; exact gateDepLevels_getD_append_left Φ gs₁ _ hi
            have hih := compileUnivRedMux_spec u' wireOf k e ρ ss wAlive' wOut' gsG hokG
              (by rw [← hgsG_eq, List.length_append, heq₁, List.length_append]; omega)
              (by rw [hpreG_ev 0 (by rw [heq₁, List.length_append]; omega), hpre₁_ev 0 (by omega)]; exact hw0)
              (by rw [hpreG_dep 0 (by rw [heq₁, List.length_append]; omega), hpre₁_dep 0 (by omega)]; exact hd0)
              (by rw [← hgsG_eq, List.length_append]
                  simp only [wAlive', wFal, List.length_cons, List.length_nil]; omega)
              (by rw [← hgsG_eq, List.length_append]
                  simp only [wOut', wFal, List.length_cons, List.length_nil]; omega)
              hdepG_al hdepG_out
              (fun s hs b' idx' c' hseq v hv => by
                obtain ⟨hlt, hdp, hev⟩ := hvars s (List.mem_cons_of_mem _ hs) b' idx' c' hseq v hv
                have hlt₁ : wireOf v < gs₁.length := by rw [heq₁, List.length_append]; omega
                exact ⟨by rw [← hgsG_eq, List.length_append]; omega,
                  by rw [hpreG_dep _ hlt₁, hpre₁_dep _ hlt]; exact hdp,
                  by rw [hpreG_ev _ hlt₁, hpre₁_ev _ hlt]; exact hev⟩)
            rcases hih with ⟨ext₂, heq₂, hlen₂, hok₂, hout₂, hdout₂, htr₂, hfl₂⟩
            dsimp only [compileUnivRedMux]
            simp only [beq_self_eq_true, ↓reduceIte]
            refine ⟨ext₁ ++ [.neg wc, .conj alive wFal, .conj alive wc,
              .neg out, .neg wFire, .conj wNo wNf, .neg wAnd] ++ ext₂,
              ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hgsG_eq, heq₂, ← hgsG_eq, heq₁]; simp only [List.append_assoc]
            · simp only [univRedMuxBudget, beq_self_eq_true, ↓reduceIte, List.length_append,
                List.length_cons, List.length_nil]
              omega
            · rwa [hgsG_eq]
            · rwa [hgsG_eq]
            · rwa [hgsG_eq]
            · intro halT houtF
              rw [hgsG_eq]
              dsimp only [firstFalsifiedQEF]
              cases hc : concl.eval ρ with
              | false =>
                  simp only [decide_true, Bool.not_false, Bool.and_self, ↓reduceIte, Option.getD_some]
                  have halG : OracleCircuit.lookup
                      (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gsG [])
                        wAlive' = false := by
                    rw [hevG_al, halT, hc]; rfl
                  rw [hfl₂ halG, hevG_out, halT, houtF, hc]; rfl
              | true =>
                  simp only [decide_true, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                  have halG : OracleCircuit.lookup
                      (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gsG [])
                        wAlive' = true := by
                    rw [hevG_al, halT, hc]; rfl
                  have houtG : OracleCircuit.lookup
                      (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gsG [])
                        wOut' = false := by
                    rw [hevG_out, halT, houtF, hc]; rfl
                  exact htr₂ halG houtG
            · intro halF
              rw [hgsG_eq]
              have halG : OracleCircuit.lookup
                  (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gsG [])
                    wAlive' = false := by
                rw [hevG_al, halF]; rfl
              rw [hfl₂ halG, hevG_out, halF]
              cases OracleCircuit.lookup
                (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gs []) out <;> rfl
      · have hbeq : (u' == u) = false := beq_false_of_ne hu'
        have hih := compileUnivRedMux_spec u wireOf k e ρ ss alive out gs hok hlen2 hw0 hd0 hal hout hdal hdout
          (fun s hs => hvars s (List.mem_cons_of_mem _ hs))
        simpa only [compileUnivRedMux, hbeq, Bool.false_eq_true, ↓reduceIte,
          univRedMuxBudget, Nat.zero_add, firstFalsifiedQEF, decide_eq_false hu',
          Bool.false_and] using hih

/-- Level-by-level compiler walking a suffix `P₂` of `Φ.qprefix` starting at depth `lvl`, building
pure DAG gates and wire assignments for every prefix variable and extension variable. -/
def compileQEFPrefix (Φ : PCNF) (base : Nat) (defs : List PForm) (steps : List QEFStep) :
    Prefix → Nat → (Nat → Nat) → List OracleCircuit.Gate → List OracleCircuit.Gate × (Nat → Nat)
  | [], _, wireOf, gs => (gs, wireOf)
  | (.exist, x) :: rest, lvl, wireOf, gs =>
      let wX := gs.length
      let gs₁ := gs ++ [.input x]
      let wireOf₁ : Nat → Nat := fun v => if v = x then wX else wireOf v
      let (gs₂, wireOf₂) := compileExtsAtLevel Φ base defs (lvl + 1) 0 defs wireOf₁ gs₁
      compileQEFPrefix Φ base defs steps rest (lvl + 1) wireOf₂ gs₂
  | (.univ, u) :: rest, lvl, wireOf, gs =>
      let (gs₁, _, wU) := compileUnivRedMux u wireOf steps 1 0 gs
      let wireOf₁ : Nat → Nat := fun v => if v = u then wU else wireOf v
      let (gs₂, wireOf₂) := compileExtsAtLevel Φ base defs (lvl + 1) 0 defs wireOf₁ gs₁
      compileQEFPrefix Φ base defs steps rest (lvl + 1) wireOf₂ gs₂

/-- Raw compiled pure DAG `(gates, wireOf)` extracted from `π : QEFProof Φ`. -/
def compileQEFToPureDAG {Φ : PCNF} (π : QEFProof Φ) : List OracleCircuit.Gate × (Nat → Nat) :=
  let (gs₀, wireOf₀) := compileExtsAtLevel Φ π.base π.defs 0 0 π.defs (fun _ => 0) [.falsum, .verum]
  compileQEFPrefix Φ π.base π.defs π.steps Φ.qprefix 0 wireOf₀ gs₀

private theorem compileExtsAtLevel_spec {Φ : PCNF} {base : Nat} {allDefs : List PForm}
    (hvalid : pefExtValid base allDefs) (k : Nat) (e : QAssign) (cur : QAssign) :
    ∀ (j : Nat) (ds : List PForm) (wireOf : Nat → Nat) (gs : List OracleCircuit.Gate),
      (∀ t : Nat, ∀ ht : t < ds.length,
        ∃ ht' : j + t < allDefs.length, ds[t]'ht = allDefs[j + t]'ht') →
      PureDAGOK Φ gs →
      2 ≤ gs.length →
      OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gs []) 0 = false →
      (gateDepLevels Φ gs).getD 0 0 = 0 →
      (∀ v : Nat, v < base + allDefs.length →
        (extDepLevel Φ base allDefs v < k ∨ (extDepLevel Φ base allDefs v = k ∧ v < base + j)) →
        wireOf v < gs.length ∧
        (gateDepLevels Φ gs).getD (wireOf v) 0 ≤ extDepLevel Φ base allDefs v ∧
        OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gs [])
          (wireOf v) = pefExtEval base allDefs cur v) →
      let r := compileExtsAtLevel Φ base allDefs k j ds wireOf gs
      ∃ ext : List OracleCircuit.Gate,
        r.1 = gs ++ ext ∧
        ext.length ≤ extLevelGateBudget Φ base allDefs k j ds ∧
        PureDAGOK Φ r.1 ∧
        (∀ v : Nat, v < base + j → r.2 v = wireOf v) ∧
        (∀ v : Nat, extDepLevel Φ base allDefs v < k → r.2 v = wireOf v) ∧
        (∀ v : Nat, v < base + allDefs.length →
          (extDepLevel Φ base allDefs v < k ∨
            (extDepLevel Φ base allDefs v = k ∧ v < base + (j + ds.length))) →
          r.2 v < r.1.length ∧
          (gateDepLevels Φ r.1).getD (r.2 v) 0 ≤ extDepLevel Φ base allDefs v ∧
          OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) r.1 [])
            (r.2 v) = pefExtEval base allDefs cur v)
  | j, [], wireOf, gs, _, hok, _, _, _, hinv =>
      ⟨[], (List.append_nil gs).symm, Nat.le_refl 0, hok, fun _ _ => rfl, fun _ _ => rfl,
        fun v hv hdep => hinv v hv (by simpa only [List.length_nil, Nat.add_zero] using hdep)⟩
  | j, D :: rest, wireOf, gs, hsub, hok, hlen2, hw0, hd0, hinv => by
      obtain ⟨hj_lt, hDj⟩ := hsub 0 (Nat.zero_lt_succ _)
      simp only [Nat.add_zero, List.getElem_cons_zero] at hj_lt hDj
      have hsub_rest : ∀ t : Nat, ∀ ht : t < rest.length,
          ∃ ht' : j + 1 + t < allDefs.length, rest[t]'ht = allDefs[j + 1 + t]'ht' := by
        intro t ht
        obtain ⟨ht', heq⟩ := hsub (t + 1) (Nat.succ_lt_succ ht)
        exact ⟨by omega, by simpa only [List.getElem_cons_succ, show j + (t + 1) = j + 1 + t by omega] using heq⟩
      by_cases hlev : extDepLevel Φ base allDefs (base + j) = k
      · have hD_max : D.maxVarSucc ≤ base + j := by
          have h := pefExtValid_maxVarSucc_getElem_local base allDefs hvalid j hj_lt
          rwa [← hDj] at h
        have hD_dep : pformDepLevel (extDepLevel Φ base allDefs) D = k := by
          rw [hDj, ← extDepLevel_ext_eq Φ base allDefs hvalid j hj_lt, hlev]
        have hD_eval : D.eval (pefExtEval base allDefs cur) = pefExtEval base allDefs cur (base + j) := by
          have hsat := pefExtEval_satisfies base allDefs cur hvalid _
            (mem_pefExtHyps_getElem base allDefs j hj_lt)
          simp only [PForm.eval_iff, PForm.eval, beq_iff_eq] at hsat
          rw [hDj, hsat]
        have hcp := compilePFormPure_spec wireOf k e (pefExtEval base allDefs cur) D gs hok hlen2 hw0 hd0
          fun v hv => by
            have hv_lt : v < base + j := Nat.lt_of_lt_of_le (PForm.lt_maxVarSucc_of_occursIn hv) hD_max
            have hv_dep : extDepLevel Φ base allDefs v ≤ k :=
              (pformDepLevel_le_iff (extDepLevel Φ base allDefs) k D).mp (Nat.le_of_eq hD_dep) v hv
            have hcond : extDepLevel Φ base allDefs v < k ∨
                (extDepLevel Φ base allDefs v = k ∧ v < base + j) := by
              rcases Nat.lt_or_eq_of_le hv_dep with hlt | heq
              · exact Or.inl hlt
              · exact Or.inr ⟨heq, hv_lt⟩
            obtain ⟨hlt, hdp, hev⟩ := hinv v (by omega) hcond
            exact ⟨hlt, Nat.le_trans hdp hv_dep, hev⟩
        rcases hcp with ⟨ext₁, heq₁, hlen₁, hok₁, hw_lt, hw_dep, hw_ev⟩
        set gs₁ := (compilePFormPure wireOf D gs).1
        set w := (compilePFormPure wireOf D gs).2
        let wireOf₁ : Nat → Nat := fun v => if v = base + j then w else wireOf v
        have hpre₁_ev : ∀ i : Nat, i < gs.length →
            OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gs₁ []) i =
              OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gs []) i := by
          intro i hi; rw [heq₁, evalGates_append]
          exact evalGates_lookup_prefix emptyOracle _ ext₁ _
            (by rw [evalGates_length, List.length_nil, Nat.zero_add]; exact hi)
        have hpre₁_dep : ∀ i : Nat, i < gs.length →
            (gateDepLevels Φ gs₁).getD i 0 = (gateDepLevels Φ gs).getD i 0 := fun i hi => by
          rw [heq₁]; exact gateDepLevels_getD_append_left Φ gs ext₁ hi
        have hinv₁ : ∀ v : Nat, v < base + allDefs.length →
            (extDepLevel Φ base allDefs v < k ∨
              (extDepLevel Φ base allDefs v = k ∧ v < base + (j + 1))) →
            wireOf₁ v < gs₁.length ∧
            (gateDepLevels Φ gs₁).getD (wireOf₁ v) 0 ≤ extDepLevel Φ base allDefs v ∧
            OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gs₁ [])
              (wireOf₁ v) = pefExtEval base allDefs cur v := by
          intro v hv hdep
          by_cases hvj : v = base + j
          · subst hvj
            simp only [wireOf₁, ↓reduceIte, hlev]
            exact ⟨hw_lt, hw_dep, by rw [hw_ev, hD_eval]⟩
          · simp only [wireOf₁, hvj, ↓reduceIte]
            have hcond : extDepLevel Φ base allDefs v < k ∨
                (extDepLevel Φ base allDefs v = k ∧ v < base + j) := by
              rcases hdep with hlt | ⟨heq, hlt⟩
              · exact Or.inl hlt
              · exact Or.inr ⟨heq, by omega⟩
            obtain ⟨hlt, hdp, hev⟩ := hinv v hv hcond
            exact ⟨by rw [heq₁, List.length_append]; omega,
              by rw [hpre₁_dep _ hlt]; exact hdp,
              by rw [hpre₁_ev _ hlt]; exact hev⟩
        have hih := compileExtsAtLevel_spec hvalid k e cur (j + 1) rest wireOf₁ gs₁ hsub_rest hok₁
          (by rw [heq₁, List.length_append]; omega)
          (by rw [hpre₁_ev 0 (by omega)]; exact hw0)
          (by rw [hpre₁_dep 0 (by omega)]; exact hd0) hinv₁
        rcases hih with ⟨ext₂, heq₂, hlen₂, hok₂, hpres₂, hpres_lt₂, hinv₂⟩
        dsimp only [compileExtsAtLevel]
        simp only [hlev, beq_self_eq_true, ↓reduceIte]
        refine ⟨ext₁ ++ ext₂, ?_, ?_, hok₂, ?_, ?_, ?_⟩
        · rw [heq₂, heq₁, List.append_assoc]
        · simp only [extLevelGateBudget, hlev, beq_self_eq_true, ↓reduceIte, List.length_append]
          omega
        · intro v hv
          rw [hpres₂ v (by omega)]
          simp only [wireOf₁, show v ≠ base + j by omega, ↓reduceIte]
        · intro v hv
          rw [hpres_lt₂ v hv]
          have hne : v ≠ base + j := fun heq => by subst heq; omega
          simp only [wireOf₁, hne, ↓reduceIte]
        · intro v hv hdep
          exact hinv₂ v hv (by
            rcases hdep with h1 | ⟨h2, h3⟩
            · exact Or.inl h1
            · exact Or.inr ⟨h2, by simp only [List.length_cons] at h3; omega⟩)
      · have hbeq : (extDepLevel Φ base allDefs (base + j) == k) = false := beq_false_of_ne hlev
        have hinv₁ : ∀ v : Nat, v < base + allDefs.length →
            (extDepLevel Φ base allDefs v < k ∨
              (extDepLevel Φ base allDefs v = k ∧ v < base + (j + 1))) →
            wireOf v < gs.length ∧
            (gateDepLevels Φ gs).getD (wireOf v) 0 ≤ extDepLevel Φ base allDefs v ∧
            OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gs [])
              (wireOf v) = pefExtEval base allDefs cur v := by
          intro v hv hdep
          rcases hdep with hlt | ⟨heq, hlt⟩
          · exact hinv v hv (Or.inl hlt)
          · have hne : v ≠ base + j := fun h => by subst h; exact hlev heq
            exact hinv v hv (Or.inr ⟨heq, by omega⟩)
        have hih := compileExtsAtLevel_spec hvalid k e cur (j + 1) rest wireOf gs hsub_rest hok
          hlen2 hw0 hd0 hinv₁
        rcases hih with ⟨ext₂, heq₂, hlen₂, hok₂, hpres₂, hpres_lt₂, hinv₂⟩
        dsimp only [compileExtsAtLevel]
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        refine ⟨ext₂, heq₂, ?_, hok₂, fun v hv => hpres₂ v (by omega), hpres_lt₂, ?_⟩
        · simp only [extLevelGateBudget, hbeq, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          exact hlen₂
        · intro v hv hdep
          exact hinv₂ v hv (by
            rcases hdep with h1 | ⟨h2, h3⟩
            · exact Or.inl h1
            · exact Or.inr ⟨h2, by simp only [List.length_cons] at h3; omega⟩)
where
  pefExtValid_maxVarSucc_getElem_local : ∀ (b : Nat) (ds : List PForm),
      pefExtValid b ds → ∀ (t : Nat) (ht : t < ds.length), (ds[t]'ht).maxVarSucc ≤ b + t
    | _, [], _, _, ht => by cases ht
    | b, D :: rest, ⟨hD, _⟩, 0, _ => by simpa using hD
    | b, _ :: rest, ⟨_, hrest⟩, t' + 1, ht => by
        have h := pefExtValid_maxVarSucc_getElem_local (b + 1) rest hrest t' (Nat.lt_of_succ_lt_succ ht)
        simpa only [List.getElem_cons_succ, show b + 1 + t' = b + (t' + 1) by omega] using h

private theorem sum_extLevelGateBudget_le {Φ : PCNF} {base : Nat} (allDefs : List PForm) :
    ∀ (j : Nat) (ds : List PForm) (ks : List Nat), ks.Nodup →
      (ks.map fun k => extLevelGateBudget Φ base allDefs k j ds).sum ≤ 3 * PForm.listFormSize ds
  | _, [], ks, _ => by
      have h0 : ∀ l : List Nat, (l.map fun _ => (0 : Nat)).sum = 0 := by
        intro l; induction l with
        | nil => rfl
        | cons _ ls ih => simp only [List.map_cons, List.sum_cons, Nat.zero_add, ih]
      simp only [extLevelGateBudget, h0, PForm.listFormSize, List.map_nil, List.sum_nil, Nat.mul_zero]
      exact Nat.le_refl 0
  | j, D :: rest, ks, hnd => by
      have ih := @sum_extLevelGateBudget_le Φ base allDefs (j + 1) rest ks hnd
      have hsplit : ∀ (f g : Nat → Nat) (l : List Nat),
          (l.map fun k => f k + g k).sum = (l.map f).sum + (l.map g).sum := by
        intro f g l; induction l with
        | nil => rfl
        | cons x xs ihs => simp only [List.map_cons, List.sum_cons, ihs]; omega
      have hsingle : ∀ (val c : Nat) (l : List Nat), l.Nodup →
          (l.map fun k => if val == k then c else 0).sum ≤ c := by
        intro val c l; induction l with
        | nil => intro _; exact Nat.zero_le c
        | cons x xs ihs =>
            intro hl
            obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hl
            simp only [List.map_cons, List.sum_cons]
            by_cases hvx : val = x
            · subst hvx
              have hzero : (xs.map fun k => if val == k then c else 0).sum = 0 := by
                clear ihs hxs_nd hl
                induction xs with
                | nil => rfl
                | cons y ys ihy =>
                    have hne : val ≠ y := fun h => hx_not (h ▸ List.mem_cons_self)
                    have hnot' : val ∉ ys := fun h => hx_not (List.mem_cons_of_mem _ h)
                    simp only [List.map_cons, List.sum_cons, beq_false_of_ne hne,
                      Bool.false_eq_true, ↓reduceIte, Nat.zero_add, ihy hnot']
              simp only [beq_self_eq_true, ↓reduceIte, hzero, Nat.add_zero]
              exact Nat.le_refl c
            · simp only [beq_false_of_ne hvx, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
              exact ihs hxs_nd
      simp only [extLevelGateBudget, hsplit]
      have hs := hsingle (extDepLevel Φ base allDefs (base + j)) (3 * D.formSize) ks hnd
      simp only [PForm.listFormSize, List.map_cons, List.sum_cons, Nat.mul_add] at ih ⊢
      omega

private theorem sum_univRedMuxBudget_le :
    ∀ (steps : List QEFStep) (us : List Nat), us.Nodup →
      (us.map fun u => univRedMuxBudget u steps).sum ≤
        10 * PForm.listFormSize (steps.map QEFStep.formula)
  | [], us, _ => by
      have h0 : ∀ l : List Nat, (l.map fun _ => (0 : Nat)).sum = 0 := by
        intro l; induction l with
        | nil => rfl
        | cons _ ls ih => simp only [List.map_cons, List.sum_cons, Nat.zero_add, ih]
      simp only [univRedMuxBudget, h0, List.map_nil, PForm.listFormSize, List.sum_nil, Nat.mul_zero]
      exact Nat.le_refl 0
  | .prop s :: ss, us, hnd => by
      have ih := sum_univRedMuxBudget_le ss us hnd
      simp only [univRedMuxBudget, List.map_cons, PForm.listFormSize, List.sum_cons, Nat.mul_add]
        at ih ⊢
      omega
  | .univRed u' b idx concl :: ss, us, hnd => by
      have ih := sum_univRedMuxBudget_le ss us hnd
      have hsplit : ∀ (f g : Nat → Nat) (l : List Nat),
          (l.map fun k => f k + g k).sum = (l.map f).sum + (l.map g).sum := by
        intro f g l; induction l with
        | nil => rfl
        | cons x xs ihs => simp only [List.map_cons, List.sum_cons, ihs]; omega
      have hsingle : ∀ (val c : Nat) (l : List Nat), l.Nodup →
          (l.map fun k => if val == k then c else 0).sum ≤ c := by
        intro val c l; induction l with
        | nil => intro _; exact Nat.zero_le c
        | cons x xs ihs =>
            intro hl
            obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hl
            simp only [List.map_cons, List.sum_cons]
            by_cases hvx : val = x
            · subst hvx
              have hzero : (xs.map fun k => if val == k then c else 0).sum = 0 := by
                clear ihs hxs_nd hl
                induction xs with
                | nil => rfl
                | cons y ys ihy =>
                    have hne : val ≠ y := fun h => hx_not (h ▸ List.mem_cons_self)
                    have hnot' : val ∉ ys := fun h => hx_not (List.mem_cons_of_mem _ h)
                    simp only [List.map_cons, List.sum_cons, beq_false_of_ne hne,
                      Bool.false_eq_true, ↓reduceIte, Nat.zero_add, ihy hnot']
              simp only [beq_self_eq_true, ↓reduceIte, hzero, Nat.add_zero]
              exact Nat.le_refl c
            · simp only [beq_false_of_ne hvx, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
              exact ihs hxs_nd
      simp only [univRedMuxBudget, hsplit]
      have hs := hsingle u' (3 * concl.formSize + 7) us hnd
      have hcpos := PForm.formSize_pos concl
      simp only [List.map_cons, QEFStep.formula, PForm.listFormSize, List.sum_cons, Nat.mul_add]
        at ih ⊢
      omega

private theorem listFormSize_defs_le_pefExtHyps :
    ∀ (base : Nat) (ds : List PForm), PForm.listFormSize ds ≤ PForm.listFormSize (pefExtHyps base ds)
  | _, [] => Nat.le_refl 0
  | base, D :: rest => by
      have ih := listFormSize_defs_le_pefExtHyps (base + 1) rest
      simp only [pefExtHyps, PForm.listFormSize, List.map_cons, List.sum_cons, PForm.formSize_iff,
        PForm.formSize] at ih ⊢
      omega

private theorem qefStep_univRed_info {Φ : PCNF} {base : Nat} {defs : List PForm}
    {steps : List QEFStep} (hval : qefStepsValid Φ base defs [] steps = true) :
    ∀ s ∈ steps, ∀ u b idx concl, s = .univRed u b idx concl →
      (∀ v : Nat, concl.occursIn v = true →
        v < base + defs.length ∧ extDepLevel Φ base defs v < levelOf Φ.qprefix u + 1) := by
  have hmax : ∀ (ss : List QEFStep) (prev : List PForm),
      qefStepsValid Φ base defs prev ss = true →
      (∀ φ ∈ prev, φ.maxVarSucc ≤ base + defs.length) →
      ∀ φ ∈ qefRun prev ss, φ.maxVarSucc ≤ base + defs.length := by
    intro ss; induction ss with
    | nil => intro prev _ hprev φ hφ; exact hprev φ hφ
    | cons st stail ih =>
        intro prev hv hprev φ hφ
        simp only [qefStepsValid, Bool.and_eq_true] at hv
        have hst : st.formula.maxVarSucc ≤ base + defs.length := by
          cases st with
          | prop gs =>
              simp only [QEFStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
              exact hv.1.2
          | univRed u' b' idx' c' =>
              dsimp only [QEFStep.isValid, QEFStep.formula] at hv ⊢
              cases hget : prev[idx']? with
              | none => rw [hget] at hv; cases hv.1
              | some φ₀ =>
                  rw [hget] at hv
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
                  rw [hv.1.2]
                  have hm0 := hprev φ₀ (List.mem_of_getElem? hget)
                  have hsub : ∀ ψ : PForm, ψ.maxVarSucc ≤ base + defs.length →
                      (pformSubstBool u' b' ψ).maxVarSucc ≤ base + defs.length := by
                    intro ψ; induction ψ with
                    | var w =>
                        intro hw
                        dsimp only [pformSubstBool, PForm.subst]
                        by_cases hwu : w = u'
                        · subst hwu; cases b' <;> simp [PForm.top, PForm.maxVarSucc]
                        · simp only [hwu, ↓reduceIte]; exact hw
                    | bot => intro _; simp [pformSubstBool, PForm.subst, PForm.maxVarSucc]
                    | imp α β ih₁ ih₂ =>
                        intro hαβ
                        simp only [PForm.maxVarSucc, Nat.max_le] at hαβ
                        exact Nat.max_le.mpr ⟨ih₁ hαβ.1, ih₂ hαβ.2⟩
                  exact hsub φ₀ hm0
        refine ih (prev ++ [st.formula]) hv.2 (fun ψ hψ => ?_) φ hφ
        rcases List.mem_append.mp hψ with h1 | h2
        · exact hprev ψ h1
        · rw [List.mem_singleton.mp h2]; exact hst
  have hall_max := hmax steps [] hval (fun _ h => by cases h)
  rw [qefRun_nil_eq_map] at hall_max
  intro s hs u b idx concl hseq v hv_occ
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs
  have hvi := qefStepsValid_getElem steps [] hval i hi
  rw [hseq, List.nil_append] at hvi
  dsimp only [QEFStep.isValid] at hvi
  let prevI := (steps.take i).map QEFStep.formula
  cases hget : prevI[idx]? with
  | none => dsimp only [prevI] at hget; rw [hget] at hvi; cases hvi
  | some φ₀ =>
      dsimp only [prevI] at hget
      rw [hget] at hvi
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hvi
      obtain ⟨⟨_, hall⟩, hceq⟩ := hvi
      have hmv := hall_max concl (List.mem_map.mpr ⟨steps[i]'hi, List.getElem_mem hi, by rw [hseq]; rfl⟩)
      refine ⟨Nat.lt_of_lt_of_le (PForm.lt_maxVarSucc_of_occursIn hv_occ) hmv, ?_⟩
      have hv_ne : v ≠ u := fun heq => by
        subst heq; rw [hceq, occursIn_pformSubstBool_self] at hv_occ; cases hv_occ
      have hv_occ0 : φ₀.occursIn v = true := by
        rw [hceq, occursIn_pformSubstBool_of_ne hv_ne] at hv_occ; exact hv_occ
      rcases (pformVarsAllowed_iff u (extDepLevel Φ base defs) (levelOf Φ.qprefix u) φ₀).mp
          hall v hv_occ0 with heq | hlt
      · exact False.elim (hv_ne heq)
      · exact hlt

private theorem compileQEFPrefix_spec {Φ : PCNF} {base : Nat} (hge : pcnfVarBound Φ ≤ base)
    {defs : List PForm} (hvalid : pefExtValid base defs) {steps : List QEFStep}
    (hval : qefStepsValid Φ base defs [] steps = true) (e : QAssign) :
    ∀ (P₁ P₂ : Prefix), Φ.qprefix = P₁ ++ P₂ →
      ∀ (cur : QAssign) (wireOf : Nat → Nat) (gs : List OracleCircuit.Gate),
        PureDAGOK Φ gs →
        2 ≤ gs.length →
        OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gs []) 0 = false →
        OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gs []) 1 = true →
        (gateDepLevels Φ gs).getD 0 0 = 0 →
        (gateDepLevels Φ gs).getD 1 0 = 0 →
        (∀ v : Nat, v < base + defs.length → extDepLevel Φ base defs v ≤ P₁.length →
          wireOf v < gs.length ∧
          (gateDepLevels Φ gs).getD (wireOf v) 0 ≤ extDepLevel Φ base defs v ∧
          OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gs [])
            (wireOf v) = pefExtEval base defs cur v) →
        (∀ u ∈ prefixVars P₁, quantOf Φ.qprefix u = some .univ →
          wireOf u < gs.length ∧
          (gateDepLevels Φ gs).getD (wireOf u) 0 ≤ levelOf Φ.qprefix u ∧
          OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gs [])
            (wireOf u) = cur u) →
        let r := compileQEFPrefix Φ base defs steps P₂ P₁.length wireOf gs
        ∃ ext : List OracleCircuit.Gate,
          r.1 = gs ++ ext ∧
          ext.length ≤ P₂.length +
            ((List.range P₂.length).map fun i =>
              extLevelGateBudget Φ base defs (P₁.length + 1 + i) 0 defs).sum +
            ((P₂.filterMap fun p => if p.1 == .univ then some p.2 else none).map
              fun u => univRedMuxBudget u steps).sum ∧
          PureDAGOK Φ r.1 ∧
          (∀ u ∈ prefixVars P₁, quantOf Φ.qprefix u = some .univ → r.2 u = wireOf u) ∧
          (∀ u ∈ prefixVars P₂, quantOf Φ.qprefix u = some .univ →
            r.2 u < r.1.length ∧
            (gateDepLevels Φ r.1).getD (r.2 u) 0 ≤ levelOf Φ.qprefix u ∧
            OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) r.1 [])
              (r.2 u) = extractQEFRespAux base defs steps P₂ cur u e) := by
  have hstep_info := qefStep_univRed_info hval
  intro P₁ P₂; induction P₂ generalizing P₁ with
  | nil =>
      intro _ cur wireOf gs hok _ _ _ _ _ _ _
      exact ⟨[], (List.append_nil gs).symm, Nat.zero_le _, hok, fun _ _ _ => rfl, fun _ h => by cases h⟩
  | cons hd rest ih =>
      intro heqP cur wireOf gs hok hlen2 hw0 hw1 hd0 hd1 hinv huinv
      have hnd : (prefixVars P₁ ++ prefixVars (hd :: rest)).Nodup := by
        have h1 := Φ.wf_prefix; rw [heqP] at h1; simpa only [prefixVars, List.map_append] using h1
      have hw_not_P₁ : hd.2 ∉ prefixVars P₁ := fun hm =>
        (List.nodup_append.mp hnd).2.2 hd.2 hm hd.2 List.mem_cons_self rfl
      have hw_not_rest : hd.2 ∉ prefixVars rest :=
        (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
      have heqP' : Φ.qprefix = (P₁ ++ [hd]) ++ rest := by
        rw [heqP, List.append_assoc, List.singleton_append]
      rcases hd with ⟨q, w⟩
      dsimp only at hw_not_P₁ hw_not_rest
      have hw_in : w ∈ prefixVars Φ.qprefix := by
        rw [heqP]; simp only [prefixVars, List.map_append, List.map_cons, List.mem_append, List.mem_cons]
        exact Or.inr (Or.inl trivial)
      have hw_lt_bound : w < pcnfVarBound Φ := lt_pcnfVarBound_of_mem_prefixVars hw_in
      have hw_lt_base : w < base := Nat.lt_of_lt_of_le hw_lt_bound hge
      have hlev_w : levelOf Φ.qprefix w = P₁.length := by
        rw [heqP, levelOf_append_right hw_not_P₁]; simp only [levelOf, ↓reduceIte, Nat.add_zero]
      have hqw : quantOf Φ.qprefix w = some q := by
        rw [heqP, quantOf_append_right hw_not_P₁]; simp only [quantOf, ↓reduceIte]
      have hlen_P1' : (P₁ ++ [(q, w)]).length = P₁.length + 1 := by
        simp only [List.length_append, List.length_singleton]
      have hcur_congr : ∀ (bVal : Bool) (v : Nat), v < base + defs.length →
          extDepLevel Φ base defs v ≤ P₁.length →
          pefExtEval base defs (updateAssign cur w bVal) v = pefExtEval base defs cur v := by
        intro bVal v hv hdep
        exact pefExtEval_congr_depLevel Φ base defs hvalid P₁.length
          (fun z _ hz => updateAssign_ne cur (fun hzw => by rw [hzw, hlev_w] at hz; omega) bVal)
          v hv hdep
      have hsub_all : ∀ t : Nat, ∀ ht : t < defs.length,
          ∃ ht' : 0 + t < defs.length, defs[t]'ht = defs[0 + t]'ht' := fun t ht =>
        ⟨by omega, by simp only [Nat.zero_add]⟩
      cases q with
      | exist =>
          let wX := gs.length
          let gs₁ := gs ++ [.input w]
          let wireOf₁ : Nat → Nat := fun v => if v = w then wX else wireOf v
          have hok₁ : PureDAGOK Φ gs₁ := pureDAGOK_snoc hok (decide_eq_true hw_lt_bound) rfl
            (fun k hk => by cases hk; rw [hqw]; intro h; cases h)
          have hpre₁_ev : ∀ i : Nat, i < gs.length →
              OracleCircuit.lookup
                  (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gs₁ []) i =
                OracleCircuit.lookup
                  (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gs []) i := by
            intro i hi; dsimp only [gs₁]; rw [evalGates_append]
            exact evalGates_lookup_prefix emptyOracle _ _ _
              (by rw [evalGates_length, List.length_nil, Nat.zero_add]; exact hi)
          have hpre₁_dep : ∀ i : Nat, i < gs.length →
              (gateDepLevels Φ gs₁).getD i 0 = (gateDepLevels Φ gs).getD i 0 := fun i hi =>
            gateDepLevels_getD_append_left Φ gs [.input w] hi
          have hwX_ev : OracleCircuit.lookup
              (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gs₁ []) wX = e w := by
            dsimp only [gs₁, wX]; rw [evalGates_snoc_last]; dsimp only [OracleCircuit.Gate.eval]
            exact lookup_assignToWord e hw_lt_bound
          have hwX_dep : (gateDepLevels Φ gs₁).getD wX 0 = P₁.length + 1 := by
            dsimp only [gs₁, wX]; rw [gateDepLevels_snoc_last]; dsimp only [gateDepLevelOf]; rw [hlev_w]
          let cur' := updateAssign cur w (e w)
          have hinv₁ : ∀ v : Nat, v < base + defs.length →
              (extDepLevel Φ base defs v < P₁.length + 1 ∨
                (extDepLevel Φ base defs v = P₁.length + 1 ∧ v < base + 0)) →
              wireOf₁ v < gs₁.length ∧
              (gateDepLevels Φ gs₁).getD (wireOf₁ v) 0 ≤ extDepLevel Φ base defs v ∧
              OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gs₁ [])
                (wireOf₁ v) = pefExtEval base defs cur' v := by
            intro v hv hcond
            rcases hcond with hlt | ⟨heq, hvb⟩
            · have hv_ne : v ≠ w := fun h => by
                subst h; rw [extDepLevel_lt_base Φ base defs hw_lt_base, hlev_w] at hlt; omega
              simp only [wireOf₁, hv_ne, ↓reduceIte]
              obtain ⟨hlt_g, hdp, hev⟩ := hinv v hv (by omega)
              exact ⟨by dsimp only [gs₁]; rw [List.length_append, List.length_singleton]; omega,
                by rw [hpre₁_dep _ hlt_g]; exact hdp,
                by rw [hpre₁_ev _ hlt_g, hev, ← hcur_congr (e w) v hv (by omega)]⟩
            · have hvb' : v < base := by omega
              rw [extDepLevel_lt_base Φ base defs hvb'] at heq
              have hlenP : Φ.qprefix.length = P₁.length + (rest.length + 1) := by
                rw [heqP, List.length_append, List.length_cons]
              have hv_lt_len : levelOf Φ.qprefix v < Φ.qprefix.length := by omega
              have hv_in : v ∈ prefixVars Φ.qprefix :=
                levelOf_lt_length_iff_mem_vars.mp hv_lt_len
              have hvw : v = w := levelOf_inj_of_nodup Φ.wf_prefix hv_in hw_in (by omega)
              subst hvw
              simp only [wireOf₁, ↓reduceIte, extDepLevel_lt_base Φ base defs hw_lt_base, hlev_w]
              refine ⟨by dsimp only [gs₁, wX]; rw [List.length_append, List.length_singleton]; omega,
                Nat.le_of_eq hwX_dep, ?_⟩
              dsimp only [cur']
              rw [hwX_ev, pefExtEval_lt base defs _ hw_lt_base, updateAssign_self]
          have hext := compileExtsAtLevel_spec hvalid (P₁.length + 1) e cur' 0 defs wireOf₁ gs₁
            hsub_all hok₁ (by dsimp only [gs₁]; rw [List.length_append, List.length_singleton]; omega)
            (by rw [hpre₁_ev 0 (by omega)]; exact hw0)
            (by rw [hpre₁_dep 0 (by omega)]; exact hd0) hinv₁
          rcases hext with ⟨ext₁, heq₁, hlen₁, hok₂, hpres₁, hpres_lt₁, hinv₂⟩
          set gs₂ := (compileExtsAtLevel Φ base defs (P₁.length + 1) 0 defs wireOf₁ gs₁).1
          set wireOf₂ := (compileExtsAtLevel Φ base defs (P₁.length + 1) 0 defs wireOf₁ gs₁).2
          have hpre₂_ev : ∀ i : Nat, i < gs₁.length →
              OracleCircuit.lookup
                  (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gs₂ []) i =
                OracleCircuit.lookup
                  (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gs₁ []) i := by
            intro i hi; rw [heq₁, evalGates_append]
            exact evalGates_lookup_prefix emptyOracle _ ext₁ _
              (by rw [evalGates_length, List.length_nil, Nat.zero_add]; exact hi)
          have hpre₂_dep : ∀ i : Nat, i < gs₁.length →
              (gateDepLevels Φ gs₂).getD i 0 = (gateDepLevels Φ gs₁).getD i 0 := fun i hi => by
            rw [heq₁]; exact gateDepLevels_getD_append_left Φ gs₁ ext₁ hi
          have huinv₂ : ∀ u ∈ prefixVars (P₁ ++ [(.exist, w)]), quantOf Φ.qprefix u = some .univ →
              wireOf₂ u < gs₂.length ∧
              (gateDepLevels Φ gs₂).getD (wireOf₂ u) 0 ≤ levelOf Φ.qprefix u ∧
              OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gs₂ [])
                (wireOf₂ u) = cur' u := by
            intro u hu hqu
            have hu_ne : u ≠ w := fun h => by subst h; rw [hqw] at hqu; cases hqu
            have hu_P1 : u ∈ prefixVars P₁ := by
              simp only [prefixVars, List.map_append, List.mem_append] at hu
              rcases hu with h1 | h2
              · exact h1
              · simp only [prefixVars, List.map_singleton, List.mem_singleton] at h2; exact False.elim (hu_ne h2)
            have hu_lt_b : u < base :=
              Nat.lt_of_lt_of_le (lt_pcnfVarBound_of_mem_prefixVars (mem_vars_of_quantOf_eq_some hqu)) hge
            have hwu2 : wireOf₂ u = wireOf u := by
              rw [hpres₁ u (by omega)]; simp only [wireOf₁, hu_ne, ↓reduceIte]
            rw [hwu2]
            obtain ⟨hlt, hdp, hev⟩ := huinv u hu_P1 hqu
            have hlt₁ : wireOf u < gs₁.length := by
              dsimp only [gs₁]; rw [List.length_append, List.length_singleton]; omega
            exact ⟨by rw [heq₁, List.length_append]; omega,
              by rw [hpre₂_dep _ hlt₁, hpre₁_dep _ hlt]; exact hdp,
              by dsimp only [cur']; rw [hpre₂_ev _ hlt₁, hpre₁_ev _ hlt, hev, updateAssign_ne cur hu_ne]⟩
          have hih := ih (P₁ ++ [(.exist, w)]) heqP' cur' wireOf₂ gs₂ hok₂
            (by rw [heq₁, List.length_append]; dsimp only [gs₁]; rw [List.length_append, List.length_singleton]; omega)
            (by rw [hpre₂_ev 0 (by dsimp only [gs₁]; rw [List.length_append, List.length_singleton]; omega),
                hpre₁_ev 0 (by omega)]; exact hw0)
            (by rw [hpre₂_ev 1 (by dsimp only [gs₁]; rw [List.length_append, List.length_singleton]; omega),
                hpre₁_ev 1 (by omega)]; exact hw1)
            (by rw [hpre₂_dep 0 (by dsimp only [gs₁]; rw [List.length_append, List.length_singleton]; omega),
                hpre₁_dep 0 (by omega)]; exact hd0)
            (by rw [hpre₂_dep 1 (by dsimp only [gs₁]; rw [List.length_append, List.length_singleton]; omega),
                hpre₁_dep 1 (by omega)]; exact hd1)
            (fun v hv hdep => by
              rw [hlen_P1'] at hdep
              have hcond : extDepLevel Φ base defs v < P₁.length + 1 ∨
                  (extDepLevel Φ base defs v = P₁.length + 1 ∧ v < base + (0 + defs.length)) := by
                rcases Nat.lt_or_eq_of_le hdep with hlt | heq
                · exact Or.inl hlt
                · exact Or.inr ⟨heq, by omega⟩
              exact hinv₂ v hv hcond)
            huinv₂
          rcases hih with ⟨ext₂, heq₂, hlen₂, hok₃, hpres₃, hres₃⟩
          have hgoal_eq :
              compileQEFPrefix Φ base defs steps ((Quant.exist, w) :: rest) P₁.length wireOf gs =
                compileQEFPrefix Φ base defs steps rest (P₁ ++ [(Quant.exist, w)]).length wireOf₂ gs₂ := by
            dsimp only [compileQEFPrefix]; rw [hlen_P1']
          rw [hgoal_eq]
          refine ⟨[.input w] ++ ext₁ ++ ext₂, ?_, ?_, hok₃, ?_, ?_⟩
          · rw [heq₂, heq₁]; dsimp only [gs₁]; simp only [List.append_assoc]
          · simp only [List.length_append, List.length_cons, List.length_nil,
              List.filterMap_cons, show (Quant.exist == Quant.univ) = false from rfl,
              Bool.false_eq_true, ↓reduceIte]
            have hrange : ((List.range (rest.length + 1)).map fun i =>
                extLevelGateBudget Φ base defs (P₁.length + 1 + i) 0 defs).sum =
                extLevelGateBudget Φ base defs (P₁.length + 1) 0 defs +
                ((List.range rest.length).map fun i =>
                  extLevelGateBudget Φ base defs ((P₁ ++ [(Quant.exist, w)]).length + 1 + i) 0 defs).sum := by
              rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map, Nat.add_zero]
              congr 1; congr 1
              exact List.map_congr_left fun i _ => by
                dsimp only [Function.comp_apply]
                rw [hlen_P1', show P₁.length + 1 + (i + 1) = P₁.length + 1 + 1 + i by omega]
            rw [hrange]; omega
          · intro u hu hqu
            have hu_ne : u ≠ w := fun h => hw_not_P₁ (h ▸ hu)
            have hu_lt_b : u < base :=
              Nat.lt_of_lt_of_le (lt_pcnfVarBound_of_mem_prefixVars (mem_vars_of_quantOf_eq_some hqu)) hge
            rw [hpres₃ u (by simp only [prefixVars, List.map_append, List.mem_append]; exact Or.inl hu) hqu,
              hpres₁ u (by omega)]
            simp only [wireOf₁, hu_ne, ↓reduceIte]
          · intro u hu hqu
            have hu_ne : u ≠ w := fun h => by subst h; rw [hqw] at hqu; cases hqu
            have hu_rest : u ∈ prefixVars rest := (List.mem_cons.mp hu).resolve_left hu_ne
            simpa only [extractQEFRespAux, cur'] using hres₃ u hu_rest hqu
      | univ =>
          have hmux := compileUnivRedMux_spec w wireOf P₁.length e (pefExtEval base defs cur)
            steps 1 0 gs hok hlen2 hw0 hd0 (by omega) (by omega)
            (by rw [hd1]; exact Nat.zero_le _) (by rw [hd0]; exact Nat.zero_le _)
            (fun s hs b' idx' concl' hseq v hv => by
              obtain ⟨hv_lt, hv_dep⟩ := hstep_info s hs w b' idx' concl' hseq v hv
              rw [hlev_w] at hv_dep
              obtain ⟨hlt, hdp, hev⟩ := hinv v hv_lt (by omega)
              exact ⟨hlt, Nat.le_trans hdp (by omega), hev⟩)
          rcases hmux with ⟨ext₀, heq₀, hlen₀, hok₁, hwU_lt, hwU_dep, hwU_tr, _⟩
          set gs₁ := (compileUnivRedMux w wireOf steps 1 0 gs).1
          set wU := (compileUnivRedMux w wireOf steps 1 0 gs).2.2
          let bStar := (firstFalsifiedQEF w (pefExtEval base defs cur) steps).getD false
          have hwU_ev : OracleCircuit.lookup
              (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gs₁ []) wU = bStar :=
            hwU_tr hw1 hw0
          have hpre₁_ev : ∀ i : Nat, i < gs.length →
              OracleCircuit.lookup
                  (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gs₁ []) i =
                OracleCircuit.lookup
                  (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gs []) i := by
            intro i hi; rw [heq₀, evalGates_append]
            exact evalGates_lookup_prefix emptyOracle _ ext₀ _
              (by rw [evalGates_length, List.length_nil, Nat.zero_add]; exact hi)
          have hpre₁_dep : ∀ i : Nat, i < gs.length →
              (gateDepLevels Φ gs₁).getD i 0 = (gateDepLevels Φ gs).getD i 0 := fun i hi => by
            rw [heq₀]; exact gateDepLevels_getD_append_left Φ gs ext₀ hi
          let wireOf₁ : Nat → Nat := fun v => if v = w then wU else wireOf v
          let cur' := updateAssign cur w bStar
          have hinv₁ : ∀ v : Nat, v < base + defs.length →
              (extDepLevel Φ base defs v < P₁.length + 1 ∨
                (extDepLevel Φ base defs v = P₁.length + 1 ∧ v < base + 0)) →
              wireOf₁ v < gs₁.length ∧
              (gateDepLevels Φ gs₁).getD (wireOf₁ v) 0 ≤ extDepLevel Φ base defs v ∧
              OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gs₁ [])
                (wireOf₁ v) = pefExtEval base defs cur' v := by
            intro v hv hcond
            rcases hcond with hlt | ⟨heq, hvb⟩
            · have hv_ne : v ≠ w := fun h => by
                subst h; rw [extDepLevel_lt_base Φ base defs hw_lt_base, hlev_w] at hlt; omega
              simp only [wireOf₁, hv_ne, ↓reduceIte]
              obtain ⟨hlt_g, hdp, hev⟩ := hinv v hv (by omega)
              exact ⟨by rw [heq₀, List.length_append]; omega,
                by rw [hpre₁_dep _ hlt_g]; exact hdp,
                by rw [hpre₁_ev _ hlt_g, hev, ← hcur_congr bStar v hv (by omega)]⟩
            · have hvb' : v < base := by omega
              rw [extDepLevel_lt_base Φ base defs hvb'] at heq
              have hlenP : Φ.qprefix.length = P₁.length + (rest.length + 1) := by
                rw [heqP, List.length_append, List.length_cons]
              have hv_lt_len : levelOf Φ.qprefix v < Φ.qprefix.length := by omega
              have hv_in : v ∈ prefixVars Φ.qprefix :=
                levelOf_lt_length_iff_mem_vars.mp hv_lt_len
              have hvw : v = w := levelOf_inj_of_nodup Φ.wf_prefix hv_in hw_in (by omega)
              subst hvw
              simp only [wireOf₁, ↓reduceIte, extDepLevel_lt_base Φ base defs hw_lt_base, hlev_w]
              refine ⟨hwU_lt, Nat.le_trans hwU_dep (Nat.le_succ _), ?_⟩
              dsimp only [cur']
              rw [hwU_ev, pefExtEval_lt base defs _ hw_lt_base, updateAssign_self]
          have hext := compileExtsAtLevel_spec hvalid (P₁.length + 1) e cur' 0 defs wireOf₁ gs₁
            hsub_all hok₁ (by rw [heq₀, List.length_append]; omega)
            (by rw [hpre₁_ev 0 (by omega)]; exact hw0)
            (by rw [hpre₁_dep 0 (by omega)]; exact hd0) hinv₁
          rcases hext with ⟨ext₁, heq₁, hlen₁, hok₂, hpres₁, hpres_lt₁, hinv₂⟩
          set gs₂ := (compileExtsAtLevel Φ base defs (P₁.length + 1) 0 defs wireOf₁ gs₁).1
          set wireOf₂ := (compileExtsAtLevel Φ base defs (P₁.length + 1) 0 defs wireOf₁ gs₁).2
          have hpre₂_ev : ∀ i : Nat, i < gs₁.length →
              OracleCircuit.lookup
                  (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gs₂ []) i =
                OracleCircuit.lookup
                  (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gs₁ []) i := by
            intro i hi; rw [heq₁, evalGates_append]
            exact evalGates_lookup_prefix emptyOracle _ ext₁ _
              (by rw [evalGates_length, List.length_nil, Nat.zero_add]; exact hi)
          have hpre₂_dep : ∀ i : Nat, i < gs₁.length →
              (gateDepLevels Φ gs₂).getD i 0 = (gateDepLevels Φ gs₁).getD i 0 := fun i hi => by
            rw [heq₁]; exact gateDepLevels_getD_append_left Φ gs₁ ext₁ hi
          have huinv₂ : ∀ u ∈ prefixVars (P₁ ++ [(.univ, w)]), quantOf Φ.qprefix u = some .univ →
              wireOf₂ u < gs₂.length ∧
              (gateDepLevels Φ gs₂).getD (wireOf₂ u) 0 ≤ levelOf Φ.qprefix u ∧
              OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gs₂ [])
                (wireOf₂ u) = cur' u := by
            intro u hu hqu
            have hu_lt_b : u < base :=
              Nat.lt_of_lt_of_le (lt_pcnfVarBound_of_mem_prefixVars (mem_vars_of_quantOf_eq_some hqu)) hge
            by_cases huw : u = w
            · subst huw
              rw [hpres₁ u (by omega)]; simp only [wireOf₁, ↓reduceIte, hlev_w]
              exact ⟨by rw [heq₁, List.length_append]; omega,
                by rw [hpre₂_dep _ hwU_lt]; exact hwU_dep,
                by dsimp only [cur']; rw [hpre₂_ev _ hwU_lt, hwU_ev, updateAssign_self]⟩
            · have hu_P1 : u ∈ prefixVars P₁ := by
                simp only [prefixVars, List.map_append, List.mem_append] at hu
                rcases hu with h1 | h2
                · exact h1
                · simp only [prefixVars, List.map_singleton, List.mem_singleton] at h2; exact False.elim (huw h2)
              rw [hpres₁ u (by omega)]; simp only [wireOf₁, huw, ↓reduceIte]
              obtain ⟨hlt, hdp, hev⟩ := huinv u hu_P1 hqu
              have hlt₁ : wireOf u < gs₁.length := by rw [heq₀, List.length_append]; omega
              exact ⟨by rw [heq₁, List.length_append]; omega,
                by rw [hpre₂_dep _ hlt₁, hpre₁_dep _ hlt]; exact hdp,
                by dsimp only [cur']; rw [hpre₂_ev _ hlt₁, hpre₁_ev _ hlt, hev, updateAssign_ne cur huw]⟩
          have hih := ih (P₁ ++ [(.univ, w)]) heqP' cur' wireOf₂ gs₂ hok₂
            (by rw [heq₁, List.length_append, heq₀, List.length_append]; omega)
            (by rw [hpre₂_ev 0 (by rw [heq₀, List.length_append]; omega), hpre₁_ev 0 (by omega)]; exact hw0)
            (by rw [hpre₂_ev 1 (by rw [heq₀, List.length_append]; omega), hpre₁_ev 1 (by omega)]; exact hw1)
            (by rw [hpre₂_dep 0 (by rw [heq₀, List.length_append]; omega), hpre₁_dep 0 (by omega)]; exact hd0)
            (by rw [hpre₂_dep 1 (by rw [heq₀, List.length_append]; omega), hpre₁_dep 1 (by omega)]; exact hd1)
            (fun v hv hdep => by
              rw [hlen_P1'] at hdep
              have hcond : extDepLevel Φ base defs v < P₁.length + 1 ∨
                  (extDepLevel Φ base defs v = P₁.length + 1 ∧ v < base + (0 + defs.length)) := by
                rcases Nat.lt_or_eq_of_le hdep with hlt | heq
                · exact Or.inl hlt
                · exact Or.inr ⟨heq, by omega⟩
              exact hinv₂ v hv hcond)
            huinv₂
          rcases hih with ⟨ext₂, heq₂, hlen₂, hok₃, hpres₃, hres₃⟩
          have hgoal_eq :
              compileQEFPrefix Φ base defs steps ((Quant.univ, w) :: rest) P₁.length wireOf gs =
                compileQEFPrefix Φ base defs steps rest (P₁ ++ [(Quant.univ, w)]).length wireOf₂ gs₂ := by
            dsimp only [compileQEFPrefix]; rw [hlen_P1']
          rw [hgoal_eq]
          refine ⟨ext₀ ++ ext₁ ++ ext₂, ?_, ?_, hok₃, ?_, ?_⟩
          · rw [heq₂, heq₁, heq₀]; simp only [List.append_assoc]
          · simp only [List.length_append, List.length_cons, List.filterMap_cons,
              beq_self_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
            have hrange : ((List.range (rest.length + 1)).map fun i =>
                extLevelGateBudget Φ base defs (P₁.length + 1 + i) 0 defs).sum =
                extLevelGateBudget Φ base defs (P₁.length + 1) 0 defs +
                ((List.range rest.length).map fun i =>
                  extLevelGateBudget Φ base defs ((P₁ ++ [(Quant.univ, w)]).length + 1 + i) 0 defs).sum := by
              rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map, Nat.add_zero]
              congr 1; congr 1
              exact List.map_congr_left fun i _ => by
                dsimp only [Function.comp_apply]
                rw [hlen_P1', show P₁.length + 1 + (i + 1) = P₁.length + 1 + 1 + i by omega]
            rw [hrange]; omega
          · intro u hu hqu
            have hu_ne : u ≠ w := fun h => hw_not_P₁ (h ▸ hu)
            have hu_lt_b : u < base :=
              Nat.lt_of_lt_of_le (lt_pcnfVarBound_of_mem_prefixVars (mem_vars_of_quantOf_eq_some hqu)) hge
            rw [hpres₃ u (by simp only [prefixVars, List.map_append, List.mem_append]; exact Or.inl hu) hqu,
              hpres₁ u (by omega)]
            simp only [wireOf₁, hu_ne, ↓reduceIte]
          · intro u hu hqu
            by_cases huw : u = w
            · subst huw
              have hu_in_P1' : u ∈ prefixVars (P₁ ++ [(.univ, u)]) := by
                simp only [prefixVars, List.map_append, List.map_singleton, List.mem_append, List.mem_singleton]
                exact Or.inr trivial
              have hpr := hpres₃ u hu_in_P1' hqu
              have hwu2 : wireOf₂ u = wU := by rw [hpres₁ u (by omega)]; simp only [wireOf₁, ↓reduceIte]
              have hwU_lt₂ : wU < gs₂.length := by rw [heq₁, List.length_append]; omega
              rw [hpr, hwu2]
              refine ⟨by rw [heq₂, List.length_append]; omega, ?_, ?_⟩
              · rw [heq₂, gateDepLevels_getD_append_left Φ gs₂ ext₂ hwU_lt₂, hpre₂_dep _ hwU_lt, hlev_w]
                exact hwU_dep
              · rw [heq₂, evalGates_append, evalGates_lookup_prefix emptyOracle _ ext₂ _
                  (by rw [evalGates_length, List.length_nil, Nat.zero_add]; exact hwU_lt₂),
                  hpre₂_ev _ hwU_lt, hwU_ev]
                simp only [extractQEFRespAux, ↓reduceIte, bStar]
            · have hu_rest : u ∈ prefixVars rest := (List.mem_cons.mp hu).resolve_left huw
              simpa only [extractQEFRespAux, huw, ↓reduceIte, cur', bStar] using hres₃ u hu_rest hqu

private theorem compileQEFToPureDAG_spec {Φ : PCNF} (π : QEFProof Φ) (e : QAssign) :
    let r := compileQEFToPureDAG π
    PureDAGOK Φ r.1 ∧
    r.1.length ≤ Φ.qprefix.length + 10 * π.proofSize + 2 ∧
    (∀ u : Nat, quantOf Φ.qprefix u = some .univ →
      r.2 u < r.1.length ∧
      (gateDepLevels Φ r.1).getD (r.2 u) 0 ≤ levelOf Φ.qprefix u ∧
      OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) r.1 [])
        (r.2 u) = (extractQEFStrategy π).resp u e) := by
  have hsub_all : ∀ t : Nat, ∀ ht : t < π.defs.length,
      ∃ ht' : 0 + t < π.defs.length, π.defs[t]'ht = π.defs[0 + t]'ht' := fun t ht =>
    ⟨by omega, by simp only [Nat.zero_add]⟩
  have h0_inv : ∀ v : Nat, v < π.base + π.defs.length →
      (extDepLevel Φ π.base π.defs v < 0 ∨
        (extDepLevel Φ π.base π.defs v = 0 ∧ v < π.base + 0)) →
      (0 : Nat) < ([.falsum, .verum] : List OracleCircuit.Gate).length ∧
      (gateDepLevels Φ [.falsum, .verum]).getD 0 0 ≤ extDepLevel Φ π.base π.defs v ∧
      OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e)
        [.falsum, .verum] []) 0 = pefExtEval π.base π.defs (fun _ => false) v := by
    intro v _ hcond
    rcases hcond with hlt | ⟨heq, hvb⟩
    · exact False.elim (Nat.not_lt_zero _ hlt)
    · rw [extDepLevel_lt_base Φ π.base π.defs (by omega)] at heq; omega
  have hext0 := compileExtsAtLevel_spec π.extValid 0 e (fun _ => false) 0 π.defs (fun _ => 0)
    [.falsum, .verum] hsub_all (pureDAGOK_init Φ) (Nat.le_refl 2) rfl rfl h0_inv
  rcases hext0 with ⟨ext₀, heq₀, hlen₀, hok₀, _, _, hinv₀⟩
  set gs₀ := (compileExtsAtLevel Φ π.base π.defs 0 0 π.defs (fun _ => 0) [.falsum, .verum]).1
  set wireOf₀ := (compileExtsAtLevel Φ π.base π.defs 0 0 π.defs (fun _ => 0) [.falsum, .verum]).2
  have hpre₀_ev : ∀ i : Nat, i < 2 →
      OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e) gs₀ []) i =
        OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (assignToWord (pcnfVarBound Φ) e)
          [.falsum, .verum] []) i := by
    intro i hi; rw [heq₀, evalGates_append]
    exact evalGates_lookup_prefix emptyOracle _ ext₀ _
      (by rw [evalGates_length, List.length_nil, Nat.zero_add]; exact hi)
  have hpre₀_dep : ∀ i : Nat, i < 2 →
      (gateDepLevels Φ gs₀).getD i 0 = (gateDepLevels Φ [.falsum, .verum]).getD i 0 := fun i hi => by
    rw [heq₀]; exact gateDepLevels_getD_append_left Φ [.falsum, .verum] ext₀ hi
  have hpref := compileQEFPrefix_spec π.base_ge π.extValid π.valid e [] Φ.qprefix
    (List.nil_append _).symm (fun _ => false) wireOf₀ gs₀ hok₀
    (by rw [heq₀, List.length_append]; simp)
    (by rw [hpre₀_ev 0 (by decide)]; rfl)
    (by rw [hpre₀_ev 1 (by decide)]; rfl)
    (by rw [hpre₀_dep 0 (by decide)]; rfl)
    (by rw [hpre₀_dep 1 (by decide)]; rfl)
    (fun v hv hdep => hinv₀ v hv (Or.inr ⟨Nat.eq_zero_of_le_zero hdep, by omega⟩))
    (fun _ h => by cases h)
  rcases hpref with ⟨ext₁, heq₁, hlen₁, hok₁, _, hres₁⟩
  dsimp only [compileQEFToPureDAG]
  refine ⟨hok₁, ?_, fun u hu => hres₁ u (mem_vars_of_quantOf_eq_some hu) hu⟩
  have hks_nd : (List.range (Φ.qprefix.length + 1)).Nodup := List.nodup_range
  have hext_sum : extLevelGateBudget Φ π.base π.defs 0 0 π.defs +
      ((List.range Φ.qprefix.length).map fun i =>
        extLevelGateBudget Φ π.base π.defs (0 + 1 + i) 0 π.defs).sum ≤
      3 * PForm.listFormSize (pefExtHyps π.base π.defs) := by
    have hsum_eq : extLevelGateBudget Φ π.base π.defs 0 0 π.defs +
        ((List.range Φ.qprefix.length).map fun i =>
          extLevelGateBudget Φ π.base π.defs (0 + 1 + i) 0 π.defs).sum =
        ((List.range (Φ.qprefix.length + 1)).map fun k =>
          extLevelGateBudget Φ π.base π.defs k 0 π.defs).sum := by
      rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
      congr 1; congr 1
      exact List.map_congr_left fun i _ => by
        dsimp only [Function.comp_apply]; rw [show 0 + 1 + i = i + 1 by omega]
    rw [hsum_eq]
    exact Nat.le_trans (sum_extLevelGateBudget_le π.defs 0 π.defs _ hks_nd)
      (Nat.mul_le_mul_left 3 (listFormSize_defs_le_pefExtHyps π.base π.defs))
  have hus_nd : (Φ.qprefix.filterMap fun p => if p.1 == .univ then some p.2 else none).Nodup := by
    have hsub : ∀ P : Prefix, (prefixVars P).Nodup →
        (P.filterMap fun p => if p.1 == .univ then some p.2 else none).Nodup := by
      intro P; induction P with
      | nil => intro _; exact List.nodup_nil
      | cons hd tl iht =>
          intro hnd
          obtain ⟨hnot, htl⟩ := List.nodup_cons.mp hnd
          rcases hd with ⟨q, v⟩
          cases q with
          | exist =>
              simpa only [List.filterMap_cons, show (Quant.exist == Quant.univ) = false from rfl,
                Bool.false_eq_true, ↓reduceIte] using iht htl
          | univ =>
              simp only [List.filterMap_cons, beq_self_eq_true, ↓reduceIte, List.nodup_cons]
              refine ⟨fun hmem => hnot ?_, iht htl⟩
              obtain ⟨p, hp, hpeq⟩ := List.mem_filterMap.mp hmem
              split at hpeq
              · have h1 : p.2 ∈ prefixVars tl := List.mem_map_of_mem (f := Prod.snd) hp
                rwa [Option.some.inj hpeq] at h1
              · cases hpeq
    exact hsub Φ.qprefix Φ.wf_prefix
  have hmux_sum := sum_univRedMuxBudget_le π.steps _ hus_nd
  have hfold_eq : ∀ (fs : List PForm) (acc : Nat),
      fs.foldl (fun a φ => a + φ.formSize) acc = acc + PForm.listFormSize fs := by
    intro fs; induction fs with
    | nil => intro acc; simp [PForm.listFormSize]
    | cons f fs ihf =>
        intro acc
        simp only [List.foldl_cons, ihf, PForm.listFormSize, List.map_cons, List.sum_cons]
        omega
  have hsz_eq : π.proofSize = PForm.listFormSize (pefExtHyps π.base π.defs) +
      PForm.listFormSize (π.steps.map QEFStep.formula) + 1 := by
    dsimp only [QEFProof.proofSize]; rw [hfold_eq, Nat.zero_add]
  change (compileQEFPrefix Φ π.base π.defs π.steps Φ.qprefix ([] : Prefix).length wireOf₀ gs₀).1.length ≤
    Φ.qprefix.length + 10 * π.proofSize + 2
  rw [heq₁, List.length_append, heq₀, List.length_append]
  simp only [List.length_cons, List.length_nil] at hlen₁ ⊢
  omega

/-- Constructive linear-size `CircuitUnivStrategy Φ` extracted from any `π : QEFProof Φ`. -/
def extractQEFCircuitStrategy {Φ : PCNF} (π : QEFProof Φ) : CircuitUnivStrategy Φ where
  varCount := pcnfVarBound Φ
  varCount_ge := Nat.le_refl _
  gates := (compileQEFToPureDAG π).1
  gates_valid := (compileQEFToPureDAG_spec π (fun _ => false)).1.1
  gates_pure := (compileQEFToPureDAG_spec π (fun _ => false)).1.2.1
  inputs_non_univ := (compileQEFToPureDAG_spec π (fun _ => false)).1.2.2
  univWire := (compileQEFToPureDAG π).2
  univWire_lt := fun u hu => ((compileQEFToPureDAG_spec π (fun _ => false)).2.2 u hu).1
  univWire_dep := fun u hu => ((compileQEFToPureDAG_spec π (fun _ => false)).2.2 u hu).2.1

/-- **Theorem 1 (Part 2) — General Circuit `∀`-Strategy Extraction for `EF + ∀-red`:**
Every `QEFProof Φ` refutation yields an explicit pure Boolean circuit strategy
`S = extractQEFCircuitStrategy π : CircuitUnivStrategy Φ` that wins (`S.Winning`), computes the
exact same responses as `extractQEFStrategy π`, and has linear gate count
`S.size ≤ Φ.qprefix.length + 10 * π.proofSize + 2`. -/
theorem qEF_extracts_circuit_strategy {Φ : PCNF} (π : QEFProof Φ) :
    let S := extractQEFCircuitStrategy π
    S.Winning ∧
    S.size ≤ Φ.qprefix.length + 10 * π.proofSize + 2 ∧
    (∀ u : Nat, quantOf Φ.qprefix u = some .univ → IsPureCircuit (S.toCircuit u)) := by
  refine ⟨?_, (compileQEFToPureDAG_spec π (fun _ => false)).2.1,
    fun u hu => (extractQEFCircuitStrategy π).toCircuit_isPure hu⟩
  intro e
  have hwin := qEF_extracts_winning_strategy π e
  rw [← hwin]
  apply evalMatrix_congr
  intro c hc l hl
  dsimp only [UnivStrategy.playAssign]
  cases hq : quantOf Φ.qprefix l.var with
  | none => rfl
  | some q =>
      cases q with
      | exist => rfl
      | univ =>
          simp only [beq_self_eq_true, ↓reduceIte, CircuitUnivStrategy.toUnivStrategy, hq,
            extractQEFCircuitStrategy]
          exact ((compileQEFToPureDAG_spec π e).2.2 l.var hq).2.2

/-- **General Circuit `∀`-Strategy Extraction for `Frege + ∀-red`:**
Every `QFregeProof Φ` yields an explicit winning pure Boolean circuit strategy of linear size
`S.size ≤ Φ.qprefix.length + 10 * π.proofSize + 2`. -/
theorem qFrege_extracts_circuit_strategy {Φ : PCNF} (π : QFregeProof Φ) :
    ∃ S : CircuitUnivStrategy Φ,
      S.Winning ∧
      S.size ≤ Φ.qprefix.length + 10 * π.proofSize + 2 ∧
      (∀ u : Nat, quantOf Φ.qprefix u = some .univ → IsPureCircuit (S.toCircuit u)) := by
  refine ⟨extractQEFCircuitStrategy π.toQEF, ?_⟩
  simpa only [QFregeProof.toQEF_proofSize] using qEF_extracts_circuit_strategy π.toQEF

/-- **Strategy-Circuit-Size Lifting for `EF + ∀-red`:**
If every winning pure Boolean circuit strategy for `Φ` requires strictly more than `B` gates, then
every `QEFProof Φ` refutation satisfies `B < Φ.qprefix.length + 10 * π.proofSize + 2`. -/
theorem qef_lower_bound_of_strategy_circuit_lower_bound {Φ : PCNF} {B : Nat}
    (hlb : ∀ S : CircuitUnivStrategy Φ, S.Winning → B < S.size) (π : QEFProof Φ) :
    B < Φ.qprefix.length + 10 * π.proofSize + 2 := by
  obtain ⟨hwin, hsz, _⟩ := qEF_extracts_circuit_strategy π
  exact Nat.lt_of_lt_of_le (hlb (extractQEFCircuitStrategy π) hwin) hsz

/-! ## Section 3: Theorem 3 (Direction 1) — Strategy + Propositional `EF` ⇒ `EF + ∀-red` -/

/-- Encode one pure `OracleCircuit.Gate` as a `PForm` Tseitin gate definition relative to wire-base
`base` (so gate `i` corresponds to extension variable `base + i`). -/
def tseitinGateDef (base : Nat) : OracleCircuit.Gate → PForm
  | .falsum => PForm.bot
  | .verum => PForm.top
  | .input k => PForm.var k
  | .neg i => (PForm.var (base + i)).neg
  | .conj i j => (PForm.var (base + i)).and (PForm.var (base + j))
  | .oracle _ => PForm.bot

/-- Tseitin gate definition list for a pure gate sequence `gs` starting at extension base `base`. -/
def tseitinGateDefs (base : Nat) (gs : List OracleCircuit.Gate) : List PForm :=
  gs.map (tseitinGateDef base)

/-- Every Tseitin gate definition has `formSize ≤ 7`. -/
theorem formSize_tseitinGateDef_le (base : Nat) (g : OracleCircuit.Gate) :
    (tseitinGateDef base g).formSize ≤ 7 := by
  cases g <;> simp [tseitinGateDef, PForm.formSize, PForm.top, PForm.neg, PForm.and]

/-- Acyclic `pefExtValid` holds for `tseitinGateDefs vc gs` whenever `gs` is structurally valid. -/
theorem pefExtValid_tseitinGateDefs (vc : Nat) (gs : List OracleCircuit.Gate)
    (hval : ∀ i : Fin gs.length, (gs[i.val]).valid vc i.val = true) :
    pefExtValid vc (tseitinGateDefs vc gs) := by
  suffices haux : ∀ (k : Nat) (rest : List OracleCircuit.Gate),
      (∀ i : Fin rest.length, (rest[i.val]).valid vc (k + i.val) = true) →
      pefExtValid (vc + k) (rest.map (tseitinGateDef vc)) by
    dsimp only [tseitinGateDefs]
    simpa only [Nat.add_zero] using haux 0 gs (fun i => by simpa only [Nat.zero_add] using hval i)
  intro k rest; induction rest generalizing k with
  | nil => intro _; trivial
  | cons g tail ih =>
      intro hv
      have hg := hv ⟨0, Nat.zero_lt_succ _⟩
      simp only [List.getElem_cons_zero, Nat.add_zero] at hg
      have hmax : (tseitinGateDef vc g).maxVarSucc ≤ vc + k := by
        cases g with
        | falsum | verum | oracle _ => simp [tseitinGateDef, PForm.top, PForm.maxVarSucc]
        | input x =>
            have hx : x < vc := of_decide_eq_true hg
            simp only [tseitinGateDef, PForm.maxVarSucc]; omega
        | neg s =>
            have hs : s < k := of_decide_eq_true hg
            simp only [tseitinGateDef, PForm.neg, PForm.maxVarSucc]; omega
        | conj s₁ s₂ =>
            obtain ⟨hs₁, hs₂⟩ := of_decide_eq_true hg
            simp only [tseitinGateDef, PForm.and, PForm.neg, PForm.maxVarSucc]; omega
      refine ⟨hmax, ?_⟩
      have htail := ih (k + 1) fun ⟨i, hi⟩ => by
        have h := hv ⟨i + 1, Nat.succ_lt_succ hi⟩
        simpa only [List.getElem_cons_succ, show k + (i + 1) = k + 1 + i by omega] using h
      simpa only [Nat.add_assoc] using htail

/-- Evaluating `pefExtEval vc (tseitinGateDefs vc gs) ρ` at wire variable `vc + i` agrees
identically with evaluating pure gate `i` of `gs` on `assignToWord vc ρ`. -/
theorem pefExtEval_tseitinGateDefs (vc : Nat) (gs : List OracleCircuit.Gate)
    (hval : ∀ i : Fin gs.length, (gs[i.val]).valid vc i.val = true)
    (hpure : gs.all isPureGate = true) (ρ : Nat → Bool) :
    ∀ i : Nat, i < gs.length →
      pefExtEval vc (tseitinGateDefs vc gs) ρ (vc + i) =
        OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (assignToWord vc ρ) gs []) i := by
  have hvalid := pefExtValid_tseitinGateDefs vc gs hval
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
      intro hi
      have hsat := pefExtEval_satisfies vc (tseitinGateDefs vc gs) ρ hvalid _
        (mem_pefExtHyps_getElem vc (tseitinGateDefs vc gs) i (by rw [tseitinGateDefs, List.length_map]; exact hi))
      simp only [PForm.eval_iff, PForm.eval, beq_iff_eq] at hsat
      rw [hsat, evalGates_getElem_eq emptyOracle (assignToWord vc ρ) gs i hi]
      let td := tseitinGateDefs vc gs
      have hget_t : td[i]'(by dsimp only [td, tseitinGateDefs]; rw [List.length_map]; exact hi) =
          tseitinGateDef vc (gs[i]'hi) := by
        dsimp only [td, tseitinGateDefs]; exact List.getElem_map _
      rw [hget_t]
      have hvi := hval ⟨i, hi⟩
      have hpi : isPureGate (gs[i]'hi) = true := List.all_eq_true.mp hpure _ (List.getElem_mem hi)
      have hev_pre : ∀ j : Nat, j < i →
          OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (assignToWord vc ρ) (gs.take i) []) j =
            OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (assignToWord vc ρ) gs []) j := by
        intro j hj
        have hsp : gs = gs.take i ++ gs.drop i := (List.take_append_drop i gs).symm
        have hlt : j < (OracleCircuit.evalGates emptyOracle (assignToWord vc ρ) (gs.take i) []).length := by
          rw [evalGates_length, List.length_nil, Nat.zero_add, List.length_take_of_le (Nat.le_of_lt hi)]
          exact hj
        conv_rhs => rw [hsp]
        rw [evalGates_append]
        exact (evalGates_lookup_prefix emptyOracle _ (gs.drop i) _ hlt).symm
      cases hg : gs[i]'hi with
      | falsum => rfl
      | verum => rfl
      | input x =>
          rw [hg] at hvi
          have hx : x < vc := of_decide_eq_true hvi
          dsimp only [tseitinGateDef, PForm.eval, OracleCircuit.Gate.eval]
          rw [pefExtEval_lt vc _ ρ hx, lookup_assignToWord ρ hx]
      | neg s =>
          rw [hg] at hvi
          have hs : s < i := of_decide_eq_true hvi
          dsimp only [tseitinGateDef, OracleCircuit.Gate.eval]
          rw [PForm.eval_neg, PForm.eval, ih s hs (Nat.lt_trans hs hi), hev_pre s hs]
      | conj s₁ s₂ =>
          rw [hg] at hvi
          obtain ⟨hs₁, hs₂⟩ := of_decide_eq_true hvi
          dsimp only [tseitinGateDef, OracleCircuit.Gate.eval]
          rw [PForm.eval_and, PForm.eval, PForm.eval, ih s₁ hs₁ (Nat.lt_trans hs₁ hi),
            ih s₂ hs₂ (Nat.lt_trans hs₂ hi), hev_pre s₁ hs₁, hev_pre s₂ hs₂]
      | oracle _ => rw [hg] at hpi; cases hpi

/-- Quantifier-dependency levels of Tseitin gate extension variables `vc + i` match `gateDepLevels`
exactly (even when additional extension definitions `extraDefs` are appended afterward). -/
theorem extDepLevel_tseitinGateDefs (Φ : PCNF) (vc : Nat) (gs : List OracleCircuit.Gate)
    (extraDefs : List PForm)
    (hval : ∀ i : Fin gs.length, (gs[i.val]).valid vc i.val = true)
    (hpure : gs.all isPureGate = true)
    (hextra : pefExtValid (vc + gs.length) extraDefs) :
    ∀ i : Nat, i < gs.length →
      extDepLevel Φ vc (tseitinGateDefs vc gs ++ extraDefs) (vc + i) =
        (gateDepLevels Φ gs).getD i 0 := by
  have hvalid : pefExtValid vc (tseitinGateDefs vc gs ++ extraDefs) :=
    (pefExtValid_append vc _ _).mpr ⟨pefExtValid_tseitinGateDefs vc gs hval,
      by simpa only [tseitinGateDefs, List.length_map] using hextra⟩
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
      intro hi
      have hi_all : i < (tseitinGateDefs vc gs ++ extraDefs).length := by
        rw [List.length_append, tseitinGateDefs, List.length_map]; omega
      rw [extDepLevel_ext_eq Φ vc _ hvalid i hi_all]
      rw [List.getElem_append_left (by rw [tseitinGateDefs, List.length_map]; exact hi)]
      let td := tseitinGateDefs vc gs
      have hget_t : td[i]'(by dsimp only [td, tseitinGateDefs]; rw [List.length_map]; exact hi) =
          tseitinGateDef vc (gs[i]'hi) := by
        dsimp only [td, tseitinGateDefs]; exact List.getElem_map _
      rw [hget_t]
      rw [gateDepLevels_getElem_eq Φ gs i hi]
      have hvi := hval ⟨i, hi⟩
      have hpi : isPureGate (gs[i]'hi) = true := List.all_eq_true.mp hpure _ (List.getElem_mem hi)
      have hpre_dep : ∀ j : Nat, j < i →
          (gateDepLevels Φ (gs.take i)).getD j 0 = (gateDepLevels Φ gs).getD j 0 := by
        intro j hj
        have hsp : gs = gs.take i ++ gs.drop i := (List.take_append_drop i gs).symm
        have hlt : j < (gs.take i).length := by rw [List.length_take_of_le (Nat.le_of_lt hi)]; exact hj
        conv_rhs => rw [hsp]
        exact (gateDepLevels_getD_append_left Φ (gs.take i) (gs.drop i) hlt).symm
      cases hg : gs[i]'hi with
      | falsum => rfl
      | verum => rfl
      | input x =>
          rw [hg] at hvi
          have hx : x < vc := of_decide_eq_true hvi
          dsimp only [tseitinGateDef, pformDepLevel, gateDepLevelOf]
          exact extDepLevel_lt_base Φ vc _ hx
      | neg s =>
          rw [hg] at hvi
          have hs : s < i := of_decide_eq_true hvi
          dsimp only [tseitinGateDef, PForm.neg, pformDepLevel, gateDepLevelOf]
          rw [Nat.max_zero, ih s hs (Nat.lt_trans hs hi), hpre_dep s hs]
      | conj s₁ s₂ =>
          rw [hg] at hvi
          obtain ⟨hs₁, hs₂⟩ := of_decide_eq_true hvi
          dsimp only [tseitinGateDef, PForm.and, PForm.neg, pformDepLevel, gateDepLevelOf]
          rw [Nat.max_zero, Nat.max_zero, ih s₁ hs₁ (Nat.lt_trans hs₁ hi),
            ih s₂ hs₂ (Nat.lt_trans hs₂ hi), hpre_dep s₁ hs₁, hpre_dep s₂ hs₂]
      | oracle _ => rw [hg] at hpi; cases hpi

/-- Innermost-to-outermost list of all universal variables appearing in `Φ.qprefix`. -/
def univVarsRev (Φ : PCNF) : List Nat :=
  (Φ.qprefix.filterMap fun p => if p.1 == .univ then some p.2 else none).reverse

/-- Membership in `univVarsRev Φ` holds iff `quantOf Φ.qprefix u = some .univ`. -/
theorem mem_univVarsRev_iff {Φ : PCNF} {u : Nat} :
    u ∈ univVarsRev Φ ↔ quantOf Φ.qprefix u = some .univ := by
  dsimp only [univVarsRev]
  rw [List.mem_reverse, List.mem_filterMap]
  constructor
  · rintro ⟨⟨q, v⟩, hp, heq⟩
    cases q with
    | exist => simp at heq
    | univ =>
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at heq
        subst heq
        have haux : ∀ P : Prefix, (prefixVars P).Nodup → (.univ, v) ∈ P → quantOf P v = some .univ := by
          intro P; induction P with
          | nil => intro _ h; cases h
          | cons hd tl ih =>
              intro hnd hmem
              obtain ⟨hnot, htl⟩ := List.nodup_cons.mp hnd
              rcases List.mem_cons.mp hmem with rfl | hp'
              · simp [quantOf]
              · have hne : v ≠ hd.2 := fun h => hnot (h ▸ List.mem_map_of_mem (f := Prod.snd) hp')
                simp only [quantOf, hne, ↓reduceIte]; exact ih htl hp'
        exact haux Φ.qprefix Φ.wf_prefix hp
  · intro hq
    have : ∀ P : Prefix, quantOf P u = some .univ → (.univ, u) ∈ P := by
      intro P; induction P with
      | nil => intro h; cases h
      | cons hd tl ih =>
          rcases hd with ⟨q, v⟩
          intro h
          dsimp only [quantOf] at h
          by_cases huv : u = v
          · subst huv; simp only [↓reduceIte, Option.some.injEq] at h; subst h; exact List.mem_cons_self
          · simp only [huv, ↓reduceIte] at h; exact List.mem_cons_of_mem _ (ih h)
    exact ⟨(.univ, u), this Φ.qprefix hq, by simp⟩

/-- `univVarsRev Φ` lists universal variables in strictly decreasing quantifier level order. -/
theorem univVarsRev_strictly_decreasing (Φ : PCNF) :
    let rev := univVarsRev Φ
    ∀ (i j : Nat) (hi : i < rev.length) (hj : j < rev.length),
      i < j → levelOf Φ.qprefix (rev[j]'hj) < levelOf Φ.qprefix (rev[i]'hi) := by
  have haux : ∀ (P₁ P₂ : Prefix), Φ.qprefix = P₁ ++ P₂ →
      let us := P₂.filterMap fun p => if p.1 == .univ then some p.2 else none
      ∀ (i j : Nat) (hi : i < us.length) (hj : j < us.length),
        i < j → levelOf Φ.qprefix (us[i]'hi) < levelOf Φ.qprefix (us[j]'hj) := by
    intro P₁ P₂; induction P₂ generalizing P₁ with
    | nil => intro _ _ _ _ hj _; cases hj
    | cons hd tl ih =>
        intro heqP
        have hnd : (prefixVars P₁ ++ prefixVars (hd :: tl)).Nodup := by
          have h1 := Φ.wf_prefix; rw [heqP] at h1; simpa only [prefixVars, List.map_append] using h1
        have hw_not_P₁ : hd.2 ∉ prefixVars P₁ := fun hm =>
          (List.nodup_append.mp hnd).2.2 hd.2 hm hd.2 List.mem_cons_self rfl
        have heqP' : Φ.qprefix = (P₁ ++ [hd]) ++ tl := by
          rw [heqP, List.append_assoc, List.singleton_append]
        rcases hd with ⟨q, w⟩
        cases q with
        | exist =>
            simpa only [List.filterMap_cons, show (Quant.exist == Quant.univ) = false from rfl,
              Bool.false_eq_true, ↓reduceIte] using ih (P₁ ++ [(.exist, w)]) heqP'
        | univ =>
            simp only [List.filterMap_cons, beq_self_eq_true, ↓reduceIte]
            intro i j hi hj hij
            cases i with
            | zero =>
                cases j with
                | zero => omega
                | succ j' =>
                    simp only [List.getElem_cons_zero, List.getElem_cons_succ]
                    have hlev_w : levelOf Φ.qprefix w = P₁.length := by
                      rw [heqP, levelOf_append_right hw_not_P₁]; simp [levelOf]
                    let uv := tl.filterMap fun p => if p.1 == .univ then some p.2 else none
                    have hj_mem : uv[j']'(Nat.lt_of_succ_lt_succ hj) ∈ prefixVars tl := by
                      have hm := List.getElem_mem (Nat.lt_of_succ_lt_succ hj)
                      obtain ⟨p, hp, hpeq⟩ := List.mem_filterMap.mp hm
                      split at hpeq
                      · exact (Option.some.inj hpeq) ▸ List.mem_map_of_mem hp
                      · cases hpeq
                    have hj_not : uv[j']'(Nat.lt_of_succ_lt_succ hj) ∉
                        prefixVars (P₁ ++ [(.univ, w)]) := by
                      have hnd' : (prefixVars (P₁ ++ [(.univ, w)]) ++ prefixVars tl).Nodup := by
                        have h1 := Φ.wf_prefix; rw [heqP'] at h1; simpa only [prefixVars, List.map_append] using h1
                      exact fun hm => (List.nodup_append.mp hnd').2.2 _ hm _ hj_mem rfl
                    rw [hlev_w, heqP', levelOf_append_right hj_not]
                    simp only [List.length_append, List.length_singleton]; omega
            | succ i' =>
                cases j with
                | zero => omega
                | succ j' =>
                    exact ih (P₁ ++ [(.univ, w)]) heqP' i' j'
                      (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hij)
  have hinc := haux [] Φ.qprefix (List.nil_append _).symm
  intro rev i j hi hj hij
  set us := Φ.qprefix.filterMap fun p => if p.1 == .univ then some p.2 else none
  have hlen : rev.length = us.length := List.length_reverse
  have hi' : us.length - 1 - i < us.length := by omega
  have hj' : us.length - 1 - j < us.length := by omega
  have hgi : rev[i]'hi = us[us.length - 1 - i]'hi' := by
    dsimp only [rev, univVarsRev]; exact List.getElem_reverse hi
  have hgj : rev[j]'hj = us[us.length - 1 - j]'hj' := by
    dsimp only [rev, univVarsRev]; exact List.getElem_reverse hj
  rw [hgi, hgj]
  exact hinc (us.length - 1 - j) (us.length - 1 - i) hj' hi' (by omega)

/-- Universal strategy response equations `u ↔ w_{S.univWire u}` ordered innermost-to-outermost. -/
def strategyEqHyps (Φ : PCNF) (S : CircuitUnivStrategy Φ) : List PForm :=
  (univVarsRev Φ).map fun u => (PForm.var u).iff (PForm.var (S.varCount + S.univWire u))

/-- Propositional Tseitin-substituted hypotheses for `Φ` under circuit strategy `S`:
gate axioms `pefExtHyps`, universal response equations `strategyEqHyps`, and matrix clauses
`pcnfMatrixPForms Φ`. -/
def strategySubstHyps (Φ : PCNF) (S : CircuitUnivStrategy Φ) : List PForm :=
  pefExtHyps S.varCount (tseitinGateDefs S.varCount S.gates) ++
    strategyEqHyps Φ S ++ pcnfMatrixPForms Φ

/-- Exact semantic equivalence: `strategySubstHyps Φ S` is propositionally unsatisfiable iff
`S.Winning` holds (`S.toUnivStrategy` falsifies `Φ.matrix` on every existential assignment). -/
theorem strategySubstHyps_unsat_iff_winning {Φ : PCNF} (S : CircuitUnivStrategy Φ) :
    (∀ ρ : Nat → Bool, ¬ (∀ h ∈ strategySubstHyps Φ S, h.eval ρ = true)) ↔ S.Winning := by
  constructor
  · intro hunsat e
    cases hmat : evalMatrix Φ.matrix (S.toUnivStrategy.playAssign e) with
    | false => rfl
    | true =>
        exfalso
        let ρ₀ := S.toUnivStrategy.playAssign e
        let ρ := pefExtEval S.varCount (tseitinGateDefs S.varCount S.gates) ρ₀
        apply hunsat ρ
        intro h hm
        rcases List.mem_append.mp hm with h12 | hmat_h
        · rcases List.mem_append.mp h12 with hext | heq
          · exact pefExtEval_satisfies S.varCount _ ρ₀
              (pefExtValid_tseitinGateDefs S.varCount S.gates S.gates_valid) h hext
          · obtain ⟨u, hu_mem, rfl⟩ := List.mem_map.mp heq
            have hu : quantOf Φ.qprefix u = some .univ := mem_univVarsRev_iff.mp hu_mem
            have hu_lt : u < S.varCount := Nat.lt_of_lt_of_le
              (lt_pcnfVarBound_of_mem_prefixVars (mem_vars_of_quantOf_eq_some hu)) S.varCount_ge
            simp only [PForm.eval_iff, PForm.eval, beq_iff_eq]
            dsimp only [ρ]
            rw [pefExtEval_lt S.varCount _ ρ₀ hu_lt,
              pefExtEval_tseitinGateDefs S.varCount S.gates S.gates_valid S.gates_pure ρ₀
                (S.univWire u) (S.univWire_lt u hu)]
            have hag : ∀ x : Nat, quantOf Φ.qprefix x = some .exist →
                levelOf Φ.qprefix x < levelOf Φ.qprefix u → ρ₀ x = e x := by
              intro x hqx _
              dsimp only [ρ₀, UnivStrategy.playAssign]
              rw [hqx]; rfl
            have hulev : levelOf Φ.qprefix u ≤ Φ.qprefix.length :=
              Nat.le_of_lt (levelOf_lt_length_iff_mem_vars.mpr (mem_vars_of_quantOf_eq_some hu))
            rw [evalGates_congr_depLevel Φ S.varCount S.gates S.gates_valid S.gates_pure
              S.inputs_non_univ (levelOf Φ.qprefix u) hag hulev (S.univWire u)
              (S.univWire_lt u hu) (S.univWire_dep u hu)]
            dsimp only [ρ₀, UnivStrategy.playAssign, CircuitUnivStrategy.toUnivStrategy]
            simp only [hu, beq_self_eq_true, ↓reduceIte]
        · have hmv := Nat.le_trans (pcnfMatrixPForms_maxVarSucc_le Φ h hmat_h) S.varCount_ge
          have hcongr : h.eval ρ = h.eval ρ₀ :=
            PForm.eval_congr_occurs h fun v hv =>
              pefExtEval_lt S.varCount _ ρ₀ (Nat.lt_of_lt_of_le (PForm.lt_maxVarSucc_of_occursIn hv) hmv)
          rw [hcongr]
          exact (pcnfMatrixPForms_eval_iff Φ ρ₀).mpr hmat h hmat_h
  · intro hwin ρ hsat
    have hgate : ∀ i : Nat, i < S.gates.length →
        ρ (S.varCount + i) =
          OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (assignToWord S.varCount ρ) S.gates []) i := by
      intro i
      induction i using Nat.strong_induction_on with
      | h i ih =>
          intro hi
          let td := tseitinGateDefs S.varCount S.gates
          have hi' : i < td.length := by
            dsimp only [td, tseitinGateDefs]; rw [List.length_map]; exact hi
          have hmem : ((PForm.var (S.varCount + i)).iff (td[i]'hi')) ∈ strategySubstHyps Φ S :=
            List.mem_append_left _ (List.mem_append_left _
              (mem_pefExtHyps_getElem S.varCount _ i hi'))
          have hev := hsat _ hmem
          simp only [PForm.eval_iff, PForm.eval, beq_iff_eq] at hev
          have hget_td : td[i]'hi' = tseitinGateDef S.varCount (S.gates[i]'hi) := by
            dsimp only [td, tseitinGateDefs]; exact List.getElem_map _
          rw [hget_td] at hev
          rw [hev, evalGates_getElem_eq emptyOracle (assignToWord S.varCount ρ) S.gates i hi]
          have hvi := S.gates_valid ⟨i, hi⟩
          have hpi : isPureGate (S.gates[i]'hi) = true :=
            List.all_eq_true.mp S.gates_pure _ (List.getElem_mem hi)
          have hev_pre : ∀ j : Nat, j < i →
              OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (assignToWord S.varCount ρ)
                (S.gates.take i) []) j =
                OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (assignToWord S.varCount ρ)
                  S.gates []) j := by
            intro j hj
            have hsp : S.gates = S.gates.take i ++ S.gates.drop i := (List.take_append_drop i S.gates).symm
            have hlt : j < (OracleCircuit.evalGates emptyOracle (assignToWord S.varCount ρ)
                (S.gates.take i) []).length := by
              rw [evalGates_length, List.length_nil, Nat.zero_add, List.length_take_of_le (Nat.le_of_lt hi)]
              exact hj
            conv_rhs => rw [hsp]
            rw [evalGates_append]
            exact (evalGates_lookup_prefix emptyOracle _ (S.gates.drop i) _ hlt).symm
          cases hg : S.gates[i]'hi with
          | falsum => rfl
          | verum => rfl
          | input x =>
              rw [hg] at hvi
              have hx : x < S.varCount := of_decide_eq_true hvi
              dsimp only [tseitinGateDef, PForm.eval, OracleCircuit.Gate.eval]
              rw [lookup_assignToWord ρ hx]
          | neg s =>
              rw [hg] at hvi
              have hs : s < i := of_decide_eq_true hvi
              dsimp only [tseitinGateDef, OracleCircuit.Gate.eval]
              rw [PForm.eval_neg, PForm.eval, ih s hs (Nat.lt_trans hs hi), hev_pre s hs]
          | conj s₁ s₂ =>
              rw [hg] at hvi
              obtain ⟨hs₁, hs₂⟩ := of_decide_eq_true hvi
              dsimp only [tseitinGateDef, OracleCircuit.Gate.eval]
              rw [PForm.eval_and, PForm.eval, PForm.eval, ih s₁ hs₁ (Nat.lt_trans hs₁ hi),
                ih s₂ hs₂ (Nat.lt_trans hs₂ hi), hev_pre s₁ hs₁, hev_pre s₂ hs₂]
          | oracle _ => rw [hg] at hpi; cases hpi
    have hmat_ρ : evalMatrix Φ.matrix ρ = true :=
      (pcnfMatrixPForms_eval_iff Φ ρ).mp fun h hh => hsat h (List.mem_append_right _ hh)
    have hmat_play : evalMatrix Φ.matrix (S.toUnivStrategy.playAssign ρ) = true := by
      rw [← hmat_ρ]
      apply evalMatrix_congr
      intro c hc l hl
      dsimp only [UnivStrategy.playAssign]
      cases hq : quantOf Φ.qprefix l.var with
      | none => rfl
      | some q =>
          cases q with
          | exist => rfl
          | univ =>
              simp only [beq_self_eq_true, ↓reduceIte, CircuitUnivStrategy.toUnivStrategy, hq]
              have hmem : ((PForm.var l.var).iff (PForm.var (S.varCount + S.univWire l.var))) ∈
                  strategySubstHyps Φ S :=
                List.mem_append_left _ (List.mem_append_right _
                  (List.mem_map_of_mem (mem_univVarsRev_iff.mpr hq)))
              have hev := hsat _ hmem
              simp only [PForm.eval_iff, PForm.eval, beq_iff_eq] at hev
              rw [← hgate (S.univWire l.var) (S.univWire_lt l.var hq), ← hev]
    rw [hwin ρ] at hmat_play
    cases hmat_play


end PNP.QBFFregeCircuitStrategy
