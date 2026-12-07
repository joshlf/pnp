/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Kab01SmallCircuitEnumAndHardnessTestCore
import PNP.Kab01NWZeroErrorSimulatorAndRefuterCore
import PNP.Kab01EasyWitnessAndUniformZPPTheorem
import PNP.NaturalProofsBarrier
import PNP.Nisan91AC0UnconditionalPRGTheorem
import PNP.EasyWitnessWilliamsBridge
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis
import Mathlib.Computability.DFA
import Mathlib.Tactic.Linarith

/-!
# Kabanets (2001) Unified Atlas: Easy Witnesses, Hardness Tests, & Public Bridges

Unifies the three core formalization modules of Valentine Kabanets, *Easiness Assumptions and
Hardness Tests: Trading Time for Zero Error*, *Journal of Computer and System Sciences*
63(2):236–252 (2001, `doi:10.1006/jcss.2001.1763`) with five live complexity-theory modules in
the public repository:

1. **Natural Proofs & Unconditional `AC⁰` PRG Bridge (`Section 1`):**
   Lifts `isHardTruthTable` into `NaturalProofsBarrier.TruthTableProperty` (`kab01HardnessProp`),
   proves exact hit-count equality `uniformHits (kab01HardnessProp s T) n = hardTableCount n (s n) (T n)`
   and formal `LargeDensity` (`kab01HardnessProp_large_density`), pairing Kabanets's large
   hardness test with `razborov_rudich_natural_proofs_barrier`, `firstHardTable_useful_yet_anti_large`,
   and `Nisan91AC0UnconditionalPRGTheorem.nisan91_unconditional_ac0_prg`.

2. **Williams Easy-Witness & Circuit-SAT Bridge (`Section 2`):**
   Translates any `EasyWitnessWilliamsBridge.SuccinctTableVerifier` into a Kabanets
   `SearchRelation` (`succinctToSearchRelation`) with exact witness equivalence
   (`relLang_succinctToSearchRelation_iff`), bridging `kab01_nexp_easy_witness_dichotomy` to
   `ikw_easy_witness_dichotomy`, `hard_table_verifier_forces_no_easy_witness`, and
   `williams_faster_sat_implies_circuit_lower_bound`.

3. **Finite-Automata Low-Complexity Witness Bridge (`Section 3`):**
   Compiles the enumerated truth tables of `enumCircuits n s` via `FiniteAutomata.compile` into a
   finite deterministic automaton recognizing precisely the `2 ^ n`-bit words computable by
   `SmallCircuit n s`, proving regularity (`enumCircuitWords_regular`) and connecting to
   `FiniteAutomata.diagonal_language_regular`.

4. **Chandra–Kozen–Stockmeyer Alternation & CVP Bridge (`Section 4`):**
   Compiles any `SmallCircuit n s` on input `x` 1-to-1 into a well-formed
   `CKSAPTimeEqPSPACETheorem.Gate` list (`compileGateListToCKS`), proves exact wire-by-wire
   semantic preservation (`cval_compileGateListToCKS`), deduces alternating log-space evaluation
   via `cvpATM_eval` and `cvp_space_bound`, and pairs with `alogspace_p_simulations` and
   `aptime_pspace_simulations`.

5. **Grand Barrier Synthesis & Unified Capstone Atlas (`Section 5`):**
   Integrates `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` and assembles the
   unified capstone theorem `kabanets01_easy_witness_and_hardness_test_unified_atlas`.
-/

namespace PNP.EasyWitnessHardnessTestKabanets01Atlas

open scoped BigOperators
open PNP.Kab01SmallCircuitEnumAndHardnessTestCore
open PNP.Kab01NWZeroErrorSimulatorAndRefuterCore
open PNP.Kab01EasyWitnessAndUniformZPPTheorem
open PNP.NaturalProofsBarrier
open PNP.Nisan91AC0UnconditionalPRGTheorem
open PNP.Nisan91ParityHardnessPRGCore
open PNP.EasyWitnessWilliamsBridge
open PNP.FiniteAutomata
open PNP.FiniteDiagonal
open PNP.CKSAlternatingTMCore
open PNP.CKSAlternatingTimeVsSpaceCore
open PNP.CKSAPTimeEqPSPACETheorem
open PNP.GrandBarrierSynthesis

/-! ## Section 1: Bridge to Natural Proofs Barrier & Unconditional `AC⁰` PRGs -/

section NaturalProofsBridge

/-- Lifts Kabanets's deterministic hardness test `isHardTruthTable` into a
`NaturalProofsBarrier.TruthTableProperty` over `2 ^ n`-bit words. -/
def kab01HardnessProp (s T : Nat → Nat) : TruthTableProperty :=
  fun n w => isHardTruthTable n (s n) (T n) (wordToTable n w)

/-- Exact hit-count correspondence: the number of `2 ^ n`-bit words in `allTruthTables n`
accepted by `kab01HardnessProp s T` equals `hardTableCount n (s n) (T n)`. -/
theorem uniformHits_kab01HardnessProp_eq_hardTableCount (s T : Nat → Nat) (n : Nat) :
    uniformHits (kab01HardnessProp s T) n = hardTableCount n (s n) (T n) := by
  unfold uniformHits hardTableCount
  have hnd : ((allTruthTables n).filter (kab01HardnessProp s T n)).Nodup :=
    (allTruthTables_nodup n).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_bij (fun w _ => wordToTable n w) ?_ ?_ ?_
  · intro w hw
    simp only [List.mem_toFinset, List.mem_filter] at hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hw.2
  · intro w₁ hw₁ w₂ hw₂ heq
    simp only [List.mem_toFinset, List.mem_filter] at hw₁ hw₂
    have hl₁ : w₁.length = 2 ^ n := (mem_allTruthTables_iff n w₁).mp hw₁.1
    have hl₂ : w₂.length = 2 ^ n := (mem_allTruthTables_iff n w₂).mp hw₂.1
    rw [← tableToWord_wordToTable hl₁, ← tableToWord_wordToTable hl₂, heq]
  · intro h hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
    refine ⟨tableToWord h, ?_, wordToTable_tableToWord h⟩
    simp only [List.mem_toFinset, List.mem_filter]
    refine ⟨(mem_allTruthTables_iff n (tableToWord h)).mpr (tableToWord_length h), ?_⟩
    simpa [kab01HardnessProp] using hh

/-- **Razborov–Rudich Largeness of Kabanets's Hardness Test (`kab01HardnessProp_large_density`):**
Whenever `hardTableProb n (s n) (T n) ≥ 1 / invDenom n` at every slice `n` (as established by
`kab01_hard_truth_tables_abundant`), `kab01HardnessProp s T` satisfies formal
`NaturalProofsBarrier.LargeDensity` with denominator `invDenom`. -/
theorem kab01HardnessProp_large_density (s T invDenom : Nat → Nat)
    (hpos : ∀ n, 1 ≤ invDenom n)
    (hprob : ∀ n, (1 : ℚ) / (invDenom n : ℚ) ≤ hardTableProb n (s n) (T n)) :
    LargeDensity (kab01HardnessProp s T) invDenom := by
  intro n
  rw [uniformHits_kab01HardnessProp_eq_hardTableCount]
  have hp := hprob n
  unfold hardTableProb at hp
  have hinv_pos : (0 : ℚ) < (invDenom n : ℚ) := by exact_mod_cast hpos n
  have h2n_pos : (0 : ℚ) < (2 ^ (2 ^ n) : ℚ) := by positivity
  have hmul : (2 ^ (2 ^ n) : ℚ) ≤ (invDenom n : ℚ) * (hardTableCount n (s n) (T n) : ℚ) := by
    have h1 := (div_le_div_iff₀ hinv_pos h2n_pos).mp hp
    linarith
  exact_mod_cast hmul

/-- **Bridge 1 (`kab01_natural_proofs_and_nw_prg_bridge`):**
Unites Kabanets's large hardness-test property (`kab01HardnessProp_large_density`) with the
Razborov–Rudich natural proofs barrier (`razborov_rudich_natural_proofs_barrier`), anti-large
first-hard truth tables (`firstHardTable_useful_yet_anti_large`), and Nisan's unconditional
`AC⁰` polynomial-design PRG (`nisan91_unconditional_ac0_prg`). -/
theorem kab01_natural_proofs_and_nw_prg_bridge :
    (∀ (s T : Nat → Nat) (n : Nat),
      uniformHits (kab01HardnessProp s T) n = hardTableCount n (s n) (T n)) ∧
    (∀ (s T invDenom : Nat → Nat), (∀ n, 1 ≤ invDenom n) →
      (∀ n, (1 : ℚ) / (invDenom n : ℚ) ≤ hardTableProb n (s n) (T n)) →
      LargeDensity (kab01HardnessProp s T) invDenom) ∧
    (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S),
      PRFSecure F invDenom →
      ∀ P : TruthTableProperty,
        ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
    (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
      UsefulAgainstBitSize (isFirstHardProp S) S ∧
      (∀ n : Nat, S n + 1 ≤ 2 ^ n → uniformHits (isFirstHardProp S) n = 1)) ∧
    (∀ (d S m invEps : Nat), 1 ≤ m → 1 ≤ invEps →
      ∃ (q : Nat) (D : PNP.Nisan91AC0DesignCore.NisanDesign m (q * q)
        (nisanBlockSize d S m invEps) (nisanOverlapParam m)),
        Nat.Prime q ∧ q * q ≤ nisanSeedBound d S m invEps ∧
        ∀ C : PNP.Nisan91ParityHardnessPRGCore.AC0Circuit m,
          C.WellFormed → C.depth ≤ d → C.size ≤ S →
          PNP.Nisan91AC0DesignCore.distAdv
            (PNP.Nisan91AC0DesignCore.nisanAC0PRG D) C.eval ≤ (1 : ℚ) / (invEps : ℚ)) :=
  ⟨uniformHits_kab01HardnessProp_eq_hardTableCount,
   kab01HardnessProp_large_density,
   fun F hSec P => razborov_rudich_natural_proofs_barrier F hSec P,
   fun S hS => let h := firstHardTable_useful_yet_anti_large S hS; ⟨h.1, h.2.1⟩,
   nisan91_unconditional_ac0_prg⟩

end NaturalProofsBridge

/-! ## Section 2: Bridge to Williams Easy-Witness & Circuit-SAT Lower Bounds -/

section WilliamsBridge

/-- Translates an `EasyWitnessWilliamsBridge.SuccinctTableVerifier` at input length `n` into a
Kabanets `SearchRelation n n` operating on `TruthTable n` via `tableToWord`. -/
def succinctToSearchRelation (V : SuccinctTableVerifier) (n : Nat) : SearchRelation n n where
  accepts x w := AcceptsTable V (List.ofFn x) (tableToWord w)

/-- Exact witness-existence correspondence between `succinctToSearchRelation V n` and
`EasyWitnessWilliamsBridge.AcceptsTable` on length-`2 ^ n` witness words. -/
theorem relLang_succinctToSearchRelation_iff (V : SuccinctTableVerifier) (n : Nat)
    (x : Fin n → Bool) :
    relLang (succinctToSearchRelation V n) x ↔
      ∃ W : PNP.EasyWitnessWilliamsBridge.Word,
        W.length = 2 ^ n ∧ AcceptsTable V (List.ofFn x) W = true := by
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨tableToWord w, tableToWord_length w, hw⟩
  · rintro ⟨W, hlen, hacc⟩
    refine ⟨wordToTable n W, ?_⟩
    dsimp only [succinctToSearchRelation]
    rw [tableToWord_wordToTable hlen]
    exact hacc

/-- **Bridge 2 (`kab01_williams_easy_witness_bridge`):**
Connects Kabanets (2001)'s `NEXP` truth-table easy-witness dichotomy
(`kab01_nexp_easy_witness_dichotomy`) directly with the Impagliazzo–Kabanets–Wigderson
easy-witness dichotomy (`ikw_easy_witness_dichotomy`), the hard-table witness lower bound
(`hard_table_verifier_forces_no_easy_witness`), and Williams's faster-SAT algorithmic lower bound
(`williams_faster_sat_implies_circuit_lower_bound`). -/
theorem kab01_williams_easy_witness_bridge :
    (∀ (V : SuccinctTableVerifier) (n : Nat) (x : Fin n → Bool),
      relLang (succinctToSearchRelation V n) x ↔
        ∃ W : PNP.EasyWitnessWilliamsBridge.Word,
          W.length = 2 ^ n ∧ AcceptsTable V (List.ofFn x) W = true) ∧
    (∀ (V : SuccinctTableVerifier) (s : Nat → Nat),
      (EasyWitnessFamily (succinctToSearchRelation V) s ∧
        ∀ n : Nat,
          (enumCircuits n (s n)).length ≤ circuitEnumBound n (s n) ∧
          ∀ x : Fin n → Bool,
            (easyWitnessSearch (succinctToSearchRelation V n) (s n) x).isSome = true ↔
              relLang (succinctToSearchRelation V n) x) ∨
      (∃ (n : Nat) (x : Fin n → Bool),
        relLang (succinctToSearchRelation V n) x ∧
        ∀ w : TruthTable n,
          (succinctToSearchRelation V n).accepts x w = true → ¬ hasSmallCircuit n (s n) w)) ∧
    (∀ (V : SuccinctTableVerifier) (S : Nat → Nat),
      (∃ x : PNP.EasyWitnessWilliamsBridge.Word,
        (∃ W : PNP.EasyWitnessWilliamsBridge.Word, AcceptsTable V x W = true) ∧
        ∀ C : PNP.OracleCircuit.Circuit,
          C.WellFormed → C.varCount = x.length → (PNP.OracleCircuit.encode C).length ≤ S x.length →
            AcceptsTable V x (PNP.ConstructiveKarpLipton.circuitTable x.length C) = false) ∨
      ∀ x : PNP.EasyWitnessWilliamsBridge.Word,
        (∃ W : PNP.EasyWitnessWilliamsBridge.Word, AcceptsTable V x W = true) ↔
          ∃ xs ∈ PNP.ConstructiveKarpLipton.wordsUpTo (S x.length),
            ∃ C, PNP.OracleCircuit.parse xs = some C ∧
              C.varCount = x.length ∧
              ∀ q ∈ PNP.ConstructiveKarpLipton.wordsOfLen x.length,
                V.check x q (PNP.ConstructiveKarpLipton.evalPure C) = true) ∧
    (∀ (S : Nat → Nat), (∃ n : Nat, S n + 1 ≤ 2 ^ n) →
      ¬ HasEasyWitnesses (hardTableVerifier S) S) ∧
    (∀ {B S D_bound T_fast : Nat → Nat},
      AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False) :=
  ⟨relLang_succinctToSearchRelation_iff,
   fun V s => kab01_nexp_easy_witness_dichotomy (succinctToSearchRelation V) s,
   ikw_easy_witness_dichotomy,
   hard_table_verifier_forces_no_easy_witness,
   williams_faster_sat_implies_circuit_lower_bound⟩

end WilliamsBridge

/-! ## Section 3: Bridge to Finite Automata Low-Complexity Witness Recognition -/

section FiniteAutomataBridge

/-- Finite list of all `2 ^ n`-bit words representing truth tables of `SmallCircuit n s` circuits. -/
def enumCircuitWords (n s : Nat) : List (List Bool) :=
  (enumCircuits n s).map (fun C => tableToWord C.truthTable)

/-- A binary word `w` lies in `enumCircuitWords n s` iff `w.length = 2 ^ n` and `w` encodes a
truth table computable by some `SmallCircuit n s`. -/
theorem mem_enumCircuitWords_iff (n s : Nat) (w : List Bool) :
    w ∈ enumCircuitWords n s ↔ w.length = 2 ^ n ∧ hasSmallCircuit n s (wordToTable n w) := by
  unfold enumCircuitWords hasSmallCircuit
  simp only [List.mem_map]
  constructor
  · rintro ⟨C, _, rfl⟩
    exact ⟨tableToWord_length C.truthTable, ⟨C, (wordToTable_tableToWord C.truthTable).symm⟩⟩
  · rintro ⟨hlen, C, hCw⟩
    refine ⟨C, mem_enumCircuits C, ?_⟩
    rw [hCw, tableToWord_wordToTable hlen]

/-- Compiling `enumCircuitWords n s` via `FiniteAutomata.compile` yields a finite deterministic
automaton accepting `w` iff `w` is a `2 ^ n`-bit easy-witness truth table of circuit size `≤ s`. -/
theorem enumCircuitWords_dfa_accepts (n s : Nat) (w : List Bool) :
    w ∈ (FiniteAutomata.compile (enumCircuitWords n s)).accepts ↔
      w.length = 2 ^ n ∧ hasSmallCircuit n s (wordToTable n w) := by
  rw [FiniteAutomata.compile_accepts, mem_enumCircuitWords_iff]

/-- The set of `2 ^ n`-bit truth tables computable by `SmallCircuit n s` is a regular language. -/
theorem enumCircuitWords_regular (n s : Nat) :
    Language.IsRegular
      ({w : List Bool | w.length = 2 ^ n ∧ hasSmallCircuit n s (wordToTable n w)} : Language Bool) := by
  have heq : ({w : List Bool | w.length = 2 ^ n ∧ hasSmallCircuit n s (wordToTable n w)} :
      Language Bool) = {w : List Bool | w ∈ enumCircuitWords n s} := by
    ext w
    exact (mem_enumCircuitWords_iff n s w).symm
  rw [heq]
  exact FiniteAutomata.list_language_regular (enumCircuitWords n s)

/-- **Bridge 3 (`kab01_finite_automata_easy_witness_bridge`):**
Connects Kabanets's small-circuit truth-table enumeration `enumCircuits` to `FiniteAutomata.compile`,
`FiniteAutomata.decideWord`, regularity of finite easy-witness slices, and
`FiniteAutomata.diagonal_language_regular`. -/
theorem kab01_finite_automata_easy_witness_bridge :
    (∀ (n s : Nat) (w : List Bool),
      w ∈ (FiniteAutomata.compile (enumCircuitWords n s)).accepts ↔
        w.length = 2 ^ n ∧ hasSmallCircuit n s (wordToTable n w)) ∧
    (∀ (n s : Nat) (w : List Bool),
      FiniteAutomata.decideWord (enumCircuitWords n s) w = true ↔
        w.length = 2 ^ n ∧ hasSmallCircuit n s (wordToTable n w)) ∧
    (∀ (n s : Nat),
      Language.IsRegular
        ({w : List Bool | w.length = 2 ^ n ∧ hasSmallCircuit n s (wordToTable n w)} :
          Language Bool)) ∧
    (∀ (run : Runs) (p : Nat),
      Language.IsRegular
        ({input | language run p input = true} : Language Bool)) :=
  ⟨enumCircuitWords_dfa_accepts,
   fun n s w => (FiniteAutomata.decideWord_iff (enumCircuitWords n s) w).trans
     (mem_enumCircuitWords_iff n s w),
   enumCircuitWords_regular,
   FiniteAutomata.diagonal_language_regular⟩

end FiniteAutomataBridge

/-! ## Section 4: Bridge to Chandra–Kozen–Stockmeyer Alternation & CVP -/

section CKSBridge

/-- Translates a single fan-in-2 `GateOp w` 1-to-1 into a `CKSAPTimeEqPSPACETheorem.Gate`. -/
def compileGateOpToCKS {w : Nat} : GateOp w → CKSAPTimeEqPSPACETheorem.Gate
  | .const b => .input b
  | .not a => .not a.val
  | .and a b => .and a.val b.val
  | .or a b => .or a.val b.val

/-- Compiles a straight-line `GateList n s` evaluated on input `x : Fin n → Bool` into a
`CKSAPTimeEqPSPACETheorem.Gate` list of exact length `n + s`. -/
def compileGateListToCKS {n : Nat} :
    {s : Nat} → GateList n s → (Fin n → Bool) → List CKSAPTimeEqPSPACETheorem.Gate
  | 0, .nil, x => (List.finRange n).map (fun i => CKSAPTimeEqPSPACETheorem.Gate.input (x i))
  | _ + 1, .snoc prev g, x => compileGateListToCKS prev x ++ [compileGateOpToCKS g]

/-- The compiled CKS gate list has exact length `n + s`. -/
@[simp]
theorem compileGateListToCKS_length {n : Nat} :
    ∀ {s : Nat} (gl : GateList n s) (x : Fin n → Bool),
      (compileGateListToCKS gl x).length = n + s
  | 0, .nil, _ => by simp [compileGateListToCKS]
  | s + 1, .snoc prev g, x => by
    simp [compileGateListToCKS, compileGateListToCKS_length prev x, Nat.add_assoc]

/-- Every compiled `GateList n s` satisfies `CKSAPTimeEqPSPACETheorem.WellFormed`. -/
theorem compileGateListToCKS_wellFormed {n : Nat} :
    ∀ {s : Nat} (gl : GateList n s) (x : Fin n → Bool),
      CKSAPTimeEqPSPACETheorem.WellFormed (compileGateListToCKS gl x)
  | 0, .nil, x => by
    intro g hg
    simp only [compileGateListToCKS, List.getElem_map]
  | s + 1, .snoc prev g, x => by
    intro idx hidx
    have hlen : (compileGateListToCKS prev x).length = n + s :=
      compileGateListToCKS_length prev x
    simp only [compileGateListToCKS] at hidx ⊢
    by_cases hlt : idx < (compileGateListToCKS prev x).length
    · rw [List.getElem_append_left hlt]
      exact compileGateListToCKS_wellFormed prev x idx hlt
    · have heq : idx = (compileGateListToCKS prev x).length := by
        simp only [List.length_append, List.length_singleton] at hidx
        omega
      have hidx_ge : (compileGateListToCKS prev x).length ≤ idx := by omega
      rw [List.getElem_append_right hidx_ge]
      have hsub : idx - (compileGateListToCKS prev x).length = 0 := by omega
      simp only [hsub, List.getElem_singleton]
      cases g with
      | const b => trivial
      | not a =>
        dsimp only [compileGateOpToCKS]
        have := a.isLt
        omega
      | and a b =>
        dsimp only [compileGateOpToCKS]
        have := a.isLt
        have := b.isLt
        omega
      | or a b =>
        dsimp only [compileGateOpToCKS]
        have := a.isLt
        have := b.isLt
        omega

/-- Appending gates to a CKS circuit does not change `cval` on strictly earlier indices. -/
theorem cval_append_of_lt (gs extra : List CKSAPTimeEqPSPACETheorem.Gate) :
    ∀ (k : Nat), k < gs.length →
      CKSAPTimeEqPSPACETheorem.cval (gs ++ extra) k = CKSAPTimeEqPSPACETheorem.cval gs k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    let combined := gs ++ extra
    have hget : combined[k]? = gs[k]? := List.getElem?_append_left hk
    change CKSAPTimeEqPSPACETheorem.cval combined k = CKSAPTimeEqPSPACETheorem.cval gs k
    rw [CKSAPTimeEqPSPACETheorem.cval.eq_def, CKSAPTimeEqPSPACETheorem.cval.eq_def, hget]
    cases hopt : gs[k]? with
    | none => rfl
    | some gate =>
      cases gate with
      | input b => rfl
      | not i =>
        dsimp only
        split_ifs with hi
        · rw [ih i hi (lt_trans hi hk)]
        · rfl
      | and i j =>
        dsimp only
        by_cases hi : i < k <;> by_cases hj : j < k
        · simp only [hi, hj, ↓reduceDIte]
          rw [ih i hi (lt_trans hi hk), ih j hj (lt_trans hj hk)]
        · simp only [hi, hj, ↓reduceDIte]
          rw [ih i hi (lt_trans hi hk)]
        · simp only [hi, hj, ↓reduceDIte]
          rw [ih j hj (lt_trans hj hk)]
        · simp only [hi, hj, ↓reduceDIte]
      | or i j =>
        dsimp only
        by_cases hi : i < k <;> by_cases hj : j < k
        · simp only [hi, hj, ↓reduceDIte]
          rw [ih i hi (lt_trans hi hk), ih j hj (lt_trans hj hk)]
        · simp only [hi, hj, ↓reduceDIte]
          rw [ih i hi (lt_trans hi hk)]
        · simp only [hi, hj, ↓reduceDIte]
          rw [ih j hj (lt_trans hj hk)]
        · simp only [hi, hj, ↓reduceDIte]

/-- **Exact Wire-by-Wire Semantic Preservation (`cval_compileGateListToCKS`):**
For every `GateList n s`, input `x`, and wire `w : Fin (n + s)`, `CKSAPTimeEqPSPACETheorem.cval`
on the compiled circuit equals `evalWires gl x w` identically. -/
theorem cval_compileGateListToCKS {n : Nat} :
    ∀ {s : Nat} (gl : GateList n s) (x : Fin n → Bool) (w : Fin (n + s)),
      CKSAPTimeEqPSPACETheorem.cval (compileGateListToCKS gl x) w.val = evalWires gl x w
  | 0, .nil, x, w => by
    have hw : w.val < n := w.isLt
    let base := compileGateListToCKS .nil x
    change CKSAPTimeEqPSPACETheorem.cval base w.val = evalWires .nil x w
    rw [CKSAPTimeEqPSPACETheorem.cval.eq_def]
    have hget : base[w.val]? = some (CKSAPTimeEqPSPACETheorem.Gate.input (x w)) := by
      have hlen_base : w.val < base.length := by
        simp [base, compileGateListToCKS, hw]
      rw [List.getElem?_eq_getElem hlen_base]
      simp [base, compileGateListToCKS]
    rw [hget]
    rfl
  | s + 1, .snoc prev g, x, w => by
    have hlen : (compileGateListToCKS prev x).length = n + s :=
      compileGateListToCKS_length prev x
    by_cases hw : w.val < n + s
    · rw [evalWires_snoc_lt prev g x w hw]
      have hlt : w.val < (compileGateListToCKS prev x).length := by omega
      simp only [compileGateListToCKS]
      rw [cval_append_of_lt (compileGateListToCKS prev x) [compileGateOpToCKS g] w.val hlt]
      exact cval_compileGateListToCKS prev x ⟨w.val, hw⟩
    · have hw_eq : w.val = n + s := by omega
      rw [evalWires_snoc_eq_last prev g x w hw_eq]
      let ext := compileGateListToCKS prev x ++ [compileGateOpToCKS g]
      change CKSAPTimeEqPSPACETheorem.cval ext w.val = evalGateOp (evalWires prev x) g
      rw [CKSAPTimeEqPSPACETheorem.cval.eq_def]
      have hget : ext[w.val]? = some (compileGateOpToCKS g) := by
        dsimp only [ext]
        rw [List.getElem?_append_right (by omega), hlen]
        have hsub : w.val - (n + s) = 0 := by omega
        rw [hsub]
        rfl
      rw [hget]
      cases g with
      | const b => rfl
      | not a =>
        have ha : a.val < w.val := by have := a.isLt; omega
        have hal : a.val < (compileGateListToCKS prev x).length := by have := a.isLt; omega
        dsimp only [compileGateOpToCKS, evalGateOp]
        simp only [ha, ↓reduceDIte]
        rw [cval_append_of_lt _ _ a.val hal, cval_compileGateListToCKS prev x a]
      | and a b =>
        have ha : a.val < w.val := by have := a.isLt; omega
        have hb : b.val < w.val := by have := b.isLt; omega
        have hal : a.val < (compileGateListToCKS prev x).length := by have := a.isLt; omega
        have hbl : b.val < (compileGateListToCKS prev x).length := by have := b.isLt; omega
        dsimp only [compileGateOpToCKS, evalGateOp]
        simp only [ha, hb, ↓reduceDIte]
        rw [cval_append_of_lt _ _ a.val hal, cval_append_of_lt _ _ b.val hbl,
          cval_compileGateListToCKS prev x a, cval_compileGateListToCKS prev x b]
      | or a b =>
        have ha : a.val < w.val := by have := a.isLt; omega
        have hb : b.val < w.val := by have := b.isLt; omega
        have hal : a.val < (compileGateListToCKS prev x).length := by have := a.isLt; omega
        have hbl : b.val < (compileGateListToCKS prev x).length := by have := b.isLt; omega
        dsimp only [compileGateOpToCKS, evalGateOp]
        simp only [ha, hb, ↓reduceDIte]
        rw [cval_append_of_lt _ _ a.val hal, cval_append_of_lt _ _ b.val hbl,
          cval_compileGateListToCKS prev x a, cval_compileGateListToCKS prev x b]

/-- **Alternating Log-Space Evaluation of `SmallCircuit` (`smallCircuit_eval_via_cvpATM`):**
Every `SmallCircuit n s` evaluated on `x` is decided by `CKSAPTimeEqPSPACETheorem.cvpATM` in
alternating time `C.out.val + 1 ≤ n + s` and alternating space `Nat.size C.out.val + 1`
(logarithmic in `n + s`). -/
theorem smallCircuit_eval_via_cvpATM {n s : Nat} (C : SmallCircuit n s) (x : Fin n → Bool)
    (b : Bool) :
    let gs := compileGateListToCKS C.gates x
    (cvpATM gs).eval (C.out.val + 1) (C.out.val, b) = (C.eval x == b) ∧
    (cvpATM gs).SpaceBound (fun c => Nat.size c.1 + 1) (Nat.size C.out.val + 1) (C.out.val, b) := by
  dsimp only
  have hwf := compileGateListToCKS_wellFormed C.gates x
  have hlt : C.out.val < (compileGateListToCKS C.gates x).length := by
    rw [compileGateListToCKS_length]
    exact C.out.isLt
  have heval := cvpATM_eval (compileGateListToCKS C.gates x) hwf C.out.val hlt
    (C.out.val + 1) (le_refl _) b
  rw [cval_compileGateListToCKS C.gates x C.out] at heval
  exact ⟨heval, cvp_space_bound (compileGateListToCKS C.gates x) hwf C.out.val b⟩

/-- **Bridge 4 (`kab01_cks_alternation_cvp_bridge`):**
Unites verified 1-to-1 compilation of `SmallCircuit` into `CKSAPTimeEqPSPACETheorem.cvpATM`
with the Chandra–Kozen–Stockmeyer `ALOGSPACE = P` simulation theorem. -/
theorem kab01_cks_alternation_cvp_bridge :
    (∀ {n s : Nat} (C : SmallCircuit n s) (x : Fin n → Bool) (b : Bool),
      let gs := compileGateListToCKS C.gates x
      (cvpATM gs).eval (C.out.val + 1) (C.out.val, b) = (C.eval x == b) ∧
      (cvpATM gs).SpaceBound (fun c => Nat.size c.1 + 1) (Nat.size C.out.val + 1) (C.out.val, b)) ∧
    ((∀ L, ALOGSPACE L → ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ)
        (_ : DecidableEq Γ) (M : TapeATM Q Γ) (c b : ℕ), ∀ x : List Bool,
        (L x = true ↔ M.init ∈ labels (M.toATM x)
            (cfgSet x.length (c * Nat.log 2 x.length + c))
            (cfgSet (Q := Q) (Γ := Γ) x.length (c * Nat.log 2 x.length + c)).card) ∧
        (cfgSet (Q := Q) (Γ := Γ) x.length (c * Nat.log 2 x.length + c)).card ≤
          Fintype.card Q * ((x.length + 1) * ((c * Nat.log 2 x.length + c) *
            ((Fintype.card Γ + 1) ^ c * (x.length + 1) ^ (c * Fintype.card Γ)))) ∧
        fixpointTests (M.toATM x) (cfgSet x.length (c * Nat.log 2 x.length + c)) ≤
          (cfgSet (Q := Q) (Γ := Γ) x.length (c * Nat.log 2 x.length + c)).card *
            (cfgSet (Q := Q) (Γ := Γ) x.length (c * Nat.log 2 x.length + c)).card * (b + 1)) ∧
      (∀ L, PTIME1 L → ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ)
        (_ : DecidableEq Γ) (M : DTM1 Q Γ) (q₀ qacc : Q) (blank : Γ) (sym : Bool → Γ)
        (T : ℕ → ℕ) (k : ℕ), ∀ x : List Bool,
        (L x = true ↔
          (tableauATM (M.tableau (inputCfg q₀ blank sym x))
              (Finset.univ : Finset (Γ × Option Q)).toList
              ((Finset.univ : Finset Γ).toList.map fun a => (a, some qacc))).eval
            (2 * T x.length + 1) (.root (T x.length)) = true) ∧
        (tableauATM (M.tableau (inputCfg q₀ blank sym x))
            (Finset.univ : Finset (Γ × Option Q)).toList
            ((Finset.univ : Finset Γ).toList.map fun a => (a, some qacc))).SpaceBound TabCfg.size
          (2 * (k * Nat.size x.length + Nat.size k + 3) + 4) (.root (T x.length)))) :=
  ⟨fun C x b => smallCircuit_eval_via_cvpATM C x b, alogspace_p_simulations⟩

end CKSBridge

/-! ## Section 5: Grand Barrier Synthesis & Unified Kabanets (2001) Capstone Atlas -/

section UnifiedCapstoneAtlas

/-- **Bridge 5 (`kab01_grand_barrier_synthesis_bridge`):**
Places Kabanets's (2001) unconditional zero-error `RP` refuter-free-lunch theorem, easy-witness
win-win dichotomy, and large hardness-test density directly alongside the repository's four-barrier
synthesis (`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem kab01_grand_barrier_synthesis_bridge
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Kabanets (2001) large hardness test + unconditional uniform refuter-free zero-error `RP`:
    ((∀ (s T invDenom : Nat → Nat), (∀ n, 1 ≤ invDenom n) →
        (∀ n, (1 : ℚ) / (invDenom n : ℚ) ≤ hardTableProb n (s n) (T n)) →
        LargeDensity (kab01HardnessProp s T) invDenom) ∧
      (∀ {m s_M : Nat → Nat}, (∀ n, 1 ≤ m n) → ∀ (a invDelta : Nat → Nat),
        (∀ n, 1 ≤ invDelta n) → ∀ (V : ∀ n : Nat, RPVerifier n (m n) (s_M n)) (n : Nat),
        ∃ (ℓ T q : Nat) (D : NWDesign (m n) (q * q) ℓ (a n)),
          1 ≤ ℓ ∧ 1 ≤ T ∧ 2 * m n * T ≤ 2 ^ ℓ ∧ Nat.Prime q ∧
          (∀ x h, (V n).lang x = false →
            zeroErrSim (nwReconSize (m n) (a n) (s_M n)) T D ((V n).circuit x).eval h ≠
              some true) ∧
          (∀ (R : MistakeRefuter n) (h : TruthTable ℓ),
            ¬ refuterFindsMistake (nwReconSize (m n) (a n) (s_M n)) T D (V n) R.target h) ∧
          (∀ h : TruthTable ℓ,
            isHardTruthTable ℓ (nwReconSize (m n) (a n) (s_M n)) T h = true →
              ∀ R : MistakeRefuter n,
                zeroErrSim (nwReconSize (m n) (a n) (s_M n)) T D ((V n).circuit R.target).eval h =
                  some ((V n).lang R.target)) ∧
          (1 : ℚ) - (1 : ℚ) / (invDelta n : ℚ) ≤
            (((Finset.univ : Finset (TruthTable ℓ)).filter
              (fun h => ∀ x : Fin n → Bool,
                zeroErrSim (nwReconSize (m n) (a n) (s_M n)) T D ((V n).circuit x).eval h =
                  some ((V n).lang x))).card : ℚ) / (2 ^ (2 ^ ℓ) : ℚ))) ∧
    -- (2) Relativization vs. white-box non-extensionality, Natural Proofs, & Williams barriers:
    ((∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S),
        PRFSecure F invDenom →
        ∀ P : TruthTableProperty,
          ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False) ∧
      (∀ n S : Nat, S + 1 ≤ 2 ^ n →
        PNP.WindowCollapseAndMetaComplexity.TimeBoundedIncompressible S n
          (PNP.ConstructiveKarpLipton.firstHardTable n S))) := by
  have hgb := four_barrier_and_escape_route_synthesis
  exact ⟨⟨kab01HardnessProp_large_density,
          fun hm a invDelta hDelta V n =>
            kab01_rp_uniform_refuter_free_lunch hm a invDelta hDelta V n⟩,
         ⟨hgb.2.1.1, hgb.2.2.2.1, hgb.2.2.2.2.2.1⟩⟩

/-- **Unified Kabanets (2001) Capstone Atlas (`kabanets01_easy_witness_and_hardness_test_unified_atlas`):**
Assembles the complete four-module mechanization of Valentine Kabanets (2001,
`doi:10.1006/jcss.2001.1763`):
1. Exponential hardness-test abundance and non-vacuous parameter existence;
2. Nisan–Wigderson hybrid reconstruction and unconditional zero-error `RP` & `BPP` simulations;
3. Easy-witness win-win dichotomy, asymptotic `RP` search-avoidance LB, uniform refuter-proof
   `RP` simulation, and `NEXP` truth-table dichotomy;
4. All three concrete `decide` sharpness witnesses (`zeroTT2` vs. `nwGen`, `BPP` false positive
   vs. `RP` zero error, and `XOR_2` hardness on `n = 2`); and
5. All five live public complexity-theory bridges (`NaturalProofsBarrier` + `Nisan91AC0UnconditionalPRGTheorem`,
   `EasyWitnessWilliamsBridge`, `FiniteAutomata`, `CKSAPTimeEqPSPACETheorem`, and
   `GrandBarrierSynthesis`). -/
theorem kabanets01_easy_witness_and_hardness_test_unified_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- Pillar 1: Exponential hardness-test abundance & parameter existence
    ((∀ {n s T : Nat}, 1 ≤ n → 1 ≤ T → T ≤ 2 ^ (n - 1) →
        1 - (2 * (circuitEnumBound n s : ℚ)) / (2 ^ (T ^ 2 / (4 * 2 ^ n)) : ℚ) ≤
          hardTableProb n s T) ∧
      (∀ (s invDelta R : Nat), 1 ≤ invDelta → 1 ≤ R →
        ∃ (n T : Nat), 1 ≤ n ∧ 1 ≤ T ∧ 2 * R * T ≤ 2 ^ n ∧
          (1 : ℚ) - (1 : ℚ) / (invDelta : ℚ) ≤ hardTableProb n s T)) ∧
    -- Pillar 2: NW hybrid reconstruction + unconditional zero-error `RP` & `BPP` simulations
    ((∀ {m t ℓ a s_M : Nat}, 1 ≤ m → ∀ (D : NWDesign m t ℓ a) (h : TruthTable ℓ)
        (E : SmallCircuit m s_M),
        ∃ C : SmallCircuit ℓ (nwReconSize m a s_M),
          PNP.Nisan91AC0DesignCore.distAdv (nwGen D h) E.eval / (m : ℚ) ≤
            (agreeCountTT C.truthTable h : ℚ) / (2 ^ ℓ : ℚ) - (1 : ℚ) / 2) ∧
      (∀ {n m s_M : Nat}, 1 ≤ m → ∀ (a invDelta : Nat), 1 ≤ invDelta →
        ∀ (V : RPVerifier n m s_M),
          ∃ (ℓ T q : Nat) (D : NWDesign m (q * q) ℓ a),
            1 ≤ ℓ ∧ 1 ≤ T ∧ 2 * m * T ≤ 2 ^ ℓ ∧ Nat.Prime q ∧
            (∀ x h, V.lang x = false →
              zeroErrSim (nwReconSize m a s_M) T D (V.circuit x).eval h ≠ some true) ∧
            (∀ x h b,
              zeroErrSim (nwReconSize m a s_M) T D (V.circuit x).eval h = some b →
                b = V.lang x) ∧
            (1 : ℚ) - (1 : ℚ) / (invDelta : ℚ) ≤
              (((Finset.univ : Finset (TruthTable ℓ)).filter
                (fun h => ∀ x : Fin n → Bool,
                  zeroErrSim (nwReconSize m a s_M) T D (V.circuit x).eval h =
                    some (V.lang x))).card : ℚ) / (2 ^ (2 ^ ℓ) : ℚ)) ∧
      (∀ {n m s_M : Nat}, 1 ≤ m → ∀ (a invDelta : Nat), 1 ≤ invDelta →
        ∀ (V : BPPVerifier n m s_M),
          ∃ (ℓ T q : Nat) (D : NWDesign m (q * q) ℓ a),
            1 ≤ ℓ ∧ 1 ≤ T ∧ 6 * m * T ≤ 2 ^ ℓ ∧ Nat.Prime q ∧
            (∀ x h b,
              zeroErrBPPSim (nwReconSize m a s_M) T D (V.circuit x).eval h = some b →
                b = V.lang x) ∧
            (1 : ℚ) - (1 : ℚ) / (invDelta : ℚ) ≤
              (((Finset.univ : Finset (TruthTable ℓ)).filter
                (fun h => ∀ x : Fin n → Bool,
                  zeroErrBPPSim (nwReconSize m a s_M) T D (V.circuit x).eval h =
                    some (V.lang x))).card : ℚ) / (2 ^ (2 ^ ℓ) : ℚ))) ∧
    -- Pillar 3: Easy-Witness win-win dichotomy & `NEXP` truth-table dichotomy
    ((∀ {n k : Nat} (V : SearchRelation n k) (s : Nat),
        (∀ x : Fin n → Bool, (easyWitnessSearch V s x).isSome = true ↔ relLang V x) ∨
        (∃ x : Fin n → Bool,
          relLang V x ∧
          (∀ C : SmallCircuit k s, V.accepts x C.truthTable = false) ∧
          (∀ w : TruthTable k, V.accepts x w = true → ¬ hasSmallCircuit k s w))) ∧
      (∀ (V : ∀ n : Nat, SearchRelation n n) (s : Nat → Nat),
        (EasyWitnessFamily V s ∧
          ∀ n : Nat,
            (enumCircuits n (s n)).length ≤ circuitEnumBound n (s n) ∧
            ∀ x : Fin n → Bool,
              (easyWitnessSearch (V n) (s n) x).isSome = true ↔ relLang (V n) x) ∨
        (∃ (n : Nat) (x : Fin n → Bool),
          relLang (V n) x ∧
          ∀ w : TruthTable n, (V n).accepts x w = true → ¬ hasSmallCircuit n (s n) w))) ∧
    -- Pillar 4: Concrete sharpness witnesses (`decide`-verified)
    (((1 : ℚ) / 2 ≤ PNP.Nisan91AC0DesignCore.unifProb denseOr2 ∧
        (∀ z : Fin 4 → Bool, denseOr2 (nwGen concreteDesign24 zeroTT2 z) = false) ∧
        isHardTruthTable 2 1 1 zeroTT2 = false ∧
        zeroErrSim 1 1 concreteDesign24 denseOr2 zeroTT2 = none) ∧
      (PNP.Nisan91AC0DesignCore.unifProb sparseNor2 ≤ (1 : ℚ) / 3 ∧
        rawBPPMajSim concreteDesign24 sparseNor2 zeroTT2 = true ∧
        zeroErrBPPSim 1 1 concreteDesign24 sparseNor2 zeroTT2 = none) ∧
      (isHardTruthTable 2 0 1 xor2TT = true ∧
        isHardTruthTable 2 0 1 proj0TT = false ∧
        hardTableCount 2 0 1 = 4 ∧
        zeroErrSim 0 1 concreteDesign24 denseOr2 xor2TT = some true)) ∧
    -- Pillar 5: Five public complexity-theory bridges
    ((∀ (s T : Nat → Nat) (n : Nat),
        uniformHits (kab01HardnessProp s T) n = hardTableCount n (s n) (T n)) ∧
      (∀ (V : SuccinctTableVerifier) (n : Nat) (x : Fin n → Bool),
        relLang (succinctToSearchRelation V n) x ↔
          ∃ W : PNP.EasyWitnessWilliamsBridge.Word,
            W.length = 2 ^ n ∧ AcceptsTable V (List.ofFn x) W = true) ∧
      (∀ (n s : Nat) (w : List Bool),
        w ∈ (FiniteAutomata.compile (enumCircuitWords n s)).accepts ↔
          w.length = 2 ^ n ∧ hasSmallCircuit n s (wordToTable n w)) ∧
      (∀ {n s : Nat} (C : SmallCircuit n s) (x : Fin n → Bool) (b : Bool),
        let gs := compileGateListToCKS C.gates x
        (cvpATM gs).eval (C.out.val + 1) (C.out.val, b) = (C.eval x == b) ∧
        (cvpATM gs).SpaceBound (fun c => Nat.size c.1 + 1) (Nat.size C.out.val + 1)
          (C.out.val, b)) ∧
      (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S),
        PRFSecure F invDenom →
        ∀ P : TruthTableProperty,
          ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S))) :=
  ⟨⟨fun hn hT1 hTM => (kab01_hard_truth_tables_abundant hn hT1 hTM).2,
    kab01_exists_abundant_hardness_params⟩,
   ⟨fun hm D h E => kab01_nw_distinguisher_gives_approximator hm D h E,
    fun hm a invDelta hDelta V => kab01_zeroErrSim_zpp_guarantee hm a invDelta hDelta V,
    fun hm a invDelta hDelta V => kab01_zeroErrBPPSim_zpp_guarantee hm a invDelta hDelta V⟩,
   ⟨fun V s => kab01_easy_witness_win_win_dichotomy V s,
    kab01_nexp_easy_witness_dichotomy⟩,
   ⟨kab01_bad_seed_zero_breaks_nwGen,
    ⟨kab01_bpp_false_positive_vs_rp_zero_error.1,
     kab01_bpp_false_positive_vs_rp_zero_error.2.1,
     kab01_bpp_false_positive_vs_rp_zero_error.2.2.1⟩,
    ⟨kab01_xor2_hard_against_size0_circuits.1,
     kab01_xor2_hard_against_size0_circuits.2.1,
     kab01_xor2_hard_against_size0_circuits.2.2.2.1,
     kab01_xor2_hard_against_size0_circuits.2.2.2.2⟩⟩,
   ⟨uniformHits_kab01HardnessProp_eq_hardTableCount,
    relLang_succinctToSearchRelation_iff,
    enumCircuitWords_dfa_accepts,
    fun C x b => smallCircuit_eval_via_cvpATM C x b,
    kab01_grand_barrier_synthesis_bridge.2.1⟩⟩

end UnifiedCapstoneAtlas

end PNP.EasyWitnessHardnessTestKabanets01Atlas
