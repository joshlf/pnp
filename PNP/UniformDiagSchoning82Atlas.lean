/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Sch82SharpnessAndWitnessTheorem
import PNP.FiniteAutomata
import PNP.ConstructiveKarpLipton
import PNP.SelfReduciblePSPACE
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

/-!
# Unified Schöning (1982) Uniform Diagonalization Atlas

This module is the fourth and capstone file formalizing:

> Uwe Schöning,
> *"A uniform approach to obtain diagonal sets in complexity classes"*,
> *Theoretical Computer Science* **18**(1):95–103 (April 1982),
> `doi:10.1016/0304-3975(82)90114-1`.

This standalone clocked `WordProg` formalization—covering recursively presentable classes closed
under finite variations, countable effective unions, Ladner's theorem, `NP ≠ coNP` separations,
unconditional `EXP \ (P ∪ EXP-complete)` intermediate sets, strict infinite degree density chains,
three structural sharpness counterexamples, four executable `decide` witnesses, and five live
public `PNP` bridges—complements `cslib-frontier`'s
`Classes/{RecursivelyPresentable,UniformDiagonalization,Ladner}.lean`.

## Five Live Public `PNP` Bridges

1. **Bridge 1 (`sch82_bridge_finite_automata`):**
   Compiles every finite word list `PNP.FiniteAutomata.decideWord words` and every finite-state
   `DFA Bool (Fin m)` (`m ≥ 1`, start state `0`) directly into `WordProg` (`InP`), proving
   `FinDFARegClass ⊆ InP` (where `InP` and `InL` are `RecPresentable ∧ ClosedUnderFiniteVar`),
   contrasting with Schöning's unconditional diagonal intermediate set `D ∉ InP` (hence
   `¬ FinDFARegClass D`), and pairing with `PNP.FiniteAutomata.list_language_regular` and
   `PNP.FiniteAutomata.diagonal_language_regular`.
2. **Bridge 2 (`sch82_bridge_constructive_karp_lipton`):**
   Connects Schöning's Ladner (`NP \ (P ∪ NPC)`) and `NP ≠ coNP` diagonalization corollaries with
   `PNP.ConstructiveKarpLipton.inP_implies_inPPoly`, choice-free Shannon non-uniform separation
   (`diagonalHardLang_not_inPPoly`), and witness-circuit Karp–Lipton `Π₂ ↔ Σ₂` collapse
   (`inPPoly_satWord_imp_pi2_iff_sigma2`).
3. **Bridge 3 (`sch82_bridge_self_reducible_pspace`):**
   Connects Schöning's non-complete intermediate sets and Ladner density steps with
   `PNP.SelfReduciblePSPACE.bstarQBF_collapsing`, `testOracleQBF_sat`, and the uniform
   oracle-solver refutation `no_uniform_qbf_collapsing_solver`.
4. **Bridge 4 (`sch82_bridge_cks_aptime_pspace`):**
   Connects Schöning's unconditional `EXP \ (P ∪ EXP-complete)` intermediate set and infinite
   strictly ascending degree chain inside `InEXP` with Chandra–Kozen–Stockmeyer (1981)'s
   `APTIME = PSPACE`, `ALOGSPACE = P`, and `APSPACE = EXPTIME` complementation and inclusion
   theorems (`aptime_pspace_simulations`, `alogspace_compl`, `apspace_compl`).
5. **Bridge 5 (`sch82_bridge_grand_barrier_synthesis`, Peano-consistency isolated):**
   Unites Schöning's uniform diagonalization, `NP \ (P ∪ NPC)`, unconditional
   `EXP \ (P ∪ EXP-complete)`, and all three structural sharpness contrasts with the active-variable
   SAT and Shannon non-uniform conjuncts of `unconditional_constructive_separations_choice_free`
   and `four_barrier_and_escape_route_synthesis` from `PNP.GrandBarrierSynthesis`.

**Scope & Assumption Boundary.** The `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`
premise is isolated strictly to Bridge 5 (`sch82_bridge_grand_barrier_synthesis`) and the unified
atlas theorem `uniform_diag_schoning82_atlas`. All core Schöning (1982) theorems, unconditional
`EXP \ (P ∪ EXP-complete)` intermediate sets and dense chains, structural sharpness contrasts,
executable `decide` witnesses, and Bridges 1–4 are completely independent of Peano consistency.
Open complexity separations (`P ≠ NP`, `NP ≠ coNP`) remain open and are neither claimed nor assumed.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PNP.UniformDiagSchoning82Atlas

open PNP.Sch82

/-! ## Section 1: Bridge 1 — Concrete `FiniteAutomata` Compilation into `WordProg` (`InP`) -/

/-- Upper bound on word lengths occurring in a finite word list `words`. -/
def maxWordLen (words : List Word) : ℕ :=
  words.foldl (fun acc w => max acc w.length) 0

/-- Every word `w ∈ words` satisfies `w.length ≤ maxWordLen words`. -/
theorem length_le_maxWordLen {words : List Word} {w : Word} (hw : w ∈ words) :
    w.length ≤ maxWordLen words := by
  have hgen : ∀ (ws : List Word) (init : ℕ),
      (∀ u ∈ ws, u.length ≤ ws.foldl (fun acc x => max acc x.length) init) ∧
      init ≤ ws.foldl (fun acc x => max acc x.length) init := by
    intro ws
    induction ws with
    | nil => intro init; exact ⟨fun _ h => (by cases h), le_refl init⟩
    | cons u us ih =>
      intro init
      obtain ⟨hus, hinit⟩ := ih (max init u.length)
      refine ⟨fun x hx => ?_, le_trans (le_max_left _ _) hinit⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact le_trans (le_max_right _ _) hinit
      · exact hus x hx'
  exact (hgen words 0).1 w hw

/-- Deterministic `WordProg` deciding `PNP.FiniteAutomata.decideWord words` via `patchFinite`. -/
def finiteWordListProg (words : List Word) : WordProg :=
  let cutoff := maxWordLen words + 1
  .patchFinite cutoff (buildBoolTable (PNP.FiniteAutomata.decideWord words) cutoff) (.constB false)

/-- Every finite word list language `PNP.FiniteAutomata.decideWord words` belongs to `InP`. -/
theorem finiteAutomata_decideWord_inP (words : List Word) :
    InP (PNP.FiniteAutomata.decideWord words) := by
  let cutoff := maxWordLen words + 1
  let tbl := buildBoolTable (PNP.FiniteAutomata.decideWord words) cutoff
  refine ⟨finiteWordListProg words, tbl.length + 3, 1, by omega, fun x => ?_⟩
  have hev := evalWP_patchFinite (co := cutoff) (tbl := tbl) (base := .constB false)
    (x := x) (fb := 1) (b := false)
    (fuel := (tbl.length + 3) * (x.length + 1) ^ 1)
    (by simp; nlinarith) (fun _ => by rw [evalWP_eq]; simp [evalWPStep])
  change (evalWP (.patchFinite cutoff tbl (.constB false)) x _).1 =
    some (PNP.FiniteAutomata.decideWord words x)
  rw [hev]; congr 1
  by_cases hlt : x.length < cutoff
  · simp only [hlt, ↓reduceIte]
    exact lookupBoolTable_buildBoolTable (PNP.FiniteAutomata.decideWord words) cutoff hlt
  · simp only [hlt, ↓reduceIte]
    have hnotmem : x ∉ words := by
      intro hmem
      have hle := length_le_maxWordLen hmem
      dsimp only [cutoff] at hlt; omega
    cases h : PNP.FiniteAutomata.decideWord words x
    · rfl
    · exact False.elim (hnotmem ((PNP.FiniteAutomata.decideWord_iff words x).mp h))

/-- Class of binary languages accepted by finite-state table DFAs `runDFATable`. -/
def FinDFARegClass : LangClass :=
  fun L => ∃ (m : ℕ) (t0 t1 : List ℕ) (acc : List Bool), ∀ x : Word, L x = runDFATable m t0 t1 acc x

/-- Every `FinDFARegClass` language belongs to `InP` via `WordProg.dfaProg`. -/
theorem finDFARegClass_subset_inP {L : Lang} (hL : FinDFARegClass L) : InP L := by
  obtain ⟨m, t0, t1, acc, hM⟩ := hL
  refine ⟨.dfaProg m t0 t1 acc, 1, 1, le_refl 1, fun x => ?_⟩
  rw [evalWP_eq]; dsimp only [evalWPStep]
  have hnot : ¬ 1 * (x.length + 1) ^ 1 < x.length + 1 := by simp
  simp only [hnot, ↓reduceIte, hM x]

/-- Compile any concrete `DFA Bool (Fin m)` (`m ≥ 1`) with start state `0` into `WordProg.dfaProg`. -/
noncomputable def compileFinDFA {m : ℕ} (M : DFA Bool (Fin m)) : WordProg :=
  let trans0 := (List.finRange m).map (fun s => (M.step s false).val)
  let trans1 := (List.finRange m).map (fun s => (M.step s true).val)
  let acc := (List.finRange m).map (fun s => @decide (s ∈ M.accept) (Classical.propDecidable _))
  .dfaProg m trans0 trans1 acc

/-- Exact state-evolution correspondence for `compileFinDFA M`. -/
theorem runDFATable_compileFinDFA {m : ℕ} (hm : 0 < m) (M : DFA Bool (Fin m))
    (hstart : M.start = ⟨0, hm⟩) (x : Word) :
    runDFATable m
      ((List.finRange m).map (fun s => (M.step s false).val))
      ((List.finRange m).map (fun s => (M.step s true).val))
      ((List.finRange m).map (fun s => @decide (s ∈ M.accept) (Classical.propDecidable _))) x =
      @decide (x ∈ M.accepts) (Classical.propDecidable _) := by
  let fr := List.finRange m
  let t0 := fr.map (fun s => (M.step s false).val)
  let t1 := fr.map (fun s => (M.step s true).val)
  let acc := fr.map (fun s => @decide (s ∈ M.accept) (Classical.propDecidable _))
  have hfin_get (s : Fin m) : fr[s.val]? = some s := by
    have hlt : s.val < fr.length := by simp [fr, s.isLt]
    rw [List.getElem?_eq_getElem hlt]
    simp [fr]
  have hfold : ∀ (w : Word) (s : Fin m),
      w.foldl (fun st b => (if b then t1 else t0).getD st 0 % m) s.val = (M.evalFrom s w).val := by
    intro w
    induction w with
    | nil => intro s; rfl
    | cons b bs ih =>
      intro s
      simp only [List.foldl_cons, DFA.evalFrom_cons]
      have hstep : ((if b then t1 else t0).getD s.val 0) % m = (M.step s b).val := by
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, t0, List.getD_eq_getElem?_getD,
            List.getElem?_map, hfin_get s, Option.map_some, Option.getD_some]
          exact Nat.mod_eq_of_lt (M.step s false).isLt
        · simp only [↓reduceIte, t1, List.getD_eq_getElem?_getD, List.getElem?_map,
            hfin_get s, Option.map_some, Option.getD_some]
          exact Nat.mod_eq_of_lt (M.step s true).isLt
      rw [hstep]
      exact ih (M.step s b)
  have hm_ne : m ≠ 0 := by omega
  unfold runDFATable
  simp only [hm_ne, ↓reduceIte]
  have hfin := hfold x ⟨0, hm⟩
  change acc.getD (x.foldl (fun st b => (if b then t1 else t0).getD st 0 % m) 0) false = _
  rw [hfin]
  have heval : M.evalFrom ⟨0, hm⟩ x = M.eval x := by rw [← hstart]; rfl
  rw [heval]
  simp only [acc, List.getD_eq_getElem?_getD, List.getElem?_map, hfin_get (M.eval x),
    Option.map_some, Option.getD_some]
  exact Bool.eq_iff_iff.mpr (by simp [DFA.mem_accepts])

/-- Every `DFA Bool (Fin m)` (`m ≥ 1`, start state `0`) lies in `FinDFARegClass` and hence `InP`. -/
theorem finDFA_inP {m : ℕ} (hm : 0 < m) (M : DFA Bool (Fin m)) (hstart : M.start = ⟨0, hm⟩) :
    FinDFARegClass (fun x => @decide (x ∈ M.accepts) (Classical.propDecidable _)) ∧
    InP (fun x => @decide (x ∈ M.accepts) (Classical.propDecidable _)) := by
  have hreg : FinDFARegClass (fun x => @decide (x ∈ M.accepts) (Classical.propDecidable _)) :=
    ⟨m, (List.finRange m).map (fun s => (M.step s false).val),
     (List.finRange m).map (fun s => (M.step s true).val),
     (List.finRange m).map (fun s => @decide (s ∈ M.accept) (Classical.propDecidable _)),
     fun x => (runDFATable_compileFinDFA hm M hstart x).symm⟩
  exact ⟨hreg, finDFARegClass_subset_inP hreg⟩

/-- **Bridge 1 (`sch82_bridge_finite_automata`):**
Connects `PNP.FiniteAutomata` with Schöning (1982):
1. Every finite word list (`decideWord words`) and every `Fin m` DFA (`m ≥ 1`, start `0`) compiles
   directly into `WordProg` (`FinDFARegClass ⊆ InP`, where `InP` and `InL` are both
   `RecPresentable ∧ ClosedUnderFiniteVar`).
2. Schöning's unconditional `EXP`-intermediate diagonal language `D ∈ InEXP \ (InP ∪ EXPCompleteClass)`
   escapes `FinDFARegClass` (`¬ FinDFARegClass D`).
3. Pairs directly with `PNP.FiniteAutomata.list_language_regular` and
   `PNP.FiniteAutomata.diagonal_language_regular`. -/
theorem sch82_bridge_finite_automata :
    (∀ words : List Word, InP (PNP.FiniteAutomata.decideWord words)) ∧
    (∀ {m : ℕ} (hm : 0 < m) (M : DFA Bool (Fin m)), M.start = ⟨0, hm⟩ →
      FinDFARegClass (fun x => @decide (x ∈ M.accepts) (Classical.propDecidable _)) ∧
      InP (fun x => @decide (x ∈ M.accepts) (Classical.propDecidable _))) ∧
    ((RecPresentable InP ∧ ClosedUnderFiniteVar InP) ∧
      (RecPresentable InL ∧ ClosedUnderFiniteVar InL)) ∧
    (∃ D : Lang, InEXP D ∧ ¬ FinDFARegClass D ∧ ¬ InP D ∧ ¬ PolyManyOneRed expCompleteLang D) ∧
    (∀ words : List Word,
      Language.IsRegular ({input | input ∈ words} : _root_.Language Bool)) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : ℕ),
      Language.IsRegular ({input | PNP.FiniteDiagonal.language run p input = true} :
        _root_.Language Bool)) := by
  obtain ⟨G, _, hEXP, hnotP, hnotHard⟩ := sch82_unconditional_exp_intermediate
  exact ⟨finiteAutomata_decideWord_inP,
    fun {_} hm M hs => finDFA_inP hm M hs,
    ⟨⟨inP_recPresentable, inP_closedUnderFiniteVar⟩,
     ⟨inL_recPresentable, inL_closedUnderFiniteVar⟩⟩,
    ⟨sch82DiagLang expCompleteLang emptyLang G, hEXP,
     fun hreg => hnotP (finDFARegClass_subset_inP hreg), hnotP, hnotHard⟩,
    fun words => PNP.FiniteAutomata.list_language_regular words,
    fun run p => PNP.FiniteAutomata.diagonal_language_regular run p⟩

/-! ## Section 2: Bridge 2 — Constructive Karp–Lipton & Non-Uniform Circuit Lower Bounds -/

/-- **Bridge 2 (`sch82_bridge_constructive_karp_lipton`):**
Pairs Schöning's Ladner (`NP \ (P ∪ NPC)`) and `NP ≠ coNP` uniform-diagonalization corollaries
with `PNP.ConstructiveKarpLipton`'s `P ⊆ P/poly` (`inP_implies_inPPoly`), choice-free Shannon
non-uniform lower bound (`diagonalHardLang_not_inPPoly`), and witness-circuit Karp–Lipton
`Π₂ ↔ Σ₂` collapse (`inPPoly_satWord_imp_pi2_iff_sigma2`). -/
theorem sch82_bridge_constructive_karp_lipton :
    (((∃ L : Lang, InNP L ∧ ¬ InP L) →
        ∃ D : Lang, InNP D ∧ ¬ InP D ∧ ¬ PolyManyOneRed npCompleteLang D) ∧
      ((∃ L : Lang, InNP L ∧ ¬ InCoNP L) →
        ∃ D : Lang, InNP D ∧ ¬ InP D ∧ ¬ InCoNP D ∧ ¬ PolyManyOneRed npCompleteLang D)) ∧
    ((∀ {L : Word → Bool}, PNP.SATCertificate.InP L → PNP.ConstructiveKarpLipton.InPPoly L) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      (PNP.ConstructiveKarpLipton.InPPoly PNP.SATCertificate.satWord →
        ∃ c k : ℕ, ∀ (n₁ n₂ : ℕ) (φ : PNP.FiniteSearch.Formula (n₁ + n₂)),
          PNP.ConstructiveKarpLipton.evalPi2 n₁ n₂ φ = true ↔
            ∃ Cs : List PNP.OracleCircuit.Circuit,
              Cs.length = (PNP.SATCertificate.encodeFormula φ).length + 1 ∧
              (∀ (m : ℕ) (hm : m < Cs.length),
                (PNP.OracleCircuit.encode Cs[m]).length ≤ c * (m + 1) ^ k) ∧
              ∀ (u : Word) (hu : u.length = n₁),
                (PNP.ConstructiveKarpLipton.restrictMany φ u hu).eval
                  (fun i => PNP.OracleCircuit.lookup
                    (PNP.ConstructiveKarpLipton.circuitSelfReduce Cs
                      (PNP.ConstructiveKarpLipton.restrictMany φ u hu)) i) = true)) :=
  ⟨⟨sch82_ladner_and_union_corollaries.2.1, sch82_ladner_and_union_corollaries.2.2.1⟩,
   ⟨fun h => PNP.ConstructiveKarpLipton.inP_implies_inPPoly h,
    PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly,
    fun h => PNP.ConstructiveKarpLipton.inPPoly_satWord_imp_pi2_iff_sigma2 h⟩⟩

/-! ## Section 3: Bridge 3 — Self-Reducible `PSPACE` & Non-Complete Intermediate Sets -/

/-- **Bridge 3 (`sch82_bridge_self_reducible_pspace`):**
Unites Schöning's non-complete intermediate sets and Ladner density step (`A <_m^p D <_m^p B`)
with `PNP.SelfReduciblePSPACE`'s `QBF`-collapsing oracle `bstarQBF` (`bstarQBF_collapsing`),
`testOracleQBF_sat`, and the uniform oracle-solver barrier `no_uniform_qbf_collapsing_solver`. -/
theorem sch82_bridge_self_reducible_pspace :
    (((∃ L : Lang, InNP L ∧ ¬ InP L) →
        ∃ D : Lang, InNP D ∧ ¬ InP D ∧ ¬ PolyManyOneRed npCompleteLang D) ∧
      (∀ {A B : Lang}, DecidableLang A → DecidableLang B → Nontrivial A →
        PolyManyOneRed A B → ¬ PolyManyOneRed B A →
        ∃ D : Lang, DecidableLang D ∧
          PolyManyOneRed A D ∧ ¬ PolyManyOneRed D A ∧
          PolyManyOneRed D B ∧ ¬ PolyManyOneRed B D)) ∧
    (PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
      (∀ (A : Word → Bool) (n : ℕ),
        PNP.SelfReduciblePSPACE.OracleQBF.Sat A
          (PNP.SelfReduciblePSPACE.encodeOracleQBF
            (PNP.SelfReduciblePSPACE.testOracleQBF n)) ↔
          PNP.FreshBlock.BlockTrue A n) ∧
      ¬ ∃ e : ℕ, ∀ A : Word → Bool,
        PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
        ∃ c k : ℕ, ∀ x : Word, ∃ b : Bool,
          PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
          (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) :=
  ⟨⟨sch82_ladner_and_union_corollaries.2.1, sch82_dense_intermediate_degrees.1⟩,
   ⟨PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
    PNP.SelfReduciblePSPACE.testOracleQBF_sat,
    PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩⟩

/-! ## Section 4: Bridge 4 — Chandra–Kozen–Stockmeyer `APTIME = PSPACE` & `EXP` Gap Constructions -/

/-- **Bridge 4 (`sch82_bridge_cks_aptime_pspace`):**
Pairs Schöning's unconditional `EXP \ (P ∪ EXP-complete)` intermediate set and strictly ascending
infinite `EXP` degree chain with Chandra–Kozen–Stockmeyer (1981)'s alternating time-vs-space
closure theorems (`aptime_pspace_simulations`, `alogspace_compl`, `apspace_compl`) from
`PNP.CKSAPTimeEqPSPACETheorem`. -/
theorem sch82_bridge_cks_aptime_pspace :
    ((∃ D : Lang, InEXP D ∧ ¬ InP D ∧ ¬ PolyManyOneRed expCompleteLang D) ∧
      (∃ chain : ℕ → Lang,
        (∀ n : ℕ, InEXP (chain n) ∧ ¬ InP (chain n) ∧ ¬ PolyManyOneRed expCompleteLang (chain n)) ∧
        (∀ n : ℕ, PolyManyOneRed (chain n) (chain (n + 1)) ∧
          ¬ PolyManyOneRed (chain (n + 1)) (chain n)))) ∧
    ((∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.ALOGSPACE L →
        PNP.CKSAPTimeEqPSPACETheorem.ALOGSPACE (fun x => !L x)) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APSPACE L →
        PNP.CKSAPTimeEqPSPACETheorem.APSPACE (fun x => !L x))) :=
  ⟨⟨sch82_ladner_and_union_corollaries.2.2.2, sch82_dense_intermediate_degrees.2.2⟩,
   ⟨PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.1,
    PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.2,
    fun _ h => PNP.CKSAPTimeEqPSPACETheorem.alogspace_compl h,
    fun _ h => PNP.CKSAPTimeEqPSPACETheorem.apspace_compl h⟩⟩

/-! ## Section 5: Bridge 5 — Grand Barrier Synthesis (Peano Consistency Isolated) -/

/-- **Bridge 5 (`sch82_bridge_grand_barrier_synthesis`, Peano-consistency isolated):**
Unites Schöning's uniform diagonalization, `NP \ (P ∪ NPC)`, unconditional
`EXP \ (P ∪ EXP-complete)`, and sharpness contrasts with:
- Active-variable SAT equivalence and choice-free Shannon non-uniform lower bound (the first two
  conjuncts of `unconditional_constructive_separations_choice_free`), and
- The four-barrier synthesis (`four_barrier_and_escape_route_synthesis`: relativization vs.
  white-box non-extensionality, Razborov–Rudich natural proofs vs. anti-largeness, indirect
  diagonalization quartic ceiling, and Williams/meta-complexity polarity).

The `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` premise enters strictly via
`four_barrier_and_escape_route_synthesis`. -/
theorem sch82_bridge_grand_barrier_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((∀ {𝒞₁ 𝒞₂ : LangClass} {A₁ A₂ : Lang},
        RecPresentable 𝒞₁ → ClosedUnderFiniteVar 𝒞₁ →
        RecPresentable 𝒞₂ → ClosedUnderFiniteVar 𝒞₂ →
        DecidableLang A₁ → DecidableLang A₂ →
        ¬ 𝒞₁ A₁ → ¬ 𝒞₂ A₂ →
        ∃ G : Lang, InP G ∧
          ¬ 𝒞₁ (sch82DiagLang A₁ A₂ G) ∧ ¬ 𝒞₂ (sch82DiagLang A₁ A₂ G) ∧
          PolyManyOneRed (sch82DiagLang A₁ A₂ G) (disjointUnion A₁ A₂)) ∧
      ((∃ L : Lang, InNP L ∧ ¬ InP L) →
        ∃ D : Lang, InNP D ∧ ¬ InP D ∧ ¬ PolyManyOneRed npCompleteLang D) ∧
      (∃ D : Lang, InEXP D ∧ ¬ InP D ∧ ¬ PolyManyOneRed expCompleteLang D) ∧
      (¬ ClosedUnderFiniteVar (inPFixedEmpty false) ∧ ¬ RecPresentable notFinVarFull)) ∧
    ((∀ {n : ℕ} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1 ∧ ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ3 ∧ ¬ PNP.OracleCounterexample.RelativizedQ4) ∧
      (∀ {S invDenom : ℕ → ℕ} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ (p : PNP.BinaryMachine.Program) (x : Word) (m T : ℕ),
        20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
          (PNP.SATCertificate.compileTableauFormula p x m T)).card ∧
        200 * T ^ 4 ≤ (PNP.SATCertificate.compileTableauWord p x m T).length) ∧
      (∀ {B S D_bound T_fast : ℕ → ℕ},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
          False)) := by
  have hcore := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨fun h1 hf1 h2 hf2 hd1 hd2 hn1 hn2 =>
        let ⟨G, hGP, ⟨hnot1, hnot2⟩, hred, _, _, _⟩ :=
          sch82_uniform_diagonalization h1 hf1 h2 hf2 hd1 hd2 hn1 hn2
        ⟨G, hGP, hnot1, hnot2, hred⟩,
      sch82_ladner_and_union_corollaries.2.1,
      sch82_ladner_and_union_corollaries.2.2.2,
      ⟨inPFixedEmpty_not_closedUnderFiniteVar false, notFinVarFull_not_recPresentable⟩⟩,
    ⟨hcore.1, hcore.2.1⟩,
    ⟨⟨hbar.1.1.1, hbar.1.1.2.1, hbar.1.1.2.2.1, hbar.1.1.2.2.2.1, hbar.1.1.2.2.2.2.1⟩,
     hbar.2.1.1,
     hbar.2.2.1.1,
     hbar.2.2.2.1⟩⟩

/-! ## Section 6: Unified Schöning (1982) Uniform Diagonalization Atlas -/

/-- **Unified Schöning (1982) Uniform Diagonalization Atlas
(`uniform_diag_schoning82_atlas`):**
Master capstone combining the full formalization of Uwe Schöning,
*"A uniform approach to obtain diagonal sets in complexity classes"*,
*Theoretical Computer Science* **18**(1):95–103 (April 1982, `doi:10.1016/0304-3975(82)90114-1`):
1. **Flagship Theorem 1 (`sch82_uniform_diagonalization`):**
   Explicit self-clocked lookback gap indicator `G ∈ InP` yielding
   `D := (A₁ ∩ G) ∪ (A₂ \ G) ∉ 𝒞₁ ∪ 𝒞₂` with `D ≤_m^p A₁ ⊕ A₂` and `InNP`/`InEXP` transfer.
2. **Flagship Theorem 2 (`sch82_ladner_and_union_corollaries`):**
   Countable effective unions, Ladner's theorem (`P ≠ NP ⇒ NP \ (P ∪ NPC)`),
   `NP ≠ coNP ⇒ NP \ (P ∪ coNP ∪ NPC)`, and unconditional `EXP \ (P ∪ EXP-complete)`.
3. **Flagship Theorem 3 (`sch82_dense_intermediate_degrees`):**
   Ladner's density step (`A <_m^p D <_m^p B`), conditional infinite strictly ascending chain inside
   `NP \ (P ∪ NPC)`, and unconditional infinite strictly ascending chain inside
   `EXP \ (P ∪ EXP-complete)`.
4. **Three Structural Sharpness Contrasts & Four Executable `decide` Witnesses
   (`Sch82SharpnessAndWitnessTheorem`):**
   Necessity of `ClosedUnderFiniteVar`, necessity of `RecPresentable`, necessity of base separation
   (`P = NP` collapse), and all four kernel-checked `decide` certificates.
5. **Five Live Public `PNP` Bridges:**
   `FiniteAutomata`, `ConstructiveKarpLipton`, `SelfReduciblePSPACE`, `CKSAPTimeEqPSPACETheorem`,
   and `GrandBarrierSynthesis` (isolating `[FFL.Entailment.Consistent Peano]` strictly here). -/
theorem uniform_diag_schoning82_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Flagship Theorem 1 — Schöning (1982) Main Uniform Diagonalization Theorem:
    (∀ {𝒞₁ 𝒞₂ : LangClass} {A₁ A₂ : Lang},
      RecPresentable 𝒞₁ → ClosedUnderFiniteVar 𝒞₁ →
      RecPresentable 𝒞₂ → ClosedUnderFiniteVar 𝒞₂ →
      DecidableLang A₁ → DecidableLang A₂ →
      ¬ 𝒞₁ A₁ → ¬ 𝒞₂ A₂ →
      ∃ G : Lang, InP G ∧
        ¬ 𝒞₁ (sch82DiagLang A₁ A₂ G) ∧ ¬ 𝒞₂ (sch82DiagLang A₁ A₂ G) ∧
        PolyManyOneRed (sch82DiagLang A₁ A₂ G) (disjointUnion A₁ A₂)) ∧
    -- (2) Flagship Theorem 2 — Countable Effective Unions, Ladner, `NP ≠ coNP`, & `EXP`:
    (((∃ L : Lang, InNP L ∧ ¬ InP L) →
        ∃ D : Lang, InNP D ∧ ¬ InP D ∧ ¬ PolyManyOneRed npCompleteLang D) ∧
      ((∃ L : Lang, InNP L ∧ ¬ InCoNP L) →
        ∃ D : Lang, InNP D ∧ ¬ InP D ∧ ¬ InCoNP D ∧ ¬ PolyManyOneRed npCompleteLang D) ∧
      (∃ D : Lang, InEXP D ∧ ¬ InP D ∧ ¬ PolyManyOneRed expCompleteLang D)) ∧
    -- (3) Flagship Theorem 3 — Ladner Density & Unconditional Infinite `EXP` Chain:
    ((∀ {A B : Lang}, DecidableLang A → DecidableLang B → Nontrivial A →
        PolyManyOneRed A B → ¬ PolyManyOneRed B A →
        ∃ D : Lang, DecidableLang D ∧
          PolyManyOneRed A D ∧ ¬ PolyManyOneRed D A ∧
          PolyManyOneRed D B ∧ ¬ PolyManyOneRed B D) ∧
      (∃ chain : ℕ → Lang,
        (∀ n : ℕ, InEXP (chain n) ∧ ¬ InP (chain n) ∧ ¬ PolyManyOneRed expCompleteLang (chain n)) ∧
        (∀ n : ℕ, PolyManyOneRed (chain n) (chain (n + 1)) ∧
          ¬ PolyManyOneRed (chain (n + 1)) (chain n)))) ∧
    -- (4) Sharpness Contrasts & Four Executable `decide` Witnesses:
    ((¬ ClosedUnderFiniteVar (inPFixedEmpty false) ∧
        ∀ G : Lang, InP G →
          inPFixedEmpty false (sch82DiagLang fullLang emptyLang G) ∨
          inPFixedEmpty true (sch82DiagLang fullLang emptyLang G)) ∧
      (¬ RecPresentable notFinVarFull ∧
        ∀ G : Lang,
          notFinVarFull (sch82DiagLang fullLang emptyLang G) ∨
          finVarFull (sch82DiagLang fullLang emptyLang G)) ∧
      ((∀ L : Lang, InNP L → InP L) →
        ¬ ∃ D : Lang, InNP D ∧ ¬ InP D ∧ ¬ PolyManyOneRed npCompleteLang D) ∧
      ((List.range 16).map toyLookbackGap =
          [true, true, true, false, false, false, false,
           true, true, true, true, true, false, false, false, false] ∧
        (wordsOfLen 3 ++ wordsOfLen 4).all (fun x =>
          witnessPatchedEvenLen x == witnessEvenLen x) = true ∧
        evalCNF3 [true, true, false] witnessCNF3 = true ∧
        (wordsOfLen 3).all (fun x =>
          sch82DiagLang witnessA1 witnessA2 witnessG x ==
            disjointUnion witnessA1 witnessA2
              (if witnessG x then false :: x else true :: x)) = true)) ∧
    -- (5) Five Live Public `PNP` Bridges:
    ((∀ words : List Word, InP (PNP.FiniteAutomata.decideWord words)) ∧
      (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
      (PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
      (¬ PNP.OracleCounterexample.RelativizedQ1)) := by
  have hb1 := sch82_bridge_finite_automata
  have hb2 := sch82_bridge_constructive_karp_lipton
  have hb3 := sch82_bridge_self_reducible_pspace
  have hb4 := sch82_bridge_cks_aptime_pspace
  have hb5 := sch82_bridge_grand_barrier_synthesis
  exact ⟨hb5.1.1,
    ⟨sch82_ladner_and_union_corollaries.2.1,
     sch82_ladner_and_union_corollaries.2.2.1,
     sch82_ladner_and_union_corollaries.2.2.2⟩,
    ⟨sch82_dense_intermediate_degrees.1, sch82_dense_intermediate_degrees.2.2⟩,
    ⟨⟨inPFixedEmpty_not_closedUnderFiniteVar false,
      sch82_non_finvar_class_escape.2.2.2.2.2.2.2.2⟩,
     ⟨notFinVarFull_not_recPresentable,
      sch82_non_rec_presentable_escape.2.2.2.2.2.2.2⟩,
     fun h => (sch82_collapse_when_base_inside.1 h).2,
     sch82_all_decide_witnesses⟩,
    ⟨hb1.1, hb2.2.2.1, hb3.2.1, hb4.2.2.1, hb5.2.2.1.2.1⟩⟩

end PNP.UniformDiagSchoning82Atlas
